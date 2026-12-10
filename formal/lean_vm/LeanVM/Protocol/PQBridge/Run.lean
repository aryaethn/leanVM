/-
  LeanVM.Protocol.PQBridge.Run

  The whole-run correspondence between the compiled verifier's run and the bridge's sponge
  run along a history (`PQBridge.runHist`): the supply's indexing, a successful run's trace and
  its every completed prefix, the original single-permutation interpreter, the log of the calls
  tagged by call site, and the group starts without ghost reachability. A separate module on the
  bridge (`LeanVM.Protocol.PQBridge`), which it leaves unchanged; nothing imports this module.
-/

module

public import LeanVM.Protocol.PQBridge
public import LeanVM.Protocol.WithHashBridge

/-!
# A successful run of the compiled verifier is its sponge run along a history

* **The supply's indexing** (`Supply.shift`, `Supply.cons`, `evOps_shift`, `runHist_shift`,
  `shift_one_cons`, `supplyOf`, `runHist_supplyOf_cons`): every event, a challenge and an opening
  included, takes one index of the supply; shifting a supply shifts the whole sponge run (`runHist`,
  a `StateM` program, not only its last sponge).
* **Successful steps, at every completed prefix** (`Step`, `Steps`, `runWithHash_eq_some_iff_steps`,
  `Steps.after`, `Steps.runHist_writer`, `Steps.prefix`, `runWithHash_prefixes`,
  `runWithHash_sponge_projection`, and the inversions `Step.read_eq`, `Step.sample_eq`,
  `Step.grind_eq`, `Step.commit_eq`, `Step.query_eq`): a run of `runWithHash` with any hash `H` and
  any total state function `F` returns exactly when it is a trace of the interpreter's successful steps,
  which records the actual scalars, challenges, bits, commitment shapes and opening rows, and whose
  auxiliary records (nonces, root halves) form one supply; along every completed prefix of the trace
  the program follows the history to the actual continuation and the sponge run with that one supply
  reaches the actual sponge.
* **The statement's run** (`run_prefixes`, `run_sponge_projection`, `runProofBool_eq_true_iff`,
  `runProofBool_projection`, `run_ret_not_accepting`): the statement's `Compile.run` over one
  permutation, through `run_eq_withHash`; a verifier's acceptance is a successful run returning
  `true` with no byte left, which a successful run alone does not give.
* **The calls by call site** (`CallSite`, `tagPerm`, `runTagged`, `transcriptRun`,
  `runTagged_writer`, `runTagged_erase`, `runTagged_transcript`, `Steps.log_prefix`,
  `run_log_prefixes`, `run_log_projection`, `length_eq_transcript_add_merkle`, and the counts
  `runHist_sample_cached`, `runHist_sample_fresh`, `runHist_grind_full`, `runHist_grind_room`,
  `runHist_commit_span`, `runHist_grind_sample`): the run with every permutation call logged with
  its call site, the transcript's or the Merkle hash's, both the same `F`. Erasing the tags gives
  the statement's run with the permutation logging its inputs; the transcript's calls alone are the
  sponge run's log, at every completed prefix; every call is one or the other. The tags are the
  observer's, by call site and never by value: no independence of the two sites follows.
* **Group starts without `Reachable`** (`read_inv_of_after`, `grind_inv_of_after`,
  `commit_inv_of_after`, `group_start_of_after`, `after_of_reachable`, `group_start_of_run`,
  `group_start_next_sample`, `Steps.group_start_actual`, `group_start_actual_of_run`,
  `group_start_call_of_run`): `group_start_along` with `P.after h = some q` in place of `Reachable`;
  at a read or a commitment it describes the squeeze that would come next, and only a next challenge
  in the trace makes it an actual call, which is then the last transcript call in the log through that challenge.
* **Controls** (`nonce_index_counts_every_event`, `absorbNonce_log_injective`,
  `move_indexed_nonce_replays_other_log`, `keccak256With_merkle_calls`,
  `keccak256With_log_ne_transcript`, `value_filter_misattributes`, `not_reachable_of_after`): an
  index of the prover's moves alone reads another nonce and replays another log; the Merkle hash's
  calls are calls of the permutation that the sponge run does not log, so a log of all calls
  overcounts; attributing calls by value miscounts; a followed history need not be `Reachable`.

The transport of a monad-generic program between two instantiations (`MonadRel`) carries the three
log facts of the calls by call site through `runWithHash`, `openWithHash` and `keccak256With`.

`F` is a total state function throughout. The call sites use it without assuming bijectivity.

The run starts from a given state: the statement's digest and the sponge's seed, computed before it,
are outside these theorems. Nothing here makes a history `Reachable`: its committed words are
annotations, and the opening rows need not be answers from them (`not_reachable_of_after`).
-/

namespace LeanVM.Protocol.PQBridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The supply's indexing -/

/-- The supply from index `k` on: its index `i` is the supply's `k + i`. -/
def Supply.shift (sup : Supply) (k : ℕ) : Supply where
  nonce i := sup.nonce (k + i)
  half i := sup.half (k + i)

/-- The supply with `n` and `hv` at index `0`, then `tail` from index `1` on. -/
def Supply.cons (n : Parameters.E) (hv : Parameters.E × Parameters.E) (tail : Supply) : Supply where
  nonce
    | 0 => n
    | i + 1 => tail.nonce i
  half
    | 0 => hv
    | i + 1 => tail.half i

/-- The record in front: its nonce at index `0`. -/
@[simp] theorem Supply.cons_nonce_zero (n : Parameters.E) (hv : Parameters.E × Parameters.E)
    (tail : Supply) : (Supply.cons n hv tail).nonce 0 = n := rfl

/-- The record in front: its root halves at index `0`. -/
@[simp] theorem Supply.cons_half_zero (n : Parameters.E) (hv : Parameters.E × Parameters.E)
    (tail : Supply) : (Supply.cons n hv tail).half 0 = hv := rfl

/-- Past the record in front, the nonces are the tail's, one index on. -/
@[simp] theorem Supply.cons_nonce_succ (n : Parameters.E) (hv : Parameters.E × Parameters.E)
    (tail : Supply) (i : ℕ) : (Supply.cons n hv tail).nonce (i + 1) = tail.nonce i := rfl

/-- Past the record in front, the root halves are the tail's, one index on. -/
@[simp] theorem Supply.cons_half_succ (n : Parameters.E) (hv : Parameters.E × Parameters.E)
    (tail : Supply) (i : ℕ) : (Supply.cons n hv tail).half (i + 1) = tail.half i := rfl

/-- An event's operations read the supply at its index only: shifting the supply by `k` is
reading it `k` further on. -/
theorem evOps_shift (sup : Supply) (k i : ℕ) (e : Ev) :
    evOps (sup.shift k) i e = evOps sup (k + i) e := by
  cases e <;> rfl

/-- One step of the sponge run along a history. -/
theorem runHist_cons (F : KeccakState → KeccakState) (sup : Supply) (i : ℕ) (e : Ev)
    (es : List Ev) (sp : Sponge) :
    runHist F sup i (e :: es) sp =
      (runOps F (evOps sup i e) sp >>= fun sp' ↦ runHist F sup (i + 1) es sp') := rfl

/-- **Shifting the supply shifts the whole run**: the sponge run along a history from index `i`
with the supply shifted by `k` is, as a `StateM` program, the run from index `k + i` with the
supply. Every event moves the index, a challenge and an opening included. -/
theorem runHist_shift (F : KeccakState → KeccakState) (sup : Supply) (k : ℕ) :
    ∀ (i : ℕ) (h : List Ev) (sp : Sponge),
      runHist F (sup.shift k) i h sp = runHist F sup (k + i) h sp
  | _, [], _ => rfl
  | i, e :: es, sp => by
    have ih : (fun sp' ↦ runHist F (sup.shift k) (i + 1) es sp') =
        fun sp' ↦ runHist F sup (k + i + 1) es sp' :=
      funext fun sp' ↦ runHist_shift F sup k (i + 1) es sp'
    rw [runHist_cons, runHist_cons, evOps_shift, ih]

/-- The supply with a record in front, shifted by one, is the supply it was put in front of. -/
theorem shift_one_cons (n : Parameters.E) (hv : Parameters.E × Parameters.E) (tail : Supply) :
    (Supply.cons n hv tail).shift 1 = tail := by
  cases tail with
  | mk nonce half =>
    simp only [Supply.shift, Nat.add_comm 1, Supply.cons_nonce_succ, Supply.cons_half_succ]

/-- The run along `e :: es` with a record in front of the supply is the event's operations with
the record, then the run along `es` with the rest of the supply, from index `0` again. -/
theorem runHist_supplyOf_cons (F : KeccakState → KeccakState) (n : Parameters.E)
    (hv : Parameters.E × Parameters.E) (tail : Supply) (e : Ev) (es : List Ev) (sp : Sponge) :
    runHist F (Supply.cons n hv tail) 0 (e :: es) sp =
      (runOps F (evOps (Supply.cons n hv tail) 0 e) sp >>= fun sp' ↦ runHist F tail 0 es sp') := by
  have h1 : (fun sp' ↦ runHist F (Supply.cons n hv tail) (0 + 1) es sp') =
      fun sp' ↦ runHist F tail 0 es sp' := by
    funext sp'
    have := runHist_shift F (Supply.cons n hv tail) 1 0 es sp'
    rw [shift_one_cons] at this
    exact this.symm
  rw [runHist_cons, h1]

/-- What a successful step reads beyond its event: the nonce of a proof of work and the two
halves of a commitment's root (the other events' records are not read). -/
structure StepAux where
  /-- The proof of work's nonce. -/
  nonce : Parameters.E
  /-- The commitment's root, as its two halves. -/
  halves : Parameters.E × Parameters.E

/-- The supply of a trace's records: the `j`-th record at index `j`, then `tail`. -/
def supplyOf : List (Ev × StepAux) → Supply → Supply
  | [], tail => tail
  | (_, a) :: tr, tail => Supply.cons a.nonce a.halves (supplyOf tr tail)

/-- A trace's supply, in two pieces: the first piece's records, then the second's. -/
theorem supplyOf_append (tr tr' : List (Ev × StepAux)) (tail : Supply) :
    supplyOf (tr ++ tr') tail = supplyOf tr (supplyOf tr' tail) := by
  induction tr with
  | nil => rfl
  | cons p tr ih =>
    obtain ⟨e, a⟩ := p
    simp only [List.cons_append, supplyOf, ih]

/-- A trace's supply, read through a prefix: the prefix's records, then the rest's. -/
theorem supplyOf_take_drop (tr : List (Ev × StepAux)) (j : ℕ) (tail : Supply) :
    supplyOf tr tail = supplyOf (tr.take j) (supplyOf (tr.drop j) tail) := by
  conv_lhs => rw [← List.take_append_drop j tr]
  exact supplyOf_append _ _ _

/-! ## Transport between two instantiations of a monad-generic program -/

/-- A relation between computations of two monads that relates equal returns and that sequencing
keeps: the form of a simulation of one instantiation of a monad-generic program by another. -/
structure MonadRel (m₁ m₂ : Type → Type) [Monad m₁] [Monad m₂] where
  /-- The relation. -/
  R : {β : Type} → m₁ β → m₂ β → Prop
  /-- It relates equal returns. -/
  rel_pure : ∀ {β : Type} (b : β), R (Pure.pure b) (Pure.pure b)
  /-- Sequencing keeps it. -/
  rel_bind : ∀ {β γ : Type} {x₁ : m₁ β} {x₂ : m₂ β} {f₁ : β → m₁ γ} {f₂ : β → m₂ γ},
    R x₁ x₂ → (∀ b, R (f₁ b) (f₂ b)) → R (x₁ >>= f₁) (x₂ >>= f₂)

namespace MonadRel

variable {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂] (ρ : MonadRel m₁ m₂)

/-- A relation of the two branches gives one of the conditionals on the same condition. -/
theorem rel_ite {β : Type} {c : Prop} {inst : Decidable c} {a₁ b₁ : m₁ β} {a₂ b₂ : m₂ β}
    (ha : c → ρ.R a₁ a₂) (hb : ¬c → ρ.R b₁ b₂) :
    ρ.R (@ite _ c inst a₁ b₁) (@ite _ c inst a₂ b₂) := by
  cases inst with
  | isFalse h => exact hb h
  | isTrue h => exact ha h

/-- Mapping related functions over a list: related computations. -/
theorem rel_mapM [LawfulMonad m₁] [LawfulMonad m₂] {β γ : Type} {f₁ : β → m₁ γ} {f₂ : β → m₂ γ}
    (hf : ∀ b, ρ.R (f₁ b) (f₂ b)) : ∀ l : List β, ρ.R (l.mapM f₁) (l.mapM f₂)
  | [] => by
    simp only [List.mapM_nil]
    exact ρ.rel_pure _
  | b :: l => by
    simp only [List.mapM_cons]
    exact ρ.rel_bind (hf b) fun _ ↦ ρ.rel_bind (rel_mapM hf l) fun _ ↦ ρ.rel_pure _

/-- A duplex on related permutations. -/
theorem rel_duplex {π₁ : KeccakState → m₁ KeccakState} {π₂ : KeccakState → m₂ KeccakState}
    (hπ : ∀ u, ρ.R (π₁ u) (π₂ u)) (sp : Sponge) : ρ.R (duplex π₁ sp) (duplex π₂ sp) := by
  unfold duplex
  exact ρ.rel_bind (hπ _) fun _ ↦ ρ.rel_pure _

/-- Absorbing on related permutations. -/
theorem rel_absorb {π₁ : KeccakState → m₁ KeccakState} {π₂ : KeccakState → m₂ KeccakState}
    (hπ : ∀ u, ρ.R (π₁ u) (π₂ u)) (sp : Sponge) (x : Parameters.E) (t : ℕ) :
    ρ.R (absorb π₁ sp x t) (absorb π₂ sp x t) := by
  unfold absorb
  dsimp only
  exact ρ.rel_ite (fun _ ↦ ρ.rel_bind (ρ.rel_duplex hπ sp) fun _ ↦ ρ.rel_pure _)
    fun _ ↦ ρ.rel_bind (ρ.rel_pure _) fun _ ↦ ρ.rel_pure _

/-- A squeeze on related permutations, a cached challenge included. -/
theorem rel_squeeze {π₁ : KeccakState → m₁ KeccakState} {π₂ : KeccakState → m₂ KeccakState}
    (hπ : ∀ u, ρ.R (π₁ u) (π₂ u)) (sp : Sponge) : ρ.R (squeeze π₁ sp) (squeeze π₂ sp) := by
  rcases sp with ⟨state, pending, _ | c⟩
  · exact ρ.rel_bind (ρ.rel_duplex hπ _) fun _ ↦ ρ.rel_pure _
  · exact ρ.rel_pure _

/-- A proof of work's absorption and permutation on related permutations. -/
theorem rel_absorbNonce {π₁ : KeccakState → m₁ KeccakState} {π₂ : KeccakState → m₂ KeccakState}
    (hπ : ∀ u, ρ.R (π₁ u) (π₂ u)) (sp : Sponge) (n : Parameters.E) :
    ρ.R (absorbNonce π₁ sp n) (absorbNonce π₂ sp n) := by
  unfold absorbNonce
  exact ρ.rel_bind (ρ.rel_absorb hπ _ _ _) fun _ ↦ ρ.rel_bind (ρ.rel_duplex hπ _) fun _ ↦
    ρ.rel_pure _

/-- Keccak's absorption of whole blocks and the padded last one on related permutations. -/
theorem rel_absorbWith {π₁ : KeccakState → m₁ KeccakState} {π₂ : KeccakState → m₂ KeccakState}
    (hπ : ∀ u, ρ.R (π₁ u) (π₂ u)) :
    ∀ (n : ℕ) (state : KeccakState) (data : List UInt8),
      ρ.R (absorbWith π₁ n state data) (absorbWith π₂ n state data)
  | 0, _, _ => by
    simp only [absorbWith, absorbBlockWith]
    exact hπ _
  | n + 1, _, _ => by
    simp only [absorbWith, absorbBlockWith]
    exact ρ.rel_bind (hπ _) fun st ↦ rel_absorbWith hπ n st _

/-- Keccak-256 on related permutations. -/
theorem rel_keccak256With {π₁ : KeccakState → m₁ KeccakState}
    {π₂ : KeccakState → m₂ KeccakState} (hπ : ∀ u, ρ.R (π₁ u) (π₂ u)) (data : List UInt8) :
    ρ.R (keccak256With π₁ data) (keccak256With π₂ data) := by
  unfold keccak256With
  exact ρ.rel_bind (ρ.rel_absorbWith hπ _ _ _) fun _ ↦ ρ.rel_pure _

variable [LawfulMonad m₁] [LawfulMonad m₂]

/-- The climb of a Merkle opening's levels on related hashes. -/
theorem rel_climbLevelsWithHash {H₁ : Bytes → m₁ Digest256} {H₂ : Bytes → m₂ Digest256}
    (hH : ∀ b, ρ.R (H₁ b) (H₂ b)) :
    ∀ (height : ℕ) (nodes : List (ℕ × Digest256)) (bytes : Bytes),
      ρ.R (climbLevelsWithHash H₁ height nodes bytes) (climbLevelsWithHash H₂ height nodes bytes)
  | 0, _, _ => ρ.rel_pure _
  | height + 1, nodes, bytes => by
    simp only [climbLevelsWithHash]
    rcases pairUp nodes bytes with _ | ⟨pairs, bytes'⟩
    · exact ρ.rel_pure _
    · refine ρ.rel_bind (ρ.rel_mapM (fun p ↦ ?_) _) fun up ↦
        ρ.rel_bind (rel_climbLevelsWithHash hH height up bytes') fun r ↦ ?_
      · obtain ⟨i, l, r⟩ := p
        exact ρ.rel_bind (hH _) fun _ ↦ ρ.rel_pure _
      · rcases r with _ | ⟨levels, top, bytes''⟩ <;> exact ρ.rel_pure _

/-- A Merkle opening on related hashes. -/
theorem rel_openWithHash {H₁ : Bytes → m₁ Digest256} {H₂ : Bytes → m₂ Digest256}
    (hH : ∀ b, ρ.R (H₁ b) (H₂ b)) (root : Digest256) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes) :
    ρ.R (openWithHash H₁ root height width row ps bytes)
      (openWithHash H₂ root height width row ps bytes) := by
  unfold openWithHash
  dsimp only
  split
  · exact ρ.rel_pure _
  · refine ρ.rel_bind (ρ.rel_mapM (fun p ↦ ?_) _) fun nodes ↦
      ρ.rel_bind (ρ.rel_climbLevelsWithHash hH _ _ _) fun r ↦ ?_
    · obtain ⟨q, leaf⟩ := p
      exact ρ.rel_bind (hH _) fun _ ↦ ρ.rel_pure _
    · rcases r with _ | ⟨levels, top, bytes'⟩
      · exact ρ.rel_pure _
      · exact ρ.rel_ite (fun _ ↦ ρ.rel_pure _) fun _ ↦ ρ.rel_pure _

/-- **The compiled run is transported** by any relation the hash and the permutation are. -/
theorem rel_runWithHash {H₁ : Bytes → m₁ Digest256} {H₂ : Bytes → m₂ Digest256}
    {F₁ : KeccakState → m₁ KeccakState} {F₂ : KeccakState → m₂ KeccakState}
    (hH : ∀ b, ρ.R (H₁ b) (H₂ b)) (hF : ∀ u, ρ.R (F₁ u) (F₂ u)) {α : Type}
    (P : VerifierProgram α) :
    ∀ s, ρ.R (runWithHash H₁ F₁ P s) (runWithHash H₂ F₂ P s) := by
  induction P with
  | ret a => intro s; exact ρ.rel_pure _
  | fail => intro s; exact ρ.rel_pure _
  | read k ih =>
    intro s
    simp only [runWithHash]
    split
    · exact ρ.rel_bind (ρ.rel_absorb hF _ _ _) fun _ ↦ ih _ _
    · exact ρ.rel_pure _
  | sample k ih =>
    intro s
    simp only [runWithHash]
    exact ρ.rel_bind (ρ.rel_squeeze hF _) fun r ↦ by
      obtain ⟨c, sp⟩ := r
      exact ih c _
  | grind bits k ih =>
    intro s
    simp only [runWithHash]
    split
    · exact ρ.rel_bind (ρ.rel_absorbNonce hF _ _) fun r ↦ by
        obtain ⟨pow, sp⟩ := r
        exact ρ.rel_ite (fun _ ↦ ih _) fun _ ↦ ρ.rel_pure _
    · exact ρ.rel_pure _
  | commit height width row k ih =>
    intro s
    simp only [runWithHash]
    split
    · split
      · exact ρ.rel_bind (ρ.rel_absorb hF _ _ _) fun _ ↦
          ρ.rel_bind (ρ.rel_absorb hF _ _ _) fun _ ↦ ih _
      · exact ρ.rel_pure _
    · exact ρ.rel_pure _
  | query i ps k ih =>
    intro s
    simp only [runWithHash]
    split
    · refine ρ.rel_bind (ρ.rel_openWithHash hH _ _ _ _ _ _) fun r ↦ ?_
      rcases r with _ | ⟨openings, rest⟩
      · exact ρ.rel_pure _
      · exact ih _ _
    · exact ρ.rel_pure _

end MonadRel

/-- A computation of `Id` and one that returns its value and appends the same entries to any
log: the writer form of a run whose permutation logs and returns what `Id`'s would. -/
def writerRel (ω : Type) : MonadRel Id (StateM (List ω)) where
  R y x := ∃ w, ∀ L, x.run L = (y, L ++ w)
  rel_pure _ := ⟨[], fun L ↦ by rw [List.append_nil]; rfl⟩
  rel_bind := by
    rintro β γ x₁ x₂ f₁ f₂ ⟨w, hw⟩ hf
    obtain ⟨w', hw'⟩ := hf x₁
    refine ⟨w ++ w', fun L ↦ ?_⟩
    show (f₂ (x₂.run L).1).run (x₂.run L).2 = (f₁ x₁, L ++ (w ++ w'))
    rw [hw L, ← List.append_assoc]
    exact hw' _

/-- A computation of `Id` and one that returns its value and leaves any state as it is. -/
def silentRel (σ : Type) : MonadRel Id (StateM σ) where
  R y x := ∀ L, x.run L = (y, L)
  rel_pure _ _ := rfl
  rel_bind := by
    intro β γ x₁ x₂ f₁ f₂ hx hf L
    show (f₂ (x₂.run L).1).run (x₂.run L).2 = (f₁ x₁, L)
    rw [hx L]
    exact hf _ _

/-- Two state computations that agree once the first's state is mapped by `g`: from any state,
the first's value and mapped state are the second's from the mapped state. -/
def stateRel {σ₁ σ₂ : Type} (g : σ₁ → σ₂) : MonadRel (StateM σ₁) (StateM σ₂) where
  R x y := ∀ L, ((x.run L).1, g (x.run L).2) = y.run (g L)
  rel_pure _ _ := rfl
  rel_bind := by
    intro β γ x₁ x₂ f₁ f₂ hx hf L
    show (((f₁ (x₁.run L).1).run (x₁.run L).2).1, g ((f₁ (x₁.run L).1).run (x₁.run L).2).2) =
      (f₂ (x₂.run (g L)).1).run (x₂.run (g L)).2
    rw [← hx L]
    exact hf _ _

/-- The writer form, read: the computation runs on as its value would, after its entries. -/
theorem run_bind_writer {ω β γ : Type} {y : β} {x : StateM (List ω) β} {w : List ω}
    (hw : ∀ L, x.run L = (y, L ++ w)) (f : β → StateM (List ω) γ) (L : List ω) :
    (x >>= f).run L = (f y).run (L ++ w) := by
  show (f (x.run L).1).run (x.run L).2 = _
  rw [hw L]

/-- The permutation logging its input is a writer of the permutation. -/
theorem logPerm_writer (F : KeccakState → KeccakState) (u : KeccakState) :
    (writerRel KeccakState).R (F u) (logPerm F u) :=
  ⟨[u], fun _ ↦ rfl⟩

/-! ## The compiled run's clauses, in any monad -/

section Clauses

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)
  {α : Type}

/-- The read clause of the compiled run, where a scalar parses and no challenge waits. -/
theorem runWithHash_read_of (k : Parameters.E → VerifierProgram α) (s : VerifierProgramState)
    {x : Parameters.E} {rest : Bytes} (hx : takeScalar s.proof = some (x, rest))
    (hg : s.sponge.ground = none) :
    runWithHash H F (.read k) s = (absorb F s.sponge x dsObserve >>= fun sponge ↦
      runWithHash H F (k x)
        { sponge := sponge, proof := rest, roots := s.roots,
          read := { scalars := s.read.scalars ++ [x], openings := s.read.openings } }) := by
  simp only [runWithHash, hx, hg]

/-- The proof-of-work clause of the compiled run, where the nonce parses and no challenge waits. -/
theorem runWithHash_grind_of (bits : ℕ) (k : VerifierProgram α) (s : VerifierProgramState)
    {n : Parameters.E} {rest : Bytes} (hn : takeScalar s.proof = some (n, rest))
    (hg : s.sponge.ground = none) :
    runWithHash H F (.grind bits k) s = (absorbNonce F s.sponge n >>= fun r ↦
      if powOk bits r.1 then
        runWithHash H F k
          { sponge := r.2, proof := rest, roots := s.roots,
            read := { scalars := s.read.scalars ++ [n], openings := s.read.openings } }
      else pure none) := by
  simp only [runWithHash, hn, hg]

/-- The commitment clause of the compiled run, where both halves parse and no challenge waits. -/
theorem runWithHash_commit_of (height width row : ℕ) (k : VerifierProgram α)
    (s : VerifierProgramState) {x₀ x₁ : Parameters.E} {rest₀ rest : Bytes}
    (h₀ : takeScalar s.proof = some (x₀, rest₀)) (h₁ : takeScalar rest₀ = some (x₁, rest))
    (hg : s.sponge.ground = none) :
    runWithHash H F (.commit height width row k) s = (absorb F s.sponge x₀ dsObserve >>= fun sp ↦
      absorb F sp x₁ dsObserve >>= fun sponge ↦
      runWithHash H F k
        { sponge := sponge, proof := rest,
          roots := s.roots ++ [(digestFromHalves (x₀, x₁), height, width, row)],
          read := { scalars := s.read.scalars ++ [x₀, x₁], openings := s.read.openings } }) := by
  simp only [runWithHash, h₀, h₁, hg]

/-- The opening clause of the compiled run, at a commitment that exists. -/
theorem runWithHash_query_of (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram α)
    (s : VerifierProgramState) {root : Digest256} {height width row : ℕ}
    (hr : s.roots[i]? = some (root, height, width, row)) :
    runWithHash H F (.query i ps k) s =
      (openWithHash H root height width row ps s.proof >>= fun r ↦ match r with
        | some (openings, rest) => runWithHash H F (k (openings.map (·.leaf)))
            { sponge := s.sponge, proof := rest, roots := s.roots,
              read := { scalars := s.read.scalars, openings := s.read.openings ++ [openings] } }
        | none => pure none) := by
  simp only [runWithHash, hr]
  rfl

end Clauses

/-! ## The successful steps of the interpreter -/

section Steps

variable (H : Bytes → Id Digest256) (F : KeccakState → KeccakState)

/-- **A successful step of the compiled run** with the hash `H` and the permutation `F`, at the
program `P` and state `s`, to the program `P'` and state `s'`, recording the event `e` and the
auxiliary record `a`: the five clauses of `runWithHash` that continue, with their guards (the
bytes parse, no grind's challenge waits, the proof of work passes, the commitment is read, the
opening checks). The event holds the actual scalar, challenge, bits, shape and rows; the record
the actual nonce and root halves where they are read. A commitment's word is an annotation that
no clause reads; the records the step does not read are any. -/
inductive Step {α : Type} :
    VerifierProgram α → VerifierProgramState → Ev → StepAux → VerifierProgram α →
      VerifierProgramState → Prop where
  | read {k : Parameters.E → VerifierProgram α} {s : VerifierProgramState} {x : Parameters.E}
      {rest : Bytes} (a : StepAux) :
      takeScalar s.proof = some (x, rest) → s.sponge.ground = none →
      Step (.read k) s (.read x) a (k x)
        { sponge := absorb (m := Id) F s.sponge x dsObserve, proof := rest, roots := s.roots,
          read := { scalars := s.read.scalars ++ [x], openings := s.read.openings } }
  | sample {k : Parameters.E → VerifierProgram α} {s : VerifierProgramState} (a : StepAux) :
      Step (.sample k) s (.sample (squeeze (m := Id) F s.sponge).1) a
        (k (squeeze (m := Id) F s.sponge).1)
        { sponge := (squeeze (m := Id) F s.sponge).2, proof := s.proof, roots := s.roots,
          read := s.read }
  | grind {bits : ℕ} {k : VerifierProgram α} {s : VerifierProgramState} {n : Parameters.E}
      {rest : Bytes} (hv : Parameters.E × Parameters.E) :
      takeScalar s.proof = some (n, rest) → s.sponge.ground = none →
      powOk bits (absorbNonce (m := Id) F s.sponge n).1 = true →
      Step (.grind bits k) s (.grind bits) ⟨n, hv⟩ k
        { sponge := (absorbNonce (m := Id) F s.sponge n).2, proof := rest, roots := s.roots,
          read := { scalars := s.read.scalars ++ [n], openings := s.read.openings } }
  | commit {height width row : ℕ} {k : VerifierProgram α} {s : VerifierProgramState}
      {x₀ x₁ : Parameters.E} {rest₀ rest : Bytes} (n : Parameters.E) (W : Word) :
      takeScalar s.proof = some (x₀, rest₀) → takeScalar rest₀ = some (x₁, rest) →
      s.sponge.ground = none →
      Step (.commit height width row k) s (.commit height width W) ⟨n, (x₀, x₁)⟩ k
        { sponge := absorb (m := Id) F (absorb (m := Id) F s.sponge x₀ dsObserve) x₁ dsObserve,
          proof := rest,
          roots := s.roots ++ [(digestFromHalves (x₀, x₁), height, width, row)],
          read := { scalars := s.read.scalars ++ [x₀, x₁], openings := s.read.openings } }
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} {s : VerifierProgramState}
      {root : Digest256} {height width row : ℕ} {openings : List Opening} {rest : Bytes}
      (a : StepAux) :
      s.roots[i]? = some (root, height, width, row) →
      openWithHash (m := Id) H root height width row ps s.proof = some (openings, rest) →
      Step (.query i ps k) s (.query (openings.map (·.leaf))) a (k (openings.map (·.leaf)))
        { sponge := s.sponge, proof := rest, roots := s.roots,
          read := { scalars := s.read.scalars, openings := s.read.openings ++ [openings] } }

/-- **A trace of successful steps**: the events and records of consecutive steps, from `P` at `s`
to `Q` at `t`. -/
inductive Steps {α : Type} :
    VerifierProgram α → VerifierProgramState → List (Ev × StepAux) → VerifierProgram α →
      VerifierProgramState → Prop where
  | nil {P : VerifierProgram α} {s : VerifierProgramState} : Steps P s [] P s
  | cons {P P' Q : VerifierProgram α} {s s' t : VerifierProgramState} {e : Ev} {a : StepAux}
      {tr : List (Ev × StepAux)} :
      Step H F P s e a P' s' → Steps P' s' tr Q t → Steps P s ((e, a) :: tr) Q t

variable {H F}

/-- A step is the interpreter's: the run from before it is the run from after it. -/
theorem Step.runWithHash_eq {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {e : Ev} {a : StepAux} (hs : Step H F P s e a P' s') :
    runWithHash (m := Id) H F P s = runWithHash (m := Id) H F P' s' := by
  cases hs with
  | read a hx hg => exact runWithHash_read_of H F _ s hx hg
  | sample a => rfl
  | grind hv hn hg hp =>
    rw [runWithHash_grind_of H F _ _ s hn hg]
    show (if powOk _ _ then _ else _) = _
    simp only [hp, ↓reduceIte]
  | commit n W h₀ h₁ hg => exact runWithHash_commit_of H F _ _ _ _ s h₀ h₁ hg
  | query a hr ho =>
    rw [runWithHash_query_of H F _ _ _ s hr, ho]
    rfl

/-- A trace is the interpreter's: the run from its start is the run from its end. -/
theorem Steps.runWithHash_eq {α : Type} {P Q : VerifierProgram α} {s t : VerifierProgramState}
    {tr : List (Ev × StepAux)} (hs : Steps H F P s tr Q t) :
    runWithHash (m := Id) H F P s = runWithHash (m := Id) H F Q t := by
  induction hs with
  | nil => rfl
  | cons h _ ih => exact h.runWithHash_eq.trans ih

/-- The program reads a step's event as the step goes: to the step's next program. -/
theorem Step.after_cons {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {e : Ev} {a : StepAux} (hs : Step H F P s e a P' s') (es : List Ev) :
    P.after (e :: es) = P'.after es := by
  cases hs <;> simp [VerifierProgram.after]

/-- **The program follows a trace's history** to the trace's last program. -/
theorem Steps.after {α : Type} {P Q : VerifierProgram α} {s t : VerifierProgramState}
    {tr : List (Ev × StepAux)} (hs : Steps H F P s tr Q t) :
    P.after (tr.map Prod.fst) = some Q := by
  induction hs with
  | nil => simp [VerifierProgram.after]
  | cons h _ ih => exact (h.after_cons _).trans ih

/-- A trace in two pieces: the steps of each, through the state between them. -/
theorem Steps.append_iff {α : Type} {P Q : VerifierProgram α} {s t : VerifierProgramState}
    (tr₁ tr₂ : List (Ev × StepAux)) :
    Steps H F P s (tr₁ ++ tr₂) Q t ↔
      ∃ R u, Steps H F P s tr₁ R u ∧ Steps H F R u tr₂ Q t := by
  induction tr₁ generalizing P s with
  | nil => exact ⟨fun h ↦ ⟨P, s, .nil, h⟩, fun ⟨R, u, h₁, h₂⟩ ↦ by cases h₁; exact h₂⟩
  | cons p tr₁ ih =>
    constructor
    · intro h
      cases h with
      | cons hstep hrest =>
        obtain ⟨R, u, h₁, h₂⟩ := ih.1 hrest
        exact ⟨R, u, .cons hstep h₁, h₂⟩
    · rintro ⟨R, u, h₁, h₂⟩
      cases h₁ with
      | cons hstep hrest => exact .cons hstep (ih.2 ⟨R, u, hrest, h₂⟩)

/-- The sponge an event's operations reach, and the log they append, from a step's state, with a
supply that holds the step's record at the event's index. -/
theorem Step.evOps_writer {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {e : Ev} {a : StepAux} (hs : Step H F P s e a P' s') (sup : Supply) (i : ℕ)
    (hn : sup.nonce i = a.nonce) (hh : sup.half i = a.halves) :
    ∃ w, ∀ L, (runOps F (evOps sup i e) s.sponge).run L = (s'.sponge, L ++ w) := by
  have hF := logPerm_writer F
  cases hs with
  | @read k _ x rest _ hx hg =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_absorb hF s.sponge x dsObserve
    exact ⟨w, fun L ↦ (run_bind_writer hw _ L).trans rfl⟩
  | sample _ =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_squeeze hF s.sponge
    refine ⟨w, fun L ↦ ?_⟩
    show (((squeeze (logPerm F) s.sponge).run L).1.2, ((squeeze (logPerm F) s.sponge).run L).2) = _
    rw [hw]
  | @grind bits k _ n rest hv hn' hg hp =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_absorbNonce hF s.sponge n
    refine ⟨w, fun L ↦ ?_⟩
    show (((absorbNonce (logPerm F) s.sponge (sup.nonce i)).run L).1.2,
      ((absorbNonce (logPerm F) s.sponge (sup.nonce i)).run L).2) = _
    rw [hn]
    rw [hw]
  | commit n W h₀ h₁ hg =>
    simp only at hh
    obtain ⟨w₀, hw₀⟩ := (writerRel _).rel_absorb hF s.sponge (sup.half i).1 dsObserve
    obtain ⟨w₁, hw₁⟩ := (writerRel _).rel_absorb hF
      (absorb (m := Id) F s.sponge (sup.half i).1 dsObserve) (sup.half i).2 dsObserve
    refine ⟨w₀ ++ w₁, fun L ↦ (run_bind_writer hw₀ _ L).trans ?_⟩
    refine (run_bind_writer hw₁ _ _).trans ?_
    rw [hh, ← List.append_assoc]
    rfl
  | query a hr ho => exact ⟨[], fun L ↦ by rw [List.append_nil]; rfl⟩

/-- **The sponge run along a trace's history**, with the trace's records as the supply from index
`0` (then any `tail`), reaches the trace's last sponge and only appends to the log. -/
theorem Steps.runHist_writer {α : Type} {P Q : VerifierProgram α} {s t : VerifierProgramState}
    {tr : List (Ev × StepAux)} (hs : Steps H F P s tr Q t) (tail : Supply) :
    ∃ w, ∀ L, (runHist F (supplyOf tr tail) 0 (tr.map Prod.fst) s.sponge).run L =
      (t.sponge, L ++ w) := by
  induction hs with
  | nil => exact ⟨[], fun L ↦ by rw [List.append_nil]; rfl⟩
  | @cons P P' Q s s' t e a tr h _ ih =>
    obtain ⟨w₁, hw₁⟩ := h.evOps_writer (supplyOf ((e, a) :: tr) tail) 0 rfl rfl
    obtain ⟨w₂, hw₂⟩ := ih
    refine ⟨w₁ ++ w₂, fun L ↦ ?_⟩
    simp only [supplyOf, List.map_cons] at hw₁ ⊢
    rw [runHist_supplyOf_cons, run_bind_writer hw₁, hw₂, List.append_assoc]

/-- **A run returns exactly when it is a trace of successful steps** to that return: `fail` has no
step, and every other clause continues only through one. -/
theorem runWithHash_eq_some_iff_steps {α : Type} (P : VerifierProgram α) (s : VerifierProgramState)
    (a : α) (s' : VerifierProgramState) :
    runWithHash (m := Id) H F P s = some (a, s') ↔
      ∃ tr : List (Ev × StepAux), Steps H F P s tr (.ret a) s' := by
  constructor
  · intro hr
    induction P generalizing s with
    | ret b =>
      have hr' : some (b, s) = some (a, s') := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact ⟨[], .nil⟩
    | fail => simp [runWithHash] at hr
    | read k ih =>
      obtain ⟨x, rest, hx, hg, hr'⟩ := (runWithHash_read_eq_some_iff H F k s _).1 hr
      obtain ⟨tr, htr⟩ := ih x _ hr'
      exact ⟨(.read x, ⟨0, (0, 0)⟩) :: tr, .cons (.read _ hx hg) htr⟩
    | sample k ih =>
      obtain ⟨tr, htr⟩ := ih (squeeze (m := Id) F s.sponge).1
        { s with sponge := (squeeze (m := Id) F s.sponge).2 } hr
      exact ⟨(.sample (squeeze (m := Id) F s.sponge).1, ⟨0, (0, 0)⟩) :: tr, .cons (.sample _) htr⟩
    | grind bits k ih =>
      obtain ⟨n, rest, hn, hg, hp, hr'⟩ := (runWithHash_grind_eq_some_iff H F bits k s _).1 hr
      obtain ⟨tr, htr⟩ := ih _ hr'
      exact ⟨(.grind bits, ⟨n, (0, 0)⟩) :: tr, .cons (.grind _ hn hg hp) htr⟩
    | commit height width row k ih =>
      obtain ⟨x₀, x₁, rest₀, rest, h₀, h₁, hg, hr'⟩ :=
        (runWithHash_commit_eq_some_iff H F height width row k s _).1 hr
      obtain ⟨tr, htr⟩ := ih _ hr'
      exact ⟨(.commit height width fun _ ↦ List.replicate width 0, ⟨0, (x₀, x₁)⟩) :: tr,
        .cons (.commit _ _ h₀ h₁ hg) htr⟩
    | query i ps k ih =>
      obtain ⟨root, height, width, row, openings, rest, hr₀, ho, hr'⟩ :=
        (runWithHash_query_eq_some_iff H F i ps k s _).1 hr
      obtain ⟨tr, htr⟩ := ih _ _ hr'
      exact ⟨(.query (openings.map (·.leaf)), ⟨0, (0, 0)⟩) :: tr, .cons (.query _ hr₀ ho) htr⟩
  · rintro ⟨tr, htr⟩
    exact htr.runWithHash_eq

/-- A read's scalar is the one the step parsed; it is absorbed and recorded. -/
theorem Step.read_eq {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {x : Parameters.E} {a : StepAux} (hs : Step H F P s (.read x) a P' s') :
    takeScalar s.proof = some (x, s'.proof) ∧ s.sponge.ground = none ∧
      s'.sponge = absorb (m := Id) F s.sponge x dsObserve ∧ s'.roots = s.roots ∧
      s'.read.scalars = s.read.scalars ++ [x] := by
  cases hs with
  | read _ hx hg => exact ⟨hx, hg, rfl, rfl, rfl⟩

/-- A step's challenge is the actual squeeze's, from the step's sponge: drawn from the grind's
permutation where one waits, else by a permutation of its own. -/
theorem Step.sample_eq {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {c : Parameters.E} {a : StepAux} (hs : Step H F P s (.sample c) a P' s') :
    c = (squeeze (m := Id) F s.sponge).1 ∧ s'.sponge = (squeeze (m := Id) F s.sponge).2 := by
  cases hs
  exact ⟨rfl, rfl⟩

/-- A proof of work's record is the nonce the step read, which passed. -/
theorem Step.grind_eq {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {b : ℕ} {a : StepAux} (hs : Step H F P s (.grind b) a P' s') :
    takeScalar s.proof = some (a.nonce, s'.proof) ∧ s.sponge.ground = none ∧
      powOk b (absorbNonce (m := Id) F s.sponge a.nonce).1 = true ∧
      s'.sponge = (absorbNonce (m := Id) F s.sponge a.nonce).2 ∧
      s'.read.scalars = s.read.scalars ++ [a.nonce] := by
  cases hs with
  | grind _ hn hg hp => exact ⟨hn, hg, hp, rfl, rfl⟩

/-- A commitment's record is the root's two halves the step read; its root is their digest. -/
theorem Step.commit_eq {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {ht w : ℕ} {W : Word} {a : StepAux} (hs : Step H F P s (.commit ht w W) a P' s') :
    ∃ rest₀ row, takeScalar s.proof = some (a.halves.1, rest₀) ∧
      takeScalar rest₀ = some (a.halves.2, s'.proof) ∧ s.sponge.ground = none ∧
      s'.sponge = absorb (m := Id) F (absorb (m := Id) F s.sponge a.halves.1 dsObserve)
        a.halves.2 dsObserve ∧
      s'.roots = s.roots ++ [(digestFromHalves a.halves, ht, w, row)] ∧
      s'.read.scalars = s.read.scalars ++ [a.halves.1, a.halves.2] := by
  cases hs with
  | commit _ _ h₀ h₁ hg => exact ⟨_, _, h₀, h₁, hg, rfl, rfl, rfl⟩

/-- An opening's rows are the leaves the opening the step checked rebuilt; the sponge is not
touched. -/
theorem Step.query_eq {α : Type} {P P' : VerifierProgram α} {s s' : VerifierProgramState}
    {rows : List (List K)} {a : StepAux} (hs : Step H F P s (.query rows) a P' s') :
    ∃ (i : ℕ) (ps : List ℕ) (root : Digest256) (height width row : ℕ) (openings : List Opening),
      s.roots[i]? = some (root, height, width, row) ∧
      openWithHash (m := Id) H root height width row ps s.proof = some (openings, s'.proof) ∧
      rows = openings.map (·.leaf) ∧ s'.sponge = s.sponge ∧ s'.roots = s.roots ∧
      s'.read.openings = s.read.openings ++ [openings] := by
  cases hs with
  | query _ hr ho => exact ⟨_, _, _, _, _, _, _, hr, ho, rfl, rfl, rfl, rfl⟩

end Steps

/-! ### Every completed prefix of a successful run -/

/-- **A trace at a completed prefix**: for any trace, any `tail` and any prefix length `j`, the
prefix is a trace to a program `Pj` and state `sj` from which the rest of the trace goes on, the
program follows the prefix's history to `Pj`, and the sponge run along the prefix with the
trace's supply reaches `sj`'s sponge. -/
theorem Steps.prefix {H : Bytes → Id Digest256} {F : KeccakState → KeccakState} {α : Type}
    {P Q : VerifierProgram α} {s t : VerifierProgramState} {tr : List (Ev × StepAux)}
    (htr : Steps H F P s tr Q t) (tail : Supply) (j : ℕ) :
    ∃ (Pj : VerifierProgram α) (sj : VerifierProgramState),
      Steps H F P s (tr.take j) Pj sj ∧ Steps H F Pj sj (tr.drop j) Q t ∧
      P.after ((tr.take j).map Prod.fst) = some Pj ∧
      ((runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) s.sponge).run []).1 =
        sj.sponge := by
  have htr' := htr
  rw [← List.take_append_drop j tr] at htr'
  obtain ⟨Pj, sj, h₁, h₂⟩ := (Steps.append_iff _ _).1 htr'
  obtain ⟨w, hw⟩ := h₁.runHist_writer (supplyOf (tr.drop j) tail)
  refine ⟨Pj, sj, h₁, h₂, h₁.after, ?_⟩
  rw [supplyOf_take_drop tr j tail, hw]

/-- **A successful run, at every completed prefix.** For any hash `H` and any total state function `F`, a run
of `runWithHash` from `s` that returns `a` at `s'` is a trace of successful steps whose records form
one supply `supplyOf tr tail` (any `tail` beyond them) such that, at every completed prefix `j` of
the trace, the program follows the prefix's history to the actual continuation `Pj`, the trace goes
on from it to the return, and the sponge run along the prefix with that one supply reaches the
actual sponge `sj.sponge`. A return of `false` is such a return too; acceptance is
`runProofBool_projection`. -/
theorem runWithHash_prefixes (H : Bytes → Id Digest256) (F : KeccakState → KeccakState) {α : Type}
    (P : VerifierProgram α) (s : VerifierProgramState) {a : α} {s' : VerifierProgramState}
    (hr : runWithHash (m := Id) H F P s = some (a, s')) :
    ∃ tr : List (Ev × StepAux), Steps H F P s tr (.ret a) s' ∧
      ∀ (tail : Supply) (j : ℕ), ∃ (Pj : VerifierProgram α) (sj : VerifierProgramState),
        Steps H F P s (tr.take j) Pj sj ∧ Steps H F Pj sj (tr.drop j) (.ret a) s' ∧
        P.after ((tr.take j).map Prod.fst) = some Pj ∧
        ((runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) s.sponge).run []).1 =
          sj.sponge := by
  obtain ⟨tr, htr⟩ := (runWithHash_eq_some_iff_steps P s a s').1 hr
  exact ⟨tr, htr, fun tail j ↦ htr.prefix tail j⟩

/-- **A successful run's sponge**: a run of `runWithHash` with any hash and total state function that
returns has a history the program follows to the return and a supply with which the sponge run
along the history reaches the run's last sponge. -/
theorem runWithHash_sponge_projection {α : Type} (H : Bytes → Digest256)
    (F : KeccakState → KeccakState) (P : VerifierProgram α) (s : VerifierProgramState) {a : α}
    {s' : VerifierProgramState} (hr : runWithHash (m := Id) H F P s = some (a, s')) :
    ∃ (h : List Ev) (sup : Supply),
      P.after h = some (.ret a) ∧ ((runHist F sup 0 h s.sponge).run []).1 = s'.sponge := by
  obtain ⟨tr, htr, hall⟩ := runWithHash_prefixes H F P s hr
  obtain ⟨Pj, sj, -, h₂, ha, hs⟩ := hall ⟨fun _ ↦ 0, fun _ ↦ (0, 0)⟩ tr.length
  rw [List.drop_length] at h₂
  cases h₂
  rw [List.take_length] at ha hs
  exact ⟨_, _, ha, hs⟩

/-! ## The statement's run over one state function -/

/-- **The statement's run, at every completed prefix**: the statement's `Compile.run` over a
total state function `F`, which hashes with `keccak256With F`, through `run_eq_withHash`. -/
theorem run_prefixes (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) {a : α} {s' : VerifierProgramState}
    (hr : Compile.run (m := Id) F P s = some (a, s')) :
    ∃ tr : List (Ev × StepAux), Steps (keccak256With (m := Id) F) F P s tr (.ret a) s' ∧
      ∀ (tail : Supply) (j : ℕ), ∃ (Pj : VerifierProgram α) (sj : VerifierProgramState),
        Steps (keccak256With (m := Id) F) F P s (tr.take j) Pj sj ∧
        Steps (keccak256With (m := Id) F) F Pj sj (tr.drop j) (.ret a) s' ∧
        P.after ((tr.take j).map Prod.fst) = some Pj ∧
        ((runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) s.sponge).run []).1 =
          sj.sponge := by
  rw [run_eq_withHash] at hr
  exact runWithHash_prefixes _ F P s hr

/-- **The statement's run's sponge**: `runWithHash_sponge_projection` for the statement's
`Compile.run` over one permutation. -/
theorem run_sponge_projection {α : Type} (F : KeccakState → KeccakState) (P : VerifierProgram α)
    (s : VerifierProgramState) {a : α} {s' : VerifierProgramState}
    (hr : Compile.run (m := Id) F P s = some (a, s')) :
    ∃ (h : List Ev) (sup : Supply),
      P.after h = some (.ret a) ∧ ((runHist F sup 0 h s.sponge).run []).1 = s'.sponge := by
  rw [run_eq_withHash] at hr
  exact runWithHash_sponge_projection _ F P s hr

/-- **A verifier accepts** exactly when its run from the seed returns `true` with every byte read:
more than a successful run, which may return `false` or leave bytes. -/
theorem runProofBool_eq_true_iff (F : KeccakState → KeccakState) (P : VerifierProgram Bool)
    (seed : KeccakState) (π : Proof) :
    runProofBool (m := Id) F P seed π = true ↔
      ∃ s', Compile.run (m := Id) F P ⟨⟨seed, [], none⟩, π, [], {}⟩ = some (true, s') ∧
        s'.proof = [] := by
  have e : runProofBool (m := Id) F P seed π =
      (match Compile.run (m := Id) F P ⟨⟨seed, [], none⟩, π, [], {}⟩ with
        | some (true, s) => s.proof.isEmpty
        | _ => false) := rfl
  rw [e]
  rcases Compile.run (m := Id) F P ⟨⟨seed, [], none⟩, π, [], {}⟩ with _ | ⟨_ | _, s'⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, h, _⟩ ↦ (by cases h)⟩
  · exact ⟨fun h ↦ (by cases h), fun ⟨_, h, _⟩ ↦ (by cases h)⟩
  · exact ⟨fun h ↦ ⟨s', rfl, List.isEmpty_iff.1 h⟩, fun ⟨_, h, hp⟩ ↦ by
      cases h
      exact List.isEmpty_iff.2 hp⟩

/-- **An accepting verifier's run**: the accepting run's history and supply, with the facts
acceptance adds (the return is `true`, no byte is left). -/
theorem runProofBool_projection (F : KeccakState → KeccakState) (P : VerifierProgram Bool)
    (seed : KeccakState) (π : Proof) (hacc : runProofBool (m := Id) F P seed π = true) :
    ∃ s', Compile.run (m := Id) F P ⟨⟨seed, [], none⟩, π, [], {}⟩ = some (true, s') ∧
      s'.proof = [] ∧ ∃ (h : List Ev) (sup : Supply), P.after h = some (.ret true) ∧
        ((runHist F sup 0 h ⟨seed, [], none⟩).run []).1 = s'.sponge := by
  obtain ⟨s', hr, hp⟩ := (runProofBool_eq_true_iff F P seed π).1 hacc
  exact ⟨s', hr, hp, run_sponge_projection F P _ hr⟩

/-- **A successful run need not accept**: the program that returns `b` at once runs successfully
from any seed on any proof, and its verdict rejects when `b` is `false` or a byte is left. -/
theorem run_ret_not_accepting (F : KeccakState → KeccakState) (seed : KeccakState) (π : Proof)
    (b : Bool) (hb : b = false ∨ π ≠ []) :
    (∃ s', Compile.run (m := Id) F (.ret b) ⟨⟨seed, [], none⟩, π, [], {}⟩ = some (b, s')) ∧
      runProofBool (m := Id) F (.ret b) seed π = false := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rcases h : runProofBool (m := Id) F (.ret b) seed π with _ | _
  · rfl
  · obtain ⟨s', hs, hp⟩ := (runProofBool_eq_true_iff F _ seed π).1 h
    have hs' : some (b, (⟨⟨seed, [], none⟩, π, [], {}⟩ : VerifierProgramState)) =
        some (true, s') := hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl⟩ := hs'
    exact ((hb.resolve_left (by decide)) hp).elim

/-! ## The permutation's calls, by call site -/

/-- Where the verifier calls the permutation: in the transcript's sponge, or in the Merkle hash
(`keccak256With`, for the openings). -/
inductive CallSite where
  | transcript
  | merkle
  deriving DecidableEq

/-- The permutation `F`, logging each input with the call site's tag. Both sites' calls are the
same `F`: the tag is the observer's. -/
def tagPerm (F : KeccakState → KeccakState) (c : CallSite) (x : KeccakState) :
    StateM (List (CallSite × KeccakState)) KeccakState :=
  modifyGet fun L ↦ (F x, L ++ [(c, x)])

/-- The inputs of a tagged log's calls at one site, in order: selected by tag, not by value. -/
def callsAt (c : CallSite) (L : List (CallSite × KeccakState)) : List KeccakState :=
  L.filterMap fun p ↦ if p.1 = c then some p.2 else none

/-- No call in an empty log. -/
@[simp] theorem callsAt_nil (c : CallSite) : callsAt c [] = [] := rfl

/-- A site's calls in two logs, in order. -/
@[simp] theorem callsAt_append (c : CallSite) (L L' : List (CallSite × KeccakState)) :
    callsAt c (L ++ L') = callsAt c L ++ callsAt c L' := by
  simp [callsAt, List.filterMap_append]

/-- One call is at a site exactly when its tag is the site. -/
@[simp] theorem callsAt_singleton (c c' : CallSite) (x : KeccakState) :
    callsAt c [(c', x)] = if c' = c then [x] else [] := by
  by_cases h : c' = c <;> simp [callsAt, h]

/-- **Every call is at one site or the other**: a tagged log's length is its transcript calls'
and its Merkle calls'. -/
theorem length_eq_transcript_add_merkle (L : List (CallSite × KeccakState)) :
    L.length = (callsAt .transcript L).length + (callsAt .merkle L).length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨c, x⟩ := p
    rw [← List.singleton_append, callsAt_append, callsAt_append, List.length_append,
      List.length_append, List.length_append, ih]
    cases c <;> simp <;> omega

/-- **The run with its permutation calls tagged**: the transcript's calls are `F` logged with the
transcript's tag, the Merkle hash's are Keccak-256 over `F` logged with the Merkle tag. -/
def runTagged (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) :
    StateM (List (CallSite × KeccakState)) (Option (α × VerifierProgramState)) :=
  runWithHash (keccak256With (tagPerm F .merkle)) (tagPerm F .transcript) P s

/-- **The run with the transcript's calls logged alone**: the Merkle hash is Keccak-256 over the
same `F`, unlogged. -/
def transcriptRun (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) : StateM (List KeccakState) (Option (α × VerifierProgramState)) :=
  runWithHash (keccak256With fun u ↦ (pure (F u) : StateM (List KeccakState) KeccakState))
    (logPerm F) P s

/-- The permutation logging its input with a site's tag is a writer of the permutation. -/
theorem tagPerm_writer (F : KeccakState → KeccakState) (c : CallSite) (u : KeccakState) :
    (writerRel (CallSite × KeccakState)).R (F u) (tagPerm F c u) :=
  ⟨[(c, u)], fun _ ↦ rfl⟩

/-- Keccak-256 over the tagged permutation is a writer of Keccak-256 over the permutation. -/
theorem keccak256With_tagged_writer (F : KeccakState → KeccakState) (c : CallSite)
    (data : List UInt8) :
    (writerRel (CallSite × KeccakState)).R (keccak256With (m := Id) F data)
      (keccak256With (tagPerm F c) data) :=
  (writerRel _).rel_keccak256With (tagPerm_writer F c) data

/-- **The tagged run is a writer**: it returns the statement's run over `F` and appends the same
calls to any log. -/
theorem runTagged_writer (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) :
    ∃ w, ∀ L, (runTagged F P s).run L = (Compile.run (m := Id) F P s, L ++ w) := by
  rw [run_eq_withHash]
  exact (writerRel _).rel_runWithHash (keccak256With_tagged_writer F .merkle)
    (tagPerm_writer F .transcript) P s

/-- **Tag erasure**: the tagged run with its tags erased is the statement's run with the
permutation logging its inputs, from any log. -/
theorem runTagged_erase (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) (L : List (CallSite × KeccakState)) :
    (((runTagged F P s).run L).1, ((runTagged F P s).run L).2.map Prod.snd) =
      (Compile.run (logPerm F) P s).run (L.map Prod.snd) := by
  rw [run_eq_withHash]
  have hπ : ∀ c u, (stateRel (List.map Prod.snd)).R (tagPerm F c u) (logPerm F u) :=
    fun c u L ↦ by
      show (F u, (L ++ [(c, u)]).map Prod.snd) = (F u, L.map Prod.snd ++ [u])
      simp
  exact (stateRel _).rel_runWithHash ((stateRel _).rel_keccak256With (hπ .merkle))
    (hπ .transcript) P s L

/-- **The transcript projection**: the tagged run's transcript calls are the run's that logs the
transcript's calls alone, from any log. -/
theorem runTagged_transcript (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) (L : List (CallSite × KeccakState)) :
    (((runTagged F P s).run L).1, callsAt .transcript ((runTagged F P s).run L).2) =
      (transcriptRun F P s).run (callsAt .transcript L) := by
  have hT : ∀ u, (stateRel (callsAt .transcript)).R (tagPerm F .transcript u) (logPerm F u) :=
    fun u L ↦ by
      show (F u, callsAt .transcript (L ++ [(.transcript, u)])) =
        (F u, callsAt .transcript L ++ [u])
      simp
  have hM : ∀ u, (stateRel (callsAt .transcript)).R (tagPerm F .merkle u)
      (pure (F u) : StateM (List KeccakState) KeccakState) :=
    fun u L ↦ by
      show (F u, callsAt .transcript (L ++ [(.merkle, u)])) = (F u, callsAt .transcript L)
      simp
  exact (stateRel _).rel_runWithHash ((stateRel _).rel_keccak256With hM) hT P s L

/-- The run that logs the transcript's calls alone is a writer too. -/
theorem transcriptRun_writer (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) :
    ∃ w, ∀ L, (transcriptRun F P s).run L = (Compile.run (m := Id) F P s, L ++ w) := by
  rw [run_eq_withHash]
  have hM : ∀ u, (writerRel KeccakState).R (F u)
      (pure (F u) : StateM (List KeccakState) KeccakState) :=
    fun _ ↦ ⟨[], fun L ↦ by rw [List.append_nil]; rfl⟩
  exact (writerRel _).rel_runWithHash ((writerRel _).rel_keccak256With hM) (logPerm_writer F) P s

/-- The opening's Merkle hash, unlogged, leaves the log and returns the opening of `Id`. -/
theorem openWithHash_silent (F : KeccakState → KeccakState) (root : Digest256)
    (height width row : ℕ) (ps : List ℕ) (bytes : Bytes) (L : List KeccakState) :
    (openWithHash (keccak256With fun u ↦ (pure (F u) : StateM (List KeccakState) KeccakState))
        root height width row ps bytes).run L =
      (openWithHash (m := Id) (keccak256With (m := Id) F) root height width row ps bytes, L) :=
  (silentRel _).rel_openWithHash ((silentRel _).rel_keccak256With fun _ _ ↦ rfl) _ _ _ _ _ _ L

/-- The opening's Merkle hash, unlogged, in the writer form. -/
theorem openWithHash_transcript_writer (F : KeccakState → KeccakState) (root : Digest256)
    (height width row : ℕ) (ps : List ℕ) (bytes : Bytes) (L : List KeccakState) :
    (openWithHash (keccak256With fun u ↦ (pure (F u) : StateM (List KeccakState) KeccakState))
        root height width row ps bytes).run L =
      (openWithHash (m := Id) (keccak256With (m := Id) F) root height width row ps bytes,
        L ++ []) := by
  rw [List.append_nil]
  exact openWithHash_silent F root height width row ps bytes L

/-- **A step, in the run that logs the transcript's calls**: the run from before it is the run
from after it, on the log the event's sponge operations append. -/
theorem Step.transcriptRun_eq {F : KeccakState → KeccakState} {α : Type}
    {P P' : VerifierProgram α} {s s' : VerifierProgramState} {e : Ev} {a : StepAux}
    (hs : Step (keccak256With (m := Id) F) F P s e a P' s') (sup : Supply) (i : ℕ)
    (hn : sup.nonce i = a.nonce) (hh : sup.half i = a.halves) (L : List KeccakState) :
    (transcriptRun F P s).run L =
      (transcriptRun F P' s').run ((runOps F (evOps sup i e) s.sponge).run L).2 := by
  have hF := logPerm_writer F
  cases hs with
  | @read _ _ x _ _ hx hg =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_absorb hF s.sponge x dsObserve
    show _ = StateT.run (transcriptRun F _ _) ((absorb (logPerm F) s.sponge x dsObserve).run L).2
    rw [hw]
    unfold transcriptRun
    rw [runWithHash_read_of _ _ _ s hx hg, run_bind_writer hw]
  | sample _ =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_squeeze hF s.sponge
    show _ = StateT.run (transcriptRun F _ _) ((squeeze (logPerm F) s.sponge).run L).2
    rw [hw]
    exact run_bind_writer hw _ L
  | @grind _ _ _ n _ _ hn' hg hp =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_absorbNonce hF s.sponge n
    show _ = StateT.run (transcriptRun F _ _)
      ((absorbNonce (logPerm F) s.sponge (sup.nonce i)).run L).2
    rw [show sup.nonce i = n from hn, hw]
    unfold transcriptRun
    rw [runWithHash_grind_of _ _ _ _ s hn' hg, run_bind_writer hw]
    simp only [hp, ↓reduceIte]
  | @commit _ _ _ _ _ x₀ x₁ _ _ _ _ h₀ h₁ hg =>
    obtain ⟨w₀, hw₀⟩ := (writerRel _).rel_absorb hF s.sponge x₀ dsObserve
    obtain ⟨w₁, hw₁⟩ := (writerRel _).rel_absorb hF
      (absorb (m := Id) F s.sponge x₀ dsObserve) x₁ dsObserve
    show _ = StateT.run (transcriptRun F _ _)
      ((absorb (logPerm F) ((absorb (logPerm F) s.sponge (sup.half i).1 dsObserve).run L).1
        (sup.half i).2 dsObserve).run
        ((absorb (logPerm F) s.sponge (sup.half i).1 dsObserve).run L).2).2
    rw [show sup.half i = (x₀, x₁) from hh, hw₀, hw₁]
    unfold transcriptRun
    rw [runWithHash_commit_of _ _ _ _ _ _ s h₀ h₁ hg, run_bind_writer hw₀, run_bind_writer hw₁]
  | @query _ ps _ _ root height width row _ _ _ hr ho =>
    show _ = StateT.run (transcriptRun F _ _) L
    unfold transcriptRun
    rw [runWithHash_query_of _ _ _ _ _ s hr,
      run_bind_writer (openWithHash_transcript_writer F root height width row ps s.proof),
      List.append_nil, ho]

/-- **The transcript's calls along a trace are the sponge run's log**: the run that logs the
transcript's calls goes from the trace's first program and state to its last on exactly the log
the sponge run along the trace's history, with the trace's supply, appends. -/
theorem Steps.transcriptRun_eq {F : KeccakState → KeccakState} {α : Type}
    {P Q : VerifierProgram α} {s t : VerifierProgramState} {tr : List (Ev × StepAux)}
    (hs : Steps (keccak256With (m := Id) F) F P s tr Q t) (tail : Supply) (L : List KeccakState) :
    (transcriptRun F P s).run L =
      (transcriptRun F Q t).run
        ((runHist F (supplyOf tr tail) 0 (tr.map Prod.fst) s.sponge).run L).2 := by
  induction hs generalizing L with
  | nil => rfl
  | @cons P P' Q s s' t e a tr h hrest ih =>
    obtain ⟨w, hw⟩ := h.evOps_writer (supplyOf ((e, a) :: tr) tail) 0 rfl rfl
    rw [h.transcriptRun_eq (supplyOf ((e, a) :: tr) tail) 0 rfl rfl, ih]
    simp only [supplyOf, List.map_cons] at hw ⊢
    rw [runHist_supplyOf_cons, run_bind_writer hw, hw]

/-- **A step of the tagged run**: the tagged run from before a step is the tagged run from after
it, on the log with the step's calls appended. -/
theorem Step.runTagged_eq {F : KeccakState → KeccakState} {α : Type}
    {P P' : VerifierProgram α} {s s' : VerifierProgramState} {e : Ev} {a : StepAux}
    (hs : Step (keccak256With (m := Id) F) F P s e a P' s') :
    ∃ w, ∀ L, (runTagged F P s).run L = (runTagged F P' s').run (L ++ w) := by
  have hF := tagPerm_writer F .transcript
  cases hs with
  | @read _ _ x _ _ hx hg =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_absorb hF s.sponge x dsObserve
    refine ⟨w, fun L ↦ ?_⟩
    unfold runTagged
    rw [runWithHash_read_of _ _ _ s hx hg, run_bind_writer hw]
  | sample _ =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_squeeze hF s.sponge
    exact ⟨w, fun L ↦ run_bind_writer hw _ L⟩
  | @grind _ _ _ n _ _ hn hg hp =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_absorbNonce hF s.sponge n
    refine ⟨w, fun L ↦ ?_⟩
    unfold runTagged
    rw [runWithHash_grind_of _ _ _ _ s hn hg, run_bind_writer hw]
    simp only [hp, ↓reduceIte]
  | @commit _ _ _ _ _ x₀ x₁ _ _ _ _ h₀ h₁ hg =>
    obtain ⟨w₀, hw₀⟩ := (writerRel _).rel_absorb hF s.sponge x₀ dsObserve
    obtain ⟨w₁, hw₁⟩ := (writerRel _).rel_absorb hF
      (absorb (m := Id) F s.sponge x₀ dsObserve) x₁ dsObserve
    refine ⟨w₀ ++ w₁, fun L ↦ ?_⟩
    unfold runTagged
    rw [runWithHash_commit_of _ _ _ _ _ _ s h₀ h₁ hg, run_bind_writer hw₀, run_bind_writer hw₁,
      List.append_assoc]
  | @query _ ps _ _ root height width row _ _ _ hr ho =>
    obtain ⟨w, hw⟩ := (writerRel _).rel_openWithHash
      (keccak256With_tagged_writer F .merkle) root height width row ps s.proof
    refine ⟨w, fun L ↦ ?_⟩
    unfold runTagged
    rw [runWithHash_query_of _ _ _ _ _ s hr, run_bind_writer hw, ho]

/-- **A trace of the tagged run**: the tagged run from a trace's start is the tagged run from its
end, on the log with the trace's calls appended. -/
theorem Steps.runTagged_eq {F : KeccakState → KeccakState} {α : Type}
    {P Q : VerifierProgram α} {s t : VerifierProgramState} {tr : List (Ev × StepAux)}
    (hs : Steps (keccak256With (m := Id) F) F P s tr Q t) :
    ∃ w, ∀ L, (runTagged F P s).run L = (runTagged F Q t).run (L ++ w) := by
  induction hs with
  | nil => exact ⟨[], fun L ↦ by rw [List.append_nil]⟩
  | cons h _ ih =>
    obtain ⟨w₁, hw₁⟩ := h.runTagged_eq
    obtain ⟨w₂, hw₂⟩ := ih
    exact ⟨w₁ ++ w₂, fun L ↦ by rw [hw₁, hw₂, List.append_assoc]⟩

/-- **The calls along a trace, at a completed prefix.** For any trace of the statement's run over a
total state function `F` (to any program and state), any `tail` and any prefix length `j`, with `Pj` and
`sj` the program and state after the prefix, the tagged run's calls through the prefix are a log
`wj` that
* the tagged run appends before going on from `Pj` at `sj`;
* with its tags erased, the statement's run with the permutation logging its inputs appends before
  going on from `Pj` at `sj`;
* at the transcript's tag, is exactly the log of the sponge run along the prefix's history with
  the trace's supply, which reaches `sj`'s sponge;
* is, call for call, the transcript's and the Merkle hash's.
The tags select by call site; both sites call the same `F`. -/
theorem Steps.log_prefix {F : KeccakState → KeccakState} {α : Type} {P Q : VerifierProgram α}
    {s t : VerifierProgramState} {tr : List (Ev × StepAux)}
    (htr : Steps (keccak256With (m := Id) F) F P s tr Q t) (tail : Supply) (j : ℕ) :
    ∃ (Pj : VerifierProgram α) (sj : VerifierProgramState) (wj : List (CallSite × KeccakState)),
      Steps (keccak256With (m := Id) F) F P s (tr.take j) Pj sj ∧
      Steps (keccak256With (m := Id) F) F Pj sj (tr.drop j) Q t ∧
      P.after ((tr.take j).map Prod.fst) = some Pj ∧
      (∀ L, (runTagged F P s).run L = (runTagged F Pj sj).run (L ++ wj)) ∧
      (∀ L, (Compile.run (logPerm F) P s).run L =
        (Compile.run (logPerm F) Pj sj).run (L ++ wj.map Prod.snd)) ∧
      (runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) s.sponge).run [] =
        (sj.sponge, callsAt .transcript wj) ∧
      wj.length = (callsAt .transcript wj).length + (callsAt .merkle wj).length := by
  have htr' := htr
  rw [← List.take_append_drop j tr] at htr'
  obtain ⟨Pj, sj, h₁, h₂⟩ := (Steps.append_iff _ _).1 htr'
  obtain ⟨wj, hwj⟩ := h₁.runTagged_eq
  obtain ⟨v, hv⟩ := h₁.runHist_writer (supplyOf (tr.drop j) tail)
  have hsup := supplyOf_take_drop tr j tail
  -- the erased log, from a log that erases to any `L`
  have herase : ∀ L, (Compile.run (logPerm F) P s).run L =
      (Compile.run (logPerm F) Pj sj).run (L ++ wj.map Prod.snd) := fun L ↦ by
    have e₁ := runTagged_erase F P s (L.map fun u ↦ (.transcript, u))
    have e₂ := runTagged_erase F Pj sj ((L.map fun u ↦ (.transcript, u)) ++ wj)
    rw [hwj] at e₁
    have hL :
        (L.map fun u ↦ ((CallSite.transcript, u) : CallSite × KeccakState)).map Prod.snd = L := by
      simp
    rw [hL] at e₁
    rw [List.map_append, hL] at e₂
    exact e₁.symm.trans e₂
  -- the transcript projection of `wj` is the sponge run's log
  have hproj : callsAt .transcript wj = v := by
    obtain ⟨u, hu⟩ := transcriptRun_writer F Pj sj
    have t₁ := runTagged_transcript F P s []
    have t₂ := runTagged_transcript F Pj sj wj
    rw [hwj, List.nil_append] at t₁
    rw [t₂, callsAt_nil, h₁.transcriptRun_eq (supplyOf (tr.drop j) tail) [], hv, hu, hu] at t₁
    simp only [List.nil_append, Prod.mk.injEq] at t₁
    exact List.append_cancel_right t₁.2
  refine ⟨Pj, sj, wj, h₁, h₂, h₁.after, hwj, herase, ?_, length_eq_transcript_add_merkle wj⟩
  rw [hsup, hv, List.nil_append, hproj]

/-- **The calls of a successful run, at every completed prefix.** For any total state function `F`, a run of
the statement's `Compile.run` from `s` that returns `a` at `s'` is a trace of successful steps whose
records form one supply such that, at every completed prefix, the conclusions of `Steps.log_prefix`
hold: the tagged run's calls through the prefix, erased, are the logging run's, and at the
transcript's tag they are the sponge run's log along the prefix with that one supply. -/
theorem run_log_prefixes (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) {a : α} {s' : VerifierProgramState}
    (hr : Compile.run (m := Id) F P s = some (a, s')) :
    ∃ tr : List (Ev × StepAux), Steps (keccak256With (m := Id) F) F P s tr (.ret a) s' ∧
      ∀ (tail : Supply) (j : ℕ), ∃ (Pj : VerifierProgram α) (sj : VerifierProgramState)
        (wj : List (CallSite × KeccakState)),
        Steps (keccak256With (m := Id) F) F P s (tr.take j) Pj sj ∧
        Steps (keccak256With (m := Id) F) F Pj sj (tr.drop j) (.ret a) s' ∧
        P.after ((tr.take j).map Prod.fst) = some Pj ∧
        (∀ L, (runTagged F P s).run L = (runTagged F Pj sj).run (L ++ wj)) ∧
        (∀ L, (Compile.run (logPerm F) P s).run L =
          (Compile.run (logPerm F) Pj sj).run (L ++ wj.map Prod.snd)) ∧
        (runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) s.sponge).run [] =
          (sj.sponge, callsAt .transcript wj) ∧
        wj.length = (callsAt .transcript wj).length + (callsAt .merkle wj).length := by
  obtain ⟨tr, htr, -⟩ := run_prefixes F P s hr
  exact ⟨tr, htr, fun tail j ↦ htr.log_prefix tail j⟩

/-- **The calls of a successful run.** For any total state function `F`, a run of the statement's
`Compile.run` from `s` that returns `a` at `s'` has a history the program follows to the return, a
supply, and the log `W` of every permutation call of the tagged run, such that the tagged run
returns the same result with log `W`, the statement's run with the permutation logging its inputs
returns it with `W`'s tags erased, the sponge run along the history with that supply reaches `s'`'s
sponge with `W`'s transcript calls as its log, and every call of `W` is the transcript's or the
Merkle hash's. -/
theorem run_log_projection (F : KeccakState → KeccakState) {α : Type} (P : VerifierProgram α)
    (s : VerifierProgramState) {a : α} {s' : VerifierProgramState}
    (hr : Compile.run (m := Id) F P s = some (a, s')) :
    ∃ (h : List Ev) (sup : Supply) (W : List (CallSite × KeccakState)),
      P.after h = some (.ret a) ∧
      (runTagged F P s).run [] = (some (a, s'), W) ∧
      (Compile.run (logPerm F) P s).run [] = (some (a, s'), W.map Prod.snd) ∧
      (runHist F sup 0 h s.sponge).run [] = (s'.sponge, callsAt .transcript W) ∧
      W.length = (callsAt .transcript W).length + (callsAt .merkle W).length := by
  obtain ⟨tr, -, hall⟩ := run_log_prefixes F P s hr
  obtain ⟨Pj, sj, W, -, h₂, ha, ht, he, hh, hl⟩ := hall ⟨fun _ ↦ 0, fun _ ↦ (0, 0)⟩ tr.length
  rw [List.drop_length] at h₂
  cases h₂
  rw [List.take_length] at ha hh
  refine ⟨_, _, W, ha, ?_, ?_, hh, hl⟩
  · rw [ht, List.nil_append]
    rfl
  · rw [he, List.nil_append]
    rfl

/-! ## The group starts, without ghost reachability -/

/-- One more event, after a history: the program the history leads to reads it. -/
theorem after_snoc_inv {α : Type} {P : VerifierProgram α} {h : List Ev} {e : Ev}
    {q : VerifierProgram α} (ha : P.after (h ++ [e]) = some q) :
    ∃ p, P.after h = some p ∧ p.after [e] = some q := by
  rw [VerifierProgram.after_append] at ha
  rcases hp : P.after h with _ | p
  · simp [hp] at ha
  · exact ⟨p, rfl, by simpa [hp] using ha⟩

/-- A history the program follows that ends in a read came from a node that reads. -/
theorem read_inv_of_after {α : Type} {P : VerifierProgram α} {h : List Ev} {x : Parameters.E}
    {q : VerifierProgram α} (ha : P.after (h ++ [Ev.read x]) = some q) :
    ∃ k, P.after h = some (.read k) := by
  obtain ⟨p, hp, hq⟩ := after_snoc_inv ha
  cases p with
  | read k => exact ⟨k, hp⟩
  | _ => simp [VerifierProgram.after] at hq

/-- A history the program follows that ends in a proof of work came from a node of those bits. -/
theorem grind_inv_of_after {α : Type} {P : VerifierProgram α} {h : List Ev} {b : ℕ}
    {q : VerifierProgram α} (ha : P.after (h ++ [Ev.grind b]) = some q) :
    ∃ k, P.after h = some (.grind b k) := by
  obtain ⟨p, hp, hq⟩ := after_snoc_inv ha
  cases p with
  | grind b' k =>
    simp only [VerifierProgram.after] at hq
    split at hq
    · rename_i hb
      subst hb
      exact ⟨k, hp⟩
    · simp at hq
  | _ => simp [VerifierProgram.after] at hq

/-- A history the program follows that ends in a commitment came from a node of that shape; its
word is not read. -/
theorem commit_inv_of_after {α : Type} {P : VerifierProgram α} {h : List Ev} {ht w : ℕ} {W : Word}
    {q : VerifierProgram α} (ha : P.after (h ++ [Ev.commit ht w W]) = some q) :
    ∃ r k, P.after h = some (.commit ht w r k) := by
  obtain ⟨p, hp, hq⟩ := after_snoc_inv ha
  cases p with
  | commit ht' w' r k =>
    simp only [VerifierProgram.after] at hq
    split at hq
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨r, k, hp⟩
    · simp at hq
  | _ => simp [VerifierProgram.after] at hq

/-- **Every group starts at a block with a nonzero tag lane, on every history the verifier's
program follows** (`group_start_along` with `P.after h = some q` for `Reachable h`): no opening
needs to be an answer from the history's words. At a read or a commitment the block is the one
the next squeeze would take: the history alone does not say that one is taken. -/
theorem group_start_of_after (F : KeccakState → KeccakState) (sup : Supply) (σ : KeccakState)
    (bytecode : List K) (pd : Digest256) {h : List Ev} {q : VerifierProgram Bool}
    (ha : (leanVmVerifierProgram bytecode pd).after h = some q) (hb : Boundary h) (hne : h ≠ []) :
    ∃ sp l, (runHist F sup 0 h ⟨σ, [], none⟩).run [] = (sp, l) ∧ ValidPending sp.pending ∧
      ((((∃ h' x, h = h' ++ [Ev.read x]) ∨ ∃ h' ht w W, h = h' ++ [Ev.commit ht w W]) ∧
          sp.pending ≠ [] ∧ sp.ground = none ∧ TagLane (duplexInput sp) ∧
          ((squeeze (logPerm F) sp).run l).2 = l ++ [duplexInput sp]) ∨
        ((∃ h' b, h = h' ++ [Ev.grind b]) ∧ ∃ l' blk, l = l' ++ [blk] ∧ TagLane blk)) := by
  rcases boundary_cases hb with rfl | ⟨h', e, rfl, he⟩
  · exact (hne rfl).elim
  have hG := EndToEnd.Sound.grindThenSample_leanVmProgram bytecode pd
  have hv0 : ValidPending ([] : List (Parameters.E × Nat)) := ⟨by simp, by simp⟩
  have hA := runHist_append F sup h' [e] 0 ⟨σ, [], none⟩ []
  rcases hR : (runHist F sup 0 h' ⟨σ, [], none⟩).run [] with ⟨sp1, l1⟩
  rw [hR] at hA
  cases e with
  | read x =>
    obtain ⟨k, hk⟩ := read_inv_of_after ha
    obtain ⟨hv1, hg1⟩ := runHist_inv F sup h' _ _ 0 ⟨σ, [], none⟩ [] hG hv0 (.inl rfl) hk
    rw [hR] at hv1 hg1
    have hv1' : ValidPending sp1.pending := hv1
    have hg1' : sp1.ground = none :=
      (show sp1.ground = none ∨ ∃ k', VerifierProgram.read k = .sample k' from hg1).resolve_right
        (by rintro ⟨k', h'⟩; cases h')
    obtain ⟨hvs, hne', hnz⟩ := group_start_block F (PMove.read x) sp1 l1 hv1'
    have hgr : ((runOps F (evOps sup (0 + h'.length) (.read x)) sp1).run l1).1.ground = none := by
      rw [evOps_read_ground, hg1']
    exact ⟨_, _, hA, hvs, .inl ⟨.inl ⟨h', x, rfl⟩, hne', hgr, hnz, group_start_squeeze F _ _ hgr⟩⟩
  | commit ht w W =>
    obtain ⟨r, k, hk⟩ := commit_inv_of_after ha
    obtain ⟨hv1, hg1⟩ := runHist_inv F sup h' _ _ 0 ⟨σ, [], none⟩ [] hG hv0 (.inl rfl) hk
    rw [hR] at hv1 hg1
    have hv1' : ValidPending sp1.pending := hv1
    have hg1' : sp1.ground = none :=
      (show sp1.ground = none ∨ ∃ k', VerifierProgram.commit ht w r k = .sample k' from
        hg1).resolve_right (by rintro ⟨k', h'⟩; cases h')
    obtain ⟨hvs, hne', hnz⟩ := group_start_block F (PMove.commit (sup.half (0 + h'.length)).1
      (sup.half (0 + h'.length)).2) sp1 l1 hv1'
    have hgr : ((runOps F (evOps sup (0 + h'.length) (.commit ht w W)) sp1).run l1).1.ground =
        none := by
      rw [evOps_commit_ground, hg1']
    exact ⟨_, _, hA, hvs, .inl ⟨.inr ⟨h', ht, w, W, rfl⟩, hne', hgr, hnz,
      group_start_squeeze F _ _ hgr⟩⟩
  | grind b =>
    obtain ⟨k, hk⟩ := grind_inv_of_after ha
    obtain ⟨hv1, -⟩ := runHist_inv F sup h' _ _ 0 ⟨σ, [], none⟩ [] hG hv0 (.inl rfl) hk
    rw [hR] at hv1
    have hv1' : ValidPending sp1.pending := hv1
    set n := sup.nonce (0 + h'.length) with hn
    have htag : 0 < dsPowNonce ∧ dsPowNonce < 2 ^ 64 := by unfold dsPowNonce; omega
    obtain ⟨-, -, hv2, -⟩ := absorb_spec F sp1 n dsPowNonce l1 htag hv1'
    have hne2 := absorb_pending_ne F sp1 n dsPowNonce l1
    obtain ⟨-, -, hvs, -⟩ := nonce_spec F sp1 n l1 hv1'
    exact ⟨_, _, hA, hvs, .inr ⟨⟨h', b, rfl⟩, ((absorb (logPerm F) sp1 n dsPowNonce).run l1).2,
      duplexInput ((absorb (logPerm F) sp1 n dsPowNonce).run l1).1, group_start_nonce F sp1 n l1,
      lastBlock_tag_nonzero _ hv2 hne2⟩⟩
  | sample c => exact he.elim
  | query rows => exact he.elim

/-- `Reachable` histories are followed: `group_start_of_after` gives `group_start_along`. -/
theorem after_of_reachable {α : Type} {P : VerifierProgram α} {h : List Ev}
    (hr : P.Reachable h) : ∃ q, P.after h = some q := by
  induction hr with
  | nil => exact ⟨P, by simp [VerifierProgram.after]⟩
  | @read _ k x _ hk _ =>
    exact ⟨k x, by rw [VerifierProgram.after_append_single _ hk]; simp [VerifierProgram.after]⟩
  | @sample _ k c _ hk _ =>
    exact ⟨k c, by rw [VerifierProgram.after_append_single _ hk]; simp [VerifierProgram.after]⟩
  | @grind _ _ k _ hk _ =>
    exact ⟨k, by rw [VerifierProgram.after_append_single _ hk]; simp [VerifierProgram.after]⟩
  | @commit _ _ _ _ k _ _ hk _ _ =>
    exact ⟨k, by rw [VerifierProgram.after_append_single _ hk]; simp [VerifierProgram.after]⟩
  | @query _ _ _ k rows _ hk _ _ =>
    exact ⟨k rows, by rw [VerifierProgram.after_append_single _ hk]; simp [VerifierProgram.after]⟩

/-- **Group starts along a successful run**: at every nonempty boundary prefix of the trace of a run
of the verifier from its seed, the conclusion of `group_start_of_after` holds for the sponge run
along the prefix with the trace's one supply, and that run's sponge is the actual one. -/
theorem group_start_of_run (F : KeccakState → KeccakState) (σ : KeccakState) (bytecode : List K)
    (pd : Digest256) (π : Proof) {a : Bool} {s' : VerifierProgramState}
    (hr : Compile.run (m := Id) F (leanVmVerifierProgram bytecode pd) ⟨⟨σ, [], none⟩, π, [], {}⟩ =
      some (a, s')) :
    ∃ tr : List (Ev × StepAux),
      Steps (keccak256With (m := Id) F) F (leanVmVerifierProgram bytecode pd)
        ⟨⟨σ, [], none⟩, π, [], {}⟩ tr (.ret a) s' ∧
      ∀ (tail : Supply) (j : ℕ), Boundary ((tr.take j).map Prod.fst) →
        (tr.take j).map Prod.fst ≠ [] →
        ∃ Pj sj sp l, Steps (keccak256With (m := Id) F) F (leanVmVerifierProgram bytecode pd)
            ⟨⟨σ, [], none⟩, π, [], {}⟩ (tr.take j) Pj sj ∧ sp = sj.sponge ∧
          (runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) ⟨σ, [], none⟩).run [] =
            (sp, l) ∧ ValidPending sp.pending ∧
          ((((∃ h' x, (tr.take j).map Prod.fst = h' ++ [Ev.read x]) ∨
              ∃ h' ht w W, (tr.take j).map Prod.fst = h' ++ [Ev.commit ht w W]) ∧
              sp.pending ≠ [] ∧ sp.ground = none ∧ TagLane (duplexInput sp) ∧
              ((squeeze (logPerm F) sp).run l).2 = l ++ [duplexInput sp]) ∨
            ((∃ h' b, (tr.take j).map Prod.fst = h' ++ [Ev.grind b]) ∧
              ∃ l' blk, l = l' ++ [blk] ∧ TagLane blk)) := by
  obtain ⟨tr, htr, hall⟩ := run_prefixes F _ _ hr
  refine ⟨tr, htr, fun tail j hb hne ↦ ?_⟩
  obtain ⟨Pj, sj, h₁, -, ha, hs⟩ := hall tail j
  obtain ⟨sp, l, hrun, rest⟩ :=
    group_start_of_after F (supplyOf tr tail) σ bytecode pd ha hb hne
  refine ⟨Pj, sj, sp, l, h₁, ?_, hrun, rest⟩
  have := congrArg Prod.fst hrun
  exact this.symm.trans hs

/-- **An actual group start**: at a boundary prefix that ends in a read or a commitment, if the
trace's next event is a challenge, it is a fresh squeeze of the actual sponge, and the sponge run's
log through it is the log through the boundary and the very block of the nonzero tag lane. -/
theorem group_start_next_sample {F : KeccakState → KeccakState} {H : Bytes → Id Digest256}
    {α : Type} {Pj Q : VerifierProgram α} {sj t : VerifierProgramState} {sp₀ : Sponge}
    {tr : List (Ev × StepAux)} {c : Parameters.E} {aux : StepAux} {sup : Supply}
    (h₂ : Steps H F Pj sj ((Ev.sample c, aux) :: []) Q t)
    {l : List KeccakState}
    (hrun : (runHist F sup 0 (tr.map Prod.fst) sp₀).run [] = (sj.sponge, l))
    (hg : sj.sponge.ground = none) :
    c = challengeOf (F (duplexInput sj.sponge)) ∧
      (runHist F sup 0 ((tr ++ [(Ev.sample c, aux)]).map Prod.fst) sp₀).run [] =
        (t.sponge, l ++ [duplexInput sj.sponge]) := by
  have key : ∀ sp : Sponge, sp.ground = none → ∀ l : List KeccakState,
      squeeze (m := Id) F sp =
          (challengeOf (F (duplexInput sp)), ⟨F (duplexInput sp), [], none⟩) ∧
        (runOps F [.squeeze] sp).run l =
          (⟨F (duplexInput sp), [], none⟩, l ++ [duplexInput sp]) := by
    rintro ⟨st, pend, _ | c⟩ hg l
    · exact ⟨rfl, rfl⟩
    · cases hg
  cases h₂ with
  | cons hstep hnil =>
    cases hnil
    obtain ⟨hc, hst⟩ := hstep.sample_eq
    obtain ⟨hsq, hops⟩ := key sj.sponge hg l
    refine ⟨by rw [hc, hsq], ?_⟩
    rw [List.map_append, runHist_append, hrun]
    show (runOps F [.squeeze] sj.sponge).run l = (_, l ++ [duplexInput sj.sponge])
    rw [hst, hsq]
    exact hops

/-- A list's prefix one longer: the prefix and the next element. -/
private theorem take_succ_of_drop {β : Type} {l : List β} {j : ℕ} {x : β} {rest : List β}
    (h : l.drop j = x :: rest) : l.take (j + 1) = l.take j ++ [x] := by
  rw [List.take_add_one, ← List.head?_drop, h]
  rfl

/-- **A group start as an executed call, along a trace**: on a trace of the verifier's run from its
seed, at a nonempty boundary prefix that ends in a read or a commitment, when the trace's next event
is a challenge, applying `challengeOf` to `F (duplexInput sp)` gives that challenge. Here `sp` is
the sponge reached by replaying the prefix with the trace's supply. The block's tag lane is nonzero,
and replay through the challenge appends exactly that block to the prefix's log.
-/
theorem Steps.group_start_actual {F : KeccakState → KeccakState} {σ : KeccakState}
    {bytecode : List K} {pd : Digest256} {π : Proof} {Q : VerifierProgram Bool}
    {t : VerifierProgramState} {tr : List (Ev × StepAux)}
    (htr : Steps (keccak256With (m := Id) F) F (leanVmVerifierProgram bytecode pd)
      ⟨⟨σ, [], none⟩, π, [], {}⟩ tr Q t)
    (tail : Supply) (j : ℕ) (c : Parameters.E) (aux : StepAux)
    (hb : Boundary ((tr.take j).map Prod.fst))
    (hrc : (∃ h' x, (tr.take j).map Prod.fst = h' ++ [Ev.read x]) ∨
      ∃ h' ht w W, (tr.take j).map Prod.fst = h' ++ [Ev.commit ht w W])
    (hd : tr.drop j = (Ev.sample c, aux) :: tr.drop (j + 1)) :
    ∃ (sp : Sponge) (l : List KeccakState),
      (runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) ⟨σ, [], none⟩).run [] =
        (sp, l) ∧
      TagLane (duplexInput sp) ∧ c = challengeOf (F (duplexInput sp)) ∧
      ((runHist F (supplyOf tr tail) 0 ((tr.take j ++ [(Ev.sample c, aux)]).map Prod.fst)
        ⟨σ, [], none⟩).run []).2 = l ++ [duplexInput sp] := by
  obtain ⟨Pj, sj, -, h₂, ha, hs⟩ := htr.prefix tail j
  have hne : (tr.take j).map Prod.fst ≠ [] := by
    rcases hrc with ⟨h', x, he⟩ | ⟨h', ht, w, W, he⟩ <;> rw [he] <;> simp
  obtain ⟨sp, l, hrun, -, hcase⟩ :=
    group_start_of_after F (supplyOf tr tail) σ bytecode pd ha hb hne
  have hsp : sp = sj.sponge := (congrArg Prod.fst hrun).symm.trans hs
  subst hsp
  rcases hcase with ⟨-, -, hg, htag, -⟩ | ⟨⟨h', b, he⟩, -⟩
  · rw [hd] at h₂
    cases h₂ with
    | cons hstep _ =>
      obtain ⟨hc, hlog⟩ := group_start_next_sample (Steps.cons hstep .nil) hrun hg
      exact ⟨_, l, hrun, htag, hc, congrArg Prod.snd hlog⟩
  · exfalso
    rcases hrc with ⟨h'', x, he'⟩ | ⟨h'', ht, w, W, he'⟩ <;>
      have := congrArg List.getLast? (he.symm.trans he') <;> simp at this

/-- **A group start as an executed call, along a successful run**: `Steps.group_start_actual` on the
trace of a run of the verifier from its seed. -/
theorem group_start_actual_of_run (F : KeccakState → KeccakState) (σ : KeccakState)
    (bytecode : List K) (pd : Digest256) (π : Proof) {a : Bool} {s' : VerifierProgramState}
    (hr : Compile.run (m := Id) F (leanVmVerifierProgram bytecode pd) ⟨⟨σ, [], none⟩, π, [], {}⟩ =
      some (a, s')) :
    ∃ tr : List (Ev × StepAux),
      Steps (keccak256With (m := Id) F) F (leanVmVerifierProgram bytecode pd)
        ⟨⟨σ, [], none⟩, π, [], {}⟩ tr (.ret a) s' ∧
      ∀ (tail : Supply) (j : ℕ) (c : Parameters.E) (aux : StepAux),
        Boundary ((tr.take j).map Prod.fst) →
        ((∃ h' x, (tr.take j).map Prod.fst = h' ++ [Ev.read x]) ∨
          ∃ h' ht w W, (tr.take j).map Prod.fst = h' ++ [Ev.commit ht w W]) →
        tr.drop j = (Ev.sample c, aux) :: tr.drop (j + 1) →
        ∃ (sp : Sponge) (l : List KeccakState),
          (runHist F (supplyOf tr tail) 0 ((tr.take j).map Prod.fst) ⟨σ, [], none⟩).run [] =
            (sp, l) ∧
          TagLane (duplexInput sp) ∧ c = challengeOf (F (duplexInput sp)) ∧
          ((runHist F (supplyOf tr tail) 0 ((tr.take j ++ [(Ev.sample c, aux)]).map Prod.fst)
            ⟨σ, [], none⟩).run []).2 = l ++ [duplexInput sp] := by
  obtain ⟨tr, htr, -⟩ := run_prefixes F _ _ hr
  exact ⟨tr, htr, fun tail j c aux hb hrc hd ↦ htr.group_start_actual tail j c aux hb hrc hd⟩

/-- **A group start in the compiled run's own calls**: on the trace of a run of the verifier from
its seed, at a nonempty boundary prefix that ends in a read or a commitment and is followed by a
challenge `c`, the tagged run's calls through the challenge are a log `w` that the tagged run
appends before going on, and its transcript calls end with a block `blk` whose tag lane is nonzero. Applying `challengeOf` to `F blk` gives the challenge. -/
theorem group_start_call_of_run (F : KeccakState → KeccakState) (σ : KeccakState)
    (bytecode : List K) (pd : Digest256) (π : Proof) {a : Bool} {s' : VerifierProgramState}
    (hr : Compile.run (m := Id) F (leanVmVerifierProgram bytecode pd) ⟨⟨σ, [], none⟩, π, [], {}⟩ =
      some (a, s')) :
    ∃ tr : List (Ev × StepAux),
      Steps (keccak256With (m := Id) F) F (leanVmVerifierProgram bytecode pd)
        ⟨⟨σ, [], none⟩, π, [], {}⟩ tr (.ret a) s' ∧
      ∀ (j : ℕ) (c : Parameters.E) (aux : StepAux),
        Boundary ((tr.take j).map Prod.fst) →
        ((∃ h' x, (tr.take j).map Prod.fst = h' ++ [Ev.read x]) ∨
          ∃ h' ht w W, (tr.take j).map Prod.fst = h' ++ [Ev.commit ht w W]) →
        tr.drop j = (Ev.sample c, aux) :: tr.drop (j + 1) →
        ∃ (Pk : VerifierProgram Bool) (sk : VerifierProgramState)
          (w : List (CallSite × KeccakState)) (T : List KeccakState) (blk : KeccakState),
          (∀ L, (runTagged F (leanVmVerifierProgram bytecode pd) ⟨⟨σ, [], none⟩, π, [], {}⟩).run L =
            (runTagged F Pk sk).run (L ++ w)) ∧
          callsAt .transcript w = T ++ [blk] ∧ TagLane blk ∧ c = challengeOf (F blk) := by
  obtain ⟨tr, htr, -⟩ := run_prefixes F _ _ hr
  refine ⟨tr, htr, fun j c aux hb hrc hd ↦ ?_⟩
  obtain ⟨tail⟩ : Nonempty Supply := ⟨⟨fun _ ↦ 0, fun _ ↦ (0, 0)⟩⟩
  obtain ⟨sp, l, -, htag, hc, hlog⟩ := htr.group_start_actual tail j c aux hb hrc hd
  obtain ⟨Pk, sk, w, -, -, -, hw, -, hrun, -⟩ := htr.log_prefix tail (j + 1)
  refine ⟨Pk, sk, w, l, duplexInput sp, hw, ?_, htag, hc⟩
  rw [take_succ_of_drop hd] at hrun
  exact (congrArg Prod.snd hrun).symm.trans hlog

/-! ## Call accounting, event by event

By `Steps.log_prefix` the sponge run's log along a prefix is the compiled run's
transcript calls through it, so these counts are the compiled run's transcript calls. -/

/-- **A cached challenge makes no call**: a challenge drawn when a grind's challenge waits
returns the sponge with the challenge taken and calls nothing. -/
theorem runHist_sample_cached (F : KeccakState → KeccakState) (sup : Supply) (i : ℕ)
    (c c' : Parameters.E) (sp : Sponge) (L : List KeccakState) (hg : sp.ground = some c') :
    (runHist F sup i [Ev.sample c] sp).run L = ({ sp with ground := none }, L) := by
  show (((squeeze (logPerm F) sp).run L).1.2, ((squeeze (logPerm F) sp).run L).2) = _
  rw [squeeze_ground F sp c' L hg]

/-- **A fresh challenge makes one call**, on the block the sponge's queue fills. -/
theorem runHist_sample_fresh (F : KeccakState → KeccakState) (sup : Supply) (i : ℕ)
    (c : Parameters.E) (sp : Sponge) (L : List KeccakState) (hg : sp.ground = none) :
    ((runHist F sup i [Ev.sample c] sp).run L).2 = L ++ [duplexInput sp] :=
  (squeeze_fresh F sp L hg).1

/-- **A proof of work on a full queue makes two calls**: the queue's flush, then the nonce's
block. -/
theorem runHist_grind_full (F : KeccakState → KeccakState) (sup : Supply) (i b : ℕ)
    (sp : Sponge) (L : List KeccakState) (hf : sp.pending.length = rateScalars) :
    ((runHist F sup i [Ev.grind b] sp).run L).2 =
      L ++ [duplexInput sp,
        duplexInput ⟨F (duplexInput sp), [(sup.nonce i, dsPowNonce)], sp.ground⟩] := by
  show ((absorbNonce (logPerm F) sp (sup.nonce i)).run L).2 = _
  rw [(absorbNonce_run F sp (sup.nonce i) L).2, absorb_full F sp _ _ L hf]
  simp

/-- **A proof of work with room in the queue makes one call**, on the block that ends with the
nonce. -/
theorem runHist_grind_room (F : KeccakState → KeccakState) (sup : Supply) (i b : ℕ)
    (sp : Sponge) (L : List KeccakState) (hf : sp.pending.length ≠ rateScalars) :
    ((runHist F sup i [Ev.grind b] sp).run L).2 =
      L ++ [duplexInput ⟨sp.state, sp.pending ++ [(sup.nonce i, dsPowNonce)], sp.ground⟩] := by
  show ((absorbNonce (logPerm F) sp (sup.nonce i)).run L).2 = _
  rw [(absorbNonce_run F sp (sup.nonce i) L).2, absorb_room F sp _ _ L hf]

/-- **A root's halves spanning a flush**: with one place left in the queue, the first half fills
it, the second half flushes it, one call, and the second half waits alone in the new queue. -/
theorem runHist_commit_span (F : KeccakState → KeccakState) (sup : Supply) (i ht w : ℕ)
    (W : Word) (sp : Sponge) (L : List KeccakState) (hf : sp.pending.length + 1 = rateScalars) :
    (runHist F sup i [Ev.commit ht w W] sp).run L =
      (⟨F (duplexInput ⟨sp.state, sp.pending ++ [((sup.half i).1, dsObserve)], sp.ground⟩),
          [((sup.half i).2, dsObserve)], sp.ground⟩,
        L ++ [duplexInput ⟨sp.state, sp.pending ++ [((sup.half i).1, dsObserve)], sp.ground⟩]) := by
  have h₁ : sp.pending.length ≠ rateScalars := by omega
  show (absorb (logPerm F) ((absorb (logPerm F) sp (sup.half i).1 dsObserve).run L).1
      (sup.half i).2 dsObserve).run ((absorb (logPerm F) sp (sup.half i).1 dsObserve).run L).2 = _
  rw [absorb_room F sp _ _ L h₁]
  exact absorb_full F _ _ _ L (by simp only [List.length_append, List.length_singleton]; exact hf)

/-- **A challenge after a proof of work makes no call**: the grind's own call drew it. -/
theorem runHist_grind_sample (F : KeccakState → KeccakState) (sup : Supply) (i b : ℕ)
    (c : Parameters.E) (sp : Sponge) (L : List KeccakState) :
    ((runHist F sup i [Ev.grind b, Ev.sample c] sp).run L).2 =
      ((runHist F sup i [Ev.grind b] sp).run L).2 := by
  obtain ⟨c', hc'⟩ := nonce_ground F sp (sup.nonce i) L
  show ((squeeze (logPerm F) ((absorbNonce (logPerm F) sp (sup.nonce i)).run L).1.2).run
      ((absorbNonce (logPerm F) sp (sup.nonce i)).run L).2).2 =
    ((absorbNonce (logPerm F) sp (sup.nonce i)).run L).2
  rw [squeeze_ground F _ c' _ hc']

/-! ## Controls -/

/-- **The supply's index counts every event**: on a history of a challenge, an opening and a proof
of work, the proof of work's nonce is the supply's at index `2`, not at index `0` as an index of
the prover's moves alone would give. -/
theorem nonce_index_counts_every_event (F : KeccakState → KeccakState) (sup : Supply)
    (c : Parameters.E) (rows : List (List K)) (b : ℕ) (sp : Sponge) :
    runHist F sup 0 [.sample c, .query rows, .grind b] sp =
      (runOps F [.squeeze] sp >>= fun sp₁ ↦ runOps F [] sp₁ >>= fun sp₂ ↦
        runOps F [.nonce (sup.nonce 2)] sp₂ >>= fun sp₃ ↦ pure sp₃) := rfl

/-- **The nonce shapes the log**: from a sponge with nothing waiting, two different nonces put
different blocks in the log, so a supply read at a wrong index replays a different log. -/
theorem absorbNonce_log_injective (F : KeccakState → KeccakState) (σ : KeccakState)
    (g : Option Parameters.E) {n n' : Parameters.E}
    (h : ((absorbNonce (logPerm F) ⟨σ, [], g⟩ n).run []).2 =
      ((absorbNonce (logPerm F) ⟨σ, [], g⟩ n').run []).2) : n = n' := by
  have hb : ∀ x : Parameters.E, ((absorbNonce (logPerm F) ⟨σ, [], g⟩ x).run []).2 =
      [duplexInput ⟨σ, [(x, dsPowNonce)], g⟩] := fun x ↦ rfl
  rw [hb, hb, List.cons.injEq] at h
  have hv : ∀ x : Parameters.E, ValidPending [(x, dsPowNonce)] := fun x ↦
    ⟨by simp, by intro p hp; simp at hp; subst hp; unfold dsPowNonce; omega⟩
  have := congrArg decodeBlock h.1
  rw [decodeBlock_duplexInput ⟨σ, [(n, dsPowNonce)], g⟩ (hv n),
    decodeBlock_duplexInput ⟨σ, [(n', dsPowNonce)], g⟩ (hv n')] at this
  simpa using this

/-- **A supply indexed by prover moves replays another log**: on a challenge, an opening and a
proof of work, reading the proof of work's nonce at index `0` (its rank among the prover's moves)
instead of index `2` (its rank among all events) logs a different last block whenever the
supply's two nonces differ. -/
theorem move_indexed_nonce_replays_other_log (F : KeccakState → KeccakState) (σ : KeccakState)
    (c : Parameters.E) (rows : List (List K)) (b : ℕ) (sup : Supply)
    (hne : sup.nonce 0 ≠ sup.nonce 2) :
    ((runHist F sup 0 [.sample c, .query rows, .grind b] ⟨σ, [], none⟩).run []).2 ≠
      ((runOps F [.squeeze, .nonce (sup.nonce 0)] ⟨σ, [], none⟩).run []).2 := by
  intro h
  have e₁ : ((runHist F sup 0 [.sample c, .query rows, .grind b] ⟨σ, [], none⟩).run []).2 =
      [duplexInput ⟨σ, [], none⟩,
        duplexInput ⟨F (duplexInput ⟨σ, [], none⟩), [(sup.nonce 2, dsPowNonce)], none⟩] := rfl
  have e₂ : ((runOps F [.squeeze, .nonce (sup.nonce 0)] ⟨σ, [], none⟩).run []).2 =
      [duplexInput ⟨σ, [], none⟩,
        duplexInput ⟨F (duplexInput ⟨σ, [], none⟩), [(sup.nonce 0, dsPowNonce)], none⟩] := rfl
  rw [e₁, e₂] at h
  have hblk := (List.cons.inj (List.cons.inj h).2).1
  have hv : ∀ x : Parameters.E, ValidPending [(x, dsPowNonce)] := fun x ↦
    ⟨by simp, by intro p hp; simp at hp; subst hp; unfold dsPowNonce; omega⟩
  have := congrArg decodeBlock hblk
  rw [decodeBlock_duplexInput ⟨F (duplexInput ⟨σ, [], none⟩), [(sup.nonce 2, dsPowNonce)], none⟩
      (hv _),
    decodeBlock_duplexInput ⟨F (duplexInput ⟨σ, [], none⟩), [(sup.nonce 0, dsPowNonce)], none⟩
      (hv _)] at this
  exact hne (by simpa using this.symm)

/-- **The Merkle hash calls the permutation**, at least once for every input, and none of its calls
is tagged as a transcript call. A run log containing any such Merkle call has more entries than
its transcript projection. -/
theorem keccak256With_merkle_calls (F : KeccakState → KeccakState) (data : List UInt8) :
    ((keccak256With (tagPerm F .merkle) data).run []).2 ≠ [] ∧
      callsAt .transcript ((keccak256With (tagPerm F .merkle) data).run []).2 = [] := by
  have key : ∀ (n : ℕ) (st : KeccakState) (d : List UInt8) (L : List (CallSite × KeccakState)),
      L.length < ((absorbWith (tagPerm F .merkle) n st d).run L).2.length := by
    intro n
    induction n with
    | zero =>
      intro st d L
      obtain ⟨u, hu⟩ : ∃ u, (absorbWith (tagPerm F .merkle) 0 st d).run L =
          (absorbWith (m := Id) F 0 st d, L ++ [(.merkle, u)]) := ⟨_, rfl⟩
      rw [hu]
      simp
    | succ n ih =>
      intro st d L
      obtain ⟨u, hu⟩ : ∃ u, ∀ L' : List (CallSite × KeccakState),
          (absorbBlockWith (tagPerm F .merkle) st (d.take rate)).run L' =
            (absorbBlockWith (m := Id) F st (d.take rate), L' ++ [(.merkle, u)]) :=
        ⟨_, fun _ ↦ rfl⟩
      have e : (absorbWith (tagPerm F .merkle) (n + 1) st d).run L =
          (absorbWith (tagPerm F .merkle) n (absorbBlockWith (m := Id) F st (d.take rate))
            (d.drop rate)).run (L ++ [(.merkle, u)]) := run_bind_writer hu _ L
      have := ih (absorbBlockWith (m := Id) F st (d.take rate)) (d.drop rate) (L ++ [(.merkle, u)])
      rw [e]
      simp only [List.length_append, List.length_singleton] at this
      omega
  have e : ((keccak256With (tagPerm F .merkle) data).run []).2 =
      ((absorbWith (tagPerm F .merkle) (data.length / rate) (Vector.replicate 25 0) data).run
        []).2 := rfl
  have hM : ∀ u, (stateRel (callsAt .transcript)).R (tagPerm F .merkle u)
      (pure (F u) : StateM (List KeccakState) KeccakState) :=
    fun u L ↦ by
      show (F u, callsAt .transcript (L ++ [(.merkle, u)])) = (F u, callsAt .transcript L)
      simp
  have hT := (stateRel (callsAt .transcript)).rel_keccak256With hM data []
  have hS : (keccak256With (fun u ↦ (pure (F u) : StateM (List KeccakState) KeccakState))
      data).run [] = (keccak256With (m := Id) F data, []) :=
    (silentRel _).rel_keccak256With (fun _ _ ↦ rfl) data []
  rw [callsAt_nil, hS] at hT
  refine ⟨fun h0 ↦ ?_, congrArg Prod.snd hT⟩
  have := key (data.length / rate) (Vector.replicate 25 0) data []
  rw [← e, h0] at this
  simp at this

/-- **A log of all calls overcounts the transcript's**: the log of every permutation call of
Keccak-256 over the tagged permutation, its tags erased, is not its log of transcript calls. -/
theorem keccak256With_log_ne_transcript (F : KeccakState → KeccakState) (data : List UInt8) :
    callsAt .transcript ((keccak256With (tagPerm F .merkle) data).run []).2 ≠
      ((keccak256With (tagPerm F .merkle) data).run []).2.map Prod.snd := by
  obtain ⟨hne, hT⟩ := keccak256With_merkle_calls F data
  rw [hT]
  intro h
  exact hne (List.map_eq_nil_iff.1 h.symm)

/-- **Calls are attributed by call site, not by value**: in a log where the transcript and the
Merkle hash call the permutation on the same input, the transcript's calls are that one call, while
keeping every call whose input the transcript also gave counts it twice. Whether a run meets such
a pair is not claimed: the attribution by value is wrong as a rule, whatever the runs do. -/
theorem value_filter_misattributes (x : KeccakState) :
    callsAt .transcript [(.transcript, x), (.merkle, x)] = [x] ∧
      ([(CallSite.transcript, x), (CallSite.merkle, x)].map Prod.snd).filter
        (fun y ↦ decide (y ∈ callsAt .transcript [(.transcript, x), (.merkle, x)])) = [x, x] := by
  simp [callsAt]

/-- **A followed history need not be `Reachable`**: a commitment's annotated word and an opening
whose rows are not the word's answer. The program follows it, but no interactive run of it has
these rows; the whole-run correspondence concludes `after`, not `Reachable`. -/
theorem not_reachable_of_after :
    let P : VerifierProgram Unit := .commit 0 1 1 (.query 0 [0] fun _ ↦ .ret ())
    let h : List Ev := [.commit 0 1 fun _ ↦ [0], .query [[1]]]
    P.after h = some (.ret ()) ∧ ¬ P.Reachable h := by
  intro P h
  refine ⟨by simp [P, h, VerifierProgram.after], fun hr ↦ ?_⟩
  have hh : h = [.commit 0 1 fun _ ↦ [0]] ++ [.query [[1]]] := rfl
  rw [hh] at hr
  generalize he : [Ev.commit 0 1 fun _ ↦ [0]] ++ [Ev.query [[1]]] = h' at hr
  cases hr with
  | nil => simp at he
  | read x _ _ => have := (List.append_inj' he rfl).2; simp at this
  | sample c _ _ => have := (List.append_inj' he rfl).2; simp at this
  | grind _ _ => have := (List.append_inj' he rfl).2; simp at this
  | commit _ _ _ _ => have := (List.append_inj' he rfl).2; simp at this
  | @query h₀ i ps k rows _ _ hans =>
    obtain ⟨rfl, hq⟩ := List.append_inj' he rfl
    simp only [List.cons.injEq, Ev.query.injEq, and_true] at hq
    subst hq
    simp [answer, commits] at hans
    obtain ⟨a, a₁, b, hi, a₂, -, hb⟩ := hans
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨-, -, rfl⟩ := hi
      simp at hb
    · simp at hi

end

end LeanVM.Protocol.PQBridge
