/-
  LeanVM.Protocol.PQBridge

  Bridge lemmas from leanVM's doom certificate to the round-by-round definitions of
  Chiesa-Di-Hu-Zheng (ePrint 2025/2166, Defs. 3.3 to 3.6). Scratch branch `scratch/pq-bridge`;
  nothing imports this module.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.Theorem
public import LeanVM.Protocol.EndToEnd.Sound.SkelFull
import LeanVM.Protocol.EndToEnd.Sound.Runs

/-!
# The bridge

* **L3** (`D_at_first_commit`, `no_candidate_not_doomed_accept`): the pointwise form of
  `doomed_of_not_extracted`, on a reachable history at the first commitment.
* **L2** (`prover_move_keeps_doom`, `group_escape`, `accept_not_doomed`): the three clauses of a
  round-by-round certificate, from `CertG`, with the Boundary groups.
* **L4** (`decodeBlock_duplexInput`, `stream_from_blocks`, `group_start_block`,
  `fits_leanVmVerifierProgram`): the sponge's block history, the group starts, and the program's
  skeleton.
* **L6** (`first_commit_decomp`, `D_at_first_commit'`): a run's first commitment is preceded by
  exactly a return of `readAnnouncedSizes`, so L3 needs no decomposition hypothesis.
* **L7** (`runHist`, `group_start_along`, `run_*_sponge`): the sponge run along a history, and
  every group of the verifier starts at a block with a nonzero tag lane.
* **L8** (`KState`, `E`, `kstate_prover_move`, `kstate_group`, `kstate_accept_escape`): a
  knowledge state function for the verifier and the three round-by-round clauses.
-/

namespace LeanVM.Protocol.PQBridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

/-! ## L3: inversion of a reachable history that ends in a commitment -/

/-- The stack's root program, followed by anything, is a commitment node only at the first level
of the ladder. -/
theorem commitStack_bind_commit {β : Type} {logN ρ lanes ht w r : ℕ}
    {f : Unit → VerifierProgram β} {k : VerifierProgram β}
    (h : (commitStack logN ρ lanes).bind f = .commit ht w r k) :
    ∃ level rest, Whir.ladder logN ρ = some (level :: rest) ∧
      ht = levelHeight logN level ∧ w = 2 ^ level.fold ∧ r = lanes := by
  unfold commitStack at h
  rcases hl : Whir.ladder logN ρ with _ | _ | ⟨level, rest⟩
  · simp [hl, Verifier.liftOption, VerifierProgram.bind] at h
  · simp [hl, Verifier.liftOption, VerifierProgram.bind] at h
  · simp only [hl, Verifier.liftOption, VerifierProgram.bind_eq, VerifierProgram.bind,
      VerifierProgram.readCommitment, VerifierProgram.commit.injEq] at h
    exact ⟨level, rest, rfl, h.1.symm, h.2.1.symm, h.2.2.1.symm⟩



/-! ## L2: the certificate's round-by-round clauses -/

/-- An event the prover makes. -/
def IsProverMove : Ev → Prop
  | .read _ => True
  | .grind _ => True
  | .commit _ _ _ => True
  | _ => False

/-- A reachable history that ends in a read came from a node that reads. -/
theorem reachable_read_inv {P : VerifierProgram Bool} {h : List Ev} {x : E}
    (hr : P.Reachable (h ++ [Ev.read x])) :
    ∃ k, P.after h = some (.read k) ∧ P.Reachable h := by
  generalize hh : h ++ [Ev.read x] = h' at hr
  cases hr with
  | nil => simp at hh
  | @read h₀ k x' hr' hk =>
    obtain ⟨rfl, -⟩ := List.append_inj' hh rfl
    exact ⟨k, hk, hr'⟩
  | sample c _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | grind _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | commit _ _ _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | query _ _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this

theorem reachable_grind_inv {P : VerifierProgram Bool} {h : List Ev} {b : ℕ}
    (hr : P.Reachable (h ++ [Ev.grind b])) :
    ∃ k, P.after h = some (.grind b k) ∧ P.Reachable h := by
  generalize hh : h ++ [Ev.grind b] = h' at hr
  cases hr with
  | nil => simp at hh
  | read x _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | sample c _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | @grind h₀ b' k hr' hk =>
    obtain ⟨rfl, he⟩ := List.append_inj' hh rfl
    simp only [List.cons.injEq, Ev.grind.injEq, and_true] at he
    subst he
    exact ⟨k, hk, hr'⟩
  | commit _ _ _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | query _ _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this

theorem reachable_commit_inv' {P : VerifierProgram Bool} {h : List Ev} {ht w : ℕ} {W : Word}
    (hr : P.Reachable (h ++ [Ev.commit ht w W])) :
    ∃ r k, P.after h = some (.commit ht w r k) ∧ WellShaped w W ∧ P.Reachable h := by
  generalize hh : h ++ [Ev.commit ht w W] = h' at hr
  cases hr with
  | nil => simp at hh
  | read x _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | sample c _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | grind _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this
  | @commit h₀ ht₀ w₀ r k word hr' hk hw =>
    obtain ⟨rfl, he⟩ := List.append_inj' hh rfl
    simp only [List.cons.injEq, Ev.commit.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨r, k, hk, hw, hr'⟩
  | query _ _ _ =>
    have := (List.append_inj' hh rfl).2
    simp at this

section Cert

variable {P : VerifierProgram Bool} {G : List Ev → Prop}

/-- **(a) Prover moves keep doom.** From a doomed history, a prover move that the program expects
(a scalar, a proof of work, a well-shaped commitment) and that keeps the run reachable leaves the
history doomed. This is CDHZ's clause that the prover alone cannot escape the invariant. -/
theorem prover_move_keeps_doom (C : CertG P G) {h : List Ev} {e : Ev} (he : IsProverMove e)
    (hr : P.Reachable (h ++ [e])) (hD : C.D h) : C.D (h ++ [e]) := by
  cases e with
  | read x =>
    obtain ⟨k, hk, hrh⟩ := reachable_read_inv hr
    exact C.read x hrh hk hD
  | grind b =>
    obtain ⟨k, hk, hrh⟩ := reachable_grind_inv hr
    exact C.grind hrh hk hD
  | commit ht w W =>
    obtain ⟨r, k, hk, hw, hrh⟩ := reachable_commit_inv' hr
    exact C.commit W hrh hk hw hD
  | sample c => exact he.elim
  | query rows => exact he.elim

/-- **(b) A group leaves doom with probability at most `ε`.** From a doomed boundary history at
which the program draws a challenge or opens rows, the probability, over the group's uniform
challenges, of reaching the next prover move (or the verdict) outside doom is at most `ε h`. -/
theorem group_escape (C : CertG P G) {h : List Ev} {p : VerifierProgram Bool}
    (hr : P.Reachable h) (hb : Boundary h) (hp : P.after h = some p)
    (hq : (∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) (hD : C.D h) :
    esc C.D h p ≤ C.ε h :=
  C.group hr hb hp hq hD

/-- **(c) An accepting full history is never doomed.** -/
theorem accept_not_doomed (C : Cert P) {h : List Ev} (hr : P.Reachable h)
    (ha : P.after h = some (.ret true)) : ¬ C.D h :=
  fun hD ↦ C.final hr ha hD

end Cert

/-! ### The group is the maximal run of challenges between two prover moves -/

/-- A challenge does not end a group: the history after it is no boundary. -/
theorem not_boundary_sample (h : List Ev) (c : E) : ¬ Boundary (h ++ [Ev.sample c]) := by
  simp [Boundary]

/-- Nor does an opening. -/
theorem not_boundary_query (h : List Ev) (rows : List (List K)) :
    ¬ Boundary (h ++ [Ev.query rows]) := by
  simp [Boundary]

/-- A prover move does: the history after it is a boundary. -/
theorem boundary_of_prover_move (h : List Ev) (e : Ev) (he : IsProverMove e) :
    Boundary (h ++ [e]) := by
  cases e <;> simp [Boundary] <;> exact he.elim

/-- A boundary history is the empty one, or ends in a prover move. -/
theorem boundary_cases {h : List Ev} (hb : Boundary h) :
    h = [] ∨ ∃ h' e, h = h' ++ [e] ∧ IsProverMove e := by
  rcases List.eq_nil_or_concat h with rfl | ⟨h', e, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨h', e, List.concat_eq_append .., ?_⟩
    cases e <;> simp [Boundary] at hb ⊢ <;> trivial

theorem esc_sample (D : List Ev → Prop) (h : List Ev) (k : E → VerifierProgram Bool) :
    esc D h (.sample k) = (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, esc D (h ++ [Ev.sample c]) (k c) := by
  rw [esc]

theorem esc_query (D : List Ev → Prop) (h : List Ev) (i : ℕ) (ps : List ℕ)
    (k : List (List K) → VerifierProgram Bool) :
    esc D h (.query i ps k) = match answer h i ps with
      | some rows => esc D (h ++ [Ev.query rows]) (k rows)
      | none => 0 := by
  rw [esc]
  rfl

/-- **Two challenges with no prover move between them are one group**: the escape of a double
sample is the average over both challenges of the continuation's, a single term, charged once, at
the boundary before the first. (The merged groups of the verifier: the public input's challenge
and the Keccak reduction's first claim; a GKR layer's `y` and the next layer's combiner.) -/
theorem esc_sample_sample (D : List Ev → Prop) (h : List Ev)
    (k : E → E → VerifierProgram Bool) :
    esc D h (.sample fun c ↦ .sample (k c)) =
      (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, (Fintype.card E : ℝ≥0∞)⁻¹ *
        ∑ c' : E, esc D (h ++ [Ev.sample c] ++ [Ev.sample c']) (k c c') := by
  rw [esc]
  refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [esc]



section L3

variable (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput)

/-- **L3: the root's doom, at a reachable history at the first commitment.** If the history is
`l₁ ++ [commit W]`, `l₁` a return of `readAnnouncedSizes`, and it is a run of the verifier (every
event expected, the word well shaped), then the certificate's doom holds at it. Acceptance is not
used: the existing proof (`doomedRun_of_verify`) uses it only to recover this shape, and the
well-shapedness of the word. Candidates are not used either: the doom at the root is
`RootDoom`, the commitment's shape and its word. -/
theorem D_at_first_commit {l₁ : List Ev} {a : Verifier.Layout × ℕ} {ht w : ℕ} {W : Word}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret a))
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable
      (l₁ ++ [Ev.commit ht w W])) :
    (stmtCert O prog input).D (l₁ ++ [Ev.commit ht w W]) := by
  obtain ⟨r, k, hafter, hwell, -⟩ := reachable_commit_inv' hr
  obtain ⟨lay, ρ⟩ := a
  obtain ⟨s, hg, hreads⟩ := good_of_readSizes (prog := prog) hl₁
  obtain ⟨hlay, hs, hadm⟩ := hg
  simp only at hlay hadm
  subst hlay
  have hP : ∃ f : Unit → VerifierProgram Bool,
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after l₁ =
        some ((commitStack (verifierLayout prog s).stackLog ρ
          (verifierLayout prog s).stackLanes).bind f) := by
    rw [leanVmVerifierProgram_eq, vePre]
    simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
    rw [VerifierProgram.after_bind_of_after _ _ l₁ hl₁]
    exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hP
  rw [hf, Option.some.injEq] at hafter
  obtain ⟨level, rest, hlad, hht, hw', -⟩ := commitStack_bind_commit hafter
  have hce' : (commitStack (verifierLayout prog s).stackLog ρ
      (verifierLayout prog s).stackLanes).after [Ev.commit ht w W] = some (.ret ()) := by
    subst hht hw'
    unfold commitStack
    rw [hlad]
    simp [Verifier.liftOption, VerifierProgram.bind, VerifierProgram.readCommitment,
      VerifierProgram.after]
  have hcomm : commits (l₁ ++ [Ev.commit ht w W]) = commits [Ev.commit ht w W] := by
    rw [Compile.commits_append, hreads, commits_map_read, List.nil_append]
  have hwell' : ∀ ht' w' W', Ev.commit ht w W = Ev.commit ht' w' W' → WellShaped w' W' := by
    intro ht' w' W' he
    obtain ⟨-, rfl, rfl⟩ := Ev.commit.inj he
    exact hwell
  have hshape : O.ShapeOK₀ (μs prog s) ρ (commits (l₁ ++ [Ev.commit ht w W])) := by
    rw [hcomm]; exact O.shape_commitStack hadm hwell' hce'
  have hdoom : RootDoom O prog s ρ (commits (l₁ ++ [Ev.commit ht w W])) :=
    ⟨hshape, O.word₀ _, O.shape_word hshape⟩
  exact leanVmSpec_D_commit O prog input hl₁ ⟨rfl, hs, hadm⟩ hce' hdoom

/-- **L3 as asked: no candidate implies doom.** The history is at the first commitment of the
word `W`, the sizes it announced are `s` and the rate `ρ`, and no candidate of `W` at level 0's
threshold satisfies the leanISA relation: the certificate's doom holds. The hypothesis on the
candidates is not needed (`D_at_first_commit`): it enters at `final` (`no_candidate_not_doomed_accept`). -/
theorem D_at_first_commit_of_no_candidate {l₁ : List Ev} {a : Verifier.Layout × ℕ} {ht w : ℕ}
    {W : Word} {s : Sizes}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret a))
    (_ha : a.1 = verifierLayout prog s)
    (_hno : ∀ q ∈ Candidates (leanIsaμ prog s) a.2 (O.thr₀ (leanIsaμ prog s) a.2) W,
      ¬ M3Holds (leanIsaInstance prog s) input q)
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable
      (l₁ ++ [Ev.commit ht w W])) :
    (stmtCert O prog input).D (l₁ ++ [Ev.commit ht w W]) :=
  D_at_first_commit O prog input hl₁ hr

/-- **Where the candidates enter.** From a history that extends the first commitment of `W`, no
candidate of `W` satisfying the relation means no accepting run is doomed: an accepting history
that is doomed has a candidate that satisfies the relation (`final`, then `goodRun_cand`). So the
extractor's failure can only be repaired by the group escapes. -/
theorem no_candidate_not_doomed_accept {l₁ t : List Ev} {a : Verifier.Layout × ℕ} {ht w : ℕ}
    {W : Word} {s : Sizes}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret a))
    (ha : a.1 = verifierLayout prog s)
    (hno : ∀ q ∈ Candidates (leanIsaμ prog s) a.2 (O.thr₀ (leanIsaμ prog s) a.2) W,
      ¬ M3Holds (leanIsaInstance prog s) input q)
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable
      (l₁ ++ [Ev.commit ht w W] ++ t))
    (hacc : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after
      (l₁ ++ [Ev.commit ht w W] ++ t) = some (.ret true)) :
    ¬ (stmtCert O prog input).D (l₁ ++ [Ev.commit ht w W] ++ t) := by
  intro hD
  have hG := (stmtCert O prog input).final hr hacc hD
  obtain ⟨s', ρ', W', -, hann, hfw, q, hq, hM⟩ := goodRun_cand O prog input hacc hG
  have hpre : l₁ <+: l₁ ++ [Ev.commit ht w W] ++ t :=
    ⟨[Ev.commit ht w W] ++ t, by simp⟩
  rw [announced_eq prog hpre hl₁ ha] at hann
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hann)
  have hfw0 : firstWord (l₁ ++ [Ev.commit ht w W]) = some W := by
    obtain ⟨s₀, -, hreads⟩ := good_of_readSizes (prog := prog) hl₁
    have hc : commits [Ev.commit ht w W] = [(ht, w, W)] := rfl
    unfold firstWord
    rw [commits_append, hreads, commits_map_read, hc]
    rfl
  rw [firstWord_append hfw0] at hfw
  obtain rfl := Option.some.inj hfw
  exact hno q hq hM

end L3

/-! ## L4 -/


/-! ## L4: the sponge's blocks -/

/-- The scalars and tags a list of rate lanes carries, four lanes a slot, up to the first slot
whose tag lane is zero. -/
def decodeLanes : List UInt64 → List (E × Nat)
  | a :: b :: c :: d :: rest =>
    if d = 0 then [] else (E.ofLimbs (K.ofLane a) (K.ofLane b) (K.ofLane c), d.toNat) :: decodeLanes rest
  | _ => []

/-- The scalars and tags a Keccak input block carries in its rate. -/
def decodeBlock (b : KeccakState) : List (E × Nat) :=
  decodeLanes (List.ofFn fun i : Fin 16 ↦ Keccak.lane b i)

/-- A waiting queue the sponge can hold: at most four scalars, each with a tag that is nonzero as
a lane. -/
def ValidPending (p : List (E × Nat)) : Prop :=
  p.length ≤ 4 ∧ ∀ s ∈ p, 0 < s.2 ∧ s.2 < 2 ^ 64

theorem decodeLanes_zeros (n : Nat) : decodeLanes (List.replicate n 0) = [] := by
  match n with
  | 0 | 1 | 2 | 3 => simp [decodeLanes, List.replicate]
  | n + 4 => simp [decodeLanes, List.replicate]

theorem toUInt64_toNat {t : Nat} (h : t < 2 ^ 64) : (t.toUInt64).toNat = t := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem ofLimbs_limb (x : E) :
    E.ofLimbs (K.ofLane (x.limb 0).lane) (K.ofLane (x.limb 1).lane) (K.ofLane (x.limb 2).lane) =
      x := by
  rcases x with ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩
  simp [E.limb]

theorem ofLimbs_limb' (x : E) : E.ofLimbs (x.limb 0) (x.limb 1) (x.limb 2) = x := by
  rcases x with ⟨a, b, c⟩
  simp [E.limb]

theorem decodeLanes_pendingLanes :
    ∀ (p : List (E × Nat)) (rest : List UInt64), (∀ s ∈ p, 0 < s.2 ∧ s.2 < 2 ^ 64) →
      decodeLanes rest = [] → decodeLanes (pendingLanes p ++ rest) = p
  | [], rest, _, hr => by simpa [pendingLanes] using hr
  | (x, t) :: p, rest, hv, hr => by
    have ht := hv (x, t) (by simp)
    have hd : (t.toUInt64).toNat = t := toUInt64_toNat ht.2
    have hne : t.toUInt64 ≠ 0 := by
      intro h0
      have : (t.toUInt64).toNat = 0 := by rw [h0]; rfl
      omega
    have ih := decodeLanes_pendingLanes p rest (fun s hs ↦ hv s (List.mem_cons_of_mem _ hs)) hr
    simp only [pendingLanes, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    simp [decodeLanes, hne, hd, ih, ofLimbs_limb']

theorem lane_duplexInput (sp : Sponge) (i : Nat) (hi : i < 16) :
    Keccak.lane (duplexInput sp) i = (pendingLanes sp.pending).getD i 0 := by
  unfold Keccak.lane duplexInput
  simp [Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, hi, show i < 25 by omega]

theorem length_pendingLanes (p : List (E × Nat)) : (pendingLanes p).length = 4 * p.length := by
  induction p with
  | nil => rfl
  | cons s p ih => simp [pendingLanes, List.flatMap_cons] at ih ⊢; omega

theorem ofFn_rate (sp : Sponge) (h : sp.pending.length ≤ 4) :
    (List.ofFn fun i : Fin 16 ↦ Keccak.lane (duplexInput sp) i) =
      pendingLanes sp.pending ++ List.replicate (16 - 4 * sp.pending.length) 0 := by
  apply List.ext_getElem
  · simp [length_pendingLanes]; omega
  · intro i h1 h2
    have hi : i < 16 := by simpa using h1
    simp only [List.getElem_ofFn]
    rw [lane_duplexInput _ _ hi, List.getElem_append]
    by_cases hlt : i < (pendingLanes sp.pending).length
    · simp [hlt, List.getD_eq_getElem?_getD]
    · have hge : (pendingLanes sp.pending).length ≤ i := by omega
      simp [hlt, List.getD_eq_getElem?_getD]

theorem decodeBlock_duplexInput (sp : Sponge) (h : ValidPending sp.pending) :
    decodeBlock (duplexInput sp) = sp.pending := by
  unfold decodeBlock
  rw [ofFn_rate sp h.1]
  exact decodeLanes_pendingLanes _ _ h.2 (decodeLanes_zeros _)

/-! ### The sponge, run on a permutation that logs its inputs -/

/-- The permutation `F`, logging every block it is given. -/
def logPerm (F : KeccakState → KeccakState) (x : KeccakState) :
    StateM (List KeccakState) KeccakState :=
  modifyGet fun l => (F x, l ++ [x])

theorem absorb_full (F : KeccakState → KeccakState) (sp : Sponge) (x : E) (t : Nat)
    (l : List KeccakState) (h : sp.pending.length = rateScalars) :
    (absorb (logPerm F) sp x t).run l =
      (⟨F (duplexInput sp), [(x, t)], sp.ground⟩, l ++ [duplexInput sp]) := by
  unfold absorb
  simp only [h, ↓reduceIte]
  rfl

theorem absorb_room (F : KeccakState → KeccakState) (sp : Sponge) (x : E) (t : Nat)
    (l : List KeccakState) (h : sp.pending.length ≠ rateScalars) :
    (absorb (logPerm F) sp x t).run l =
      (⟨sp.state, sp.pending ++ [(x, t)], sp.ground⟩, l) := by
  unfold absorb
  simp only [h, ↓reduceIte]
  rfl

theorem duplex_run (F : KeccakState → KeccakState) (sp : Sponge) (l : List KeccakState) :
    (duplex (logPerm F) sp).run l = (⟨F (duplexInput sp), [], sp.ground⟩, l ++ [duplexInput sp]) :=
  rfl

theorem squeeze_ground (F : KeccakState → KeccakState) (sp : Sponge) (c : E) (l : List KeccakState)
    (h : sp.ground = some c) :
    (squeeze (logPerm F) sp).run l = ((c, { sp with ground := none }), l) := by
  unfold squeeze
  simp only [h]
  rfl

theorem squeeze_fresh (F : KeccakState → KeccakState) (sp : Sponge) (l : List KeccakState)
    (h : sp.ground = none) :
    ((squeeze (logPerm F) sp).run l).2 = l ++ [duplexInput sp] ∧
    ((squeeze (logPerm F) sp).run l).1.2.pending = [] := by
  unfold squeeze
  simp only [h]
  exact ⟨rfl, rfl⟩

/-- An operation of the sponge: a scalar absorbed with its tag, a squeeze, a grinding nonce. -/
inductive SOp where
  | absorb (x : E) (tag : Nat)
  | squeeze
  | nonce (n : E)

/-- The tagged scalar an operation puts in the stream. -/
def SOp.stream : SOp → List (E × Nat)
  | .absorb x t => [(x, t)]
  | .squeeze => []
  | .nonce n => [(n, dsPowNonce)]

/-- The operation's tags are nonzero lanes. -/
def SOp.Valid : SOp → Prop
  | .absorb _ t => 0 < t ∧ t < 2 ^ 64
  | _ => True

def SOp.run (F : KeccakState → KeccakState) : SOp → Sponge → StateM (List KeccakState) Sponge
  | .absorb x t, sp => Compile.absorb (logPerm F) sp x t
  | .squeeze, sp => do let r ← Compile.squeeze (logPerm F) sp; pure r.2
  | .nonce n, sp => do let r ← Compile.absorbNonce (logPerm F) sp n; pure r.2

def runOps (F : KeccakState → KeccakState) : List SOp → Sponge → StateM (List KeccakState) Sponge
  | [], sp => pure sp
  | o :: os, sp => do let sp' ← o.run F sp; runOps F os sp'

theorem validPending_snoc {p : List (E × Nat)} (h : ValidPending p) (hl : p.length < 4) {t : Nat}
    (ht : 0 < t ∧ t < 2 ^ 64) (x : E) : ValidPending (p ++ [(x, t)]) := by
  refine ⟨by simp; omega, ?_⟩
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact h.2 s hs
  · simp at hs; subst hs; exact ht

theorem absorb_spec (F : KeccakState → KeccakState) (sp : Sponge) (x : E) (t : Nat) (l : List KeccakState)
    (ht : 0 < t ∧ t < 2 ^ 64) (hv : ValidPending sp.pending) :
    ∃ new, ((absorb (logPerm F) sp x t).run l).2 = l ++ new ∧
      ValidPending ((absorb (logPerm F) sp x t).run l).1.pending ∧
      new.flatMap decodeBlock ++ ((absorb (logPerm F) sp x t).run l).1.pending =
        sp.pending ++ [(x, t)] := by
  by_cases h : sp.pending.length = rateScalars
  · rw [absorb_full F sp x t l h]
    refine ⟨[duplexInput sp], rfl, ⟨by simp, ?_⟩, ?_⟩
    · intro s hs; simp at hs; subst hs; exact ht
    · simp [decodeBlock_duplexInput sp hv]
  · rw [absorb_room F sp x t l h]
    have hl : sp.pending.length < 4 := by
      have := hv.1; unfold rateScalars at h; omega
    exact ⟨[], by simp, validPending_snoc hv hl ht x, by simp⟩

theorem squeeze_spec (F : KeccakState → KeccakState) (sp : Sponge) (l : List KeccakState)
    (hv : ValidPending sp.pending) :
    ∃ new, ((squeeze (logPerm F) sp).run l).2 = l ++ new ∧
      ValidPending ((squeeze (logPerm F) sp).run l).1.2.pending ∧
      new.flatMap decodeBlock ++ ((squeeze (logPerm F) sp).run l).1.2.pending = sp.pending := by
  rcases hg : sp.ground with _ | c
  · obtain ⟨h1, h2⟩ := squeeze_fresh F sp l hg
    refine ⟨[duplexInput sp], h1, ?_, ?_⟩
    · rw [h2]; exact ⟨by simp, by simp⟩
    · rw [h2]; simp [decodeBlock_duplexInput sp hv]
  · rw [squeeze_ground F sp c l hg]
    exact ⟨[], by simp, hv, by simp⟩

theorem absorbNonce_run (F : KeccakState → KeccakState) (sp : Sponge) (n : E)
    (l : List KeccakState) :
    ((absorbNonce (logPerm F) sp n).run l).1.2.pending = [] ∧
    ((absorbNonce (logPerm F) sp n).run l).2 =
      ((absorb (logPerm F) sp n dsPowNonce).run l).2 ++
        [duplexInput ((absorb (logPerm F) sp n dsPowNonce).run l).1] :=
  ⟨rfl, rfl⟩

theorem nonce_spec (F : KeccakState → KeccakState) (sp : Sponge) (n : E) (l : List KeccakState)
    (hv : ValidPending sp.pending) :
    ∃ new, ((absorbNonce (logPerm F) sp n).run l).2 = l ++ new ∧
      ValidPending ((absorbNonce (logPerm F) sp n).run l).1.2.pending ∧
      new.flatMap decodeBlock ++ ((absorbNonce (logPerm F) sp n).run l).1.2.pending =
        sp.pending ++ [(n, dsPowNonce)] := by
  have htag : 0 < dsPowNonce ∧ dsPowNonce < 2 ^ 64 := by unfold dsPowNonce; omega
  obtain ⟨h1, h2⟩ := absorbNonce_run F sp n l
  obtain ⟨new, hl, hv', heq⟩ := absorb_spec F sp n dsPowNonce l htag hv
  refine ⟨new ++ [duplexInput ((absorb (logPerm F) sp n dsPowNonce).run l).1], ?_, ?_, ?_⟩
  · rw [h2, hl, List.append_assoc]
  · rw [h1]; exact ⟨by simp, by simp⟩
  · rw [h1]
    simpa [decodeBlock_duplexInput _ hv'] using heq

theorem SOp.run_spec (F : KeccakState → KeccakState) (o : SOp) (sp : Sponge) (l : List KeccakState)
    (ho : o.Valid) (hv : ValidPending sp.pending) :
    ∃ new, ((o.run F sp).run l).2 = l ++ new ∧ ValidPending ((o.run F sp).run l).1.pending ∧
      new.flatMap decodeBlock ++ ((o.run F sp).run l).1.pending = sp.pending ++ o.stream := by
  cases o with
  | absorb x t => exact absorb_spec F sp x t l ho hv
  | squeeze =>
    obtain ⟨new, h1, h2, h3⟩ := squeeze_spec F sp l hv
    refine ⟨new, h1, h2, ?_⟩
    simp only [SOp.stream, List.append_nil]
    exact h3
  | nonce n =>
    exact nonce_spec F sp n l hv

/-- **The block history determines the stream.** Run any operations on the sponge with the
permutation logging its inputs: the blocks logged, decoded from their rate lanes, followed by the
scalars still waiting, are the scalars and nonces absorbed, in order, with their tags. -/
theorem stream_from_blocks (F : KeccakState → KeccakState) :
    ∀ (ops : List SOp) (sp : Sponge) (l : List KeccakState), (∀ o ∈ ops, o.Valid) →
      ValidPending sp.pending →
      ∃ new, ((runOps F ops sp).run l).2 = l ++ new ∧
        ValidPending ((runOps F ops sp).run l).1.pending ∧
        new.flatMap decodeBlock ++ ((runOps F ops sp).run l).1.pending =
          sp.pending ++ ops.flatMap SOp.stream
  | [], sp, l, _, hv =>
    ⟨[], (List.append_nil l).symm, hv, by
      show List.flatMap decodeBlock [] ++ sp.pending = sp.pending ++ List.flatMap SOp.stream []
      simp⟩
  | o :: os, sp, l, ho, hv => by
    obtain ⟨new₁, h1, hv1, e1⟩ := SOp.run_spec F o sp l (ho o (by simp)) hv
    obtain ⟨new₂, h2, hv2, e2⟩ := stream_from_blocks F os ((o.run F sp).run l).1
      ((o.run F sp).run l).2 (fun o' h ↦ ho o' (by simp [h])) hv1
    have hrun : (runOps F (o :: os) sp).run l =
        (runOps F os ((o.run F sp).run l).1).run ((o.run F sp).run l).2 := rfl
    refine ⟨new₁ ++ new₂, ?_, ?_, ?_⟩
    · rw [hrun, h2, h1, List.append_assoc]
    · rw [hrun]; exact hv2
    · rw [hrun, List.flatMap_append, List.flatMap_cons, List.append_assoc, e2, ← List.append_assoc,
        e1, List.append_assoc]

/-- **Uniqueness**: two runs from the same sponge that log the same blocks and end with the same
waiting scalars absorbed the same scalars and nonces. -/
theorem stream_unique (F : KeccakState → KeccakState) (ops ops' : List SOp) (sp : Sponge)
    (l : List KeccakState) (ho : ∀ o ∈ ops, o.Valid) (ho' : ∀ o ∈ ops', o.Valid)
    (hv : ValidPending sp.pending)
    (hlog : ((runOps F ops sp).run l).2 = ((runOps F ops' sp).run l).2)
    (hpend : ((runOps F ops sp).run l).1.pending = ((runOps F ops' sp).run l).1.pending) :
    ops.flatMap SOp.stream = ops'.flatMap SOp.stream := by
  obtain ⟨new, h1, -, e1⟩ := stream_from_blocks F ops sp l ho hv
  obtain ⟨new', h2, -, e2⟩ := stream_from_blocks F ops' sp l ho' hv
  have hnew : new = new' := by
    have := hlog; rw [h1, h2] at this; exact List.append_cancel_left this
  subst hnew
  rw [hpend] at e1
  exact List.append_cancel_left (e1.symm.trans e2)

/-! ### Group starts -/

theorem getD_pendingLanes_tag :
    ∀ (p : List (E × Nat)) (i : Nat) (h : i < p.length),
      (pendingLanes p).getD (4 * i + 3) 0 = (p[i]).2.toUInt64
  | [], i, h => by simp at h
  | (x, t) :: p, 0, _ => by simp [pendingLanes]
  | (x, t) :: p, i + 1, h => by
    have ih := getD_pendingLanes_tag p i (by simpa using h)
    simp only [pendingLanes, List.flatMap_cons] at ih ⊢
    rw [show 4 * (i + 1) + 3 = (4 * i + 3) + 4 by omega]
    simpa [List.getD_eq_getElem?_getD] using ih

/-- The block a sponge permutes has the tag of each waiting scalar in its slot's fourth lane. -/
theorem lane_tag (sp : Sponge) (i : Nat) (h : i < sp.pending.length) (hl : sp.pending.length ≤ 4) :
    Keccak.lane (duplexInput sp) (4 * i + 3) = (sp.pending[i]).2.toUInt64 := by
  rw [lane_duplexInput _ _ (by omega)]
  exact getD_pendingLanes_tag _ _ h

/-- **A block that carries a scalar has a nonzero tag lane**: the last waiting scalar's tag is in
slot `length - 1`, and it is nonzero. -/
theorem lastBlock_tag_nonzero (sp : Sponge) (hv : ValidPending sp.pending) (hne : sp.pending ≠ []) :
    ∃ j, j < 4 ∧ Keccak.lane (duplexInput sp) (4 * j + 3) ≠ 0 := by
  have hlen : 0 < sp.pending.length := List.length_pos_iff.2 hne
  refine ⟨sp.pending.length - 1, by have := hv.1; omega, ?_⟩
  rw [lane_tag sp _ (by omega) hv.1]
  have ht := hv.2 _ (List.getElem_mem (by omega : sp.pending.length - 1 < sp.pending.length))
  intro h0
  have : ((sp.pending[sp.pending.length - 1]).2.toUInt64).toNat = 0 := by rw [h0]; rfl
  rw [toUInt64_toNat ht.2] at this
  omega

/-- A prover move on the sponge: the scalars it absorbs. A commitment is its root's two halves. -/
inductive PMove where
  | read (x : E)
  | grind (n : E)
  | commit (x₀ x₁ : E)

def PMove.absorbs : PMove → List SOp
  | .read x => [.absorb x dsObserve]
  | .grind n => [.absorb n dsPowNonce]
  | .commit a b => [.absorb a dsObserve, .absorb b dsObserve]

theorem PMove.absorbs_valid (m : PMove) : ∀ o ∈ m.absorbs, o.Valid := by
  have h1 : 0 < dsObserve ∧ dsObserve < 2 ^ 64 := by unfold dsObserve; omega
  have h4 : 0 < dsPowNonce ∧ dsPowNonce < 2 ^ 64 := by unfold dsPowNonce; omega
  have h1' : dsObserve < 18446744073709551616 := by unfold dsObserve; omega
  have h4' : dsPowNonce < 18446744073709551616 := by unfold dsPowNonce; omega
  cases m <;> simp [PMove.absorbs, SOp.Valid, h1, h4, h1', h4']

theorem absorb_pending_ne (F : KeccakState → KeccakState) (sp : Sponge) (x : E) (t : Nat)
    (l : List KeccakState) : ((absorb (logPerm F) sp x t).run l).1.pending ≠ [] := by
  by_cases h : sp.pending.length = rateScalars
  · rw [absorb_full F sp x t l h]; simp
  · rw [absorb_room F sp x t l h]; simp

theorem PMove.pending_ne (F : KeccakState → KeccakState) (m : PMove) (sp : Sponge)
    (l : List KeccakState) : ((runOps F m.absorbs sp).run l).1.pending ≠ [] := by
  cases m with
  | read x => exact absorb_pending_ne F sp x _ l
  | grind n => exact absorb_pending_ne F sp n _ l
  | commit a b => exact absorb_pending_ne F _ b _ _

/-- **A group starts at a block with a nonzero tag lane.** After any prover move, from a sponge
that holds a valid queue, the sponge's queue is nonempty and valid, so the permutation that starts
the group (a squeeze's, or for a grind its own) takes a block whose rate carries the last scalar of
the move with a nonzero tag in its slot's fourth lane. -/
theorem group_start_block (F : KeccakState → KeccakState) (m : PMove) (sp : Sponge)
    (l : List KeccakState) (hv : ValidPending sp.pending) :
    ValidPending ((runOps F m.absorbs sp).run l).1.pending ∧
      ((runOps F m.absorbs sp).run l).1.pending ≠ [] ∧
      ∃ j, j < 4 ∧
        Keccak.lane (duplexInput ((runOps F m.absorbs sp).run l).1) (4 * j + 3) ≠ 0 := by
  obtain ⟨new, -, hv1, -⟩ := stream_from_blocks F m.absorbs sp l m.absorbs_valid hv
  have hne := PMove.pending_ne F m sp l
  exact ⟨hv1, hne, lastBlock_tag_nonzero _ hv1 hne⟩

/-- For a read or a commitment, the permutation that starts the group is the next squeeze's, on
this very block. -/
theorem group_start_squeeze (F : KeccakState → KeccakState) (sp₁ : Sponge) (l : List KeccakState)
    (hg : sp₁.ground = none) :
    ((squeeze (logPerm F) sp₁).run l).2 = l ++ [duplexInput sp₁] :=
  (squeeze_fresh F sp₁ l hg).1

/-- For a grind, the permutation that starts the group is its own, on the block that holds the
nonce: it is the last block the nonce's absorption logs. -/
theorem group_start_nonce (F : KeccakState → KeccakState) (sp : Sponge) (n : E)
    (l : List KeccakState) :
    ((absorbNonce (logPerm F) sp n).run l).2 =
      ((absorb (logPerm F) sp n dsPowNonce).run l).2 ++
        [duplexInput ((absorb (logPerm F) sp n dsPowNonce).run l).1] :=
  (absorbNonce_run F sp n l).2


/-! ### The program starts with a prover move, and its skeleton -/

section Program

variable (bytecode : List K) (pd : Digest256)

/-- **No group starts at the empty history**: the verifier's first move is a read (of the announced
sizes), a prover move, so `Boundary []` starts no group. -/
theorem leanVmVerifierProgram_starts_with_read : ∃ k, leanVmVerifierProgram bytecode pd = .read k := by
  rw [leanVmVerifierProgram_eq, vePre]
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  have h : 2 + tables.length = 7 + 1 := rfl
  simp [readAnnouncedSizes, h, VerifierProgram.readScalars, VerifierProgram.readScalar,
    VerifierProgram.bind]

theorem no_group_at_nil {p : VerifierProgram Bool}
    (hp : (leanVmVerifierProgram bytecode pd).after [] = some p) :
    ¬ ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) := by
  obtain ⟨k, hk⟩ := leanVmVerifierProgram_starts_with_read bytecode pd
  simp only [VerifierProgram.after, Option.some.injEq] at hp
  subst hp
  rw [hk]
  rintro (⟨k', h⟩ | ⟨i, ps, k', h⟩) <;> cases h

/-- **(c) The verifier's operations depend on the challenges only through rejection.** Along every
history on which the verifier returns, the history gives the announced sizes (its first eight
events, all reads), and the verifier performs the skeleton those sizes fix: each event is the
operation it fixes (a read, a challenge, a proof of work of given bits, a commitment of given
shape, an opening of a given commitment at the positions its challenges give). No challenge and no
later scalar changes the operation sequence. -/
theorem fits_leanVmVerifierProgram {hist : List Ev} {b : Bool}
    (h : (leanVmVerifierProgram bytecode pd).after hist = some (.ret b)) :
    ∃ a, decSizes bytecode (hist.take skSizes.length) = some a ∧
      Fits [] (leanVmVerifierProgram bytecode pd) hist (skSizes ++ skBodyFull a.1 a.2) :=
  fits_verifyExecution_ret computedBytecodeValue (skel_computedBytecodeValue) bytecode pd true h

/-- Two returning histories that announce the same sizes perform the same operations. -/
theorem same_sizes_same_skeleton {hist hist' : List Ev} {b b' : Bool}
    (h : (leanVmVerifierProgram bytecode pd).after hist = some (.ret b))
    (h' : (leanVmVerifierProgram bytecode pd).after hist' = some (.ret b'))
    (hsz : hist.take skSizes.length = hist'.take skSizes.length) :
    ∃ sk, Fits [] (leanVmVerifierProgram bytecode pd) hist sk ∧
      Fits [] (leanVmVerifierProgram bytecode pd) hist' sk := by
  obtain ⟨a, ha, hf⟩ := fits_leanVmVerifierProgram bytecode pd h
  obtain ⟨a', ha', hf'⟩ := fits_leanVmVerifierProgram bytecode pd h'
  rw [hsz] at ha
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact ⟨_, hf, hf'⟩

end Program

/-! ## L6: the first commitment's history is a return of `readAnnouncedSizes` -/

section L6

/-- A program that only reads, returns or fails: no commitment, opening, challenge or proof of
work anywhere in its tree. -/
def ReadsOnly {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, ReadsOnly (k x)
  | .sample _ => False
  | .grind _ _ => False
  | .commit .. => False
  | .query .. => False

theorem ReadsOnly.ret_ {α : Type} (a : α) : ReadsOnly (VerifierProgram.ret a) := trivial

theorem ReadsOnly.bind {α β : Type} (f : α → VerifierProgram β) (p : VerifierProgram α) :
    ReadsOnly p → (∀ a, ReadsOnly (f a)) → ReadsOnly (p.bind f) := by
  induction p with
  | ret a => intro _ hf; exact hf a
  | fail => intro _ _; trivial
  | read k ih => intro hp hf x; exact ih x (hp x) hf
  | sample k ih => intro hp; exact hp.elim
  | grind b k ih => intro hp; exact hp.elim
  | commit h w r k ih => intro hp; exact hp.elim
  | query i ps k ih => intro hp; exact hp.elim

/-- Nodes reached by a run of a reads-only program are reads-only. -/
theorem ReadsOnly.after {α : Type} (l : List Ev) :
    ∀ {p q : VerifierProgram α}, ReadsOnly p → p.after l = some q → ReadsOnly q := by
  induction l with
  | nil =>
    intro p q hp h
    simp only [VerifierProgram.after, Option.some.injEq] at h
    exact h ▸ hp
  | cons e es ih =>
    intro p q hp h
    cases p with
    | ret a => simp [VerifierProgram.after] at h
    | fail => simp [VerifierProgram.after] at h
    | read k =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih (hp _) h
    | sample k => exact hp.elim
    | grind b k => exact hp.elim
    | commit h w r k => exact hp.elim
    | query i ps k => exact hp.elim

/-- A run of a reads-only program has no commitment. -/
theorem ReadsOnly.commits_nil {α : Type} (l : List Ev) :
    ∀ {p q : VerifierProgram α}, ReadsOnly p → p.after l = some q → commits l = [] := by
  induction l with
  | nil => intro p q _ _; rfl
  | cons e es ih =>
    intro p q hp h
    cases p with
    | ret a => simp [VerifierProgram.after] at h
    | fail => simp [VerifierProgram.after] at h
    | read k =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      simpa [commits] using ih (hp _) h
    | sample k => exact hp.elim
    | grind b k => exact hp.elim
    | commit h w r k => exact hp.elim
    | query i ps k => exact hp.elim

theorem readsOnly_readScalars {n : ℕ} : ReadsOnly (VerifierProgram.readScalars n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [VerifierProgram.readScalars, VerifierProgram.readScalar, VerifierProgram.bind_eq]
    intro x
    exact ReadsOnly.bind (fun xs ↦ (pure (x :: xs) : VerifierProgram (List E))) _ ih
      fun _ ↦ ReadsOnly.ret_ _

theorem readsOnly_require {c : Prop} [Decidable c] : ReadsOnly (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

theorem readsOnly_liftOption {α : Type} (o : Option α) : ReadsOnly (Verifier.liftOption o) := by
  cases o <;> trivial

/-- **The announced sizes' phase passes only through reads.** `readAnnouncedSizes` reads eight
scalars, checks them, builds the layout, and returns: no commitment, opening, challenge or proof of
work. -/
theorem readsOnly_readAnnouncedSizes (bytecode : List K) : ReadsOnly (readAnnouncedSizes bytecode) := by
  unfold readAnnouncedSizes
  simp only [VerifierProgram.bind_eq]
  refine ReadsOnly.bind _ _ readsOnly_readScalars fun a ↦ ?_
  refine ReadsOnly.bind _ _ readsOnly_require fun _ ↦ ?_
  refine ReadsOnly.bind _ _ readsOnly_require fun _ ↦ ?_
  refine ReadsOnly.bind _ _ (readsOnly_liftOption _) fun _ ↦ ?_
  exact ReadsOnly.bind _ _ readsOnly_require fun _ ↦ ReadsOnly.ret_ _

/-- A history with no commitment has no commitment event. -/
theorem commits_eq_nil_of_mem : ∀ {l : List Ev}, commits l = [] →
    ∀ {ht w W}, Ev.commit ht w W ∈ l → False
  | [], _, _, _, _, hm => by simp at hm
  | e :: es, h, ht, w, W, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [commits] at h
    · refine commits_eq_nil_of_mem (l := es) ?_ hm
      cases e <;> simp_all [commits]

/-- The root's program, followed by anything, only reads events from a commitment, if it reads
any. -/
theorem commitStack_bind_after_cons {logN ρ lanes : ℕ} {f : Unit → VerifierProgram Bool}
    {e : Ev} {es : List Ev} {r : VerifierProgram Bool}
    (h : ((commitStack logN ρ lanes).bind f).after (e :: es) = some r) :
    ∃ ht w W, e = Ev.commit ht w W := by
  unfold commitStack at h
  simp only [VerifierProgram.bind_eq] at h
  rcases hl : Whir.ladder logN ρ with _ | _ | ⟨level, rest⟩
  all_goals
    simp only [hl, Verifier.liftOption, VerifierProgram.bind] at h
  · simp [VerifierProgram.after] at h
  · simp [VerifierProgram.after] at h
  · cases e with
    | commit ht w W => exact ⟨_, _, _, rfl⟩
    | read x => simp [VerifierProgram.readCommitment, VerifierProgram.after, VerifierProgram.bind] at h
    | sample x => simp [VerifierProgram.readCommitment, VerifierProgram.after, VerifierProgram.bind] at h
    | grind x => simp [VerifierProgram.readCommitment, VerifierProgram.after, VerifierProgram.bind] at h
    | query x => simp [VerifierProgram.readCommitment, VerifierProgram.after, VerifierProgram.bind] at h

variable (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput)

/-- **L6. A first commitment's history is a return of `readAnnouncedSizes`.** If `h ++ [commit W]`
is a run of the verifier and `h` has no commitment, then `readAnnouncedSizes` returns after `h`.
The verifier's tree starts with `readAnnouncedSizes` (a `bind`); a node of the bind is either one
of `readAnnouncedSizes` (never a commitment: `readsOnly_readAnnouncedSizes`), or a node of what
follows a return, and the first node after that return is the root's commitment, which
`h`'s events would have to contain. -/
theorem first_commit_decomp {h : List Ev} {ht w : ℕ} {W : Word}
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable
      (h ++ [Ev.commit ht w W]))
    (hfirst : commits h = []) :
    ∃ a, (readAnnouncedSizes (bytecodeWords prog)).after h = some (.ret a) := by
  obtain ⟨r, k, hafter, -, -⟩ := reachable_commit_inv' hr
  rw [leanVmVerifierProgram_eq, vePre] at hafter
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc] at hafter
  rcases VerifierProgram.after_bind_cases _ hafter with ⟨q, hq, hbind⟩ | ⟨a, l₁, l₂, rfl, h1, h2, h3⟩
  · -- inside `readAnnouncedSizes`
    have hnc := ReadsOnly.after _ (readsOnly_readAnnouncedSizes (bytecodeWords prog)) hq
    cases q with
    | ret a => exact ⟨a, hq⟩
    | fail => simp [VerifierProgram.bind] at hbind
    | read k' => simp [VerifierProgram.bind] at hbind
    | sample k' => simp [VerifierProgram.bind] at hbind
    | grind b k' => simp [VerifierProgram.bind] at hbind
    | commit a b c d => exact hnc.elim
    | query a b c => exact hnc.elim
  · -- after a return of `readAnnouncedSizes`: the first event is the root's commitment
    obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil h2
    obtain ⟨ht', w', W', rfl⟩ := commitStack_bind_after_cons h3
    exact (commits_eq_nil_of_mem (ht := ht') (w := w') (W := W') hfirst (by simp)).elim

/-- **L3 without the shape hypothesis.** Every run of the verifier that ends at its first
commitment has the certificate's doom: the history's events before the commitment are the
announced sizes' reads (`first_commit_decomp`), and the doom at the root is `RootDoom`
(`D_at_first_commit`). Neither acceptance, the decomposition of the history, nor the candidates
are hypotheses. -/
theorem D_at_first_commit' {h : List Ev} {ht w : ℕ} {W : Word}
    (hr : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).Reachable
      (h ++ [Ev.commit ht w W]))
    (hfirst : commits h = []) :
    (stmtCert O prog input).D (h ++ [Ev.commit ht w W]) := by
  obtain ⟨a, hl₁⟩ := first_commit_decomp prog input hr hfirst
  exact D_at_first_commit O prog input hl₁ hr

end L6

/-! ## L7: the sponge run along a history -/

section L7

/-- What the prover supplies that a history does not record: the nonce of the `i`-th event if it is
a proof of work, and the two halves of the root if it is a commitment (`Ev.commit` records the
word, not its root; `Ev.grind` records the bits, not the nonce). The sponge's queue lengths and
tags do not depend on these. -/
structure Supply where
  nonce : ℕ → E
  half : ℕ → E × E

/-- The sponge operations the verifier performs at an event, as `Compile.run` does: a scalar is
absorbed with `dsObserve`, a challenge is squeezed, a proof of work absorbs its nonce and permutes
(`absorbNonce`), a commitment absorbs its root's two halves, an opening touches no sponge. -/
def evOps (sup : Supply) (i : ℕ) : Ev → List SOp
  | .read x => [.absorb x dsObserve]
  | .sample _ => [.squeeze]
  | .grind _ => [.nonce (sup.nonce i)]
  | .commit .. => [.absorb (sup.half i).1 dsObserve, .absorb (sup.half i).2 dsObserve]
  | .query _ => []

theorem evOps_valid (sup : Supply) (i : ℕ) (e : Ev) : ∀ o ∈ evOps sup i e, o.Valid := by
  have h1 : 0 < dsObserve ∧ dsObserve < 2 ^ 64 := by unfold dsObserve; omega
  have h1' : dsObserve < 18446744073709551616 := by unfold dsObserve; omega
  have h4 : 0 < dsPowNonce ∧ dsPowNonce < 2 ^ 64 := by unfold dsPowNonce; omega
  cases e <;> simp [evOps, SOp.Valid, h1, h1']

/-- **The sponge run along a history**, from the event at position `i`: the operations of each
event in turn, on a permutation that logs its inputs. A Lean definition of the sponge's part of
`Compile.run` (the events it follows are the ones `Compile.run` produces, `run_read_sponge` and
its siblings below). -/
def runHist (F : KeccakState → KeccakState) (sup : Supply) :
    ℕ → List Ev → Sponge → StateM (List KeccakState) Sponge
  | _, [], sp => pure sp
  | i, e :: es, sp => do
    let sp' ← runOps F (evOps sup i e) sp
    runHist F sup (i + 1) es sp'

theorem runHist_append (F : KeccakState → KeccakState) (sup : Supply) :
    ∀ (h h' : List Ev) (i : ℕ) (sp : Sponge) (l : List KeccakState),
      (runHist F sup i (h ++ h') sp).run l =
        (runHist F sup (i + h.length) h' ((runHist F sup i h sp).run l).1).run
          ((runHist F sup i h sp).run l).2
  | [], h', i, sp, l => rfl
  | e :: es, h', i, sp, l => by
    have ih := runHist_append F sup es h' (i + 1) ((runOps F (evOps sup i e) sp).run l).1
      ((runOps F (evOps sup i e) sp).run l).2
    have : i + 1 + es.length = i + (e :: es).length := by simp; omega
    rw [this] at ih
    exact ih

theorem runHist_single (F : KeccakState → KeccakState) (sup : Supply) (i : ℕ) (e : Ev) (sp : Sponge)
    (l : List KeccakState) :
    (runHist F sup i [e] sp).run l = (runOps F (evOps sup i e) sp).run l := rfl

theorem absorb_ground (F : KeccakState → KeccakState) (sp : Sponge) (x : E) (t : Nat)
    (l : List KeccakState) : ((absorb (logPerm F) sp x t).run l).1.ground = sp.ground := by
  by_cases h : sp.pending.length = rateScalars
  · rw [absorb_full F sp x t l h]
  · rw [absorb_room F sp x t l h]

theorem squeeze_ground_none (F : KeccakState → KeccakState) (sp : Sponge) (l : List KeccakState) :
    ((squeeze (logPerm F) sp).run l).1.2.ground = none := by
  rcases hg : sp.ground with _ | c
  · unfold squeeze; simp only [hg]; exact hg
  · rw [squeeze_ground F sp c l hg]

theorem nonce_ground (F : KeccakState → KeccakState) (sp : Sponge) (n : E) (l : List KeccakState) :
    ∃ c, ((absorbNonce (logPerm F) sp n).run l).1.2.ground = some c := ⟨_, rfl⟩

theorem evOps_read_ground (F : KeccakState → KeccakState) (sup : Supply) (i : ℕ) (x : E)
    (sp : Sponge) (l : List KeccakState) :
    ((runOps F (evOps sup i (.read x)) sp).run l).1.ground = sp.ground :=
  absorb_ground F sp x dsObserve l

theorem evOps_commit_ground (F : KeccakState → KeccakState) (sup : Supply) (i : ℕ) (ht w : ℕ)
    (W : Word) (sp : Sponge) (l : List KeccakState) :
    ((runOps F (evOps sup i (.commit ht w W)) sp).run l).1.ground = sp.ground := by
  show ((absorb (logPerm F) ((absorb (logPerm F) sp (sup.half i).1 dsObserve).run l).1
      (sup.half i).2 dsObserve).run ((absorb (logPerm F) sp (sup.half i).1 dsObserve).run l).2).1.ground
    = sp.ground
  rw [absorb_ground, absorb_ground]

theorem evOps_sample_ground (F : KeccakState → KeccakState) (sup : Supply) (i : ℕ) (c : E)
    (sp : Sponge) (l : List KeccakState) :
    ((runOps F (evOps sup i (.sample c)) sp).run l).1.ground = none :=
  squeeze_ground_none F sp l

/-- The invariant of the run along a history, by induction on it: the queue stays valid, and a
challenge waits in the sponge only where the program's next node is a challenge (it is drawn by the
grind's own permutation, and the verifier's runs reject an absorb while it waits). -/
theorem runHist_inv (F : KeccakState → KeccakState) (sup : Supply) :
    ∀ (h : List Ev) (P : VerifierProgram Bool) (q : VerifierProgram Bool) (i : ℕ) (sp : Sponge)
      (l : List KeccakState), GrindThenSample P → ValidPending sp.pending →
      (sp.ground = none ∨ ∃ k, P = .sample k) → P.after h = some q →
      ValidPending ((runHist F sup i h sp).run l).1.pending ∧
        (((runHist F sup i h sp).run l).1.ground = none ∨ ∃ k, q = .sample k)
  | [], P, q, i, sp, l, _, hv, hg, hq => by
    simp only [VerifierProgram.after, Option.some.injEq] at hq
    subst hq
    exact ⟨hv, hg⟩
  | e :: es, P, q, i, sp, l, hG, hv, hg, hq => by
    have hrun : (runHist F sup i (e :: es) sp).run l =
        (runHist F sup (i + 1) es ((runOps F (evOps sup i e) sp).run l).1).run
          ((runOps F (evOps sup i e) sp).run l).2 := rfl
    obtain ⟨new, -, hv1, -⟩ := stream_from_blocks F (evOps sup i e) sp l (evOps_valid sup i e) hv
    have step : ∀ Q : VerifierProgram Bool, Q.after es = some q → GrindThenSample Q →
        (((runOps F (evOps sup i e) sp).run l).1.ground = none ∨ ∃ k, Q = .sample k) →
        ValidPending ((runHist F sup i (e :: es) sp).run l).1.pending ∧
          (((runHist F sup i (e :: es) sp).run l).1.ground = none ∨ ∃ k, q = .sample k) :=
      fun Q hQ hGQ hg1 ↦ by
        rw [hrun]
        exact runHist_inv F sup es Q q (i + 1) _ _ hGQ hv1 hg1 hQ
    cases P with
    | ret a => simp [VerifierProgram.after] at hq
    | fail => simp [VerifierProgram.after] at hq
    | read k =>
      have hg0 : sp.ground = none := hg.resolve_right (by rintro ⟨k', h'⟩; cases h')
      cases e with
      | read x =>
        simp only [VerifierProgram.after] at hq
        exact step (k x) hq (grindThenSample_after hG (l := [Ev.read x]) (by simp [VerifierProgram.after]))
          (.inl (by rw [evOps_read_ground, hg0]))
      | _ => simp [VerifierProgram.after] at hq
    | sample k =>
      cases e with
      | sample c =>
        simp only [VerifierProgram.after] at hq
        exact step (k c) hq (grindThenSample_after hG (l := [Ev.sample c]) (by simp [VerifierProgram.after]))
          (.inl (evOps_sample_ground F sup i c sp l))
      | _ => simp [VerifierProgram.after] at hq
    | grind b k =>
      cases e with
      | grind b' =>
        simp only [VerifierProgram.after] at hq
        split at hq
        · rename_i hb
          subst hb
          have hk : ∃ k', k = .sample k' := hG [] b k rfl
          exact step k hq (grindThenSample_after hG (l := [Ev.grind b]) (by simp [VerifierProgram.after]))
            (.inr hk)
        · simp at hq
      | _ => simp [VerifierProgram.after] at hq
    | commit ht w r k =>
      have hg0 : sp.ground = none := hg.resolve_right (by rintro ⟨k', h'⟩; cases h')
      cases e with
      | commit ht' w' W =>
        simp only [VerifierProgram.after] at hq
        split at hq
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          exact step k hq (grindThenSample_after hG (l := [Ev.commit ht w W]) (by simp [VerifierProgram.after]))
            (.inl (by rw [evOps_commit_ground, hg0]))
        · simp at hq
      | _ => simp [VerifierProgram.after] at hq
    | query i' ps k =>
      have hg0 : sp.ground = none := hg.resolve_right (by rintro ⟨k', h'⟩; cases h')
      cases e with
      | query rows =>
        simp only [VerifierProgram.after] at hq
        exact step (k rows) hq (grindThenSample_after hG (l := [Ev.query rows]) (by simp [VerifierProgram.after]))
          (.inl hg0)
      | _ => simp [VerifierProgram.after] at hq

/-- A permutation input with a nonzero tag lane: some slot's fourth lane is nonzero. -/
def TagLane (blk : KeccakState) : Prop := ∃ j, j < 4 ∧ Keccak.lane blk (4 * j + 3) ≠ 0

/-- **L7. Every group of the verifier starts at a block with a nonzero tag lane**, against the sponge
run the verifier performs. For every history `h ≠ []` on which `leanVmVerifierProgram` is
`Reachable` and `Boundary h`, from any seed state, any permutation `F`, and any supply of the
nonces and root halves the history does not record, `runHist` (the sponge's run along `h`, logging
the permutation's inputs) ends with a valid queue, and:

* if `h` ends in a scalar or a commitment, the queue is nonempty, no challenge waits, and the next
  permutation, the one the group's first squeeze runs, takes `duplexInput sp`, whose tag lane is
  nonzero;
* if `h` ends in a proof of work, the last block logged is the permutation of the nonce, whose
  output is the group's first challenge, and its tag lane is nonzero (the nonce's own, `4`). -/
theorem group_start_along (F : KeccakState → KeccakState) (sup : Supply) (σ : KeccakState)
    (bytecode : List K) (pd : Digest256) {h : List Ev}
    (hr : (leanVmVerifierProgram bytecode pd).Reachable h) (hb : Boundary h) (hne : h ≠ []) :
    ∃ sp l, (runHist F sup 0 h ⟨σ, [], none⟩).run [] = (sp, l) ∧ ValidPending sp.pending ∧
      ((((∃ h' x, h = h' ++ [Ev.read x]) ∨ ∃ h' ht w W, h = h' ++ [Ev.commit ht w W]) ∧
          sp.pending ≠ [] ∧ sp.ground = none ∧ TagLane (duplexInput sp) ∧
          ((squeeze (logPerm F) sp).run l).2 = l ++ [duplexInput sp]) ∨
        ((∃ h' b, h = h' ++ [Ev.grind b]) ∧ ∃ l' blk, l = l' ++ [blk] ∧ TagLane blk)) := by
  rcases boundary_cases hb with rfl | ⟨h', e, rfl, he⟩
  · exact (hne rfl).elim
  have hG := grindThenSample_leanVmProgram bytecode pd
  have hv0 : ValidPending ([] : List (E × Nat)) := ⟨by simp, by simp⟩
  have hA := runHist_append F sup h' [e] 0 ⟨σ, [], none⟩ []
  rcases hR : (runHist F sup 0 h' ⟨σ, [], none⟩).run [] with ⟨sp1, l1⟩
  rw [hR] at hA
  cases e with
  | read x =>
    obtain ⟨k, hk, -⟩ := reachable_read_inv hr
    obtain ⟨hv1, hg1⟩ := runHist_inv F sup h' _ _ 0 ⟨σ, [], none⟩ [] hG hv0 (.inl rfl) hk
    rw [hR] at hv1 hg1
    have hv1' : ValidPending sp1.pending := hv1
    have hg1' : sp1.ground = none :=
      (show sp1.ground = none ∨ ∃ k', VerifierProgram.read k = .sample k' from hg1).resolve_right
        (by rintro ⟨k', h'⟩; cases h')
    obtain ⟨hvs, hne', hnz⟩ := group_start_block F (PMove.read x) sp1 l1 hv1'
    have hgr : ((runOps F (evOps sup (0 + h'.length) (.read x)) sp1).run l1).1.ground = none := by
      rw [evOps_read_ground, hg1']
    refine ⟨_, _, hA, hvs, .inl ⟨.inl ⟨h', x, rfl⟩, hne', hgr, ?_, ?_⟩⟩
    · exact hnz
    · exact group_start_squeeze F _ _ hgr
  | commit ht w W =>
    obtain ⟨r, k, hk, -, -⟩ := reachable_commit_inv' hr
    obtain ⟨hv1, hg1⟩ := runHist_inv F sup h' _ _ 0 ⟨σ, [], none⟩ [] hG hv0 (.inl rfl) hk
    rw [hR] at hv1 hg1
    have hv1' : ValidPending sp1.pending := hv1
    have hg1' : sp1.ground = none :=
      (show sp1.ground = none ∨ ∃ k', VerifierProgram.commit ht w r k = .sample k' from hg1).resolve_right
        (by rintro ⟨k', h'⟩; cases h')
    obtain ⟨hvs, hne', hnz⟩ := group_start_block F (PMove.commit (sup.half (0 + h'.length)).1
      (sup.half (0 + h'.length)).2) sp1 l1 hv1'
    have hgr : ((runOps F (evOps sup (0 + h'.length) (.commit ht w W)) sp1).run l1).1.ground = none := by
      rw [evOps_commit_ground, hg1']
    refine ⟨_, _, hA, hvs, .inl ⟨.inr ⟨h', ht, w, W, rfl⟩, hne', hgr, ?_, ?_⟩⟩
    · exact hnz
    · exact group_start_squeeze F _ _ hgr
  | grind b =>
    obtain ⟨k, hk, -⟩ := reachable_grind_inv hr
    obtain ⟨hv1, -⟩ := runHist_inv F sup h' _ _ 0 ⟨σ, [], none⟩ [] hG hv0 (.inl rfl) hk
    rw [hR] at hv1
    have hv1' : ValidPending sp1.pending := hv1
    set n := sup.nonce (0 + h'.length) with hn
    have htag : 0 < dsPowNonce ∧ dsPowNonce < 2 ^ 64 := by unfold dsPowNonce; omega
    obtain ⟨-, -, hv2, -⟩ := absorb_spec F sp1 n dsPowNonce l1 htag hv1'
    have hne2 := absorb_pending_ne F sp1 n dsPowNonce l1
    obtain ⟨-, -, hvs, -⟩ := nonce_spec F sp1 n l1 hv1'
    refine ⟨_, _, hA, hvs, .inr ⟨⟨h', b, rfl⟩, ((absorb (logPerm F) sp1 n dsPowNonce).run l1).2,
      duplexInput ((absorb (logPerm F) sp1 n dsPowNonce).run l1).1, ?_, ?_⟩⟩
    · exact group_start_nonce F sp1 n l1
    · exact lastBlock_tag_nonzero _ hv2 hne2
  | sample c => exact he.elim
  | query rows => exact he.elim

/-! ### The operations of `evOps` are the ones `Compile.run` performs

One equation per clause of the compiled reading `Compile.run` (`Statement/Verifier/Transcript.lean`),
in any monad and for any permutation: at a node and an event, `run` updates the sponge by exactly
the operations `evOps` lists, then continues. -/

section RunClauses

variable {α : Type} {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

theorem run_read_sponge (k : E → VerifierProgram α) (s : VerifierProgramState) {x : E}
    {rest : Proof} (h : takeScalar s.proof = some (x, rest)) (hg : s.sponge.ground = none) :
    Compile.run π (.read k) s = (do
      let sponge ← absorb π s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      Compile.run π (k x) { s with sponge := sponge, proof := rest, read := read }) := by
  simp [Compile.run, h, hg]

theorem run_sample_sponge (k : E → VerifierProgram α) (s : VerifierProgramState) :
    Compile.run π (.sample k) s = (do
      let (c, sponge) ← squeeze π s.sponge
      Compile.run π (k c) { s with sponge := sponge }) := rfl

theorem run_grind_sponge (bits : ℕ) (k : VerifierProgram α) (s : VerifierProgramState) {n : E}
    {rest : Proof} (h : takeScalar s.proof = some (n, rest)) (hg : s.sponge.ground = none) :
    Compile.run π (.grind bits k) s = (do
      let (pow, sponge) ← absorbNonce π s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then Compile.run π k { s with sponge := sponge, proof := rest, read := read }
      else pure none) := by
  simp [Compile.run, h, hg]

theorem run_commit_sponge (ht w r : ℕ) (k : VerifierProgram α) (s : VerifierProgramState)
    {root : Digest256} {rest : Proof} (h : takeDigest s.proof = some (root, rest))
    (hg : s.sponge.ground = none) :
    Compile.run π (.commit ht w r k) s = (do
      let sponge ← absorb π s.sponge (KeccakHash.digestHalves root).1 dsObserve
      let sponge ← absorb π sponge (KeccakHash.digestHalves root).2 dsObserve
      let read := { s.read with
        scalars := s.read.scalars ++ [(KeccakHash.digestHalves root).1, (KeccakHash.digestHalves root).2] }
      let roots := s.roots ++ [(root, ht, w, r)]
      Compile.run π k { s with sponge := sponge, proof := rest, roots := roots, read := read }) := by
  simp [Compile.run, h, hg]

end RunClauses

end L7

/-! ## L8: a knowledge state function for the leanVM verifier -/

section L8

variable (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput)

/-- The verifier's program. -/
abbrev Pv : VerifierProgram Bool :=
  leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)

/-- A witness of the leanISA relation: the sizes and a stack on them (`extractStack`'s type). -/
abbrev Wit := Σ s : Sizes, Column (leanIsaμ prog s)

/-- **`(x, w) ∈ R`**: the stack satisfies the leanISA relation at its sizes. -/
def RelW (w : Wit prog) : Prop := M3Holds (leanIsaInstance prog w.1) input w.2

/-- A challenge event: a sample or an opening. -/
def IsChallenge : Ev → Prop
  | .sample _ => True
  | .query _ => True
  | _ => False

/-- **`Good W`**, on a history: the sizes it announced and the word `W` of its first commitment
have a candidate of `W` at level 0's threshold that satisfies the leanISA relation. -/
def Good (h : List Ev) : Prop :=
  ∃ s ρ W, announced prog h = some (s, ρ) ∧ firstWord h = some W ∧
    ∃ q ∈ Candidates (leanIsaμ prog s) ρ (O.thr₀ (leanIsaμ prog s) ρ) W,
      M3Holds (leanIsaInstance prog s) input q

open Classical in
/-- **The Lean extractor, on a history**: the candidate `extractStack` picks (a classical choice),
if the history's first commitment has one satisfying the relation. -/
noncomputable def extractHist (h : List Ev) : Option (Wit prog) :=
  match announced prog h, firstWord h with
  | some (s, ρ), some W =>
    if hq : ∃ q ∈ Candidates (leanIsaμ prog s) ρ (O.thr₀ (leanIsaμ prog s) ρ) W,
        M3Holds (leanIsaInstance prog s) input q then
      some ⟨s, hq.choose⟩
    else none
  | _, _ => none

/-- **`E`**: the extracted witness where there is one, and the given one otherwise. Before the
first commitment it is the identity (`extractHist` is `none` there); from it on it is the
extracted stack of the history's first commitment, the same along every extension. -/
noncomputable def E (h : List Ev) (w : Wit prog) : Wit prog := (extractHist O prog input h).getD w

open Classical in
/-- **`KState`**, on a history and a witness:

* before the first commitment, `(x, w) ∈ R`;
* from the first commitment to the first challenge, `(x, w) ∈ R ∧ Good W`;
* on a full history that has had a challenge, the verdict (`accept`);
* on a longer partial history, `Good W ∨ ¬ D h`. -/
noncomputable def KState (h : List Ev) (w : Wit prog) : Prop :=
  if commits h = [] then RelW prog input w
  else if ∀ e ∈ h, ¬ IsChallenge e then RelW prog input w ∧ Good O prog input h
  else if ∃ b, (Pv prog input).after h = some (.ret b) then
    (Pv prog input).after h = some (.ret true)
  else Good O prog input h ∨ ¬ (stmtCert O prog input).D h

/-! ### The first commitment, and what stays fixed after it -/

theorem announced_spec {h : List Ev} {p : Sizes × ℕ} (hann : announced prog h = some p) :
    ∃ l₁, l₁ <+: h ∧ (readAnnouncedSizes (bytecodeWords prog)).after l₁ =
      some (.ret (verifierLayout prog p.1, p.2)) := by
  unfold announced at hann
  split at hann
  · rename_i hex
    obtain rfl := Option.some.inj hann
    exact hex.choose_spec
  · simp at hann

theorem announced_append {h : List Ev} {p : Sizes × ℕ} (hann : announced prog h = some p)
    (t : List Ev) : announced prog (h ++ t) = some p := by
  obtain ⟨l₁, hpre, hl₁⟩ := announced_spec prog hann
  exact announced_eq prog (hpre.trans (List.prefix_append _ _)) hl₁ rfl

/-- The sizes of a history that has a commitment are those of any prefix of it that has one:
`readAnnouncedSizes` returns before the first commitment. -/
theorem announced_of_append {h t : List Ev} {p : Sizes × ℕ} (hc : commits h ≠ [])
    (hann : announced prog (h ++ t) = some p) : announced prog h = some p := by
  obtain ⟨l₁, hpre, hl₁⟩ := announced_spec prog hann
  have hl₁c : commits l₁ = [] := ReadsOnly.commits_nil l₁ (readsOnly_readAnnouncedSizes _) hl₁
  have hpre' : l₁ <+: h := by
    rcases le_total l₁.length h.length with hle | hle
    · exact List.prefix_of_prefix_length_le hpre (List.prefix_append h t) hle
    · obtain ⟨u, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append h t) hpre hle
      rw [Compile.commits_append] at hl₁c
      exact absurd (List.append_eq_nil_iff.1 hl₁c).1 hc
  exact announced_eq prog hpre' hl₁ rfl

theorem firstWord_append_ne {h : List Ev} (hc : commits h ≠ []) (t : List Ev) :
    firstWord (h ++ t) = firstWord h := by
  unfold firstWord
  rw [Compile.commits_append]
  rcases hcs : commits h with _ | ⟨c, cs⟩
  · exact absurd hcs hc
  · rfl

/-- **`Good` is fixed from the first commitment on.** -/
theorem good_append {h : List Ev} (hc : commits h ≠ []) (t : List Ev) :
    Good O prog input (h ++ t) ↔ Good O prog input h := by
  constructor
  · rintro ⟨s, ρ, W, hann, hfw, q, hq, hM⟩
    exact ⟨s, ρ, W, announced_of_append prog hc hann, by rwa [firstWord_append_ne hc] at hfw,
      q, hq, hM⟩
  · rintro ⟨s, ρ, W, hann, hfw, q, hq, hM⟩
    exact ⟨s, ρ, W, announced_append prog hann t, firstWord_append hfw t, q, hq, hM⟩

/-- **The extractor's witness satisfies the relation where `Good` holds.** -/
theorem relW_E_of_good {h : List Ev} (hg : Good O prog input h) (w : Wit prog) :
    RelW prog input (E O prog input h w) := by
  obtain ⟨s, ρ, W, hann, hfw, hq⟩ := hg
  simp only [E, extractHist, hann, hfw, hq, ↓reduceDIte, Option.getD_some]
  exact hq.choose_spec.2

/-! ### No challenge before the first commitment -/

theorem commitStack_bind_not_challenge (logN ρ lanes : ℕ) (f : Unit → VerifierProgram Bool) :
    ¬ ((∃ k, (commitStack logN ρ lanes).bind f = .sample k) ∨
      ∃ i ps k, (commitStack logN ρ lanes).bind f = .query i ps k) := by
  unfold commitStack
  simp only [VerifierProgram.bind_eq]
  rcases hl : Whir.ladder logN ρ with _ | _ | ⟨level, rest⟩ <;>
    simp [Verifier.liftOption, VerifierProgram.bind, VerifierProgram.readCommitment]

/-- **No group before the first commitment**: along a history with no commitment, the verifier's
next node is no challenge and no opening (it reads the sizes, then commits). -/
theorem node_at_C0 {h : List Ev} {p : VerifierProgram Bool}
    (hafter : (Pv prog input).after h = some p) (hc : commits h = []) :
    ¬ ((∃ k, p = .sample k) ∨ ∃ i ps k, p = .query i ps k) := by
  unfold Pv at hafter
  rw [leanVmVerifierProgram_eq, vePre] at hafter
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc] at hafter
  rcases VerifierProgram.after_bind_cases _ hafter with ⟨q, hq, rfl⟩ | ⟨a, l₁, l₂, rfl, h1, h2, h3⟩
  · have hro := ReadsOnly.after _ (readsOnly_readAnnouncedSizes (bytecodeWords prog)) hq
    cases q with
    | ret a => exact commitStack_bind_not_challenge a.1.stackLog a.2 a.1.stackLanes _
    | fail => rintro (⟨k, hk⟩ | ⟨i, ps, k, hk⟩) <;> simp [VerifierProgram.bind] at hk
    | read k' => rintro (⟨k, hk⟩ | ⟨i, ps, k, hk⟩) <;> simp [VerifierProgram.bind] at hk
    | sample k' => exact hro.elim
    | grind b k' => exact hro.elim
    | commit a b c d => exact hro.elim
    | query a b c => exact hro.elim
  · obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil h2
    obtain ⟨ht', w', W', rfl⟩ := commitStack_bind_after_cons h3
    simp [Compile.commits_append, commits] at hc

/-- Before the first commitment of a run, no challenge has been made. -/
theorem no_challenge_C0 {h : List Ev} (hr : (Pv prog input).Reachable h) (hc : commits h = []) :
    ∀ e ∈ h, ¬ IsChallenge e := by
  induction hr with
  | nil => simp
  | @read h k x hr' hk ih =>
    have hc' : commits h = [] := by simpa [Compile.commits_append, commits] using hc
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact ih hc' e he
    · simp at he; subst he; simp [IsChallenge]
  | @sample h k c hr' hk ih =>
    have hc' : commits h = [] := by simpa [Compile.commits_append, commits] using hc
    exact ((node_at_C0 prog input hk hc') (.inl ⟨k, rfl⟩)).elim
  | @grind h b k hr' hk ih =>
    have hc' : commits h = [] := by simpa [Compile.commits_append, commits] using hc
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact ih hc' e he
    · simp at he; subst he; simp [IsChallenge]
  | @commit h ht w r k word hr' hk hw ih =>
    simp [Compile.commits_append, commits] at hc
  | @query h i ps k rows hr' hk hans ih =>
    have hc' : commits h = [] := by simpa [Compile.commits_append, commits] using hc
    exact ((node_at_C0 prog input hk hc') (.inr ⟨i, ps, k, rfl⟩)).elim

/-- **Doom holds from the first commitment to the first challenge**: the doom at the first
commitment (`D_at_first_commit'`) is kept by the prover moves that follow it. -/
theorem doom_C1 {h : List Ev} (hr : (Pv prog input).Reachable h) (hc : commits h ≠ [])
    (hnc : ∀ e ∈ h, ¬ IsChallenge e) : (stmtCert O prog input).D h := by
  induction hr with
  | nil => exact absurd rfl hc
  | @read h k x hr' hk ih =>
    have hc' : commits h ≠ [] := by simpa [Compile.commits_append, commits] using hc
    exact (stmtCert O prog input).read x hr' hk
      (ih hc' fun e he ↦ hnc e (List.mem_append_left _ he))
  | @sample h k c hr' hk ih => exact ((hnc (Ev.sample c) (by simp)) trivial).elim
  | @grind h b k hr' hk ih =>
    have hc' : commits h ≠ [] := by simpa [Compile.commits_append, commits] using hc
    exact (stmtCert O prog input).grind hr' hk
      (ih hc' fun e he ↦ hnc e (List.mem_append_left _ he))
  | @commit h ht w r k word hr' hk hw ih =>
    by_cases hc0 : commits h = []
    · exact D_at_first_commit' O prog input (.commit word hr' hk hw) hc0
    · exact (stmtCert O prog input).commit word hr' hk hw
        (ih hc0 fun e he ↦ hnc e (List.mem_append_left _ he))
  | @query h i ps k rows hr' hk hans ih => exact ((hnc (Ev.query rows) (by simp)) trivial).elim

/-! ### (c) The verdict -/

/-- **An accepting history without a good candidate is not doomed**, on a history: `final`, then
`goodRun_cand`, the same two steps as `no_candidate_not_doomed_accept`, with `Good` read off the
history in place of the decomposition at the first commitment. -/
theorem accept_not_doomed_of_not_good {h : List Ev} (hr : (Pv prog input).Reachable h)
    (hacc : (Pv prog input).after h = some (.ret true)) (hng : ¬ Good O prog input h) :
    ¬ (stmtCert O prog input).D h := fun hD ↦ by
  obtain ⟨s, ρ, W, -, hann, hfw, q, hq, hM⟩ :=
    goodRun_cand O prog input hacc ((stmtCert O prog input).final hr hacc hD)
  exact hng ⟨s, ρ, W, hann, hfw, q, hq, hM⟩

/-- The same, from the decomposition at the first commitment, through
`no_candidate_not_doomed_accept` itself: no candidate of `W` satisfies the relation. -/
theorem accept_not_doomed_of_not_good' {l₁ t : List Ev} {a : Verifier.Layout × ℕ} {ht w : ℕ}
    {W : Word} {s : Sizes}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret a))
    (ha : a.1 = verifierLayout prog s)
    (hng : ¬ Good O prog input (l₁ ++ [Ev.commit ht w W] ++ t))
    (hr : (Pv prog input).Reachable (l₁ ++ [Ev.commit ht w W] ++ t))
    (hacc : (Pv prog input).after (l₁ ++ [Ev.commit ht w W] ++ t) = some (.ret true)) :
    ¬ (stmtCert O prog input).D (l₁ ++ [Ev.commit ht w W] ++ t) := by
  refine no_candidate_not_doomed_accept O prog input hl₁ ha (fun q hq hM ↦ hng ?_) hr hacc
  have hpre : l₁ <+: l₁ ++ [Ev.commit ht w W] ++ t := ⟨[Ev.commit ht w W] ++ t, by simp⟩
  have hfw0 : firstWord (l₁ ++ [Ev.commit ht w W]) = some W := by
    obtain ⟨s₀, -, hreads⟩ := good_of_readSizes (prog := prog) hl₁
    have hc : commits [Ev.commit ht w W] = [(ht, w, W)] := rfl
    unfold firstWord
    rw [commits_append, hreads, commits_map_read, hc]
    rfl
  exact ⟨s, a.2, W, announced_eq prog hpre hl₁ ha, firstWord_append hfw0 t, q, hq, hM⟩

/-! ### The escape probability, compared -/

open Classical in
/-- At a node where `esc` stops (a prover move, or an accepting return) it is the indicator of
leaving `D`. -/
def IsLeaf : VerifierProgram Bool → Prop
  | .read _ => True
  | .grind _ _ => True
  | .commit .. => True
  | .ret b => b = true
  | _ => False

open Classical in
theorem esc_leaf (D : List Ev → Prop) (h : List Ev) {p : VerifierProgram Bool} (hp : IsLeaf p) :
    esc D h p = if D h then 0 else 1 := by
  cases p with
  | ret b =>
    cases b
    · simp [IsLeaf] at hp
    · simp [esc]
  | fail => exact hp.elim
  | read k => simp [esc]
  | sample k => exact hp.elim
  | grind b k => simp [esc]
  | commit ht w r k => simp [esc]
  | query i ps k => exact hp.elim

/-- **A pointwise comparison of leaves compares the escapes.** If the leaves reached by the group's
challenges and openings leave `D'` whenever they leave `D`, the escape from `D'` is at most the
escape from `D`: the probability is a sum over the same runs. `Inv` holds along the group (it is
kept by every event). -/
theorem esc_mono {P : VerifierProgram Bool} (D D' Inv : List Ev → Prop)
    (hInv : ∀ h e, Inv h → Inv (h ++ [e]))
    (hleaf : ∀ h' p', Inv h' → P.Reachable h' → P.after h' = some p' → IsLeaf p' → D h' → D' h') :
    ∀ (p : VerifierProgram Bool) (h : List Ev), Inv h → P.Reachable h → P.after h = some p →
      esc D' h p ≤ esc D h p := by
  intro p
  induction p with
  | ret b =>
    intro h hI hr ha
    cases b
    · simp [esc]
    · rw [esc_leaf D' h (by simp [IsLeaf]), esc_leaf D h (by simp [IsLeaf])]
      have := hleaf h _ hI hr ha (by simp [IsLeaf])
      split_ifs <;> simp_all
  | fail => intro h _ _ _; simp [esc]
  | read k ih =>
    intro h hI hr ha
    rw [esc_leaf D' h (by simp [IsLeaf]), esc_leaf D h (by simp [IsLeaf])]
    have := hleaf h _ hI hr ha (by simp [IsLeaf])
    split_ifs <;> simp_all
  | grind b k ih =>
    intro h hI hr ha
    rw [esc_leaf D' h (by simp [IsLeaf]), esc_leaf D h (by simp [IsLeaf])]
    have := hleaf h _ hI hr ha (by simp [IsLeaf])
    split_ifs <;> simp_all
  | commit ht w r k ih =>
    intro h hI hr ha
    rw [esc_leaf D' h (by simp [IsLeaf]), esc_leaf D h (by simp [IsLeaf])]
    have := hleaf h _ hI hr ha (by simp [IsLeaf])
    split_ifs <;> simp_all
  | sample k ih =>
    intro h hI hr ha
    rw [esc_sample, esc_sample]
    gcongr with c _
    refine ih c _ (hInv _ _ hI) (.sample c hr ha) ?_
    rw [VerifierProgram.after_append_single _ ha]
    simp [VerifierProgram.after]
  | query i ps k ih =>
    intro h hI hr ha
    rw [esc_query, esc_query]
    rcases hans : answer h i ps with _ | rows
    · simp
    · simp only
      refine ih rows _ (hInv _ _ hI) (.query hr ha hans) ?_
      rw [VerifierProgram.after_append_single _ ha]
      simp [VerifierProgram.after]

/-- **The first step of a group** (a challenge or an opening) establishes `Inv`, and the comparison
holds from the group's start. -/
theorem esc_chal_mono {P : VerifierProgram Bool} (D D' Inv : List Ev → Prop)
    (hInv : ∀ h e, Inv h → Inv (h ++ [e]))
    (hleaf : ∀ h' p', Inv h' → P.Reachable h' → P.after h' = some p' → IsLeaf p' → D h' → D' h')
    {h : List Ev} {p : VerifierProgram Bool} (hr : P.Reachable h) (ha : P.after h = some p)
    (hq : (∃ k, p = .sample k) ∨ ∃ i ps k, p = .query i ps k)
    (hInv0 : ∀ e, IsChallenge e → Inv (h ++ [e])) : esc D' h p ≤ esc D h p := by
  rcases hq with ⟨k, rfl⟩ | ⟨i, ps, k, rfl⟩
  · rw [esc_sample, esc_sample]
    gcongr with c _
    refine esc_mono D D' Inv hInv hleaf (k c) _ (hInv0 _ trivial) (.sample c hr ha) ?_
    rw [VerifierProgram.after_append_single _ ha]
    simp [VerifierProgram.after]
  · rw [esc_query, esc_query]
    rcases hans : answer h i ps with _ | rows
    · simp
    · simp only
      refine esc_mono D D' Inv hInv hleaf (k rows) _ (hInv0 _ trivial) (.query hr ha hans) ?_
      rw [VerifierProgram.after_append_single _ ha]
      simp [VerifierProgram.after]

/-! ### The three clauses -/

/-- **(a) Prover moves keep `KState = 0`.** For every witness, a move the verifier expects that
keeps the run reachable. The step from the first commitment to the first challenge stays inside
`(x, w) ∈ R ∧ Good W`; afterwards `Good W ∨ ¬ D`, where doom is kept by the move
(`prover_move_keeps_doom`) and an accepting return from doom is a good run
(`accept_not_doomed_of_not_good`). -/
theorem kstate_prover_move {h : List Ev} {e : Ev} (hr : (Pv prog input).Reachable h)
    (hr' : (Pv prog input).Reachable (h ++ [e])) (he : IsProverMove e) (w : Wit prog)
    (h0 : ¬ KState O prog input h w) : ¬ KState O prog input (h ++ [e]) w := by
  have hnce : ¬ IsChallenge e := by cases e <;> simp_all [IsProverMove, IsChallenge]
  have hch : ∀ e' ∈ h ++ [e], IsChallenge e' → e' ∈ h := by
    intro e' he' hce
    rcases List.mem_append.1 he' with h1 | h1
    · exact h1
    · simp at h1; rw [h1] at hce; exact absurd hce hnce
  have hcm : commits (h ++ [e]) = commits h ++ commits [e] := Compile.commits_append _ _
  unfold KState at h0 ⊢
  by_cases hc : commits h = []
  · simp only [hc, ↓reduceIte] at h0
    have hnc := no_challenge_C0 prog input hr hc
    have hnc' : ∀ e' ∈ h ++ [e], ¬ IsChallenge e' := by
      intro e' he' hce
      exact hnc e' (hch e' he' hce) hce
    by_cases hc' : commits (h ++ [e]) = []
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc')]; exact h0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_left_of_eq_true _ _ (eq_true hnc')]
      exact fun hh ↦ h0 hh.1
  · simp only [hc, ↓reduceIte] at h0
    have hc' : commits (h ++ [e]) ≠ [] := by
      rw [hcm]; intro h1; exact hc (List.append_eq_nil_iff.1 h1).1
    simp only [show ¬ commits (h ++ [e]) = [] from hc', ↓reduceIte]
    have hgood := good_append O prog input hc [e]
    by_cases hnc : ∀ e' ∈ h, ¬ IsChallenge e'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnc)] at h0
      have hnc' : ∀ e' ∈ h ++ [e], ¬ IsChallenge e' := by
        intro e' he' hce
        exact hnc e' (hch e' he' hce) hce
      rw [ite_eq_left_of_eq_true _ _ (eq_true hnc')]
      exact fun hh ↦ h0 ⟨hh.1, hgood.1 hh.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnc)] at h0
      have hnc' : ¬ ∀ e' ∈ h ++ [e], ¬ IsChallenge e' := by
        intro hall
        apply hnc
        intro e' he1 hce
        exact hall e' (List.mem_append_left _ he1) hce
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnc')]
      -- the program is at a prover move at `h`, so it has not returned
      have hnf : ¬ ∃ b, (Pv prog input).after h = some (.ret b) := by
        rintro ⟨b, hb⟩
        cases e with
        | read x => obtain ⟨k, hk, -⟩ := reachable_read_inv hr'; rw [hb] at hk; cases hk
        | grind b' => obtain ⟨k, hk, -⟩ := reachable_grind_inv hr'; rw [hb] at hk; cases hk
        | commit ht w' W => obtain ⟨r, k, hk, -, -⟩ := reachable_commit_inv' hr'; rw [hb] at hk; cases hk
        | sample c => exact he.elim
        | query rows => exact he.elim
      simp only [hnf, ↓reduceIte] at h0
      have hng : ¬ Good O prog input h := fun hg ↦ h0 (.inl hg)
      have hD : (stmtCert O prog input).D h := by
        by_contra hnd; exact h0 (.inr hnd)
      have hD' := prover_move_keeps_doom (stmtCert O prog input) he hr' hD
      have hng' : ¬ Good O prog input (h ++ [e]) := fun hg ↦ hng (hgood.1 hg)
      by_cases hF : ∃ b, (Pv prog input).after (h ++ [e]) = some (.ret b)
      · simp only [hF, ↓reduceIte]
        intro hacc
        exact accept_not_doomed_of_not_good O prog input hr' hacc hng' hD'
      · simp only [hF, ↓reduceIte]
        exact fun hh ↦ hh.elim hng' (fun hnd ↦ hnd hD')

/-- **(b) A group moves `KState` from `0` to `1` with probability at most `ε h`.** At a reachable
boundary history `h` where the verifier draws a challenge or opens rows, from a witness `w` the
extractor `E` replaces (by the stack of the first commitment where it has one), the probability,
over the group's uniform challenges, of reaching the next prover move, or the verdict, with
`KState = 1`, given `KState = 0` at `h`, is at most the certificate's `ε h`: `esc` for the
indicator of `¬ KState` (a decreasing leaf test), compared with `esc` for the doom predicate
(`esc_chal_mono`), which `group_escape` bounds. -/
theorem kstate_group {h : List Ev} {p : VerifierProgram Bool}
    (hr : (Pv prog input).Reachable h) (hb : Boundary h) (hp : (Pv prog input).after h = some p)
    (hq : (∃ k, p = .sample k) ∨ ∃ i ps k, p = .query i ps k) (w : Wit prog)
    (h0 : ¬ KState O prog input h (E O prog input h w)) :
    esc (fun h' ↦ ¬ KState O prog input h' (E O prog input h w)) h p ≤
      (stmtCert O prog input).ε h := by
  have hc : commits h ≠ [] := fun hc ↦ node_at_C0 prog input hp hc hq
  have key : ¬ Good O prog input h ∧ (stmtCert O prog input).D h := by
    unfold KState at h0
    simp only [hc, ↓reduceIte] at h0
    by_cases hnc : ∀ e ∈ h, ¬ IsChallenge e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnc)] at h0
      exact ⟨fun hg ↦ h0 ⟨relW_E_of_good O prog input hg w, hg⟩, doom_C1 O prog input hr hc hnc⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnc)] at h0
      have hnf : ¬ ∃ b, (Pv prog input).after h = some (.ret b) := by
        rintro ⟨b, hb⟩
        rw [hp] at hb
        obtain rfl := Option.some.inj hb
        rcases hq with ⟨k, hk⟩ | ⟨i, ps, k, hk⟩ <;> cases hk
      simp only [hnf, ↓reduceIte] at h0
      exact ⟨fun hg ↦ h0 (.inl hg), by by_contra hnd; exact h0 (.inr hnd)⟩
  refine le_trans ?_ (group_escape (stmtCert O prog input) hr hb hp hq key.2)
  refine esc_chal_mono (stmtCert O prog input).D
    (fun h' ↦ ¬ KState O prog input h' (E O prog input h w))
    (fun h' ↦ ∃ t, h' = h ++ t ∧ ∃ e ∈ t, IsChallenge e) ?_ ?_ hr hp hq ?_
  · rintro h' e ⟨t, rfl, e', he', hce⟩
    exact ⟨t ++ [e], by simp, e', List.mem_append_left _ he', hce⟩
  · rintro h' p' ⟨t, rfl, e, het, hce⟩ hr' hp' - hD'
    have hc' : commits (h ++ t) ≠ [] := by
      rw [Compile.commits_append]; intro h1; exact hc (List.append_eq_nil_iff.1 h1).1
    have hng' : ¬ Good O prog input (h ++ t) := fun hg ↦ key.1 ((good_append O prog input hc t).1 hg)
    unfold KState
    simp only [hc', show ¬ ∀ e' ∈ h ++ t, ¬ IsChallenge e' from fun hn ↦ hn e (List.mem_append_right _ het) hce, ↓reduceIte]
    by_cases hF : ∃ b, (Pv prog input).after (h ++ t) = some (.ret b)
    · simp only [hF, ↓reduceIte]
      intro hacc
      exact accept_not_doomed_of_not_good O prog input hr' hacc hng' hD'
    · simp only [hF, ↓reduceIte]
      intro hK
      exact hK.elim hng' (fun hnd ↦ hnd hD')
  · intro e he
    exact ⟨[e], rfl, e, by simp, he⟩

/-- **(c) The last group's bad event is an escape.** A full history that accepts, whose first
commitment has no good candidate, is not doomed: the accepting return that would take `KState`
from `0` to `1` leaves `D`, which is the event the last group's `ε` already bounds
(`kstate_group` at a leaf `ret true`). -/
theorem kstate_accept_escape {h : List Ev} (hr : (Pv prog input).Reachable h)
    (hacc : (Pv prog input).after h = some (.ret true)) (hng : ¬ Good O prog input h) :
    ¬ (stmtCert O prog input).D h :=
  accept_not_doomed_of_not_good O prog input hr hacc hng

end L8

/-! ## L9: a group start's input is a prefix of every later group's input (draft §8.3, (prefix))

The draft's Model I analysis needs, for `j < i`, group `j`'s input `x̂_j` to be a function of group
`i`'s input `x̂_i`: the earlier challenge `T_j (x̂_j)` is then read off `x̂_i`. Here the input is the
stream of tagged scalars and nonces the sponge absorbed (`stream_from_blocks` recovers it from the
logged blocks, `stream_unique` makes it unique). Two facts give it:

* the stream of a prefix of a history is a prefix of the history's stream (`histStream_append`);
* the stream's length at the `n`-th event is fixed by the announced sizes, because each event's
  contribution is fixed by the operation of the skeleton those sizes fix
  (`fits_streamLen`, `stream_prefix_of_sizes`).

So `x̂_j = take L x̂_i`, with `L` a function of the first eight scalars of `x̂_i` and of `j`
(`group_stream_prefix`). It is stated for prefixes of returning histories, which is where the draft
uses it: the group whose bad event wins sits on a run on which the verifier returns. -/

section L9

/-- The scalars and nonces a history absorbs, in order: the stream `stream_from_blocks` recovers. -/
def histStream (sup : Supply) : ℕ → List Ev → List (LeanVM.Parameters.E × Nat)
  | _, [] => []
  | i, e :: es => (evOps sup i e).flatMap SOp.stream ++ histStream sup (i + 1) es

theorem histStream_append (sup : Supply) :
    ∀ (h h' : List Ev) (i : ℕ),
      histStream sup i (h ++ h') = histStream sup i h ++ histStream sup (i + h.length) h'
  | [], h', i => by simp [histStream]
  | e :: es, h', i => by
    have ih := histStream_append sup es h' (i + 1)
    have hl : i + 1 + es.length = i + (e :: es).length := by simp; omega
    rw [hl] at ih
    simp only [List.cons_append, histStream]
    rw [ih, List.append_assoc]

/-- How many scalars an event puts in the stream. -/
def evStreamLen : Ev → ℕ
  | .read _ => 1
  | .sample _ => 0
  | .grind _ => 1
  | .commit .. => 2
  | .query _ => 0

/-- How many scalars the event an operation fixes puts in the stream. -/
def opStreamLen : Op → ℕ
  | .read => 1
  | .sample => 0
  | .grind _ => 1
  | .commit .. => 2
  | .query .. => 0

theorem histStream_length (sup : Supply) :
    ∀ (h : List Ev) (i : ℕ), (histStream sup i h).length = (h.map evStreamLen).sum
  | [], i => by simp [histStream]
  | e :: es, i => by
    have ih := histStream_length sup es (i + 1)
    have he : ((evOps sup i e).flatMap SOp.stream).length = evStreamLen e := by
      cases e <;> simp [evOps, SOp.stream, evStreamLen]
    simp only [histStream, List.length_append, he, ih, List.map_cons, List.sum_cons]

/-- **A skeleton fixes every event's contribution to the stream.** -/
theorem fits_streamLen {α : Type} :
    ∀ {cs : List LeanVM.Parameters.E} {p : VerifierProgram α} {h : List Ev} {sk : List Op},
      Fits cs p h sk → h.map evStreamLen = sk.map opStreamLen
  | _, _, [], _, hf => by rw [Fits] at hf; subst hf; rfl
  | _, _, _ :: _, [], hf => by rw [Fits] at hf; exact hf.elim
  | cs, p, e :: h, op :: sk, hf => by
    rw [Fits] at hf
    obtain ⟨ho, p', hp, hf'⟩ := hf
    have ih := fits_streamLen hf'
    have key : evStreamLen e = opStreamLen op := by
      cases p <;> cases e <;> cases op <;>
        simp_all [opFits, VerifierProgram.after, evStreamLen, opStreamLen]
    simp only [List.map_cons, key, ih]

/-- **The stream's length at the `n`-th event is a function of the announced sizes.** Two
histories on which the verifier returns and that announce the same sizes absorb the same number of
scalars in their first `n` events, for every `n`. -/
theorem stream_prefix_of_sizes (bytecode : List K) (pd : Digest256) (sup sup' : Supply)
    {hist hist' : List Ev} {b b' : Bool}
    (h : (leanVmVerifierProgram bytecode pd).after hist = some (.ret b))
    (h' : (leanVmVerifierProgram bytecode pd).after hist' = some (.ret b'))
    (hsz : hist.take skSizes.length = hist'.take skSizes.length) (n : ℕ) :
    (histStream sup 0 (hist.take n)).length = (histStream sup' 0 (hist'.take n)).length := by
  obtain ⟨sk, hf, hf'⟩ := same_sizes_same_skeleton bytecode pd h h' hsz
  rw [histStream_length, histStream_length, List.map_take, List.map_take,
    fits_streamLen hf, fits_streamLen hf']

theorem histStream_take_eq (sup : Supply) (hist : List Ev) (n : ℕ) :
    histStream sup 0 (hist.take n) =
      (histStream sup 0 hist).take (histStream sup 0 (hist.take n)).length := by
  have := histStream_append sup (hist.take n) (hist.drop n) 0
  rw [List.take_append_drop] at this
  rw [this]
  simp

/-- **(prefix).** On a run on which the verifier returns, the stream at the `n`-th event is the
first `L` scalars of the whole stream, and `L` is the same on every returning run that announces
the same sizes. So group `j`'s input is a function of group `i`'s input, `j < i`: cut `L`, which
the skeleton of the first eight scalars fixes, from `x̂_i`. -/
theorem group_stream_prefix (bytecode : List K) (pd : Digest256) (sup sup' : Supply)
    {hist hist' : List Ev} {b b' : Bool}
    (h : (leanVmVerifierProgram bytecode pd).after hist = some (.ret b))
    (h' : (leanVmVerifierProgram bytecode pd).after hist' = some (.ret b'))
    (hsz : hist.take skSizes.length = hist'.take skSizes.length) (n : ℕ) :
    ∃ L : ℕ, histStream sup 0 (hist.take n) = (histStream sup 0 hist).take L ∧
      histStream sup' 0 (hist'.take n) = (histStream sup' 0 hist').take L :=
  ⟨_, histStream_take_eq sup hist n, by
    rw [stream_prefix_of_sizes bytecode pd sup sup' h h' hsz n]
    exact histStream_take_eq sup' hist' n⟩

/-- **Target, not proved: (prefix) for histories no returning history is known to extend.** Two
reachable histories that announce the same sizes absorb the same number of scalars in their first
`n` events. `stream_prefix_of_sizes` proves it where both return; the draft's section 8.3 needs
only that case, since the winning group sits on a returning run. -/
def PrefixPartialTarget (bytecode : List K) (pd : Digest256) : Prop :=
  ∀ (sup sup' : Supply) (h₂ h₂' : List Ev),
    (leanVmVerifierProgram bytecode pd).Reachable h₂ →
    (leanVmVerifierProgram bytecode pd).Reachable h₂' →
    skSizes.length ≤ h₂.length → skSizes.length ≤ h₂'.length →
    h₂.take skSizes.length = h₂'.take skSizes.length → ∀ n, n ≤ h₂.length → n ≤ h₂'.length →
      (histStream sup 0 (h₂.take n)).length = (histStream sup' 0 (h₂'.take n)).length

end L9

end

end LeanVM.Protocol.PQBridge
