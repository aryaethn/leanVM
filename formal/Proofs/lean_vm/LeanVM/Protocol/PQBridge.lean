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
-/

namespace LeanVM.Protocol.PQBridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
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
    rw [commits_append_hist, hreads, commits_map_read, hc]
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
  | a :: b :: _ :: d :: rest =>
    if d = 0 then [] else (E.ofLimbs (K.ofLane a) (K.ofLane b), d.toNat) :: decodeLanes rest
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
    E.ofLimbs (K.ofLane (x.limb 0).lane) (K.ofLane (x.limb 1).lane) = x := by
  rcases x with ⟨⟨a⟩, ⟨b⟩⟩
  simp [E.limb]

theorem ofLimbs_limb' (x : E) : E.ofLimbs (x.limb 0) (x.limb 1) = x := by
  rcases x with ⟨a, b⟩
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

end

end LeanVM.Protocol.PQBridge
