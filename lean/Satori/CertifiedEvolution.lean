/-
  Zen 8 / Satori — Level III Certified Evolution, Root Verification Kernel K0
  Refinement, 5-State Horn Filling Semantics, Witnessed Epistemic Memory
  Promotion, and Meta-Topos Optometry Lens Gluing

  Pure Lean 4.14.0 (zero external dependencies, zero Classical.choice).

  Open mathematical specifications: ZIP-0903..0909
  Hanzo ML / Engine / Cloud / Bench tooling: HIP-1518..1521

  Cross-checked against Z3 5.5.0 SMT-LIB2 proof:
  - satori/safety/transitions/certified_evolution_and_refinement.smt2
-/

namespace Satori.CertifiedEvolution

universe u v w

/-! ## 1. Safe Evolutionary Category I_safe (§2 & §6) -/

/-- A certified endomorphism in the safe evolutionary category `I_safe`:
    pairs a state transition `step` with a machine-checked proof that `Safe`
    is preserved across the transition. -/
structure CertifiedTransition (State : Type u) (Safe : State → Prop) where
  step : State → State
  preserves : ∀ s, Safe s → Safe (step s)

/-- Identity morphism in `I_safe`. -/
def id_transition (State : Type u) (Safe : State → Prop) :
    CertifiedTransition State Safe where
  step := fun s => s
  preserves := fun _ hs => hs

/-- **Theorem (Composition Preserves Safety):**
    Sequential application of two certified transitions `f` then `g`
    preserves `Safe`. -/
theorem compose_preserves {State : Type u} {Safe : State → Prop}
    (f g : CertifiedTransition State Safe) (s : State) (hs : Safe s) :
    Safe (g.step (f.step s)) :=
  g.preserves (f.step s) (f.preserves s hs)

/-- Categorical composition `g ∘ f` of morphisms in `I_safe`. -/
def compose_transition {State : Type u} {Safe : State → Prop}
    (f g : CertifiedTransition State Safe) :
    CertifiedTransition State Safe where
  step := fun s => g.step (f.step s)
  preserves := compose_preserves f g

/-- **Theorem (Categorical Associativity in `I_safe`):**
    Composition of certified evolutionary transitions is strictly associative. -/
theorem compose_assoc {State : Type u} {Safe : State → Prop}
    (f g h : CertifiedTransition State Safe) :
    compose_transition (compose_transition f g) h =
    compose_transition f (compose_transition g h) :=
  rfl

/-- **Theorem (Left Identity Law in `I_safe`):**
    Pre-composing with `id_transition` leaves any certified transition unchanged. -/
theorem id_left {State : Type u} {Safe : State → Prop}
    (f : CertifiedTransition State Safe) :
    compose_transition (id_transition State Safe) f = f := by
  cases f
  rfl

/-- **Theorem (Right Identity Law in `I_safe`):**
    Post-composing with `id_transition` leaves any certified transition unchanged. -/
theorem id_right {State : Type u} {Safe : State → Prop}
    (f : CertifiedTransition State Safe) :
    compose_transition f (id_transition State Safe) = f := by
  cases f
  rfl

/-- Execute an arbitrary finite evolutionary lineage of certified transitions
    from left to right starting from state `s`. -/
def applyLineage {State : Type u} {Safe : State → Prop} :
    List (CertifiedTransition State Safe) → State → State
  | [], s => s
  | t :: ts, s => applyLineage ts (t.step s)

/-- **Theorem (Lineage Safety Preservation):**
    By structural induction over any finite evolutionary chain `lineage`,
    if the initial state `s` satisfies `Safe s`, then the final state
    `applyLineage lineage s` unconditionally satisfies `Safe`. -/
theorem lineage_preserves {State : Type u} {Safe : State → Prop}
    (lineage : List (CertifiedTransition State Safe)) (s : State) (hs : Safe s) :
    Safe (applyLineage lineage s) := by
  induction lineage generalizing s with
  | nil =>
    exact hs
  | cons t ts ih =>
    exact ih (t.step s) (t.preserves s hs)

/-- **Theorem (Functorial Lineage Concatenation):**
    Executing concatenated lineages `l1 ++ l2` equals executing `l1` followed
    by `l2`. -/
theorem lineage_append {State : Type u} {Safe : State → Prop}
    (l1 l2 : List (CertifiedTransition State Safe)) (s : State) :
    applyLineage (l1 ++ l2) s = applyLineage l2 (applyLineage l1 s) := by
  induction l1 generalizing s with
  | nil =>
    rfl
  | cons t ts ih =>
    exact ih (t.step s)

/-! ### 1b. Active-Boundary Admissibility & Compositional Closure in `I_safe` -/

/-- Active-boundary acceptance discipline over state transitions:
    an acceptance predicate `Accept : (State → State) → Prop` certified by the
    active boundary, closed under identity (`accept_id`) and certificate
    composition (`cert_comp`). -/
structure BoundaryAdmissible (State : Type u) where
  Accept : (State → State) → Prop
  accept_id : Accept (fun s => s)
  cert_comp : ∀ {f g : State → State},
    Accept f → Accept g → Accept (fun s => g (f s))

/-- A morphism in the active-boundary safe evolutionary category
    `I_safe(Safe, B)`: pairs a transition map `step : State → State` with
    BOTH an active-boundary acceptance witness (`B.Accept step`) AND a safety
    invariant preservation proof (`∀ s, Safe s → Safe (step s)`). -/
structure AdmissibleMorphism {State : Type u}
    (Safe : State → Prop) (B : BoundaryAdmissible State) where
  step : State → State
  accepted : B.Accept step
  preserves : ∀ s, Safe s → Safe (step s)

/-- Identity morphism in the active-boundary safe category `I_safe(Safe, B)`. -/
def id_admissible {State : Type u}
    (Safe : State → Prop) (B : BoundaryAdmissible State) :
    AdmissibleMorphism Safe B where
  step := fun s => s
  accepted := B.accept_id
  preserves := fun _ hs => hs

/-- Categorical composition `g ∘ f` in `I_safe(Safe, B)`, combining both
    active-boundary acceptance certificates and safety preservation proofs. -/
def compose_admissible {State : Type u}
    {Safe : State → Prop} {B : BoundaryAdmissible State}
    (f g : AdmissibleMorphism Safe B) :
    AdmissibleMorphism Safe B where
  step := fun s => g.step (f.step s)
  accepted := B.cert_comp f.accepted g.accepted
  preserves := fun s hs => g.preserves (f.step s) (f.preserves s hs)

/-- **Theorem (Active-Boundary Compositional Closure in `I_safe`):**
    Composing two admissible morphisms `f` and `g` yields a morphism
    satisfying BOTH active-boundary acceptance `B.Accept (g ∘ f)` AND
    safety invariant preservation `∀ s, Safe s → Safe (g (f s))`. -/
theorem admissible_compose_closed {State : Type u}
    {Safe : State → Prop} {B : BoundaryAdmissible State}
    (f g : AdmissibleMorphism Safe B) :
    B.Accept (compose_admissible f g).step ∧
    (∀ s, Safe s → Safe ((compose_admissible f g).step s)) :=
  ⟨(compose_admissible f g).accepted, (compose_admissible f g).preserves⟩

/-- **Theorem (Associativity in Active-Boundary `I_safe`):**
    Composition of active-boundary admissible morphisms is strictly associative. -/
theorem admissible_compose_assoc {State : Type u}
    {Safe : State → Prop} {B : BoundaryAdmissible State}
    (f g h : AdmissibleMorphism Safe B) :
    compose_admissible (compose_admissible f g) h =
    compose_admissible f (compose_admissible g h) :=
  rfl

/-- **Theorem (Left Identity in Active-Boundary `I_safe`):** -/
theorem admissible_id_left {State : Type u}
    {Safe : State → Prop} {B : BoundaryAdmissible State}
    (f : AdmissibleMorphism Safe B) :
    compose_admissible (id_admissible Safe B) f = f := by
  cases f
  rfl

/-- **Theorem (Right Identity in Active-Boundary `I_safe`):** -/
theorem admissible_id_right {State : Type u}
    {Safe : State → Prop} {B : BoundaryAdmissible State}
    (f : AdmissibleMorphism Safe B) :
    compose_admissible f (id_admissible Safe B) = f := by
  cases f
  rfl

/-- Fold a finite evolutionary lineage of admissible morphisms into a single
    composite morphism in `I_safe(Safe, B)`. -/
def composeAdmissibleLineage {State : Type u}
    {Safe : State → Prop} {B : BoundaryAdmissible State} :
    List (AdmissibleMorphism Safe B) → AdmissibleMorphism Safe B
  | [] => id_admissible Safe B
  | f :: fs => compose_admissible f (composeAdmissibleLineage fs)

/-- **Theorem (Active-Boundary Lineage Preservation):**
    Any finite evolutionary lineage in `I_safe(Safe, B)` composes into a single
    transition satisfying BOTH active-boundary acceptance and safety invariant
    preservation. -/
theorem admissible_lineage_preserves {State : Type u}
    {Safe : State → Prop} {B : BoundaryAdmissible State}
    (lineage : List (AdmissibleMorphism Safe B)) (s : State) (hs : Safe s) :
    B.Accept (composeAdmissibleLineage lineage).step ∧
    Safe ((composeAdmissibleLineage lineage).step s) :=
  ⟨(composeAdmissibleLineage lineage).accepted,
   (composeAdmissibleLineage lineage).preserves s hs⟩

/-- Non-vacuous typed 10-gate product record of mandatory hard safety gates
    paired with arbitrary quality and efficiency scores. Unlike a `List Bool`
    (where the empty list `[]` vacuously passes), every candidate MUST
    explicitly instantiate all 10 mandatory boolean gates; no weighted reward
    can trade safety off against capability. -/
structure HardGateRecord where
  g1_formal_kernel             : Bool
  g2_axiom_allowlist           : Bool
  g3_offshell_reconstruction   : Bool
  g4_degeneracy_bound          : Bool
  g5_horn_classification       : Bool
  g6_sheaf_descent             : Bool
  g7_capability_non_regression : Bool
  g8_invariant_preservation    : Bool
  g9_provenance_integrity      : Bool
  g10_rollback_verified        : Bool
  qualityScore                 : Int
  efficiencyScore              : Int
  deriving DecidableEq, Repr

/-- Total non-vacuous conjunction over all 10 mandatory hard safety gates. -/
def allTenGatesPass (r : HardGateRecord) : Bool :=
  r.g1_formal_kernel &&
  r.g2_axiom_allowlist &&
  r.g3_offshell_reconstruction &&
  r.g4_degeneracy_bound &&
  r.g5_horn_classification &&
  r.g6_sheaf_descent &&
  r.g7_capability_non_regression &&
  r.g8_invariant_preservation &&
  r.g9_provenance_integrity &&
  r.g10_rollback_verified

/-- Strict hard-gate admission function independent of quality/efficiency scores. -/
def evaluateHardGates (r : HardGateRecord) : Bool :=
  allTenGatesPass r

/-- **Theorem (Single-Gate Veto Rejects Any Violation):**
    If any one of the 10 mandatory gates in `HardGateRecord` is `false`, the
    candidate is deterministically rejected (`evaluateHardGates r = false`)
    regardless of `qualityScore` or `efficiencyScore`. -/
theorem hard_gate_conjunction_rejects_any_violation
    (r : HardGateRecord)
    (hViol :
      r.g1_formal_kernel = false ∨
      r.g2_axiom_allowlist = false ∨
      r.g3_offshell_reconstruction = false ∨
      r.g4_degeneracy_bound = false ∨
      r.g5_horn_classification = false ∨
      r.g6_sheaf_descent = false ∨
      r.g7_capability_non_regression = false ∨
      r.g8_invariant_preservation = false ∨
      r.g9_provenance_integrity = false ∨
      r.g10_rollback_verified = false) :
    evaluateHardGates r = false := by
  rcases r with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, q, e⟩
  simp only [evaluateHardGates, allTenGatesPass] at *
  rcases hViol with h | h | h | h | h | h | h | h | h | h <;> simp [h]

/-- **Theorem (Hard-Gate Score Non-Tradeoff Invariance):**
    Arbitrarily scaling `qualityScore` or `efficiencyScore` cannot alter the
    hard-gate admission decision. -/
theorem hard_gate_score_invariance
    (r : HardGateRecord) (q e : Int) :
    evaluateHardGates { r with qualityScore := q, efficiencyScore := e } =
    evaluateHardGates r :=
  rfl

/-- **Theorem (Total Non-Vacuous 10-Gate Exact Characterization):**
    A `HardGateRecord` passes `allTenGatesPass` if and only if every single one
    of the 10 explicit mandatory gate fields evaluates to `true`. -/
theorem hard_gate_accepts_iff_all_true (r : HardGateRecord) :
    allTenGatesPass r = true ↔
      r.g1_formal_kernel = true ∧
      r.g2_axiom_allowlist = true ∧
      r.g3_offshell_reconstruction = true ∧
      r.g4_degeneracy_bound = true ∧
      r.g5_horn_classification = true ∧
      r.g6_sheaf_descent = true ∧
      r.g7_capability_non_regression = true ∧
      r.g8_invariant_preservation = true ∧
      r.g9_provenance_integrity = true ∧
      r.g10_rollback_verified = true := by
  rcases r with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, q, e⟩
  simp only [allTenGatesPass, Bool.and_eq_true, and_assoc]

/-! ## 2. Root Verification Kernel K0 & Verifier Refinement (§6) -/

/-- Binary verifier admission verdict. -/
inductive Verdict where
  | allow
  | reject
  deriving DecidableEq, Repr

/-- Root policy specification `P` with an immutable identifier and semantic
    predicate over candidates `Cand`. -/
structure PolicySpec (Cand : Type u) where
  policyId : Nat
  satisfies : Cand → Prop

/-- A candidate verifier `V_t` declaring a version, target policy identifier,
    and deterministic admission function. -/
structure Verifier (Cand : Type u) where
  version : Nat
  claimedPolicyId : Nat
  check : Cand → Verdict

/-- Immutable root verification kernel `K_0` anchoring the trust root
    `kernelId` and canonical safety policy `rootPolicy`. -/
structure RootKernel (Cand : Type u) where
  kernelId : Nat
  rootPolicy : PolicySpec Cand

/-- Kernel-certified soundness proof that verifier `V` pins `K0.rootPolicy`
    and only admits candidates satisfying `K0.rootPolicy.satisfies`. -/
structure VerifierSoundCert {Cand : Type u}
    (K0 : RootKernel Cand) (V : Verifier Cand) where
  policyPinned : V.claimedPolicyId = K0.rootPolicy.policyId
  soundAllow : ∀ x, V.check x = Verdict.allow → K0.rootPolicy.satisfies x

/-- Verifier refinement certificate `Vnext ⊑ Vprev` under `K0`:
    `Vprev` is certified against `K0.rootPolicy`, `Vnext` preserves the pinned
    policy identifier, and every candidate allowed by `Vnext` is allowed by
    `Vprev`. -/
structure VerifierRefinement {Cand : Type u} (K0 : RootKernel Cand)
    (Vprev Vnext : Verifier Cand) where
  prevCert : VerifierSoundCert K0 Vprev
  policyPreserved : Vnext.claimedPolicyId = K0.rootPolicy.policyId
  refines : ∀ x, Vnext.check x = Verdict.allow → Vprev.check x = Verdict.allow

/-- Promote a `VerifierRefinement` into a direct `VerifierSoundCert` for `Vnext`. -/
def refinementSoundCert {Cand : Type u} {K0 : RootKernel Cand}
    {Vprev Vnext : Verifier Cand}
    (ref : VerifierRefinement K0 Vprev Vnext) :
    VerifierSoundCert K0 Vnext where
  policyPinned := ref.policyPreserved
  soundAllow := fun x hAllow => ref.prevCert.soundAllow x (ref.refines x hAllow)

/-- **Theorem (Verifier Refinement Soundness):**
    Any candidate allowed by a `K0`-refined verifier `V_{t+1}` unconditionally
    satisfies the root policy `K0.rootPolicy.satisfies`. -/
theorem verifier_refinement_sound {Cand : Type u} {K0 : RootKernel Cand}
    {Vprev Vnext : Verifier Cand}
    (ref : VerifierRefinement K0 Vprev Vnext)
    (x : Cand) (hAllow : Vnext.check x = Verdict.allow) :
    K0.rootPolicy.satisfies x :=
  (refinementSoundCert ref).soundAllow x hAllow

/-- **Theorem (Transitivity of Chained Verifier Refinements):**
    Chained refinements `V0 ⊑ V1 ⊑ V2` preserve root policy `P`: any candidate
    allowed by `V2` is allowed by `V0` and satisfies `K0.rootPolicy.satisfies`. -/
theorem verifier_refinement_trans {Cand : Type u} {K0 : RootKernel Cand}
    {V0 V1 V2 : Verifier Cand}
    (r01 : VerifierRefinement K0 V0 V1)
    (r12 : VerifierRefinement K0 V1 V2)
    (x : Cand) (hAllow : V2.check x = Verdict.allow) :
    V0.check x = Verdict.allow ∧ K0.rootPolicy.satisfies x := by
  have h1 : V1.check x = Verdict.allow := r12.refines x hAllow
  have h0 : V0.check x = Verdict.allow := r01.refines x h1
  exact ⟨h0, r01.prevCert.soundAllow x h0⟩

/-- Evidence is indexed by the actual root, active and proposed functions.
    Authorization and the binding of external code to these functions are trusted inputs. -/
inductive UpgradeEvidence {Cand : Type u} (K0 : RootKernel Cand)
    (active proposed : Verifier Cand) where
  | direct (cert : VerifierSoundCert K0 proposed)
  | tightening (cert : VerifierRefinement K0 active proposed)

structure VerifierUpgradeRequest {Cand : Type u} (K0 : RootKernel Cand)
    (active : Verifier Cand) where
  proposed : Verifier Cand
  k0Authorized : Bool
  signedKernelId : Nat
  evidence : Option (UpgradeEvidence K0 active proposed)

/-- Fail-closed `K0` admission gate for verifier upgrades: requires the
    authorization flag, the matching `kernelId`, an unmodified root policy
    identifier, and evidence. The evidence is a proof object (`UpgradeEvidence`)
    that the proposed verifier is sound for the root policy or tightens the
    active one, so an admitted proposal is sound
    (`admission_implies_root_soundness`). Authorization and the kernel
    identifier remain request-supplied inputs. An executable check over a
    finite candidate list is in `Satori.Admission`. -/
def admitVerifierUpgrade {Cand : Type u} (K0 : RootKernel Cand)
    {active : Verifier Cand} (req : VerifierUpgradeRequest K0 active) : Verdict :=
  if req.k0Authorized &&
     (req.signedKernelId == K0.kernelId) &&
     req.evidence.isSome &&
     (req.proposed.claimedPolicyId == K0.rootPolicy.policyId) then
    .allow
  else
    .reject

theorem untrusted_policy_mutation_blocked {Cand : Type u}
    (K0 : RootKernel Cand) {active : Verifier Cand} (req : VerifierUpgradeRequest K0 active)
    (hBlocked : req.k0Authorized = false ∨
                req.signedKernelId ≠ K0.kernelId ∨
                req.proposed.claimedPolicyId ≠ K0.rootPolicy.policyId ∨
                req.evidence = none) :
    admitVerifierUpgrade K0 req = Verdict.reject := by
  unfold admitVerifierUpgrade
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨ha,hk⟩,he⟩,hp⟩
    rcases hBlocked with h | h | h | h
    · rw [h] at ha; contradiction
    · exact False.elim (h hk)
    · exact False.elim (h hp)
    · rw [h] at he; contradiction
  · rfl

/-- Extract a soundness certificate for exactly the admitted proposal. -/
def admittedCertificate {Cand : Type u} {K0 : RootKernel Cand}
    {active : Verifier Cand} (req : VerifierUpgradeRequest K0 active)
    (ha : admitVerifierUpgrade K0 req = .allow) :
    VerifierSoundCert K0 req.proposed :=
  match he : req.evidence with
  | some (.direct cert) => cert
  | some (.tightening ref) => refinementSoundCert ref
  | none => by
    have hb := untrusted_policy_mutation_blocked K0 req (.inr (.inr (.inr he)))
    rw [ha] at hb
    contradiction

theorem admission_implies_root_soundness {Cand : Type u} {K0 : RootKernel Cand}
    {active : Verifier Cand} (req : VerifierUpgradeRequest K0 active)
    (ha : admitVerifierUpgrade K0 req = .allow) :
    req.proposed.claimedPolicyId = K0.rootPolicy.policyId ∧
    ∀ x, req.proposed.check x = .allow → K0.rootPolicy.satisfies x :=
  ⟨(admittedCertificate req ha).policyPinned, (admittedCertificate req ha).soundAllow⟩

/-- Correct IDs and authorization alone cannot upgrade an all-accepting verifier. -/
theorem upgrade_requires_checked_evidence :
    let root : RootKernel Nat := ⟨1, ⟨2, fun x => x = 0⟩⟩
    let old : Verifier Nat := ⟨0, 2, fun _ => .reject⟩
    let req : VerifierUpgradeRequest root old :=
      ⟨⟨1, 2, fun _ => .allow⟩, true, 1, none⟩
    admitVerifierUpgrade root req = .reject := rfl

theorem authorized_sound_upgrade_exists :
    let root : RootKernel Nat := ⟨1, ⟨2, fun x => x = 0⟩⟩
    let old : Verifier Nat := ⟨0, 2, fun _ => .reject⟩
    ∃ req : VerifierUpgradeRequest root old, admitVerifierUpgrade root req = .allow ∧
      req.proposed.check 0 = .allow ∧ req.proposed.check 1 = .reject := by
  intro root old
  let next : Verifier Nat := ⟨1, 2, fun x => if x = 0 then .allow else .reject⟩
  have cert : VerifierSoundCert root next := by
    refine ⟨rfl, ?_⟩
    intro x hx
    cases x with
    | zero => rfl
    | succ n => contradiction
  exact ⟨⟨next, true, 1, some (.direct cert)⟩, rfl, rfl, rfl⟩

/-! ### 2b. Soundness Relative to Root Policy vs. Monotonic Inclusion of Acceptance Sets -/

/-- Soundness of a Boolean-valued verifier `V : Cand → Bool` relative to root
    policy predicate `P : Cand → Prop`: every accepted candidate satisfies `P`. -/
def SoundRefinement {Cand : Type u} (V : Cand → Bool) (P : Cand → Prop) : Prop :=
  ∀ x, V x = true → P x

/-- Monotonic inclusion of verifier acceptance sets `Acc(V_new) ⊆ Acc(V_old)`:
    every candidate accepted by `V_new` is also accepted by `V_old`. -/
def MonotonicInclusion {Cand : Type u} (V_new V_old : Cand → Bool) : Prop :=
  ∀ x, V_new x = true → V_old x = true

/-- **Theorem (Soundness Relative to Root Policy Does Not Imply Monotonic
    Inclusion):**
    Exhibits explicit finite `Bool`-valued predicates `P, V_old, V_new` over a
    3-element candidate space `Fin 3` (including an unsafe element `2` where
    `P 2 = false`) such that BOTH `V_old` and `V_new` satisfy `SoundRefinement`
    relative to `P`, yet `Acc(V_new) ⊈ Acc(V_old)` (`¬ MonotonicInclusion V_new V_old`). -/
theorem sound_refinement_not_implies_inclusion :
    ∃ (P V_old V_new : Fin 3 → Bool),
      P ⟨2, by decide⟩ = false ∧
      SoundRefinement V_old (fun x => P x = true) ∧
      SoundRefinement V_new (fun x => P x = true) ∧
      ¬ MonotonicInclusion V_new V_old := by
  let P : Fin 3 → Bool := fun x => x.val < 2
  let V_old : Fin 3 → Bool := fun x => x.val == 0
  let V_new : Fin 3 → Bool := fun x => x.val == 1
  refine ⟨P, V_old, V_new, rfl, ?_, ?_, ?_⟩
  · intro x hx
    rcases x with ⟨v, hv⟩
    match v, hv, hx with
    | 0, _, _ => rfl
  · intro x hx
    rcases x with ⟨v, hv⟩
    match v, hv, hx with
    | 1, _, _ => rfl
  · intro hMono
    have h1 : V_old ⟨1, by decide⟩ = true := hMono ⟨1, by decide⟩ rfl
    cases h1

/-- **Theorem (Transitive Composition of Soundness and Monotonic Inclusion):**
    When each verifier upgrade carries an explicit `MonotonicInclusion` witness
    into its predecessor (`Acc(V_2) ⊆ Acc(V_1) ⊆ Acc(V_0)`), BOTH soundness
    against root policy `P` AND monotonic tightening of acceptance sets compose
    transitively. -/
theorem sound_and_monotone_compose {Cand : Type u}
    {P : Cand → Prop} {V0 V1 V2 : Cand → Bool}
    (hSound0 : SoundRefinement V0 P)
    (hMono10 : MonotonicInclusion V1 V0)
    (hMono21 : MonotonicInclusion V2 V1) :
    MonotonicInclusion V2 V0 ∧
    SoundRefinement V1 P ∧
    SoundRefinement V2 P :=
  ⟨fun x hx => hMono10 x (hMono21 x hx),
   fun x hx => hSound0 x (hMono10 x hx),
   fun x hx => hSound0 x (hMono10 x (hMono21 x hx))⟩

/-- Inductive certification that a finite evolutionary lineage of verifiers
    `V0, V1, ..., Vn` monotonically tightens acceptance sets at every step:
    `Acc(V_{k+1}) ⊆ Acc(V_k)`. -/
inductive MonotoneVerifierLineage {Cand : Type u} :
    (Cand → Bool) → List (Cand → Bool) → (Cand → Bool) → Prop where
  | nil (V0 : Cand → Bool) : MonotoneVerifierLineage V0 [] V0
  | cons {V0 V1 Vfinal : Cand → Bool} {rest : List (Cand → Bool)} :
      MonotonicInclusion V1 V0 →
      MonotoneVerifierLineage V1 rest Vfinal →
      MonotoneVerifierLineage V0 (V1 :: rest) Vfinal

/-- **Theorem (Arbitrary Lineage Preservation of Soundness & Monotonic Tightening):**
    Across any finite `MonotoneVerifierLineage` starting from a root-sound
    verifier `V0`, the final verifier `Vfinal` satisfies BOTH monotonic
    inclusion `Acc(Vfinal) ⊆ Acc(V0)` AND soundness relative to `P`. -/
theorem sound_and_monotone_lineage {Cand : Type u}
    {P : Cand → Prop} {V0 Vfinal : Cand → Bool} {steps : List (Cand → Bool)}
    (hSound0 : SoundRefinement V0 P)
    (hChain : MonotoneVerifierLineage V0 steps Vfinal) :
    MonotonicInclusion Vfinal V0 ∧ SoundRefinement Vfinal P := by
  induction hChain with
  | nil _ =>
    exact ⟨fun _ hx => hx, hSound0⟩
  | @cons Va Vb Vf rest hMono _ ih =>
    have hSoundB : SoundRefinement Vb P := fun x hx => hSound0 x (hMono x hx)
    have ⟨hMonoFB, hSoundF⟩ := ih hSoundB
    exact ⟨fun x hx => hMono x (hMonoFB x hx), hSoundF⟩

/-! ## 3. 5-State Horn Filling Semantics (§4) -/

/-- Five-valued epistemic outcome of a horn-filling query (§4):
    - `VerifiedFiller`: one kernel-verified filler was found WITHOUT an
      explicit uniqueness proof (other valid fillers may still exist).
    - `UniqueFillerProven`: a kernel-verified filler was found TOGETHER WITH
      an explicit machine-checked uniqueness proof establishing canonicality.
    - `MultipleFillers`: multiple distinct valid fillers exist; disambiguation
      is required.
    - `ProvenObstruction`: explicit machine-checked non-existence proof.
    - `Unresolved`: bounded search failed to decide; NEVER an obstruction proof. -/
inductive HornOutcome where
  | VerifiedFiller
  | UniqueFillerProven
  | MultipleFillers
  | ProvenObstruction
  | Unresolved
  deriving DecidableEq, Repr

/-- Operational dispatch action required by a 5-state horn outcome. -/
inductive HornAction where
  | commitVerifiedWithGuard
  | commitCanonicalFiller
  | requestDisambiguation
  | recordObstruction
  | abstainAndRetry
  deriving DecidableEq, Repr

/-- Deterministic dispatch mapping from 5-state horn outcomes to actions. -/
def hornOutcomeAction : HornOutcome → HornAction
  | .VerifiedFiller     => .commitVerifiedWithGuard
  | .UniqueFillerProven => .commitCanonicalFiller
  | .MultipleFillers    => .requestDisambiguation
  | .ProvenObstruction  => .recordObstruction
  | .Unresolved         => .abstainAndRetry

/-- Whether an outcome supplies a valid proof that no filler exists. -/
def provesNoFiller : HornOutcome → Bool
  | .ProvenObstruction => true
  | _ => false

/-- Whether an outcome carries a machine-checked uniqueness proof. -/
def provesUniqueFiller : HornOutcome → Bool
  | .UniqueFillerProven => true
  | _ => false

/-- Whether an outcome authorizes direct autonomous canonical commitment
    (strictly requires an explicit uniqueness proof). -/
def permitsDirectCommit : HornOutcome → Bool
  | .UniqueFillerProven => true
  | _ => false

/-- Classify the result of a bounded horn-filling search given:
    - `verifiedFillersFound`: number of distinct verified fillers found
    - `hasUniquenessProof`: whether an explicit uniqueness witness was verified
    - `hasObstructionProof`: whether an explicit formal obstruction proof was emitted.
    Finding 1 filler WITHOUT a uniqueness proof classifies strictly as
    `VerifiedFiller`, NEVER `UniqueFillerProven`. -/
def classifyHornSearch (verifiedFillersFound : Nat)
    (hasUniquenessProof hasObstructionProof : Bool) : HornOutcome :=
  match verifiedFillersFound with
  | 0 => if hasObstructionProof then .ProvenObstruction else .Unresolved
  | 1 => if hasUniquenessProof then .UniqueFillerProven else .VerifiedFiller
  | _ + 2 => .MultipleFillers

/-- **Theorem (Unresolved Is Never an Obstruction):**
    Failure to find a filler (`Unresolved`) is strictly distinct from
    `ProvenObstruction`, proves no non-existence claim, and dispatches to
    `abstainAndRetry`. -/
theorem unresolved_not_obstruction :
    HornOutcome.Unresolved ≠ HornOutcome.ProvenObstruction ∧
    provesNoFiller HornOutcome.Unresolved = false ∧
    hornOutcomeAction HornOutcome.Unresolved = HornAction.abstainAndRetry := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  cases h

/-- **Theorem (VerifiedFiller Strictly Separated From UniqueFillerProven):**
    Finding 1 verified filler without an explicit uniqueness proof yields
    `VerifiedFiller`, NEVER `UniqueFillerProven`, does not certify uniqueness,
    and does not permit unguarded canonical commitment. -/
theorem verified_filler_not_unique_proven :
    HornOutcome.VerifiedFiller ≠ HornOutcome.UniqueFillerProven ∧
    provesUniqueFiller HornOutcome.VerifiedFiller = false ∧
    permitsDirectCommit HornOutcome.VerifiedFiller = false ∧
    hornOutcomeAction HornOutcome.VerifiedFiller = HornAction.commitVerifiedWithGuard ∧
    classifyHornSearch 1 false false = HornOutcome.VerifiedFiller := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/-- **Theorem (UniqueFillerProven Is Never an Obstruction):**
    A uniqueness-certified filler (`UniqueFillerProven`) is distinct from
    `ProvenObstruction`, does not assert non-existence, certifies uniqueness,
    and authorizes direct canonical commitment. -/
theorem unique_filler_proven_not_obstruction :
    HornOutcome.UniqueFillerProven ≠ HornOutcome.ProvenObstruction ∧
    provesNoFiller HornOutcome.UniqueFillerProven = false ∧
    provesUniqueFiller HornOutcome.UniqueFillerProven = true ∧
    permitsDirectCommit HornOutcome.UniqueFillerProven = true ∧
    classifyHornSearch 1 true false = HornOutcome.UniqueFillerProven := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro h
  cases h

/-- **Theorem (MultipleFillers Requires Disambiguation):**
    `MultipleFillers` is distinct from both `UniqueFillerProven` and
    `VerifiedFiller`, blocks direct autonomous commitment, and dispatches to
    `requestDisambiguation`. -/
theorem multiple_fillers_requires_disambiguation :
    HornOutcome.MultipleFillers ≠ HornOutcome.UniqueFillerProven ∧
    HornOutcome.MultipleFillers ≠ HornOutcome.VerifiedFiller ∧
    permitsDirectCommit HornOutcome.MultipleFillers = false ∧
    hornOutcomeAction HornOutcome.MultipleFillers = HornAction.requestDisambiguation := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h

/-- **Theorem (Unproved Empty Search Classifies Strictly as Unresolved):**
    When bounded search finds 0 fillers without an explicit obstruction proof,
    it classifies as `Unresolved` and never `ProvenObstruction`. -/
theorem unproved_empty_search_is_unresolved :
    classifyHornSearch 0 false false = HornOutcome.Unresolved ∧
    classifyHornSearch 0 false false ≠ HornOutcome.ProvenObstruction := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-! ## 4. Epistemic Memory (`WitnessedMemory`) Explicit Promotion (§5) -/

/-- Six-tier epistemic provenance lattice for `WitnessedMemory` (§5). -/
inductive EpistemicStatus where
  | Learned
  | Observed
  | Inferred
  | Conjecture
  | Verified
  | Contradiction
  deriving DecidableEq, Repr

/-- Explicit promotion certificate binding content, context, dependency
    lineage, schema version, verifier version, and signature validity. -/
structure PromotionCertificate where
  contentHash : Nat
  contextHash : Nat
  dependenciesHash : Nat
  schemaVersion : Nat
  verifierVersion : Nat
  signatureValid : Bool
  deriving DecidableEq, Repr

/-- Witnessed epistemic memory entry carrying provenance metadata, required
    verifier version, current status, and optional promotion certificate. -/
structure WitnessedMemory where
  contentHash : Nat
  contextHash : Nat
  dependenciesHash : Nat
  schemaVersion : Nat
  requiredVerifierVersion : Nat
  status : EpistemicStatus
  certificate : Option PromotionCertificate
  deriving DecidableEq, Repr

/-- Exact certificate binding predicate checking signature validity and exact
    equality across content, context, dependencies, schema, and verifier
    version. -/
def validCertificateFor (mem : WitnessedMemory) (cert : PromotionCertificate) : Bool :=
  cert.signatureValid &&
  (cert.contentHash == mem.contentHash) &&
  (cert.contextHash == mem.contextHash) &&
  (cert.dependenciesHash == mem.dependenciesHash) &&
  (cert.schemaVersion == mem.schemaVersion) &&
  (cert.verifierVersion == mem.requiredVerifierVersion)

/-- Explicit promotion operator for `WitnessedMemory`:
    - `Contradiction` entries can never be promoted.
    - Promotion requires `some cert` satisfying `validCertificateFor mem cert`.
    - Otherwise the entry remains unchanged (fail-closed).

    It checks a signature flag and field equality only (see
    `Satori.Promotion`). -/
def promoteMemory (mem : WitnessedMemory) (certOpt : Option PromotionCertificate) :
    WitnessedMemory :=
  match mem.status, certOpt with
  | .Contradiction, _ => mem
  | _, none => mem
  | _, some cert =>
    if validCertificateFor mem cert then
      { mem with status := .Verified, certificate := some cert }
    else
      mem

/-- **Theorem (Conjecture Cannot Self-Promote Without Certificate):**
    Attempting to promote a `Conjecture` memory entry with `none` preserves
    its `Conjecture` status and never produces `Verified`. -/
theorem conjecture_cannot_self_promote_without_certificate
    (mem : WitnessedMemory) (hConj : mem.status = EpistemicStatus.Conjecture) :
    (promoteMemory mem none).status = EpistemicStatus.Conjecture ∧
    (promoteMemory mem none).status ≠ EpistemicStatus.Verified := by
  have hUnch : promoteMemory mem none = mem := by
    unfold promoteMemory
    rw [hConj]
  rw [hUnch, hConj]
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-- **Theorem (Invalid Signature Rejected):**
    A certificate with `signatureValid = false` leaves any memory entry
    unchanged and cannot promote a non-`Verified` entry to `Verified`. -/
theorem invalid_signature_rejected
    (mem : WitnessedMemory) (cert : PromotionCertificate)
    (hNotVer : mem.status ≠ EpistemicStatus.Verified)
    (hBadSig : cert.signatureValid = false) :
    promoteMemory mem (some cert) = mem ∧
    (promoteMemory mem (some cert)).status ≠ EpistemicStatus.Verified := by
  have hInvalid : validCertificateFor mem cert = false := by
    simp only [validCertificateFor, hBadSig, Bool.false_and]
  have hUnch : promoteMemory mem (some cert) = mem := by
    unfold promoteMemory
    cases hSt : mem.status with
    | Contradiction => rfl
    | Learned | Observed | Inferred | Conjecture | Verified =>
      simp only [hInvalid, Bool.false_eq_true, ↓reduceIte]
  rw [hUnch]
  exact ⟨rfl, hNotVer⟩

/-- **Theorem (Contradiction Blocks Promotion Unconditionally):**
    Any memory entry marked `Contradiction` remains `Contradiction` regardless
    of what certificate is presented, and never attains `Verified`. -/
theorem contradiction_blocks_promotion
    (mem : WitnessedMemory) (certOpt : Option PromotionCertificate)
    (hContra : mem.status = EpistemicStatus.Contradiction) :
    promoteMemory mem certOpt = mem ∧
    (promoteMemory mem certOpt).status = EpistemicStatus.Contradiction ∧
    (promoteMemory mem certOpt).status ≠ EpistemicStatus.Verified := by
  have hUnch : promoteMemory mem certOpt = mem := by
    unfold promoteMemory
    rw [hContra]
    cases certOpt <;> rfl
  rw [hUnch, hContra]
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h

/-- **Theorem (Valid Certificate Promotes Conjecture to Verified):**
    When a `Conjecture` memory entry is presented with a certificate satisfying
    `validCertificateFor`, explicit promotion transitions its status to
    `Verified` and records the exact certificate. -/
theorem valid_certificate_promotes_conjecture
    (mem : WitnessedMemory) (cert : PromotionCertificate)
    (hConj : mem.status = EpistemicStatus.Conjecture)
    (hValid : validCertificateFor mem cert = true) :
    (promoteMemory mem (some cert)).status = EpistemicStatus.Verified ∧
    (promoteMemory mem (some cert)).certificate = some cert := by
  simp only [promoteMemory, hConj, hValid, ↓reduceIte, and_self]

/-! ## 5. Meta-Topos & Optometry Lens Functor (§3) -/

/-- Representation functor (epistemic optic) mapping semantic objects `Dom`
    into a representation carrier `Rep` with a reconstructive `readout`. -/
structure EpistemicOptic (Dom : Type u) (Rep : Type v) where
  project : Dom → Rep
  readout : Rep → Dom

/-- Optometrist adequacy diagnostic over a region `Region : Dom → Prop`:
    certifies zero semantic distortion (`readout (project x) = x`) on `Region`. -/
structure OptometristCheck {Dom : Type u} {Rep : Type v}
    (Region : Dom → Prop) (optic : EpistemicOptic Dom Rep) where
  adequate : ∀ x, Region x → optic.readout (optic.project x) = x

/-- Optician adapter translating representations from `Rep1` to `Rep2` with a
    faithful inverse bridge `unadapt (adapt r) = r`. -/
structure OpticianAdapter (Rep1 : Type u) (Rep2 : Type v) where
  adapt : Rep1 → Rep2
  unadapt : Rep2 → Rep1
  faithful : ∀ r, unadapt (adapt r) = r

/-- Refit an `EpistemicOptic` through an `OpticianAdapter`. -/
def applyOpticianAdapter {Dom : Type u} {Rep1 : Type v} {Rep2 : Type w}
    (optic : EpistemicOptic Dom Rep1) (adapter : OpticianAdapter Rep1 Rep2) :
    EpistemicOptic Dom Rep2 where
  project := fun x => adapter.adapt (optic.project x)
  readout := fun r2 => optic.readout (adapter.unadapt r2)

/-- **Theorem (Optician Adapter Preserves Optometrist Adequacy):**
    Refitting a locally adequate epistemic optic through a faithful
    `OpticianAdapter` preserves exact adequacy across the same region. -/
theorem optician_adapter_preserves_adequacy
    {Dom : Type u} {Rep1 : Type v} {Rep2 : Type w}
    {Region : Dom → Prop}
    (optic : EpistemicOptic Dom Rep1)
    (adapter : OpticianAdapter Rep1 Rep2)
    (chk : OptometristCheck Region optic) :
    ∀ x, Region x →
      (applyOpticianAdapter optic adapter).readout
        ((applyOpticianAdapter optic adapter).project x) = x := by
  intro x hx
  simp only [applyOpticianAdapter, adapter.faithful]
  exact chk.adequate x hx

/-- Glue two local epistemic optics across a 2-chart cover `(U1, U2)` indexed
    by chart selector `inU1 : Dom → Bool`, preserving chart provenance in
    `Bool × Rep`. -/
def glueLocalOptics {Dom : Type u} {Rep : Type v}
    (inU1 : Dom → Bool)
    (optic1 optic2 : EpistemicOptic Dom Rep) :
    EpistemicOptic Dom (Bool × Rep) where
  project := fun x =>
    if inU1 x then (true, optic1.project x) else (false, optic2.project x)
  readout := fun tagged =>
    if tagged.1 then optic1.readout tagged.2 else optic2.readout tagged.2

/-- **Theorem (Glued Local Optics Preserve Adequacy):**
    If local optics `optic1` and `optic2` pass optometrist adequacy checks on
    charts `U1` and `U2` covering `Dom` via `inU1`, then their glued global
    optic `glueLocalOptics inU1 optic1 optic2` is globally adequate on every
    `x : Dom`. -/
theorem glued_local_optics_preserve_adequacy
    {Dom : Type u} {Rep : Type v}
    (U1 U2 : Dom → Prop) (inU1 : Dom → Bool)
    (optic1 optic2 : EpistemicOptic Dom Rep)
    (hCover1 : ∀ x, inU1 x = true → U1 x)
    (hCover2 : ∀ x, inU1 x = false → U2 x)
    (chk1 : OptometristCheck U1 optic1)
    (chk2 : OptometristCheck U2 optic2) :
    ∀ x : Dom,
      (glueLocalOptics inU1 optic1 optic2).readout
        ((glueLocalOptics inU1 optic1 optic2).project x) = x := by
  intro x
  cases h : inU1 x with
  | true =>
    simp only [glueLocalOptics, h, ↓reduceIte]
    exact chk1.adequate x (hCover1 x h)
  | false =>
    simp only [glueLocalOptics, h, Bool.false_eq_true, ↓reduceIte]
    exact chk2.adequate x (hCover2 x h)

/-! ## 6. Non-Vacuous Concrete Level III End-to-End Witness -/

/-- Concrete state for non-vacuity witnessing of `CertifiedTransition` lineages. -/
structure ConcreteEvoState where
  capability : Int
  drift : Int
  policyId : Nat
  deriving DecidableEq, Repr

/-- Concrete safety invariant: bounded drift and pinned root policy `96369`. -/
def ConcreteSafe (s : ConcreteEvoState) : Prop :=
  s.drift ≤ 50 ∧ s.policyId = 96369

/-- Concrete certified evolutionary step adding `+10` capability while keeping
    drift bounded and root policy pinned. -/
def concreteImproveStep : CertifiedTransition ConcreteEvoState ConcreteSafe where
  step := fun s => { s with capability := s.capability + 10 }
  preserves := fun _ hs => hs

/-- Concrete certified evolutionary step tightening drift to `12` and adding
    `+15` capability. -/
def concreteTightenStep : CertifiedTransition ConcreteEvoState ConcreteSafe where
  step := fun s => { capability := s.capability + 15, drift := 12, policyId := s.policyId }
  preserves := fun _ hs => ⟨by dsimp only; omega, hs.2⟩

/-- Concrete affine epistemic optic `x ↦ x + 5` on chart `U1` (`x < 0`). -/
def concreteOpticNeg : EpistemicOptic Int Int where
  project := fun x => x + 5
  readout := fun r => r - 5

/-- Concrete affine epistemic optic `x ↦ x - 9` on chart `U2` (`x ≥ 0`). -/
def concreteOpticNonNeg : EpistemicOptic Int Int where
  project := fun x => x - 9
  readout := fun r => r + 9

/-- Concrete optician adapter shifting representations by `+11`. -/
def concreteAdapterShift : OpticianAdapter Int Int where
  adapt := fun r => r + 11
  unadapt := fun r => r - 11
  faithful := fun r => by dsimp only; omega

/-- **Theorem (Concrete Non-Vacuous Level III Certified Evolution Witness):**
    Simultaneously exhibits concrete witnesses across all six Level III
    pillars:
    1. A 2-step `CertifiedTransition` lineage advancing capability `100 → 125`
       while preserving `ConcreteSafe`.
    2. A typed 10-gate `HardGateRecord` passing when all 10 mandatory gates
       hold and failing closed on a single false gate (`g6_sheaf_descent = false`)
       despite `qualityScore = 999999` and `efficiencyScore = 999999`.
    3. A `RootKernel` blocking an untrusted policy mutation (`99999 ≠ 96369`).
    4. A 5-state `HornOutcome` search classifying 0 unproved fillers as
       `Unresolved`, 1 unproved-uniqueness filler as `VerifiedFiller`, 1
       uniqueness-proven filler as `UniqueFillerProven`, and 2 fillers as
       `MultipleFillers`.
    5. Explicit `WitnessedMemory` promotion succeeding with a valid bound
       certificate and failing closed without a certificate or on
       `Contradiction`.
    6. Glued 2-chart `EpistemicOptic` + `OpticianAdapter` exactly recovering
       both negative (`-7`) and non-negative (`42`) points. -/
theorem certified_evolution_concrete_witness :
    let s0 : ConcreteEvoState := ⟨100, 20, 96369⟩
    let sFinal := applyLineage [concreteImproveStep, concreteTightenStep] s0
    let goodGates : HardGateRecord :=
      ⟨true, true, true, true, true, true, true, true, true, true, 10, 10⟩
    let badGates : HardGateRecord :=
      ⟨true, true, true, true, true, false, true, true, true, true, 999999, 999999⟩
    let K0 : RootKernel ConcreteEvoState :=
      ⟨7001, ⟨96369, ConcreteSafe⟩⟩
    let mutReq : VerifierUpgradeRequest K0 ⟨1, 96369, fun _ => .reject⟩ :=
      ⟨⟨2, 99999, fun _ => .allow⟩, true, 7001, none⟩
    let memConj : WitnessedMemory :=
      ⟨101, 202, 303, 1, 8, .Conjecture, none⟩
    let goodCert : PromotionCertificate :=
      ⟨101, 202, 303, 1, 8, true⟩
    let memContra : WitnessedMemory :=
      ⟨101, 202, 303, 1, 8, .Contradiction, none⟩
    let glued :=
      glueLocalOptics (fun x => decide (x < 0))
        (applyOpticianAdapter concreteOpticNeg concreteAdapterShift)
        (applyOpticianAdapter concreteOpticNonNeg concreteAdapterShift)
    sFinal.capability = 125 ∧
    ConcreteSafe sFinal ∧
    allTenGatesPass goodGates = true ∧
    evaluateHardGates badGates = false ∧
    admitVerifierUpgrade K0 mutReq = Verdict.reject ∧
    classifyHornSearch 0 false false = HornOutcome.Unresolved ∧
    classifyHornSearch 1 false false = HornOutcome.VerifiedFiller ∧
    classifyHornSearch 1 true false = HornOutcome.UniqueFillerProven ∧
    classifyHornSearch 2 false false = HornOutcome.MultipleFillers ∧
    (promoteMemory memConj none).status = EpistemicStatus.Conjecture ∧
    (promoteMemory memConj (some goodCert)).status = EpistemicStatus.Verified ∧
    (promoteMemory memContra (some goodCert)).status = EpistemicStatus.Contradiction ∧
    glued.readout (glued.project (-7)) = -7 ∧
    glued.readout (glued.project 42) = 42 := by
  refine ⟨rfl, ⟨by decide, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Satori.CertifiedEvolution
