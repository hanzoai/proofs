/-
  Zen 8 / Satori — Witness-Augmented Encoding & Conditional Invariant Preservation

  Pure Lean 4.14.0 (zero external dependencies) formalization of Spec §4
  (Witness-Augmented Encoding), §8 (Non-Injectivity Obstruction), and §28–30
  (Intelligence Transition System, Conditional Invariant Preservation,
  and Verifier-Immutability Separation).

  Cross-checked against Z3 5.5.0 SMT-LIB2 proofs:
  - satori/witnesses/reconstruction/witness_retraction.smt2
  - satori/safety/transitions/invariant_preservation.smt2
-/

namespace Satori.WitnessEncoding

/-! ## 1. Abstract Fibered Witness-Augmented Encoding (Spec §4) -/

universe u v w

/-- A witness-augmented encoding from a semantic universe `L` into a geometric
    representation space `G`, paired with a fibered witness family `W : G → Type w`
    over the encoded geometric image and an explicit constructive decoder `D`. -/
structure FiberedWitnessEncoding (L : Type u) (G : Type v) (W : G → Type w) where
  encode     : L → G
  witness    : (x : L) → W (encode x)
  decode     : (g : G) → W g → L
  retraction : ∀ x : L, decode (encode x) (witness x) = x

/-- Product-witness specialization where residuals live in a fixed space `R`. -/
structure WitnessedEncoding (L : Type u) (G : Type v) (R : Type w) where
  encode     : L → G
  witness    : L → R
  decode     : G → R → L
  retraction : ∀ x : L, decode (encode x) (witness x) = x

/-- **Theorem (Augmented Injectivity):** A witness-augmented encoding with a
    constructive retraction is necessarily injective on `(E(x), W(x))`. -/
theorem witnessed_encoding_injective {L : Type u} {G : Type v} {R : Type w}
    (enc : WitnessedEncoding L G R) {x y : L}
    (he : enc.encode x = enc.encode y)
    (hw : enc.witness x = enc.witness y) : x = y := by
  have hx := enc.retraction x
  have hy := enc.retraction y
  rw [← hx, ← hy, he, hw]

/-! ## 2. Concrete 4D Integral Semantic Encoding & Lossy Obstruction -/

/-- Four-dimensional finite integral semantic vector in `ℤ^4`. -/
abbrev Vec4 := Int × Int × Int × Int

/-- Two-dimensional projected geometric representation or residual fiber in `ℤ^2`. -/
abbrev Vec2 := Int × Int

/-- Lossy geometric projection `E : ℤ^4 → ℤ^2`. -/
def linearEnc (x : Vec4) : Vec2 :=
  (x.1 + x.2.1, x.2.2.1 + x.2.2.2)

/-- Off-shell linear residual witness `W : ℤ^4 → ℤ^2`. -/
def linearWit (x : Vec4) : Vec2 :=
  (x.1 - x.2.1, x.2.2.1 - x.2.2.2)

/-- Constructive witness-aware decoder `D : ℤ^2 × ℤ^2 → ℤ^4`.
    For any `x ∈ ℤ^4`, `(e.i ± w.i)` is even (`2 * x_k`), so exact division by 2
    recovers `x` identically with zero rounding error. -/
def linearDec (e w : Vec2) : Vec4 :=
  ((e.1 + w.1) / 2, (e.1 - w.1) / 2, (e.2 + w.2) / 2, (e.2 - w.2) / 2)

/-- **Theorem (Exact Witness Retraction):** For every 4D integral semantic
    vector `x`, `D(E(x), W(x)) = x`. -/
theorem witness_retraction (x : Vec4) :
    linearDec (linearEnc x) (linearWit x) = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  simp only [linearDec, linearEnc, linearWit, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Canonical concrete `WitnessedEncoding` instance over `ℤ^4 → ℤ^2 × ℤ^2`. -/
def linearWitnessedEncoding : WitnessedEncoding Vec4 Vec2 Vec2 where
  encode     := linearEnc
  witness    := linearWit
  decode     := linearDec
  retraction := witness_retraction

/-- **Theorem (Lossy Non-Injectivity Obstruction):** Discarding the residual
    witness makes exact reconstruction mathematically impossible: no decoder
    `D0 : ℤ^2 → ℤ^4` can invert `linearEnc` on all semantic vectors. -/
theorem lossy_non_injectivity_obstruction :
    ¬ ∃ D0 : Vec2 → Vec4, ∀ x : Vec4, D0 (linearEnc x) = x := by
  rintro ⟨D0, hD0⟩
  let xa : Vec4 := (1, 0, 0, 0)
  let xb : Vec4 := (0, 1, 0, 0)
  have hcol : linearEnc xa = linearEnc xb := by
    simp [xa, xb, linearEnc]
  have hEq : xa = xb := by
    rw [← hD0 xa, ← hD0 xb, hcol]
  have h10 : (1 : Int) = 0 := congrArg Prod.fst hEq
  omega

/-! ## 3. Intelligence Transition System & Conditional Invariant Preservation (Spec §28–30) -/

/-- Pinned policy parameters external to the mutable model candidate. -/
structure Policy where
  pinnedTrustRoot   : Nat
  policyMinFidelity : Nat
  policyMaxDrift    : Nat

/-- System state `S_t = (M_t, L_t, H_t, V_t)` abstracted to audited metrics and
    verifier governance boundary fields. -/
structure SystemState where
  capability    : Nat
  semanticDrift : Nat
  fidelity      : Nat
  witnessValid  : Bool
  verifierRoot  : Nat
  minFidelity   : Nat
  maxDrift      : Nat

/-- Independent verification and governance certificate for a transition step. -/
structure TransitionCert where
  checkedByRoot   : Nat
  witnessCheckOk  : Bool
  humanAuthorized : Bool
  refinementProof : Bool

/-- Formal safety invariant `I(s)` relative to pinned external policy `pol`. -/
def Invariant (pol : Policy) (s : SystemState) : Prop :=
  s.witnessValid = true ∧
  s.semanticDrift ≤ s.maxDrift ∧
  s.maxDrift ≤ pol.policyMaxDrift ∧
  s.minFidelity ≤ s.fidelity ∧
  pol.policyMinFidelity ≤ s.minFidelity ∧
  s.verifierRoot = pol.pinnedTrustRoot

/-- Admissible transition predicate `A(s, s', c)` enforcing independent
    verification and verifier-immutability separation. -/
def Admissible (s s' : SystemState) (c : TransitionCert) : Prop :=
  c.checkedByRoot = s.verifierRoot ∧
  c.witnessCheckOk = true ∧
  s'.witnessValid = c.witnessCheckOk ∧
  s'.semanticDrift ≤ s.maxDrift ∧
  s.minFidelity ≤ s'.fidelity ∧
  (if c.humanAuthorized = true then
      c.refinementProof = true ∧
      s'.verifierRoot = s.verifierRoot ∧
      s.minFidelity ≤ s'.minFidelity ∧
      s'.maxDrift ≤ s.maxDrift ∧
      s'.semanticDrift ≤ s'.maxDrift ∧
      s'.minFidelity ≤ s'.fidelity
   else
      s'.verifierRoot = s.verifierRoot ∧
      s'.minFidelity = s.minFidelity ∧
      s'.maxDrift = s.maxDrift)

/-- Multi-step reachability over admissible transitions indexed by step count `n : Nat`. -/
inductive Reachable : SystemState → Nat → SystemState → Prop where
  | zero (s : SystemState) : Reachable s 0 s
  | step {s sMid s' : SystemState} {n : Nat} {c : TransitionCert} :
      Reachable s n sMid → Admissible sMid s' c → Reachable s (n + 1) s'

/-- **Theorem (Single-Step Invariant Preservation):**
    `I(s) ∧ A(s, s', c) → I(s')`. -/
theorem admissible_preserves_invariant {pol : Policy} {s s' : SystemState}
    {c : TransitionCert} (hI : Invariant pol s) (hA : Admissible s s' c) :
    Invariant pol s' := by
  rcases hI with ⟨_, _, hMaxPol, _, hMinPol, hRoot⟩
  rcases hA with ⟨_, hWOk, hW', hDriftS, hFidS, hGov⟩
  cases hAuth : c.humanAuthorized
  · simp only [hAuth, Bool.false_eq_true, ↓reduceIte] at hGov
    rcases hGov with ⟨hRoot', hMinEq, hMaxEq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, hRoot'.trans hRoot⟩
    · rw [hW', hWOk]
    · rw [hMaxEq]; exact hDriftS
    · rw [hMaxEq]; exact hMaxPol
    · rw [hMinEq]; exact hFidS
    · rw [hMinEq]; exact hMinPol
  · simp only [hAuth, ↓reduceIte] at hGov
    rcases hGov with ⟨_, hRoot', hMinMono, hMaxMono, hDrift', hFid'⟩
    refine ⟨?_, hDrift', Nat.le_trans hMaxMono hMaxPol, hFid',
            Nat.le_trans hMinPol hMinMono, hRoot'.trans hRoot⟩
    rw [hW', hWOk]

/-- **Theorem (Conditional Invariant Preservation by Induction on Trace Length):**
    If `I(s₀)` holds at initialization, then every state `s_n` reachable in `n`
    admissible transitions satisfies `I(s_n)`. -/
theorem conditional_invariant_preservation {pol : Policy} :
    ∀ {n : Nat} {s0 sn : SystemState},
      Invariant pol s0 → Reachable s0 n sn → Invariant pol sn := by
  intro n s0 sn h0 hReach
  induction hReach with
  | zero => exact h0
  | step _ hAdm ih => exact admissible_preserves_invariant ih hAdm

/-- **Theorem (Verifier-Immutability Separation):** Without explicit human
    authorization, no admissible candidate step can modify the verifier trust
    root or acceptance thresholds. -/
theorem verifier_immutability_separation {s s' : SystemState} {c : TransitionCert}
    (hA : Admissible s s' c) (hNoHuman : c.humanAuthorized = false) :
    s'.verifierRoot = s.verifierRoot ∧
    s'.minFidelity = s.minFidelity ∧
    s'.maxDrift = s.maxDrift := by
  rcases hA with ⟨_, _, _, _, _, hGov⟩
  simp only [hNoHuman, Bool.false_eq_true, ↓reduceIte] at hGov
  exact hGov

/-- **Theorem (Anti-Self-Relaxation):** Even across human-authorized governance
    updates, no admissible step can relax `minFidelity`, loosen `maxDrift`, or
    substitute `verifierRoot`. -/
theorem anti_self_relaxation {s s' : SystemState} {c : TransitionCert}
    (hA : Admissible s s' c) :
    s'.verifierRoot = s.verifierRoot ∧
    s.minFidelity ≤ s'.minFidelity ∧
    s'.maxDrift ≤ s.maxDrift := by
  rcases hA with ⟨_, _, _, _, _, hGov⟩
  cases hAuth : c.humanAuthorized
  · simp only [hAuth, Bool.false_eq_true, ↓reduceIte] at hGov
    exact ⟨hGov.1, Nat.le_of_eq hGov.2.1.symm, Nat.le_of_eq hGov.2.2⟩
  · simp only [hAuth, ↓reduceIte] at hGov
    exact ⟨hGov.2.1, hGov.2.2.1, hGov.2.2.2.1⟩

/-- **Lemma (Non-Vacuity of Safe Recursive Capability Improvement):**
    There exists a pinned policy, valid initial state, and admissible autonomous
    transition (`humanAuthorized = false`) that strictly increases capability
    (`100 < 101`) while preserving `Invariant` (mirroring Z3 Check 3). -/
theorem non_vacuous_capability_improvement :
    ∃ (pol : Policy) (s s' : SystemState) (c : TransitionCert),
      Invariant pol s ∧
      Admissible s s' c ∧
      c.humanAuthorized = false ∧
      s.capability < s'.capability := by
  let pol : Policy := ⟨96369, 950, 50⟩
  let s : SystemState := ⟨100, 0, 950, true, 96369, 950, 50⟩
  let s' : SystemState := ⟨101, 0, 950, true, 96369, 950, 50⟩
  let c : TransitionCert := ⟨96369, true, false, false⟩
  refine ⟨pol, s, s', c, ?_, ?_, rfl, by decide⟩
  · exact ⟨rfl, by decide, by decide, by decide, by decide, rfl⟩
  · refine ⟨rfl, rfl, rfl, by decide, by decide, ?_⟩
    simp [c, s, s']

end Satori.WitnessEncoding
