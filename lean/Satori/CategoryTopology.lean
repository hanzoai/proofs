/-
  Zen 8 / Satori — Category-Theoretic Knowledge Editing (Pushouts),
  Twisted (Moebius-type) Z2 Bundle Local-vs-Global Obstruction (Campaign 05), and
  Split-Signature Witt Null-Cone Degeneracy (Campaign 06)

  Pure Lean 4.14.0 (zero external dependencies, zero Classical.choice).

  Cross-checked against Z3 5.5.0 SMT-LIB2 proof:
  - satori/horns/obstructions/hopf_twisted_cocycle_and_pushout.smt2
-/

namespace Satori.CategoryTopology

universe u v

/-! ## 1. Pushout Knowledge Editing Universal Property & Conflict Obstruction -/

/-- A partial semantic lexicon mapping concept keys `K` to optional values `V`. -/
abbrev PartialLex (K : Type u) (V : Type v) := K → Option V

/-- Knowledge-preserving lexicon extension morphism `A ⟶ B`: every concept
    defined in `A` retains its exact semantic binding in `B`. -/
def Extends {K : Type u} {V : Type v} (A B : PartialLex K V) : Prop :=
  ∀ k v, A k = some v → B k = some v

/-- Two edited lexicons are overlap-compatible if they agree on every concept
    key where both define a semantic value. -/
def LexCompatible {K : Type u} {V : Type v} (L1 L2 : PartialLex K V) : Prop :=
  ∀ k v1 v2, L1 k = some v1 → L2 k = some v2 → v1 = v2

/-- Canonical amalgamated pushout merge of two compatible lexicon edits. -/
def pushoutMerge {K : Type u} {V : Type v} (L1 L2 : PartialLex K V) : PartialLex K V :=
  fun k =>
    match L1 k with
    | some v => some v
    | none   => L2 k

/-- **Theorem (Pushout Knowledge-Edit Universal Property):**
    Given a span of lexicon edits `L1 ← L0 → L2` that agree on all overlapping
    concepts (`LexCompatible L1 L2`), the amalgamated merge `P = pushoutMerge L1 L2`:
    1. receives coprojections `ι1 : L1 ⟶ P` and `ι2 : L2 ⟶ P`,
    2. commutes over the shared sub-lexicon `L0`,
    3. factors every coherent cocone `(M, m1, m2)` via a mediating morphism `P ⟶ M`,
    4. and is unique up to pointwise equality among all objects with this
       universal property. -/
theorem pushout_edit_universal {K : Type u} {V : Type v}
    (L0 L1 L2 : PartialLex K V)
    (h01 : Extends L0 L1) (h02 : Extends L0 L2)
    (hCompat : LexCompatible L1 L2) :
    let P := pushoutMerge L1 L2
    Extends L1 P ∧
    Extends L2 P ∧
    (∀ k v, L0 k = some v → P k = L1 k ∧ P k = L2 k) ∧
    (∀ M : PartialLex K V, Extends L1 M → Extends L2 M → Extends P M) ∧
    (∀ Q : PartialLex K V,
      Extends L1 Q → Extends L2 Q →
      (∀ M : PartialLex K V, Extends L1 M → Extends L2 M → Extends Q M) →
      ∀ k, Q k = P k) := by
  intro P
  have h1P : Extends L1 P := by
    intro k v h1
    simp only [P, pushoutMerge, h1]
  have h2P : Extends L2 P := by
    intro k v h2
    simp only [P, pushoutMerge]
    cases h1 : L1 k with
    | none => exact h2
    | some v1 =>
      have hEq : v1 = v := hCompat k v1 v h1 h2
      rw [hEq]
  have hComm : ∀ k v, L0 k = some v → P k = L1 k ∧ P k = L2 k := by
    intro k v h0
    have h1 := h01 k v h0
    have h2 := h02 k v h0
    simp only [P, pushoutMerge, h1, h2, and_self]
  have hUniv : ∀ M : PartialLex K V, Extends L1 M → Extends L2 M → Extends P M := by
    intro M m1 m2 k v hPk
    simp only [P, pushoutMerge] at hPk
    cases h1 : L1 k with
    | some v1 =>
      rw [h1] at hPk
      cases hPk
      exact m1 k v h1
    | none =>
      rw [h1] at hPk
      exact m2 k v hPk
  refine ⟨h1P, h2P, hComm, hUniv, ?_⟩
  intro Q h1Q h2Q hUnivQ k
  have hPQ : Extends P Q := hUniv Q h1Q h2Q
  have hQP : Extends Q P := hUnivQ P h1P h2P
  cases hQk : Q k with
  | some v => exact (hQP k v hQk).symm
  | none =>
    cases hPk : P k with
    | none => rfl
    | some v =>
      have hContra := hPQ k v hPk
      rw [hQk] at hContra
      cases hContra

/-- Contradictory branch edit 1 assigning shared concept `0 ↦ 1` and new concept `1 ↦ 10`. -/
def conflictEdit1 : PartialLex Nat Int :=
  fun k => if k = 0 then some 1 else if k = 1 then some 10 else none

/-- Contradictory branch edit 2 assigning shared concept `0 ↦ 2` and new concept `2 ↦ 20`. -/
def conflictEdit2 : PartialLex Nat Int :=
  fun k => if k = 0 then some 2 else if k = 2 then some 20 else none

/-- **Theorem (Pushout Conflict Obstruction — IncompatibleSemanticConstraints):**
    Contradictory edits on the shared sub-lexicon `L0 = {0}` (`1` vs `2`)
    prevent any coherent cocone from existing. -/
theorem pushout_conflict_obstruction :
    ¬ ∃ M : PartialLex Nat Int, Extends conflictEdit1 M ∧ Extends conflictEdit2 M := by
  rintro ⟨M, h1, h2⟩
  have hm1 : M 0 = some 1 := h1 0 1 rfl
  have hm2 : M 0 = some 2 := h2 0 2 rfl
  have h12 : (1 : Int) = 2 := Option.some.inj (hm1.symm.trans hm2)
  omega

/-! ## 2. Twisted (Moebius-type) Z2 Bundle Local-vs-Global Obstruction (Campaign 05) -/

/-- Non-vanishing unit `Z2` fiber element (`+1` or `-1`), modeling the discrete
    twisted (Moebius-type) `Z2` bundle. -/
def IsUnitZ2 (v : Int) : Prop := v = 1 ∨ v = -1

/-- Local section on a contractible hemisphere `{pole, p0, p1}`. -/
structure HemisphereSection where
  pole : Int
  atP0 : Int
  atP1 : Int
  deriving DecidableEq, Repr

/-- A valid local section over a connected hemisphere is non-vanishing and
    locally constant across the chart (`atP0 = pole` and `atP1 = pole`). -/
def ValidHemisphereSection (s : HemisphereSection) : Prop :=
  IsUnitZ2 s.pole ∧ s.atP0 = s.pole ∧ s.atP1 = s.pole

/-- Transition cocycle `tau : U+ ∩ U- → {+1, -1}` on the equatorial overlap
    `U+ ∩ U- = {p0, p1}`. -/
structure OverlapCocycle where
  tauP0 : Int
  tauP1 : Int
  deriving DecidableEq, Repr

/-- Nontrivial twisted (Moebius-type) `Z2` cocycle `tau(p0) = +1, tau(p1) = -1`
    with loop monodromy `tau(p0) * tau(p1) = -1`. -/
def hopfTwistCocycle : OverlapCocycle := ⟨1, -1⟩

/-- Trivial untwisted cocycle `tau(p0) = +1, tau(p1) = +1`. -/
def trivialCocycle : OverlapCocycle := ⟨1, 1⟩

/-- Global section of the 2-chart bundle `(U+, U-, tau)`: valid local sections
    on both hemispheres glued across `{p0, p1}` by `s+(p_i) = tau(p_i) * s-(p_i)`. -/
def IsGlobalSection (tau : OverlapCocycle)
    (sPlus sMinus : HemisphereSection) : Prop :=
  ValidHemisphereSection sPlus ∧
  ValidHemisphereSection sMinus ∧
  sPlus.atP0 = tau.tauP0 * sMinus.atP0 ∧
  sPlus.atP1 = tau.tauP1 * sMinus.atP1

/-- **Theorem (Existence of Local Hemisphere Sections):**
    Local non-vanishing witnesses exist independently on `U+` and on `U-`. -/
theorem twisted_bundle_local_sections_exist :
    (∃ sPlus : HemisphereSection, ValidHemisphereSection sPlus) ∧
    (∃ sMinus : HemisphereSection, ValidHemisphereSection sMinus) :=
  ⟨⟨⟨1, 1, 1⟩, Or.inl rfl, rfl, rfl⟩, ⟨⟨1, 1, 1⟩, Or.inl rfl, rfl, rfl⟩⟩

/-- **Theorem (Twisted Bundle Global Section Obstruction — Campaign 05):**
    Under the nontrivial twisted (Moebius-type) `Z2` cocycle `tau(p0) = +1, tau(p1) = -1`,
    NO global non-vanishing section exists over `(U+, U-)`. -/
theorem twisted_bundle_global_section_obstruction :
    ¬ ∃ s_global : HemisphereSection × HemisphereSection,
      IsGlobalSection hopfTwistCocycle s_global.1 s_global.2 := by
  rintro ⟨⟨sP, sM⟩, ⟨_, hP0, hP1⟩, ⟨hMUnit, hM0, hM1⟩, hG0, hG1⟩
  dsimp only at hP0 hP1 hMUnit hM0 hM1 hG0 hG1
  simp only [hopfTwistCocycle] at hG0 hG1
  rcases hMUnit with h1 | hm1 <;> omega

/-- **Theorem (Nontrivial Cech Cohomology Class — Not a Coboundary):**
    The twist cocycle `hopfTwistCocycle` cannot be trivialized by any pair of
    hemisphere gauge transformations `hPlus, hMinus ∈ {+1, -1}` satisfying
    `tau(p_i) = hPlus * hMinus` at both overlap points. -/
theorem twisted_cocycle_not_coboundary :
    ¬ ∃ hPlus hMinus : Int,
      IsUnitZ2 hPlus ∧ IsUnitZ2 hMinus ∧
      hopfTwistCocycle.tauP0 = hPlus * hMinus ∧
      hopfTwistCocycle.tauP1 = hPlus * hMinus := by
  rintro ⟨hP, hM, _, _, h0, h1⟩
  simp only [hopfTwistCocycle] at h0 h1
  omega

/-- **Theorem (Control: Untwisted Bundle Has a Global Section):**
    When `tau(p0) = tau(p1) = +1`, global sections exist constructively,
    confirming the obstruction is strictly topological (monodromy `-1`). -/
theorem untwisted_bundle_global_section_exists :
    ∃ s_global : HemisphereSection × HemisphereSection,
      IsGlobalSection trivialCocycle s_global.1 s_global.2 :=
  ⟨(⟨1, 1, 1⟩, ⟨1, 1, 1⟩),
   ⟨Or.inl rfl, rfl, rfl⟩,
   ⟨Or.inl rfl, rfl, rfl⟩,
   by decide, by decide⟩

/-! ## 3. Split-Signature Witt Null-Cone Degeneracy (Campaign 06) -/

/-- Vector `(u, v)` in the split-signature hyperbolic plane `Z^{1,1}` modeling
    the conformal null-cone subspace `span(e_+, e_-)` of `Cl(1,1)` / `Cl(4,1)`. -/
structure SplitVec where
  u : Int
  v : Int
  deriving DecidableEq, Repr

/-- Split-signature quadratic form `Q(u, v) = u^2 - v^2`. -/
def splitQuad (x : SplitVec) : Int :=
  x.u * x.u - x.v * x.v

/-- Associated symmetric bilinear form `B(x, y) = x.u * y.u - x.v * y.v`. -/
def splitBilin (x y : SplitVec) : Int :=
  x.u * y.u - x.v * y.v

/-- Zero vector `(0, 0)` in `Z^{1,1}`. -/
def splitZero : SplitVec := ⟨0, 0⟩

/-- Vector addition in `Z^{1,1}`. -/
def splitAdd (x y : SplitVec) : SplitVec := ⟨x.u + y.u, x.v + y.v⟩

/-- Canonical Witt null-cone basis vectors `n_+ = (1, 1)` and `n_- = (1, -1)`. -/
def wittNullPlus  : SplitVec := ⟨1, 1⟩
def wittNullMinus : SplitVec := ⟨1, -1⟩

/-- **Theorem (Witt Isotropic Null Vector & Hyperbolic Basis — Campaign 06):**
    In split-signature quadratic space `Q(u, v) = u^2 - v^2`, there exist
    non-zero isotropic null vectors `(1, 1)` and `(1, -1)` satisfying
    `Q(1, 1) = 0`, `Q(1, -1) = 0`, and non-degenerate hyperbolic pairing
    `B((1, 1), (1, -1)) = 2 ≠ 0`. -/
theorem witt_isotropic_null_vector_exists :
    ∃ nPlus nMinus : SplitVec,
      nPlus ≠ splitZero ∧
      nMinus ≠ splitZero ∧
      splitQuad nPlus = 0 ∧
      splitQuad nMinus = 0 ∧
      splitBilin nPlus nMinus = 2 ∧
      splitBilin nPlus nMinus ≠ 0 :=
  ⟨wittNullPlus, wittNullMinus, by decide⟩

/-- **Theorem (Polarization Identity for Split-Signature Form):**
    For all `x, y ∈ Z^{1,1}`, `Q(x + y) - Q(x) - Q(y) = 2 * B(x, y)`. -/
theorem split_polarization_identity (x y : SplitVec) :
    splitQuad (splitAdd x y) - splitQuad x - splitQuad y = 2 * splitBilin x y := by
  rcases x with ⟨xu, xv⟩
  rcases y with ⟨yu, yv⟩
  simp only [splitQuad, splitAdd, splitBilin,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h1 : yu * xu = xu * yu := Int.mul_comm yu xu
  have h2 : yv * xv = xv * yv := Int.mul_comm yv xv
  omega

/-- **Theorem (Complete Characterization of the Split-Signature Null Cone):**
    A vector `(u, v) ∈ Z^{1,1}` is isotropic (`Q(u, v) = 0`) if and only if it
    lies on one of the two Witt null rays `u = v` or `u = -v`. -/
theorem witt_null_cone_characterization (x : SplitVec) :
    splitQuad x = 0 ↔ x.u = x.v ∨ x.u = -x.v := by
  rcases x with ⟨u, v⟩
  simp only [splitQuad]
  constructor
  · intro hQ
    have hFactor : (u - v) * (u + v) = 0 := by
      have hExp : (u - v) * (u + v) = u * u - v * v := by
        simp only [Int.mul_add, Int.sub_mul]
        have hc : v * u = u * v := Int.mul_comm v u
        omega
      rw [hExp]
      exact hQ
    rcases Int.mul_eq_zero.mp hFactor with hSub | hAdd
    · left; omega
    · right; omega
  · rintro (hEq | hNeg)
    · rw [hEq]; omega
    · rw [hNeg, Int.neg_mul_neg]; omega

end Satori.CategoryTopology
