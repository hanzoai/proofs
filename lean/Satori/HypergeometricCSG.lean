/-
  Zen 8 / Satori — Hypergeometric Conformal CSG & Signed Distance Field
  Lexicon Unioning ("Mathematical Storms" Formalization)

  Pure Lean 4.14.0 (zero external dependencies, zero Classical.choice).

  Formalizes exact integer Signed Distance Fields (SDFs) as geometric
  semantic regions (`f x ≤ 0` for membership, `< 0` interior, `= 0` boundary,
  `> 0` exterior) and Constructive Solid Geometry (CSG) lattice operations:
    - `csgUnion f g x := min (f x) (g x)`
    - `csgIntersect f g x := max (f x) (g x)`
    - `csgComplement f x := -(f x)`
    - `csgDiff f g x := max (f x) (-(g x))`

  Proves that geometric lexicon unioning preserves 100% of both lexicons'
  semantic membership, satisfies exact commutative/associative/idempotent
  lattice and De Morgan laws, and instantiates exact algebraic conformal
  ball SDFs `|x - c|^2 - r^2` with a concrete non-vacuous 2-ball lexicon
  union witness.

  The Clifford-algebra derivation of the ball field is not formalized here; the
  bilinear-form identities are in `Satori.Conformal`. Complement by sign
  inversion is the complement of the strict interior (see `Satori.Region`):
  the boundary belongs to both `f` and its complement.

  Cross-checked against Z3 5.5.0 SMT-LIB2 proof:
  - satori/geometry/conformal/hypergeometric_csg_sdf.smt2
-/

namespace Satori.HypergeometricCSG

universe u

/-! ## 1. Signed Distance Field & CSG Algebra Definitions -/

/-- Exact integer-valued algebraic signed implicit field over ambient space `X`.
    Convention: `f x ≤ 0` denotes semantic membership (`< 0` interior,
    `= 0` boundary, `> 0` exterior). Note that pointwise `min`/`max` CSG
    preserves exact sign / set-membership semantics (and 1-Lipschitz bounds
    on unit-gradient Euclidean SDFs, though exact Euclidean distance can break
    at interior/exterior corners). -/
abbrev SDF (X : Type u) := X → Int

/-- Semantic region membership: `x` lies inside or on the boundary of `f`. -/
def InRegion {X : Type u} (f : SDF X) (x : X) : Prop := f x ≤ 0

/-- Strict interior membership: `x` lies strictly inside `f`. -/
def InInterior {X : Type u} (f : SDF X) (x : X) : Prop := f x < 0

/-- Boundary membership: `x` lies on the zero-level set of `f`. -/
def OnBoundary {X : Type u} (f : SDF X) (x : X) : Prop := f x = 0

/-- Strict exterior membership: `x` lies strictly outside `f`. -/
def InExterior {X : Type u} (f : SDF X) (x : X) : Prop := 0 < f x

/-- CSG union of two SDF regions: pointwise minimum. -/
def csgUnion {X : Type u} (f g : SDF X) : SDF X :=
  fun x => min (f x) (g x)

/-- CSG intersection of two SDF regions: pointwise maximum. -/
def csgIntersect {X : Type u} (f g : SDF X) : SDF X :=
  fun x => max (f x) (g x)

/-- CSG complement (sign inversion) of an SDF region. Its region is the
    complement of the strict interior of `f` (see `Satori.Region`). -/
def csgComplement {X : Type u} (f : SDF X) : SDF X :=
  fun x => -(f x)

/-- CSG difference `f \ g := f ∩ (¬ g)` via `max (f x) (-(g x))`. -/
def csgDiff {X : Type u} (f g : SDF X) : SDF X :=
  fun x => max (f x) (-(g x))

/-! ## 2. Exact Lattice & De Morgan Laws (Zero Classical.choice) -/

/-- **Theorem (CSG Union Commutativity):**
    `csgUnion f g = csgUnion g f`. -/
theorem csg_union_comm {X : Type u} (f g : SDF X) :
    csgUnion f g = csgUnion g f := by
  funext x
  simp only [csgUnion]
  omega

/-- **Theorem (CSG Union Associativity):**
    `csgUnion (csgUnion f g) h = csgUnion f (csgUnion g h)`. -/
theorem csg_union_assoc {X : Type u} (f g h : SDF X) :
    csgUnion (csgUnion f g) h = csgUnion f (csgUnion g h) := by
  funext x
  simp only [csgUnion]
  omega

/-- **Theorem (CSG Union Idempotence):**
    `csgUnion f f = f`. -/
theorem csg_union_idem {X : Type u} (f : SDF X) :
    csgUnion f f = f := by
  funext x
  simp only [csgUnion]
  omega

/-- **Theorem (CSG Intersection Commutativity):**
    `csgIntersect f g = csgIntersect g f`. -/
theorem csg_intersect_comm {X : Type u} (f g : SDF X) :
    csgIntersect f g = csgIntersect g f := by
  funext x
  simp only [csgIntersect]
  omega

/-- **Theorem (CSG Intersection Associativity):**
    `csgIntersect (csgIntersect f g) h = csgIntersect f (csgIntersect g h)`. -/
theorem csg_intersect_assoc {X : Type u} (f g h : SDF X) :
    csgIntersect (csgIntersect f g) h = csgIntersect f (csgIntersect g h) := by
  funext x
  simp only [csgIntersect]
  omega

/-- **Theorem (CSG De Morgan Law for Union):**
    Pointwise `-(min (f x) (g x)) = max (-(f x)) (-(g x))`, lifted to
    `csgComplement (csgUnion f g) = csgIntersect (csgComplement f) (csgComplement g)`. -/
theorem csg_demorgan_union {X : Type u} (f g : SDF X) :
    csgComplement (csgUnion f g) = csgIntersect (csgComplement f) (csgComplement g) := by
  funext x
  simp only [csgComplement, csgUnion, csgIntersect]
  omega

/-- **Theorem (CSG De Morgan Law for Intersection):**
    Pointwise `-(max (f x) (g x)) = min (-(f x)) (-(g x))`, lifted to
    `csgComplement (csgIntersect f g) = csgUnion (csgComplement f) (csgComplement g)`. -/
theorem csg_demorgan_intersect {X : Type u} (f g : SDF X) :
    csgComplement (csgIntersect f g) = csgUnion (csgComplement f) (csgComplement g) := by
  funext x
  simp only [csgComplement, csgUnion, csgIntersect]
  omega

/-! ## 3. Semantic Membership Preservation Theorems -/

/-- **Theorem (CSG Union Preserves Exact Lexicon Membership):**
    A concept point `x` belongs to the geometric union `csgUnion f g` if and
    only if it belongs to lexicon `f` or lexicon `g`. Geometric unioning
    therefore preserves 100% of both lexicons' semantic membership with zero
    spurious leakage. -/
theorem csg_union_preserves_membership {X : Type u} (f g : SDF X) (x : X) :
    f x ≤ 0 ∨ g x ≤ 0 ↔ csgUnion f g x ≤ 0 := by
  simp only [csgUnion]
  constructor
  · rintro (hf | hg)
    · omega
    · omega
  · intro h
    if hfg : f x ≤ g x then
      left; omega
    else
      right; omega

/-- **Theorem (CSG Intersection Captures Exact Semantic Overlap):**
    A concept point `x` belongs to `csgIntersect f g` if and only if it belongs
    simultaneously to both `f` and `g`. -/
theorem csg_intersect_exact_overlap {X : Type u} (f g : SDF X) (x : X) :
    f x ≤ 0 ∧ g x ≤ 0 ↔ csgIntersect f g x ≤ 0 := by
  simp only [csgIntersect]
  constructor
  · rintro ⟨hf, hg⟩; omega
  · intro h; exact ⟨by omega, by omega⟩

/-- **Theorem (CSG Difference Exact Membership):**
    A concept point `x` belongs to `csgDiff f g` if and only if it lies in `f`
    (`f x ≤ 0`) and not strictly inside `g` (`0 ≤ g x`). -/
theorem csg_diff_exact_membership {X : Type u} (f g : SDF X) (x : X) :
    (f x ≤ 0 ∧ 0 ≤ g x) ↔ csgDiff f g x ≤ 0 := by
  simp only [csgDiff]
  constructor
  · rintro ⟨hf, hg⟩; omega
  · intro h; exact ⟨by omega, by omega⟩

/-! ## 4. Exact Conformal Ball SDF & Non-Vacuous 2-Ball Union Witness -/

/-- Exact 2D lattice point in `Z^2` embedded into Conformal Geometric Algebra. -/
structure Point2 where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- Exact squared Euclidean distance `|p - c|^2 = (p.x - c.x)^2 + (p.y - c.y)^2`. -/
def distSq2 (p c : Point2) : Int :=
  (p.x - c.x) * (p.x - c.x) + (p.y - c.y) * (p.y - c.y)

/-- Exact algebraic signed implicit field `|p - c|^2 - r^2` for a conformal
    ball, without square-root or floating-point approximation (the
    bilinear-form identities are in `Satori.Conformal`). Preserves exact
    zero-level-set and sign semantics (unit-gradient Euclidean SDF holds after
    radial normalization `|p - c| - r`). -/
def conformalBallSDF (c : Point2) (r : Int) : SDF Point2 :=
  fun p => distSq2 p c - r * r

/-- **Theorem (Conformal Ball Exact Containment Characterization):**
    A point `p` lies in the conformal ball SDF centered at `c` with radius `r`
    if and only if `distSq2 p c ≤ r^2`. -/
theorem csg_conformal_ball_membership (c : Point2) (r : Int) (p : Point2) :
    distSq2 p c ≤ r * r ↔ conformalBallSDF c r p ≤ 0 := by
  simp only [conformalBallSDF]
  constructor
  · intro h; omega
  · intro h; omega

/-- Concrete lexicon ball 1: centered at `(0, 0)` with radius `2` (`r^2 = 4`). -/
def lexBallA : SDF Point2 := conformalBallSDF ⟨0, 0⟩ 2

/-- Concrete lexicon ball 2: centered at `(6, 0)` with radius `2` (`r^2 = 4`). -/
def lexBallB : SDF Point2 := conformalBallSDF ⟨6, 0⟩ 2

/-- **Theorem (Non-Vacuous Conformal 2-Ball Lexicon Union Witness):**
    For disjoint conformal lexicon balls `lexBallA` (center `(0,0)`, `r=2`) and
    `lexBallB` (center `(6,0)`, `r=2`), there exist explicit concept points
    `pA = (1,0)` (exclusively in `A`), `pB = (5,0)` (exclusively in `B`), and
    `pOut = (3,0)` (exterior to both) such that `csgUnion lexBallA lexBallB`
    contains both `pA` and `pB` while keeping `pOut` strictly exterior. -/
theorem csg_conformal_two_ball_union_witness :
    ∃ pA pB pOut : Point2,
      InRegion lexBallA pA ∧
      InExterior lexBallB pA ∧
      InRegion (csgUnion lexBallA lexBallB) pA ∧
      InExterior lexBallA pB ∧
      InRegion lexBallB pB ∧
      InRegion (csgUnion lexBallA lexBallB) pB ∧
      InExterior lexBallA pOut ∧
      InExterior lexBallB pOut ∧
      InExterior (csgUnion lexBallA lexBallB) pOut := by
  refine ⟨⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ?_⟩
  simp only [InRegion, InExterior, csgUnion, lexBallA, lexBallB, conformalBallSDF, distSq2]
  decide

end Satori.HypergeometricCSG
