import Satori.HypergeometricCSG

/-!
# Regions of integer implicit fields

An integer field `f : X → Int` splits `X` into an interior (`f x < 0`), a
boundary (`f x = 0`) and an exterior (`0 < f x`). This file states exactly how
the CSG operations of `Satori.HypergeometricCSG` (pointwise `min`, `max` and
negation, and the difference `max f (-g)`) act on these three parts, the
lattice laws they satisfy, that they preserve a Lipschitz bound, and one
example on `Z^2` with taxicab distance showing that `max` does not preserve
exact distance.

Lean 4 core only.
-/

namespace Satori.Region

open Satori.HypergeometricCSG

universe u

variable {X : Type u}

/-! ## Trichotomy -/

/-- For every field `f` and point `x`, exactly one of the following holds:
    `x` is in the interior, on the boundary, or in the exterior of `f`. -/
theorem region_trichotomy (f : SDF X) (x : X) :
    (InInterior f x ∧ ¬ OnBoundary f x ∧ ¬ InExterior f x) ∨
    (¬ InInterior f x ∧ OnBoundary f x ∧ ¬ InExterior f x) ∨
    (¬ InInterior f x ∧ ¬ OnBoundary f x ∧ InExterior f x) := by
  simp only [InInterior, OnBoundary, InExterior]
  by_cases h1 : f x < 0
  · exact Or.inl ⟨h1, by omega, by omega⟩
  · by_cases h2 : f x = 0
    · exact Or.inr (Or.inl ⟨h1, h2, by omega⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, by omega⟩)

/-! ## Complement -/

/-- `x` is in the region of the complement of `f` iff `x` is not in the
    interior of `f`. -/
theorem complement_region (f : SDF X) (x : X) :
    InRegion (csgComplement f) x ↔ ¬ InInterior f x := by
  simp only [InRegion, InInterior, csgComplement]
  constructor
  · intro h; omega
  · intro h; omega

/-- The interior of the complement of `f` is the exterior of `f`. -/
theorem complement_interior (f : SDF X) (x : X) :
    InInterior (csgComplement f) x ↔ InExterior f x := by
  simp only [InInterior, InExterior, csgComplement]
  constructor
  · intro h; omega
  · intro h; omega

/-- The complement of `f` has the same boundary as `f`. -/
theorem complement_boundary (f : SDF X) (x : X) :
    OnBoundary (csgComplement f) x ↔ OnBoundary f x := by
  simp only [OnBoundary, csgComplement]
  constructor
  · intro h; omega
  · intro h; omega

/-- The exterior of the complement of `f` is the interior of `f`. -/
theorem complement_exterior (f : SDF X) (x : X) :
    InExterior (csgComplement f) x ↔ InInterior f x := by
  simp only [InExterior, InInterior, csgComplement]
  constructor
  · intro h; omega
  · intro h; omega

/-- A point lies in both the region of `f` and the region of its complement
    iff it lies on the boundary of `f`. -/
theorem region_and_complement_iff_boundary (f : SDF X) (x : X) :
    InRegion f x ∧ InRegion (csgComplement f) x ↔ OnBoundary f x := by
  simp only [InRegion, OnBoundary, csgComplement]
  constructor
  · rintro ⟨h1, h2⟩; omega
  · intro h; exact ⟨by omega, by omega⟩

/-- The field `p ↦ p.x` on `Z^2`, whose region is the half-plane `x ≤ 0`. -/
def halfPlaneX : SDF Point2 := fun p => p.x

/-- The CSG complement is not the set complement: the point `(0, 0)` lies both
    in the region of the field `p ↦ p.x` and in the region of its
    complement. -/
theorem complement_not_set_complement :
    InRegion halfPlaneX ⟨0, 0⟩ ∧ InRegion (csgComplement halfPlaneX) ⟨0, 0⟩ :=
  (region_and_complement_iff_boundary halfPlaneX ⟨0, 0⟩).mpr rfl

/-- Complementing twice returns the original field. -/
theorem complement_involution (f : SDF X) :
    csgComplement (csgComplement f) = f := by
  funext x
  simp only [csgComplement]
  omega

/-! ## Union and intersection on the three parts -/

/-- The interior of a union is the union of the interiors. -/
theorem union_interior (f g : SDF X) (x : X) :
    InInterior (csgUnion f g) x ↔ InInterior f x ∨ InInterior g x := by
  simp only [InInterior, csgUnion]
  constructor
  · intro h
    by_cases h1 : f x < 0
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · rintro (h | h) <;> omega

/-- The exterior of a union is the intersection of the exteriors. -/
theorem union_exterior (f g : SDF X) (x : X) :
    InExterior (csgUnion f g) x ↔ InExterior f x ∧ InExterior g x := by
  simp only [InExterior, csgUnion]
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; omega

/-- A point is on the boundary of a union iff it is on the boundary of one
    field and not in the interior of the other. -/
theorem union_boundary (f g : SDF X) (x : X) :
    OnBoundary (csgUnion f g) x ↔
      (OnBoundary f x ∧ ¬ InInterior g x) ∨ (OnBoundary g x ∧ ¬ InInterior f x) := by
  simp only [OnBoundary, InInterior, csgUnion]
  constructor
  · intro h
    by_cases h1 : f x = 0
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

/-- The interior of an intersection is the intersection of the interiors. -/
theorem intersect_interior (f g : SDF X) (x : X) :
    InInterior (csgIntersect f g) x ↔ InInterior f x ∧ InInterior g x := by
  simp only [InInterior, csgIntersect]
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; omega

/-- The exterior of an intersection is the union of the exteriors. -/
theorem intersect_exterior (f g : SDF X) (x : X) :
    InExterior (csgIntersect f g) x ↔ InExterior f x ∨ InExterior g x := by
  simp only [InExterior, csgIntersect]
  constructor
  · intro h
    by_cases h1 : 0 < f x
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · rintro (h | h) <;> omega

/-- A point is on the boundary of an intersection iff it is on the boundary of
    one field and not in the exterior of the other. -/
theorem intersect_boundary (f g : SDF X) (x : X) :
    OnBoundary (csgIntersect f g) x ↔
      (OnBoundary f x ∧ ¬ InExterior g x) ∨ (OnBoundary g x ∧ ¬ InExterior f x) := by
  simp only [OnBoundary, InExterior, csgIntersect]
  constructor
  · intro h
    by_cases h1 : f x = 0
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

/-! ## Difference on the three parts -/

/-- The interior of `f` minus `g` consists of the points in the interior of `f`
    and in the exterior of `g`. -/
theorem diff_interior (f g : SDF X) (x : X) :
    InInterior (csgDiff f g) x ↔ InInterior f x ∧ InExterior g x := by
  simp only [InInterior, InExterior, csgDiff]
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; omega

/-- A point is on the boundary of `f` minus `g` iff it is on the boundary of
    `f` and not in the interior of `g`, or on the boundary of `g` and not in the
    exterior of `f`. -/
theorem diff_boundary (f g : SDF X) (x : X) :
    OnBoundary (csgDiff f g) x ↔
      (OnBoundary f x ∧ ¬ InInterior g x) ∨ (OnBoundary g x ∧ ¬ InExterior f x) := by
  simp only [OnBoundary, InInterior, InExterior, csgDiff]
  constructor
  · intro h
    by_cases h1 : f x = 0
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

/-- The exterior of `f` minus `g` consists of the points in the exterior of `f`
    or in the interior of `g`. -/
theorem diff_exterior (f g : SDF X) (x : X) :
    InExterior (csgDiff f g) x ↔ InExterior f x ∨ InInterior g x := by
  simp only [InExterior, InInterior, csgDiff]
  constructor
  · intro h
    by_cases h1 : 0 < f x
    · exact Or.inl h1
    · exact Or.inr (by omega)
  · rintro (h | h) <;> omega

/-! ## Sign -/

/-- The sign of an integer: `-1`, `0` or `1`. -/
def sgn (a : Int) : Int :=
  if a < 0 then -1 else if a = 0 then 0 else 1

/-- `sgn a` is `-1` when `a` is negative, `0` when `a` is zero and `1` when `a`
    is positive. -/
private theorem sgn_values (a : Int) :
    (a < 0 ∧ sgn a = -1) ∨ (a = 0 ∧ sgn a = 0) ∨ (0 < a ∧ sgn a = 1) := by
  unfold sgn
  by_cases h1 : a < 0
  · exact Or.inl ⟨h1, if_pos h1⟩
  · by_cases h2 : a = 0
    · exact Or.inr (Or.inl ⟨h2, by rw [if_neg h1, if_pos h2]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by rw [if_neg h1, if_neg h2]⟩)

/-- The sign of a minimum is the minimum of the signs. -/
theorem sgn_min (a b : Int) : sgn (min a b) = min (sgn a) (sgn b) := by
  have hm := sgn_values (min a b)
  have ha := sgn_values a
  have hb := sgn_values b
  omega

/-- The sign of a maximum is the maximum of the signs. -/
theorem sgn_max (a b : Int) : sgn (max a b) = max (sgn a) (sgn b) := by
  have hm := sgn_values (max a b)
  have ha := sgn_values a
  have hb := sgn_values b
  omega

/-- The sign of a negation is the negation of the sign. -/
theorem sgn_neg (a : Int) : sgn (-a) = -(sgn a) := by
  have hm := sgn_values (-a)
  have ha := sgn_values a
  omega

/-- Taking signs pointwise commutes with CSG union. -/
theorem sgn_union (f g : SDF X) :
    (fun x => sgn (csgUnion f g x)) =
      csgUnion (fun x => sgn (f x)) (fun x => sgn (g x)) := by
  funext x
  exact sgn_min (f x) (g x)

/-- Taking signs pointwise commutes with CSG intersection. -/
theorem sgn_intersect (f g : SDF X) :
    (fun x => sgn (csgIntersect f g x)) =
      csgIntersect (fun x => sgn (f x)) (fun x => sgn (g x)) := by
  funext x
  exact sgn_max (f x) (g x)

/-- Taking signs pointwise commutes with CSG complement. -/
theorem sgn_complement (f : SDF X) :
    (fun x => sgn (csgComplement f x)) = csgComplement (fun x => sgn (f x)) := by
  funext x
  exact sgn_neg (f x)

/-! ## Lattice laws

Together with the commutativity, associativity, union idempotence and De Morgan
laws of `Satori.HypergeometricCSG`, the laws below make integer fields under
`csgUnion` and `csgIntersect` a distributive lattice with a De Morgan
involution `csgComplement`. No top or bottom element is provided. -/

/-- Union absorbs intersection. -/
theorem union_intersect_absorb (f g : SDF X) :
    csgUnion f (csgIntersect f g) = f := by
  funext x
  simp only [csgUnion, csgIntersect]
  omega

/-- Intersection absorbs union. -/
theorem intersect_union_absorb (f g : SDF X) :
    csgIntersect f (csgUnion f g) = f := by
  funext x
  simp only [csgUnion, csgIntersect]
  omega

/-- Intersection distributes over union. -/
theorem intersect_union_distrib (f g h : SDF X) :
    csgIntersect f (csgUnion g h) =
      csgUnion (csgIntersect f g) (csgIntersect f h) := by
  funext x
  simp only [csgUnion, csgIntersect]
  omega

/-- Union distributes over intersection. -/
theorem union_intersect_distrib (f g h : SDF X) :
    csgUnion f (csgIntersect g h) =
      csgIntersect (csgUnion f g) (csgUnion f h) := by
  funext x
  simp only [csgUnion, csgIntersect]
  omega

/-- Intersection is idempotent. -/
theorem intersect_idem (f : SDF X) : csgIntersect f f = f := by
  funext x
  simp only [csgIntersect]
  omega

/-! ## Lipschitz bounds -/

/-- `min` changes by at most the larger of the changes of its two arguments. -/
private theorem natAbs_min_sub_min_le (a b c d : Int) :
    Int.natAbs (min a b - min c d) ≤
      max (Int.natAbs (a - c)) (Int.natAbs (b - d)) := by
  omega

/-- `max` changes by at most the larger of the changes of its two arguments. -/
private theorem natAbs_max_sub_max_le (a b c d : Int) :
    Int.natAbs (max a b - max c d) ≤
      max (Int.natAbs (a - c)) (Int.natAbs (b - d)) := by
  omega

/-- `f` is `K`-Lipschitz for `d`: `|f x - f y| ≤ K * d x y` for all `x`, `y`.
    No metric axioms are assumed of `d`. -/
def Lipschitz (K : Nat) (d : X → X → Nat) (f : SDF X) : Prop :=
  ∀ x y, Int.natAbs (f x - f y) ≤ K * d x y

/-- The union of two `K`-Lipschitz fields is `K`-Lipschitz. -/
theorem union_lipschitz {K : Nat} {d : X → X → Nat} {f g : SDF X}
    (hf : Lipschitz K d f) (hg : Lipschitz K d g) :
    Lipschitz K d (csgUnion f g) := fun x y =>
  Nat.le_trans (natAbs_min_sub_min_le (f x) (g x) (f y) (g y))
    (Nat.max_le.mpr ⟨hf x y, hg x y⟩)

/-- The intersection of two `K`-Lipschitz fields is `K`-Lipschitz. -/
theorem intersect_lipschitz {K : Nat} {d : X → X → Nat} {f g : SDF X}
    (hf : Lipschitz K d f) (hg : Lipschitz K d g) :
    Lipschitz K d (csgIntersect f g) := fun x y =>
  Nat.le_trans (natAbs_max_sub_max_le (f x) (g x) (f y) (g y))
    (Nat.max_le.mpr ⟨hf x y, hg x y⟩)

/-- The complement of a `K`-Lipschitz field is `K`-Lipschitz. -/
theorem complement_lipschitz {K : Nat} {d : X → X → Nat} {f : SDF X}
    (hf : Lipschitz K d f) : Lipschitz K d (csgComplement f) := by
  intro x y
  have h := hf x y
  simp only [csgComplement]
  omega

/-! ## `max` does not preserve exact distance -/

/-- `n` is the distance from `p` to the set `R` under `d`: some point of `R` is
    at distance `n` from `p`, and no point of `R` is closer. -/
def IsDistance (d : X → X → Nat) (R : X → Prop) (p : X) (n : Nat) : Prop :=
  (∃ q, R q ∧ d p q = n) ∧ ∀ q, R q → n ≤ d p q

/-- Taxicab distance on the integer lattice `Z^2`. -/
def taxicab (p q : Point2) : Nat :=
  Int.natAbs (p.x - q.x) + Int.natAbs (p.y - q.y)

/-- The field `p ↦ p.y`, whose region is the half-plane `y ≤ 0`. -/
def halfPlaneY : SDF Point2 := fun p => p.y

/-- At every exterior point of the half-plane `x ≤ 0`, the value of the field
    `p.x` is the taxicab distance to that half-plane. -/
theorem halfPlaneX_exact (p : Point2) (hp : InExterior halfPlaneX p) :
    IsDistance taxicab (InRegion halfPlaneX) p (Int.natAbs (halfPlaneX p)) := by
  refine ⟨⟨⟨0, p.y⟩, ?_, ?_⟩, ?_⟩
  · simp [InRegion, halfPlaneX]
  · simp only [taxicab, halfPlaneX]
    omega
  · intro q hq
    simp only [InExterior, InRegion, halfPlaneX, taxicab] at *
    omega

/-- At every exterior point of the half-plane `y ≤ 0`, the value of the field
    `p.y` is the taxicab distance to that half-plane. -/
theorem halfPlaneY_exact (p : Point2) (hp : InExterior halfPlaneY p) :
    IsDistance taxicab (InRegion halfPlaneY) p (Int.natAbs (halfPlaneY p)) := by
  refine ⟨⟨⟨p.x, 0⟩, ?_, ?_⟩, ?_⟩
  · simp [InRegion, halfPlaneY]
  · simp only [taxicab, halfPlaneY]
    omega
  · intro q hq
    simp only [InExterior, InRegion, halfPlaneY, taxicab] at *
    omega

/-- The point `(1, 1)` is exterior to the intersection of the two half-planes,
    the intersection field has value `1` there, and the taxicab distance from
    `(1, 1)` to the intersection region is `2`, so the field's value there is
    not that distance. Each input field, by contrast, equals the taxicab
    distance to its region at its exterior points (`halfPlaneX_exact`,
    `halfPlaneY_exact`). -/
theorem intersect_not_exact_distance :
    InExterior (csgIntersect halfPlaneX halfPlaneY) ⟨1, 1⟩ ∧
    csgIntersect halfPlaneX halfPlaneY ⟨1, 1⟩ = 1 ∧
    IsDistance taxicab (InRegion (csgIntersect halfPlaneX halfPlaneY)) ⟨1, 1⟩ 2 ∧
    ¬ IsDistance taxicab (InRegion (csgIntersect halfPlaneX halfPlaneY)) ⟨1, 1⟩
        (Int.natAbs (csgIntersect halfPlaneX halfPlaneY ⟨1, 1⟩)) := by
  have hv : csgIntersect halfPlaneX halfPlaneY ⟨1, 1⟩ = 1 := by
    simp only [csgIntersect, halfPlaneX, halfPlaneY]
    omega
  have h0 : InRegion (csgIntersect halfPlaneX halfPlaneY) ⟨0, 0⟩ := by
    simp only [InRegion, csgIntersect, halfPlaneX, halfPlaneY]
    omega
  have hd : taxicab ⟨1, 1⟩ ⟨0, 0⟩ = 2 := by decide
  have hlow : ∀ q, InRegion (csgIntersect halfPlaneX halfPlaneY) q →
      2 ≤ taxicab ⟨1, 1⟩ q := by
    intro q hq
    simp only [InRegion, csgIntersect, halfPlaneX, halfPlaneY] at hq
    simp only [taxicab]
    omega
  refine ⟨?_, hv, ⟨⟨⟨0, 0⟩, h0, hd⟩, hlow⟩, ?_⟩
  · simp only [InExterior, hv]
    omega
  · rintro ⟨⟨q, hq, hqd⟩, _⟩
    have h2 := hlow q hq
    rw [hv] at hqd
    have h1 : Int.natAbs 1 = 1 := rfl
    omega

end Satori.Region
