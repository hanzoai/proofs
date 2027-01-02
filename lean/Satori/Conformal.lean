/-
  Satori.Conformal — conformal-model identities over the integers.

  Points of Z^3 and spheres are represented as vectors of a five-dimensional
  integer space carrying the symmetric bilinear form of signature (4,1).
  Every conformal vector here is twice the usual one, so all coordinates stay
  in Int. The module proves the pairing identities between points and spheres,
  the membership test they give, the facts about the two null basis vectors,
  and bilinearity of the form. It also links these to the planar ball field of
  `Satori.HypergeometricCSG` and describes the integer span of the two null
  vectors of the split plane in `Satori.CategoryTopology`.

  Only vectors and the bilinear form are formalized; no Clifford product.

  Pure Lean 4.14.0 core.
-/
import Satori.HypergeometricCSG
import Satori.CategoryTopology

namespace Satori.Conformal

open Satori.HypergeometricCSG
open Satori.CategoryTopology

/-! ## Definitions -/

/-- A point of Z^3. -/
structure P3 where
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

/-- A vector of Z^5 in the basis `e1, e2, e3, e+, e-`. -/
structure V5 where
  a1 : Int
  a2 : Int
  a3 : Int
  ap : Int
  am : Int
  deriving DecidableEq, Repr

/-- The symmetric bilinear form of signature (4,1). -/
def bilin (a b : V5) : Int :=
  a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3 + a.ap * b.ap - a.am * b.am

/-- Squared Euclidean norm on Z^3. -/
def nsq (x : P3) : Int :=
  x.x1 * x.x1 + x.x2 * x.x2 + x.x3 * x.x3

/-- Squared Euclidean distance on Z^3. -/
def dist2 (x y : P3) : Int :=
  (x.x1 - y.x1) * (x.x1 - y.x1) + (x.x2 - y.x2) * (x.x2 - y.x2)
    + (x.x3 - y.x3) * (x.x3 - y.x3)

/-- Twice the usual conformal point of `x`. -/
def point (x : P3) : V5 :=
  ⟨2 * x.x1, 2 * x.x2, 2 * x.x3, nsq x - 1, nsq x + 1⟩

/-- Twice the usual conformal vector of the sphere with centre `c` and
    radius `r`. Only `r * r` enters. -/
def sphere (c : P3) (r : Int) : V5 :=
  ⟨2 * c.x1, 2 * c.x2, 2 * c.x3, nsq c - r * r - 1, nsq c - r * r + 1⟩

/-- The null vector `e- + e+` (point at infinity). -/
def einf : V5 := ⟨0, 0, 0, 1, 1⟩

/-- The null vector `e- - e+`, twice the usual origin vector. -/
def eorg : V5 := ⟨0, 0, 0, -1, 1⟩

/-- Componentwise sum. -/
def add (a b : V5) : V5 :=
  ⟨a.a1 + b.a1, a.a2 + b.a2, a.a3 + b.a3, a.ap + b.ap, a.am + b.am⟩

/-- Componentwise difference. -/
def sub (a b : V5) : V5 :=
  ⟨a.a1 - b.a1, a.a2 - b.a2, a.a3 - b.a3, a.ap - b.ap, a.am - b.am⟩

/-- Componentwise multiplication by an integer. -/
def smul (k : Int) (a : V5) : V5 :=
  ⟨k * a.a1, k * a.a2, k * a.a3, k * a.ap, k * a.am⟩

/-- The point of Z^3 with third coordinate zero lying over a planar point. -/
def embed (p : Point2) : P3 := ⟨p.x, p.y, 0⟩

/-! ## Arithmetic helpers -/

private theorem two_mul_two (a b : Int) : (2 * a) * (2 * b) = 4 * (a * b) := by
  rw [Int.mul_assoc, Int.mul_left_comm a 2 b, ← Int.mul_assoc]
  rfl

private theorem sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
  simp only [Int.mul_sub, Int.sub_mul]
  have h : b * a = a * b := Int.mul_comm b a
  omega

private theorem tail_diff (m n : Int) :
    (m - 1) * (n - 1) - (m + 1) * (n + 1) = -2 * m - 2 * n := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.one_mul, Int.mul_one]
  omega

/-! ## Pairing identities -/

/-- For all points `x, y` of Z^3, the pairing of their conformal vectors is
    `-2` times their squared Euclidean distance. -/
theorem point_pairing (x y : P3) :
    bilin (point x) (point y) = -2 * dist2 x y := by
  have h := tail_diff (nsq x) (nsq y)
  simp only [bilin, point, two_mul_two]
  simp only [dist2, sq_sub]
  unfold nsq at h ⊢
  omega

/-- Every conformal point is a null vector: `bilin (point x) (point x) = 0`. -/
theorem point_null (x : P3) : bilin (point x) (point x) = 0 := by
  rw [point_pairing]
  simp only [dist2, Int.sub_self, Int.mul_zero, Int.add_zero]

/-- For all points `x`, centres `c` and integers `r`, the pairing of the point
    with the sphere is `-2 * (dist2 x c - r * r)`. -/
theorem sphere_pairing (x c : P3) (r : Int) :
    bilin (point x) (sphere c r) = -2 * (dist2 x c - r * r) := by
  have h := tail_diff (nsq x) (nsq c - r * r)
  simp only [bilin, point, sphere, two_mul_two]
  simp only [dist2, sq_sub]
  unfold nsq at h ⊢
  omega

/-- For every centre `c` and integer `r`, the sphere vector pairs with itself
    to `4 * (r * r)`. -/
theorem sphere_norm (c : P3) (r : Int) :
    bilin (sphere c r) (sphere c r) = 4 * (r * r) := by
  have h := tail_diff (nsq c - r * r) (nsq c - r * r)
  simp only [bilin, sphere, two_mul_two]
  unfold nsq at h ⊢
  omega

/-! ## Membership -/

/-- `x` lies in the closed ball (`dist2 x c ≤ r * r`) if and only if the
    pairing of `point x` with `sphere c r` is nonnegative. -/
theorem membership (x c : P3) (r : Int) :
    dist2 x c ≤ r * r ↔ 0 ≤ bilin (point x) (sphere c r) := by
  rw [sphere_pairing]
  constructor <;> intro h <;> omega

/-- `x` lies in the open ball (`dist2 x c < r * r`) if and only if the pairing
    of `point x` with `sphere c r` is positive. -/
theorem membership_strict (x c : P3) (r : Int) :
    dist2 x c < r * r ↔ 0 < bilin (point x) (sphere c r) := by
  rw [sphere_pairing]
  constructor <;> intro h <;> omega

/-- `x` lies on the sphere (`dist2 x c = r * r`) if and only if the pairing of
    `point x` with `sphere c r` is zero. -/
theorem membership_boundary (x c : P3) (r : Int) :
    dist2 x c = r * r ↔ bilin (point x) (sphere c r) = 0 := by
  rw [sphere_pairing]
  constructor <;> intro h <;> omega

/-! ## Null basis vectors and decompositions -/

/-- `einf` is a null vector. -/
theorem einf_null : bilin einf einf = 0 := by decide

/-- `eorg` is a null vector. -/
theorem eorg_null : bilin eorg eorg = 0 := by decide

/-- The two null vectors `einf` and `eorg` pair to `-2`. -/
theorem einf_eorg_pairing : bilin einf eorg = -2 := by decide

/-- Every conformal point pairs with `einf` to `-2`. -/
theorem point_einf_pairing (x : P3) : bilin (point x) einf = -2 := by
  simp only [bilin, point, einf, Int.mul_zero, Int.mul_one]
  omega

/-- `point x` is the componentwise sum of `(2 x1, 2 x2, 2 x3, 0, 0)`,
    `nsq x` times `einf`, and `eorg`. -/
theorem point_decomposition (x : P3) :
    point x =
      add (add ⟨2 * x.x1, 2 * x.x2, 2 * x.x3, 0, 0⟩ (smul (nsq x) einf)) eorg := by
  simp only [point, add, smul, einf, eorg, V5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `sphere c r` is `point c` minus `r * r` times `einf`, componentwise. -/
theorem sphere_decomposition (c : P3) (r : Int) :
    sphere c r = sub (point c) (smul (r * r) einf) := by
  simp only [sphere, point, sub, smul, einf, V5.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## The form is symmetric and bilinear -/

/-- The form is symmetric. -/
theorem bilin_comm (a b : V5) : bilin a b = bilin b a := by
  simp only [bilin, Int.mul_comm]

/-- The form is additive in its first argument. -/
theorem bilin_add_left (a b c : V5) :
    bilin (add a b) c = bilin a c + bilin b c := by
  simp only [bilin, add, Int.add_mul]
  omega

/-- The form is homogeneous in its first argument. -/
theorem bilin_smul_left (k : Int) (a b : V5) :
    bilin (smul k a) b = k * bilin a b := by
  simp only [bilin, smul, Int.mul_assoc, Int.mul_add, Int.mul_sub]

/-! ## Link to the planar ball field -/

/-- For all planar integer points `p, c` and integers `r`, twice the planar
    ball field `distSq2 p c - r * r` is the negated pairing of the conformal
    vectors of `p` and of the sphere, both placed in the plane `x3 = 0`. -/
theorem ball_field_eq_neg_pairing (c : Point2) (r : Int) (p : Point2) :
    2 * conformalBallSDF c r p = - bilin (point (embed p)) (sphere (embed c) r) := by
  rw [sphere_pairing]
  simp only [conformalBallSDF, distSq2, dist2, embed, Int.sub_self,
    Int.mul_zero, Int.add_zero]
  omega

/-- The two balls `lexBallA` (centre `(0,0)`, radius 2) and `lexBallB` (centre
    `(6,0)`, radius 2) have no common integer point: at every point of Z^2 the
    intersection field is strictly positive. -/
theorem two_ball_disjoint :
    ∀ p : Point2, 0 < csgIntersect lexBallA lexBallB p := by
  intro p
  rcases p with ⟨x, y⟩
  simp only [csgIntersect, lexBallA, lexBallB, conformalBallSDF, distSq2,
    Int.sub_zero]
  have hy : 0 ≤ y * y := by
    if h : 0 ≤ y then
      exact Int.mul_nonneg h h
    else
      have hn : 0 ≤ -y := by omega
      have := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at this
  if hx : x ≤ 2 then
    have h4 : (0 : Int) ≤ 4 := by omega
    have hd : 4 ≤ -(x - 6) := by omega
    have hd0 : 0 ≤ -(x - 6) := by omega
    have hsq := Int.mul_le_mul hd hd h4 hd0
    rw [Int.neg_mul_neg] at hsq
    omega
  else
    have h3 : (3 : Int) ≤ x := by omega
    have h30 : (0 : Int) ≤ 3 := by omega
    have hx0 : 0 ≤ x := by omega
    have hsq := Int.mul_le_mul h3 h3 h30 hx0
    omega

/-! ## Integer span of the two null vectors of the split plane -/

/-- A vector `x` of Z^{1,1} has the form `(a + b, a - b)`, that is
    `a * (1, 1) + b * (1, -1)` with integers `a, b`, if and only if
    `x.u + x.v` is even. -/
theorem witt_span (x : SplitVec) :
    (∃ a b : Int, x = ⟨a + b, a - b⟩) ↔ (x.u + x.v) % 2 = 0 := by
  rcases x with ⟨u, v⟩
  constructor
  · rintro ⟨a, b, h⟩
    simp only [SplitVec.mk.injEq] at h
    show (u + v) % 2 = 0
    omega
  · intro h
    have h' : (u + v) % 2 = 0 := h
    refine ⟨(u + v) / 2, u - (u + v) / 2, ?_⟩
    simp only [SplitVec.mk.injEq]
    constructor <;> omega

end Satori.Conformal
