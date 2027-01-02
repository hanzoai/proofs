/-
  Satori.Phase: polynomial identities for the Hopf map with no side conditions.

  The map `hopfMap` of `Satori.HopfSymbolicDynamics` is the polynomial formula
  of the Hopf map (the complex Hopf fibration S^1 → S^3 → S^2 in quaternion
  coordinates), evaluated on integer quaternions. No sphere, fiber or fibration
  is formalized here. (The quaternionic Hopf fibration is a different map,
  S^3 → S^7 → S^4.)

  The existing theorem `hopf_fiber_invariance` assumes `c * c + s * s = 1` over
  `Int`, which has only four solutions. Apart from
  `hopf_fiber_invariance_of_scaling`, which has the statement of that theorem and
  keeps its hypothesis, the identities below hold for all integer arguments.
  Quaternions here (`Quat`) have integer coordinates.

  Transfer principle (a standard algebraic fact, not formalized in this file):
  an identity between integer polynomials that holds for all integer arguments
  holds in every commutative ring. In particular it holds over the real numbers,
  where `hopf_phase_scaling` gives invariance under every unit phase.

  Only Lean core is used.
-/
import Satori.HopfSymbolicDynamics

namespace Satori.Phase

open Satori.HopfSymbolicDynamics

private theorem two_mul_add (u : Int) : 2 * u = u + u := by omega

/-- Componentwise multiplication of an integer 3-vector by an integer. -/
def scale (k : Int) (v : Vec3) : Vec3 :=
  ⟨k * v.x, k * v.y, k * v.z⟩

private theorem scale_one (v : Vec3) : scale 1 v = v := by
  rcases v with ⟨x, y, z⟩
  simp only [scale, Int.one_mul]

/-- Right multiplication by the phase `c + s i` multiplies the Hopf image by
    `c² + s²`, for every quaternion `q` and all integers `c`, `s`. -/
theorem hopf_phase_scaling (q : Quat) (c s : Int) :
    hopfMap (mul q (phaseRotor c s)) = scale (c * c + s * s) (hopfMap q) := by
  rcases q with ⟨w, x, y, z⟩
  simp only [hopfMap, mul, phaseRotor, scale, Vec3.mk.injEq, two_mul_add,
    Int.mul_zero, Int.add_zero, Int.sub_zero,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The Hopf map is homogeneous of degree two: multiplying all four quaternion
    coordinates by `k` multiplies the image by `k²`. -/
theorem hopf_homogeneous (k w x y z : Int) :
    hopfMap ⟨k * w, k * x, k * y, k * z⟩ = scale (k * k) (hopfMap ⟨w, x, y, z⟩) := by
  simp only [hopfMap, scale, Vec3.mk.injEq, two_mul_add,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- The quaternion squared norm is multiplicative: `N(ab) = N(a) N(b)`
    (Euler's four-square identity). -/
theorem norm_mul (a b : Quat) : normSq (mul a b) = normSq a * normSq b := by
  rcases a with ⟨aw, ax, ay, az⟩
  rcases b with ⟨bw, bx, by_, bz⟩
  simp only [normSq, mul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Left multiplication by `a` multiplies the squared Euclidean norm of the Hopf
    image by `N(a)²`. -/
theorem hopf_left_norm (a q : Quat) :
    hopfNormSq (hopfMap (mul a q)) = (normSq a) ^ 2 * hopfNormSq (hopfMap q) := by
  rw [hopf_sphere_norm, hopf_sphere_norm, norm_mul]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- If `c² + s² = 1`, right multiplication by `c + s i` leaves the Hopf image
    unchanged. This is the statement of `hopf_fiber_invariance`, derived here
    from `hopf_phase_scaling`. -/
theorem hopf_fiber_invariance_of_scaling (q : Quat) (c s : Int)
    (hUnit : c * c + s * s = 1) :
    hopfMap (mul q (phaseRotor c s)) = hopfMap q := by
  rw [hopf_phase_scaling, hUnit, scale_one]

private theorem pythagorean_square (m n : Int) :
    (m * m - n * n) * (m * m - n * n) + (2 * m * n) * (2 * m * n) =
      (m * m + n * n) ^ 2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, two_mul_add]
  simp only [
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- For all integers `m`, `n`, right multiplication by the phase
    `(m² - n²) + (2mn) i` multiplies the Hopf image by `(m² + n²)²`.

    Remark (not formalized): when `(m, n) ≠ (0, 0)`, dividing the phase by
    `m² + n²` gives a rational point of the unit circle, and every rational
    point arises this way. -/
theorem hopf_pythagorean (q : Quat) (m n : Int) :
    hopfMap (mul q (phaseRotor (m * m - n * n) (2 * m * n))) =
      scale ((m * m + n * n) ^ 2) (hopfMap q) := by
  rw [hopf_phase_scaling, pythagorean_square]

/-- Phase rotors multiply like complex numbers:
    `(c + s i)(c' + s' i) = (cc' - ss') + (cs' + sc') i`. -/
theorem phase_rotor_mul (c s c' s' : Int) :
    mul (phaseRotor c s) (phaseRotor c' s') =
      phaseRotor (c * c' - s * s') (c * s' + s * c') := by
  simp only [mul, phaseRotor, Quat.mk.injEq,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero,
    Int.sub_self, and_self]

/-- Any two phase rotors commute. -/
theorem phase_rotor_comm (c s c' s' : Int) :
    mul (phaseRotor c s) (phaseRotor c' s') =
      mul (phaseRotor c' s') (phaseRotor c s) := by
  rw [phase_rotor_mul, phase_rotor_mul, Int.mul_comm c c', Int.mul_comm s s',
    Int.mul_comm c s', Int.mul_comm s c', Int.add_comm (s' * c)]

/-- The rotor `1 + 0 i` is a right identity for quaternion multiplication, so it
    acts trivially on every quaternion. -/
theorem phase_rotor_one (q : Quat) : mul q (phaseRotor 1 0) = q := by
  rcases q with ⟨w, x, y, z⟩
  simp only [mul, phaseRotor, Quat.mk.injEq, Int.mul_zero, Int.mul_one,
    Int.add_zero, Int.zero_add, Int.sub_zero, and_self]

/-- Acting by one phase rotor and then another equals acting once by their
    product. -/
theorem phase_rotor_action (q : Quat) (c s c' s' : Int) :
    mul (mul q (phaseRotor c s)) (phaseRotor c' s') =
      mul q (mul (phaseRotor c s) (phaseRotor c' s')) := by
  rcases q with ⟨w, x, y, z⟩
  simp only [mul, phaseRotor, Quat.mk.injEq,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero, Int.sub_self,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Satori.Phase
