/-
  The left action on the Hopf map.

  `Satori.HopfSymbolicDynamics` shows that `hopfMap q`, read as a pure
  quaternion, equals `q · i · q̄`, and that right multiplication by a unit
  phase `c + s i` does not change it. This module records what multiplication
  on the left does: it conjugates the image, `p ↦ a · p · ā`.

  All identities hold for every integral quaternion, with no unit-norm
  assumption. For a quaternion `a` that is not a unit, `p ↦ a · p · ā`
  multiplies the squared length by `(normSq a)²`.
-/

import Satori.HopfSymbolicDynamics

namespace Satori.Rotation

open Satori.HopfSymbolicDynamics

/-- The pure quaternion `0 + v.x i + v.y j + v.z k` of a vector `v`. -/
def pure (v : Vec3) : Quat :=
  ⟨0, v.x, v.y, v.z⟩

/-- The `i, j, k` components of `a · v · ā`, where `v` is read as a pure
    quaternion. -/
def act (a : Quat) (v : Vec3) : Vec3 :=
  ⟨(mul (mul a (pure v)) (conj a)).x,
   (mul (mul a (pure v)) (conj a)).y,
   (mul (mul a (pure v)) (conj a)).z⟩

/-- Left multiplication by `a`, applied `n` times to `q`. -/
def iter (a : Quat) : Nat → Quat → Quat
  | 0, q => q
  | n + 1, q => mul a (iter a n q)

/-- The map `p ↦ a · p · ā`, applied `n` times to `p`. -/
def conjIter (a : Quat) : Nat → Quat → Quat
  | 0, p => p
  | n + 1, p => mul (mul a (conjIter a n p)) (conj a)

/-! ## Quaternion algebra used below -/

private def scalar (n : Int) : Quat :=
  ⟨n, 0, 0, 0⟩

private theorem mul_assoc' (a b c : Quat) :
    mul (mul a b) c = mul a (mul b c) := by
  rcases a with ⟨aw, ax, ay, az⟩
  rcases b with ⟨bw, bx, by_, bz⟩
  rcases c with ⟨cw, cx, cy, cz⟩
  simp only [mul, Quat.mk.injEq,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem conj_mul' (a b : Quat) :
    conj (mul a b) = mul (conj b) (conj a) := by
  rcases a with ⟨aw, ax, ay, az⟩
  rcases b with ⟨bw, bx, by_, bz⟩
  simp only [conj, mul, Quat.mk.injEq,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add, Int.neg_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Int.mul_comm bw, Int.mul_comm bx, Int.mul_comm by_, Int.mul_comm bz]
    try omega

private theorem conj_conj' (a : Quat) : conj (conj a) = a := by
  rcases a with ⟨w, x, y, z⟩
  simp only [conj, Int.neg_neg]

private theorem conj_pure (v : Vec3) : conj (pure v) = neg (pure v) := by
  simp only [conj, neg, pure, Int.neg_zero]

private theorem neg_mul' (a b : Quat) : mul (neg a) b = neg (mul a b) := by
  rcases a with ⟨aw, ax, ay, az⟩
  rcases b with ⟨bw, bx, by_, bz⟩
  simp only [neg, mul, Quat.mk.injEq, Int.neg_mul]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem mul_neg' (a b : Quat) : mul a (neg b) = neg (mul a b) := by
  rcases a with ⟨aw, ax, ay, az⟩
  rcases b with ⟨bw, bx, by_, bz⟩
  simp only [neg, mul, Quat.mk.injEq, Int.mul_neg]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem mul_conj_self (a : Quat) :
    mul a (conj a) = scalar (normSq a) := by
  rcases a with ⟨w, x, y, z⟩
  simp only [mul, conj, scalar, normSq, Quat.mk.injEq, Int.mul_neg]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [Int.mul_comm x w, Int.mul_comm z y]; omega
  · rw [Int.mul_comm y w, Int.mul_comm z x]; omega
  · rw [Int.mul_comm z w, Int.mul_comm y x]; omega

private theorem mul_scalar_comm (a : Quat) (n : Int) :
    mul a (scalar n) = mul (scalar n) a := by
  rcases a with ⟨w, x, y, z⟩
  simp only [mul, scalar, Quat.mk.injEq, Int.mul_zero, Int.zero_mul,
    Int.add_zero, Int.zero_add, Int.sub_zero]
  exact ⟨Int.mul_comm _ _, Int.mul_comm _ _, Int.mul_comm _ _, Int.mul_comm _ _⟩

private theorem scalar_mul_scalar (m n : Int) :
    mul (scalar m) (scalar n) = scalar (m * n) := by
  simp only [mul, scalar, Int.mul_zero, Int.zero_mul,
    Int.add_zero, Int.sub_zero]

private theorem normSq_conj (a : Quat) : normSq (conj a) = normSq a := by
  rcases a with ⟨w, x, y, z⟩
  simp only [normSq, conj, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem normSq_pure (v : Vec3) : normSq (pure v) = hopfNormSq v := by
  simp only [normSq, pure, hopfNormSq, Int.mul_zero, Int.zero_add]

/-! ## The left action -/

/-- For every integral quaternion `q`, the Hopf image of `q`, read as a pure
    quaternion, equals `q · i · q̄`. This restates
    `hopf_eq_quat_conjugation` using `pure`. -/
theorem hopf_pure (q : Quat) :
    pure (hopfMap q) = mul (mul q quatI) (conj q) :=
  (hopf_eq_quat_conjugation q).symm

/-- For all integral quaternions `a` and `q`, with `p(q)` the Hopf image of `q`
    as a pure quaternion, `p(a · q) = a · p(q) · ā`. -/
theorem hopf_left_equivariance (a q : Quat) :
    pure (hopfMap (mul a q)) = mul (mul a (pure (hopfMap q))) (conj a) := by
  rw [hopf_pure (mul a q), hopf_pure q, conj_mul' a q]
  simp only [mul_assoc']

/-- For every integral quaternion `a` and vector `v`, the real part of
    `a · v · ā` is zero, where `v` is read as a pure quaternion. -/
theorem conj_act_pure (a : Quat) (v : Vec3) :
    (mul (mul a (pure v)) (conj a)).w = 0 := by
  have h : conj (mul (mul a (pure v)) (conj a)) =
      neg (mul (mul a (pure v)) (conj a)) := by
    rw [conj_mul', conj_conj', conj_mul', conj_pure, neg_mul', mul_neg',
      mul_assoc']
  have hw : (mul (mul a (pure v)) (conj a)).w =
      -(mul (mul a (pure v)) (conj a)).w := congrArg Quat.w h
  omega

/-- For every integral quaternion `a` and vector `v`, `a · v · ā` is the pure
    quaternion of the vector `act a v`. -/
theorem conj_act_eq_pure (a : Quat) (v : Vec3) :
    mul (mul a (pure v)) (conj a) = pure (act a v) := by
  have key : ∀ p : Quat, p.w = 0 → p = pure ⟨p.x, p.y, p.z⟩ := by
    intro p hp
    rcases p with ⟨w, x, y, z⟩
    subst hp
    rfl
  exact key _ (conj_act_pure a v)

/-- For all integral quaternions `a` and `q`, the Hopf image of `a · q` is the
    vector obtained from the Hopf image of `q` by `v ↦ a · v · ā`. -/
theorem hopf_map_mul_left (a q : Quat) :
    hopfMap (mul a q) = act a (hopfMap q) := by
  have h := (hopf_left_equivariance a q).trans (conj_act_eq_pure a (hopfMap q))
  exact congrArg (fun p : Quat => (⟨p.x, p.y, p.z⟩ : Vec3)) h

/-- The quaternion squared norm is multiplicative: for all integral
    quaternions `a` and `b`, `normSq (a · b) = normSq a * normSq b`. -/
theorem norm_mul (a b : Quat) :
    normSq (mul a b) = normSq a * normSq b := by
  have h : scalar (normSq (mul a b)) = scalar (normSq b * normSq a) := by
    rw [← mul_conj_self (mul a b), conj_mul', mul_assoc',
      ← mul_assoc' b (conj b) (conj a), mul_conj_self b,
      ← mul_assoc' a, mul_scalar_comm, mul_assoc', mul_conj_self a,
      scalar_mul_scalar]
  rw [Int.mul_comm (normSq a)]
  exact congrArg Quat.w h

/-- For every integral quaternion `a` and vector `v`, the squared norm of
    `a · v · ā` equals `(normSq a)² * (v.x² + v.y² + v.z²)`. -/
theorem conj_act_norm (a : Quat) (v : Vec3) :
    normSq (mul (mul a (pure v)) (conj a)) = (normSq a) ^ 2 * hopfNormSq v := by
  rw [norm_mul, norm_mul, normSq_conj, normSq_pure]
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (hopfNormSq v)]

/-- For all integral quaternions `a`, `q` and every natural number `n`, the
    Hopf image (as a pure quaternion) of `q` multiplied `n` times on the left
    by `a` equals the map `p ↦ a · p · ā` applied `n` times to the Hopf image
    of `q`. -/
theorem hopf_iter_left_equivariance (a q : Quat) (n : Nat) :
    pure (hopfMap (iter a n q)) = conjIter a n (pure (hopfMap q)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter, conjIter]
    rw [hopf_left_equivariance, ih]

/-- With `a = j = (0, 0, 1, 0)`, a quaternion of squared norm `1`, and
    `q = (1, 2, 3, 4)`: the Hopf image of `q` is `(-20, 20, 10)`, the Hopf
    image of `j · q` is `(20, 20, -10)`, and the two differ. So left
    multiplication, unlike right multiplication by a unit phase, can move the
    image point. -/
theorem hopf_left_action_moves_image :
    let a : Quat := ⟨0, 0, 1, 0⟩
    let q : Quat := ⟨1, 2, 3, 4⟩
    normSq a = 1 ∧
    hopfMap q = ⟨-20, 20, 10⟩ ∧
    hopfMap (mul a q) = ⟨20, 20, -10⟩ ∧
    hopfMap (mul a q) ≠ hopfMap q := by
  decide

end Satori.Rotation
