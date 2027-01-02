import Satori.CayleyDickson

/-!
# The Cayley–Dickson tower over `Int` at every level

`Level n` is the `n`-th Cayley–Dickson doubling of `Int` (rank `2^n`).
Everything here is about this tower over `Int`, not over an arbitrary base ring.

The module shows that the squared norm on every level is nonnegative and
vanishes only at zero; that for every `n ≥ 4` there are two elements of
positive squared norm whose product is zero, so the squared norm is not
multiplicative there; and, for contrast, that at level 2 (integral quaternions)
the squared norm is multiplicative and there are no zero divisors.

The class `CDAlg` carries no laws, so the facts about `zero` that are needed are
proved here by induction on the level.
-/

namespace Satori.Tower

open Satori.CayleyDickson

/-- `Level 0` is `Int`; `Level (n + 1)` is the doubling of `Level n`. -/
def Level : Nat → Type
  | 0 => Int
  | n + 1 => CD (Level n)

/-- The operations on `Level n`, obtained by applying the doubling instance `n` times. -/
def levelAlg : (n : Nat) → CDAlg (Level n)
  | 0 => (inferInstance : CDAlg Int)
  | n + 1 =>
    have : CDAlg (Level n) := levelAlg n
    (inferInstance : CDAlg (CD (Level n)))

/-- The bundle of operations `levelAlg 4` on `Level 4` equals the operation
    instance on the integer sedenions `SedZ`. -/
theorem level_four_alg : levelAlg 4 = (inferInstance : CDAlg SedZ) := rfl

/-! ## Laws involving zero -/

/-- The identities about `zero` and `normSq` carried through one doubling step. -/
private structure ZeroLaws {α : Type} (A : CDAlg α) : Prop where
  mul_zero : ∀ x : α, A.mul x A.zero = A.zero
  zero_mul : ∀ x : α, A.mul A.zero x = A.zero
  add_zero : ∀ x : α, A.add x A.zero = x
  zero_add : ∀ x : α, A.add A.zero x = x
  sub_zero : ∀ x : α, A.sub x A.zero = x
  conj_zero : A.conj A.zero = A.zero
  neg_zero : A.neg A.zero = A.zero
  normSq_zero : A.normSq A.zero = 0
  normSq_nonneg : ∀ x : α, 0 ≤ A.normSq x
  eq_zero_of_normSq : ∀ x : α, A.normSq x = 0 → x = A.zero

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rw [← Int.natAbs_mul_self]
  exact Int.ofNat_nonneg _

private theorem int_laws : ZeroLaws (inferInstance : CDAlg Int) where
  mul_zero := Int.mul_zero
  zero_mul := Int.zero_mul
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  sub_zero := Int.sub_zero
  conj_zero := rfl
  neg_zero := rfl
  normSq_zero := rfl
  normSq_nonneg := int_sq_nonneg
  eq_zero_of_normSq := fun x h => by
    have h' : x * x = 0 := h
    cases Int.mul_eq_zero.mp h' with
    | inl hx => exact hx
    | inr hx => exact hx

private theorem double_laws {α : Type} [A : CDAlg α] (h : ZeroLaws A) :
    ZeroLaws (inferInstance : CDAlg (CD α)) where
  mul_zero := fun x => by
    show CD.mk
        (A.sub (A.mul x.lo A.zero) (A.mul (A.conj A.zero) x.hi))
        (A.add (A.mul A.zero x.lo) (A.mul x.hi (A.conj A.zero)))
      = CD.mk A.zero A.zero
    simp only [h.conj_zero, h.mul_zero, h.zero_mul, h.sub_zero, h.add_zero]
  zero_mul := fun x => by
    show CD.mk
        (A.sub (A.mul A.zero x.lo) (A.mul (A.conj x.hi) A.zero))
        (A.add (A.mul x.hi A.zero) (A.mul A.zero (A.conj x.lo)))
      = CD.mk A.zero A.zero
    simp only [h.mul_zero, h.zero_mul, h.sub_zero, h.add_zero]
  add_zero := fun x => by
    show CD.mk (A.add x.lo A.zero) (A.add x.hi A.zero) = x
    simp only [h.add_zero]
  zero_add := fun x => by
    show CD.mk (A.add A.zero x.lo) (A.add A.zero x.hi) = x
    simp only [h.zero_add]
  sub_zero := fun x => by
    show CD.mk (A.sub x.lo A.zero) (A.sub x.hi A.zero) = x
    simp only [h.sub_zero]
  conj_zero := by
    show CD.mk (A.conj A.zero) (A.neg A.zero) = CD.mk A.zero A.zero
    simp only [h.conj_zero, h.neg_zero]
  neg_zero := by
    show CD.mk (A.neg A.zero) (A.neg A.zero) = CD.mk A.zero A.zero
    simp only [h.neg_zero]
  normSq_zero := by
    show A.normSq A.zero + A.normSq A.zero = 0
    simp only [h.normSq_zero, Int.add_zero]
  normSq_nonneg := fun x => by
    show 0 ≤ A.normSq x.lo + A.normSq x.hi
    exact Int.add_nonneg (h.normSq_nonneg _) (h.normSq_nonneg _)
  eq_zero_of_normSq := fun x hx => by
    have hx' : A.normSq x.lo + A.normSq x.hi = 0 := hx
    have h1 := h.normSq_nonneg x.lo
    have h2 := h.normSq_nonneg x.hi
    have hlo : x.lo = A.zero := h.eq_zero_of_normSq _ (by omega)
    have hhi : x.hi = A.zero := h.eq_zero_of_normSq _ (by omega)
    show x = CD.mk A.zero A.zero
    cases x
    simp only at hlo hhi
    rw [hlo, hhi]

private theorem level_laws : (n : Nat) → ZeroLaws (levelAlg n)
  | 0 => int_laws
  | n + 1 => @double_laws (Level n) (levelAlg n) (level_laws n)

/-- At every level, `x * 0 = 0`. -/
private theorem mul_zero (n : Nat) (x : Level n) :
    (levelAlg n).mul x (levelAlg n).zero = (levelAlg n).zero :=
  (level_laws n).mul_zero x

/-- At every level, `0 * x = 0`. -/
private theorem zero_mul (n : Nat) (x : Level n) :
    (levelAlg n).mul (levelAlg n).zero x = (levelAlg n).zero :=
  (level_laws n).zero_mul x

/-- At every level, `x + 0 = x`. -/
private theorem add_zero (n : Nat) (x : Level n) : (levelAlg n).add x (levelAlg n).zero = x :=
  (level_laws n).add_zero x

/-- At every level, `0 + x = x`. -/
private theorem zero_add (n : Nat) (x : Level n) : (levelAlg n).add (levelAlg n).zero x = x :=
  (level_laws n).zero_add x

/-- At every level, `x - 0 = x`. -/
private theorem sub_zero (n : Nat) (x : Level n) : (levelAlg n).sub x (levelAlg n).zero = x :=
  (level_laws n).sub_zero x

/-- At every level, the conjugate of zero is zero. -/
private theorem conj_zero (n : Nat) : (levelAlg n).conj (levelAlg n).zero = (levelAlg n).zero :=
  (level_laws n).conj_zero

/-- At every level, the negation of zero is zero. -/
private theorem neg_zero (n : Nat) : (levelAlg n).neg (levelAlg n).zero = (levelAlg n).zero :=
  (level_laws n).neg_zero

/-- At every level, the squared norm of zero is `0`. -/
private theorem normSq_zero (n : Nat) : (levelAlg n).normSq (levelAlg n).zero = 0 :=
  (level_laws n).normSq_zero

/-- For every `n` and every `x` in `Level n`, the squared norm of `x` is
    nonnegative. -/
theorem normSq_nonneg (n : Nat) (x : Level n) : 0 ≤ (levelAlg n).normSq x :=
  (level_laws n).normSq_nonneg x

/-- For every `n` and every `x` in `Level n`, if the squared norm of `x` is `0`
    then `x` is zero. -/
theorem eq_zero_of_normSq_eq_zero (n : Nat) (x : Level n)
    (h : (levelAlg n).normSq x = 0) : x = (levelAlg n).zero :=
  (level_laws n).eq_zero_of_normSq x h

/-! ## The embedding into the next level -/

/-- The embedding `x ↦ (x, 0)` of `Level n` into `Level (n + 1)`. -/
def up {n : Nat} (x : Level n) : Level (n + 1) :=
  CD.mk x (levelAlg n).zero

/-- The embedding preserves multiplication. -/
private theorem up_mul (n : Nat) (x y : Level n) :
    up ((levelAlg n).mul x y) = (levelAlg (n + 1)).mul (up x) (up y) := by
  let A := levelAlg n
  show CD.mk (A.mul x y) A.zero =
    CD.mk
      (A.sub (A.mul x y) (A.mul (A.conj A.zero) A.zero))
      (A.add (A.mul A.zero x) (A.mul A.zero (A.conj y)))
  have h : ZeroLaws A := level_laws n
  simp only [h.mul_zero, h.zero_mul, h.sub_zero, h.add_zero]

/-- The embedding preserves zero. -/
private theorem up_zero (n : Nat) : up (levelAlg n).zero = (levelAlg (n + 1)).zero := rfl

/-- The embedding preserves the squared norm. -/
private theorem normSq_up (n : Nat) (x : Level n) :
    (levelAlg (n + 1)).normSq (up x) = (levelAlg n).normSq x := by
  show (levelAlg n).normSq x + (levelAlg n).normSq (levelAlg n).zero = (levelAlg n).normSq x
  rw [normSq_zero, Int.add_zero]

/-! ## Zero divisors from dimension 16 upward -/

private theorem zero_divisors_four_add (k : Nat) :
    ∃ a b : Level (k + 4),
      0 < (levelAlg (k + 4)).normSq a ∧
      0 < (levelAlg (k + 4)).normSq b ∧
      (levelAlg (k + 4)).mul a b = (levelAlg (k + 4)).zero := by
  induction k with
  | zero =>
    have h := sedenion_zero_divisor_explicit
    refine ⟨sedZeroDivA, sedZeroDivB, ?_, ?_, h.2.2⟩
    · show 0 < CDAlg.normSq sedZeroDivA
      rw [h.1]; decide
    · show 0 < CDAlg.normSq sedZeroDivB
      rw [h.2.1]; decide
  | succ k ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    refine ⟨up a, up b, ?_, ?_, ?_⟩
    · exact (normSq_up (k + 4) a).symm ▸ ha
    · exact (normSq_up (k + 4) b).symm ▸ hb
    · exact (up_mul (k + 4) a b).symm.trans ((congrArg up hab).trans (up_zero (k + 4)))

/-- For every `n ≥ 4` there are `a` and `b` in `Level n`, each with positive
    squared norm, such that `a * b` is zero. -/
theorem zero_divisors_from_sixteen (n : Nat) (hn : 4 ≤ n) :
    ∃ a b : Level n,
      0 < (levelAlg n).normSq a ∧
      0 < (levelAlg n).normSq b ∧
      (levelAlg n).mul a b = (levelAlg n).zero := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact zero_divisors_four_add k

/-- For every `n ≥ 4` there are `a` and `b` in `Level n` such that the squared
    norm of `a * b` differs from the product of the squared norms of `a` and `b`. -/
theorem norm_not_multiplicative_from_sixteen (n : Nat) (hn : 4 ≤ n) :
    ∃ a b : Level n,
      (levelAlg n).normSq ((levelAlg n).mul a b) ≠
        (levelAlg n).normSq a * (levelAlg n).normSq b := by
  obtain ⟨a, b, ha, hb, hab⟩ := zero_divisors_from_sixteen n hn
  refine ⟨a, b, ?_⟩
  rw [hab, normSq_zero]
  exact Int.ne_of_lt (Int.mul_pos ha hb)

/-! ## Level 2: integral quaternions -/

/-- For all `x` and `y` in `Level 2` (integral quaternions), the squared norm of
    `x * y` is the product of the squared norms of `x` and `y` (Euler's
    four-square identity). -/
theorem quaternion_norm_multiplicative (x y : Level 2) :
    (levelAlg 2).normSq ((levelAlg 2).mul x y) =
      (levelAlg 2).normSq x * (levelAlg 2).normSq y := by
  change QuatZ at x
  change QuatZ at y
  show CDAlg.normSq (CDAlg.mul x y) = CDAlg.normSq x * CDAlg.normSq y
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases y with ⟨⟨e, f⟩, ⟨g, h⟩⟩
  simp only [CDAlg.normSq, CDAlg.mul, CDAlg.add, CDAlg.sub, CDAlg.neg, CDAlg.conj, id,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- For all `x` and `y` in `Level 2` (integral quaternions), if `x * y` is zero
    then `x` is zero or `y` is zero. -/
theorem quaternion_no_zero_divisors (x y : Level 2)
    (hxy : (levelAlg 2).mul x y = (levelAlg 2).zero) :
    x = (levelAlg 2).zero ∨ y = (levelAlg 2).zero := by
  have h := quaternion_norm_multiplicative x y
  rw [hxy, normSq_zero] at h
  cases Int.mul_eq_zero.mp h.symm with
  | inl hx => exact Or.inl (eq_zero_of_normSq_eq_zero 2 x hx)
  | inr hy => exact Or.inr (eq_zero_of_normSq_eq_zero 2 y hy)

end Satori.Tower
