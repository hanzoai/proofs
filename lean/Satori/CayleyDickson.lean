/-
  Zen 8 / Satori — Cayley–Dickson Tower & Exact Sedenion Zero-Divisor Obstruction

  Pure Lean 4.14.0 (zero external dependencies) formalization of Spec §3 & §8:
    - Exact recursive Cayley–Dickson doubling over `Int`:
        (a, b) * (c, d) = (a * c - conj(d) * b, d * a + b * conj(c))
        conj(a, b)      = (conj(a), -b)
        normSq(a, b)    = normSq(a) + normSq(b)
    - Tower: Int (dim 1) → ComplexZ (dim 2) → QuatZ (dim 4)
             → OctZ (dim 8) → SedZ (dim 16)
    - Machine-checked theorems (complete proofs, zero external dependencies):
        1. `quat_mul_assoc`                    : universal associativity in H
        2. `quat_non_commutative`              : i * j ≠ j * i in H
        3. `oct_not_associative`               : (e1 * e2) * e4 ≠ e1 * (e2 * e4) in O
        4. `sedenion_zero_divisor_explicit`    : (e3 + e10) * (e6 - e15) = 0 with normSq = 2
        5. `sedenion_zero_divisor_obstruction` : ∃ a b, normSq a > 0 ∧ normSq b > 0 ∧ a * b = 0
        6. `sedenion_norm_not_multiplicative`  : ∃ a b, normSq (a * b) ≠ normSq a * normSq b

  Cross-checked against Z3 5.5.0 SMT-LIB2 proof:
    satori/geometry/cayley-dickson/sedenion_zero_divisor.smt2
-/

namespace Satori.CayleyDickson

/-- Generic Cayley–Dickson doubling pair `(lo, hi)`. -/
structure CD (α : Type) where
  lo : α
  hi : α
  deriving DecidableEq, Repr

/-- Exact algebraic operations for each rung of the Cayley–Dickson tower over `Int`. -/
class CDAlg (α : Type) where
  zero   : α
  one    : α
  add    : α → α → α
  sub    : α → α → α
  neg    : α → α
  conj   : α → α
  mul    : α → α → α
  normSq : α → Int

instance : CDAlg Int where
  zero   := 0
  one    := 1
  add    := (· + ·)
  sub    := (· - ·)
  neg    := (- ·)
  conj   := id
  mul    := (· * ·)
  normSq := fun x => x * x

instance {α : Type} [CDAlg α] : CDAlg (CD α) where
  zero   := ⟨CDAlg.zero, CDAlg.zero⟩
  one    := ⟨CDAlg.one, CDAlg.zero⟩
  add    := fun x y => ⟨CDAlg.add x.lo y.lo, CDAlg.add x.hi y.hi⟩
  sub    := fun x y => ⟨CDAlg.sub x.lo y.lo, CDAlg.sub x.hi y.hi⟩
  neg    := fun x => ⟨CDAlg.neg x.lo, CDAlg.neg x.hi⟩
  conj   := fun x => ⟨CDAlg.conj x.lo, CDAlg.neg x.hi⟩
  mul    := fun x y =>
    ⟨CDAlg.sub (CDAlg.mul x.lo y.lo) (CDAlg.mul (CDAlg.conj y.hi) x.hi),
     CDAlg.add (CDAlg.mul y.hi x.lo) (CDAlg.mul x.hi (CDAlg.conj y.lo))⟩
  normSq := fun x => CDAlg.normSq x.lo + CDAlg.normSq x.hi

/-- Dimension 2: Gaussian integers `C = CD(Z)`. -/
abbrev ComplexZ := CD Int
/-- Dimension 4: Lipschitz quaternions `H = CD(C)`. -/
abbrev QuatZ    := CD ComplexZ
/-- Dimension 8: Integral octonions `O = CD(H)`. -/
abbrev OctZ     := CD QuatZ
/-- Dimension 16: Integral sedenions `S = CD(O)`. -/
abbrev SedZ     := CD OctZ

/-! ## Canonical Basis Elements -/

def hE0 : QuatZ := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
def hE1 : QuatZ := ⟨⟨0, 1⟩, ⟨0, 0⟩⟩
def hE2 : QuatZ := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
def hE3 : QuatZ := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩

def oE0 : OctZ := ⟨hE0, CDAlg.zero⟩
def oE1 : OctZ := ⟨hE1, CDAlg.zero⟩
def oE2 : OctZ := ⟨hE2, CDAlg.zero⟩
def oE3 : OctZ := ⟨hE3, CDAlg.zero⟩
def oE4 : OctZ := ⟨CDAlg.zero, hE0⟩
def oE5 : OctZ := ⟨CDAlg.zero, hE1⟩
def oE6 : OctZ := ⟨CDAlg.zero, hE2⟩
def oE7 : OctZ := ⟨CDAlg.zero, hE3⟩

def sE3  : SedZ := ⟨oE3, CDAlg.zero⟩
def sE6  : SedZ := ⟨oE6, CDAlg.zero⟩
def sE10 : SedZ := ⟨CDAlg.zero, oE2⟩
def sE15 : SedZ := ⟨CDAlg.zero, oE7⟩

/-- Canonical sedenion zero-divisor factor `a = e3 + e10`. -/
def sedZeroDivA : SedZ := CDAlg.add sE3 sE10

/-- Canonical sedenion zero-divisor factor `b = e6 - e15`. -/
def sedZeroDivB : SedZ := CDAlg.sub sE6 sE15

/-! ## Pure-Kernel Integer Monomial Normalizers for Quaternion Associativity -/

private theorem m_yzx (x y z : Int) : y * (z * x) = x * (y * z) := by
  rw [Int.mul_comm z x, ← Int.mul_assoc, Int.mul_comm y x, Int.mul_assoc]

private theorem m_zxy (x y z : Int) : z * (x * y) = x * (y * z) := by
  rw [Int.mul_comm z (x * y), Int.mul_assoc]

private theorem m_zyx (x y z : Int) : z * (y * x) = x * (y * z) := by
  rw [Int.mul_comm y x, Int.mul_comm z (x * y), Int.mul_assoc]

private theorem m_xzy (x y z : Int) : x * (z * y) = x * (y * z) := by
  rw [Int.mul_comm z y]

private theorem m_yxz (x y z : Int) : y * (x * z) = x * (y * z) := by
  rw [← Int.mul_assoc, Int.mul_comm y x, Int.mul_assoc]

/-! ## Machine-Checked Algebraic Tower Properties & Obstructions -/

/-- **Theorem (Quaternion Associativity):** Multiplication in `QuatZ` is
    universally associative across all integral quaternions. -/
theorem quat_mul_assoc (x y z : QuatZ) :
    CDAlg.mul (CDAlg.mul x y) z = CDAlg.mul x (CDAlg.mul y z) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  simp only [CDAlg.mul, CDAlg.add, CDAlg.sub, CDAlg.neg, CDAlg.conj, id, CD.mk.injEq,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg,
    Int.neg_neg, Int.mul_assoc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [
      m_yzx x0, m_yzx x1, m_yzx x2, m_yzx x3,
      m_zxy x0, m_zxy x1, m_zxy x2, m_zxy x3,
      m_zyx x0, m_zyx x1, m_zyx x2, m_zyx x3,
      m_xzy x0, m_xzy x1, m_xzy x2, m_xzy x3,
      m_yxz x0, m_yxz x1, m_yxz x2, m_yxz x3
    ]
    omega

/-- **Theorem (Quaternion Non-Commutativity):** `i * j ≠ j * i` in `QuatZ`. -/
theorem quat_non_commutative :
    ∃ x y : QuatZ, CDAlg.mul x y ≠ CDAlg.mul y x :=
  ⟨hE1, hE2, by decide⟩

/-- **Theorem (Octonion Non-Associativity):** Associativity fails at dimension 8:
    `(e1 * e2) * e4 ≠ e1 * (e2 * e4)` in `OctZ`. -/
theorem oct_not_associative :
    ∃ x y z : OctZ,
      CDAlg.mul (CDAlg.mul x y) z ≠ CDAlg.mul x (CDAlg.mul y z) :=
  ⟨oE1, oE2, oE4, by decide⟩

/-- **Theorem (Exact Sedenion Zero-Divisor Witness):**
    `a = e3 + e10` and `b = e6 - e15` have squared norm `2` each, yet `a * b = 0`. -/
theorem sedenion_zero_divisor_explicit :
    CDAlg.normSq sedZeroDivA = 2 ∧
    CDAlg.normSq sedZeroDivB = 2 ∧
    CDAlg.mul sedZeroDivA sedZeroDivB = CDAlg.zero := by
  decide

/-- **Theorem (Sedenion Zero-Divisor Obstruction):** At dimension 16, the
    Cayley–Dickson algebra admits non-zero zero divisors. -/
theorem sedenion_zero_divisor_obstruction :
    ∃ a b : SedZ,
      0 < CDAlg.normSq a ∧
      0 < CDAlg.normSq b ∧
      CDAlg.mul a b = CDAlg.zero :=
  ⟨sedZeroDivA, sedZeroDivB, by decide⟩

/-- **Theorem (Failure of Norm Multiplicativity in Sedenions):**
    `‖a * b‖² ≠ ‖a‖² · ‖b‖²` at dimension 16, confirming Hurwitz's theorem boundary
    for algebraic representation design (Spec §3). -/
theorem sedenion_norm_not_multiplicative :
    ∃ a b : SedZ,
      CDAlg.normSq (CDAlg.mul a b) ≠ CDAlg.normSq a * CDAlg.normSq b :=
  ⟨sedZeroDivA, sedZeroDivB, by decide⟩

end Satori.CayleyDickson
