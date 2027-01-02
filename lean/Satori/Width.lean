/-
  Witness width: the ceiling-logarithm form of the fiber bound.

  1. `clog m` is the least `b` with `m ≤ 2 ^ b`.
  2. A duplicate-free list inside one fiber of an exactly decodable encoding
     with `b`-bit witnesses satisfies `clog length ≤ b`.
  3. The integer projection `linearEnc : ℤ^4 → ℤ^2` has fibers containing
     arbitrarily many points, so no fixed witness width permits exact decoding.
  4. The integer residual `linearWit` separates points of a fiber, and the
     pairs (encoding, residual) are exactly the pairs of matching parity.
-/
import Satori.WitnessEncoding

namespace Satori.Width

open Satori.WitnessEncoding

universe u v

/-! ## 1. Ceiling logarithm in base 2 -/

/-- Search upward from `b`, for at most `fuel` steps, for an exponent `c`
    with `m ≤ 2 ^ c`. -/
private def clogFrom (m : Nat) : Nat → Nat → Nat
  | 0, b => b
  | fuel + 1, b => if m ≤ 2 ^ b then b else clogFrom m fuel (b + 1)

/-- The ceiling of the base-2 logarithm: the least `b` with `m ≤ 2 ^ b`
    (see `clog_spec`). In particular `clog 0 = 0`. -/
def clog (m : Nat) : Nat := clogFrom m m 0

private theorem lt_two_pow_self' (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem clogFrom_least (m : Nat) :
    ∀ (fuel b : Nat), m ≤ 2 ^ (b + fuel) → (∀ c, c < b → 2 ^ c < m) →
      m ≤ 2 ^ clogFrom m fuel b ∧ ∀ c, c < clogFrom m fuel b → 2 ^ c < m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b hTop hBelow
    exact ⟨hTop, hBelow⟩
  | succ n ih =>
    intro b hTop hBelow
    unfold clogFrom
    by_cases h : m ≤ 2 ^ b
    · rw [if_pos h]
      exact ⟨h, hBelow⟩
    · rw [if_neg h]
      apply ih (b + 1)
      · have hExp : b + 1 + n = b + (n + 1) := by omega
        rw [hExp]
        exact hTop
      · intro c hc
        by_cases hcb : c < b
        · exact hBelow c hcb
        · have hEq : c = b := by omega
          rw [hEq]
          omega

private theorem clog_least (m : Nat) :
    m ≤ 2 ^ clog m ∧ ∀ c, c < clog m → 2 ^ c < m := by
  apply clogFrom_least m m 0
  · rw [Nat.zero_add]
    exact Nat.le_of_lt (lt_two_pow_self' m)
  · intro c hc
    exact absurd hc (Nat.not_lt_zero c)

/-- For all natural numbers `m` and `b`: `m ≤ 2 ^ b` if and only if
    `clog m ≤ b`. -/
theorem clog_spec (m b : Nat) : m ≤ 2 ^ b ↔ clog m ≤ b := by
  constructor
  · intro h
    by_cases hb : clog m ≤ b
    · exact hb
    · have hLt : 2 ^ b < m := (clog_least m).2 b (by omega)
      omega
  · intro h
    exact Nat.le_trans (clog_least m).1
      (Nat.pow_le_pow_of_le_right (by decide) h)

/-- Every natural number `m` satisfies `m ≤ 2 ^ clog m`. -/
theorem le_two_pow_clog (m : Nat) : m ≤ 2 ^ clog m :=
  (clog_least m).1

/-- If `b < clog m` then `2 ^ b < m`. -/
theorem two_pow_lt_of_lt_clog (m b : Nat) (h : b < clog m) : 2 ^ b < m :=
  (clog_least m).2 b h

/-- `clog 0 = 0`. -/
theorem clog_zero : clog 0 = 0 := by decide

/-- `clog 1 = 0`. -/
theorem clog_one : clog 1 = 0 := by decide

/-- `clog 2 = 1`. -/
theorem clog_two : clog 2 = 1 := by decide

/-- `clog 5 = 3`. -/
theorem clog_five : clog 5 = 3 := by decide

/-! ## 2. Logarithmic form of the fiber bound -/

/-- Let `enc` be an encoding with `b`-bit witnesses and an exact decoder, and
    let `fiber` be a duplicate-free finite list of elements all encoded to the
    same `g`. Then `clog fiber.length ≤ b`. -/
theorem fiber_bits_lower {L : Type u} {G : Type v} {b : Nat}
    (enc : WitnessedEncoding L G (BitVec b))
    (g : G) (fiber : List L)
    (hNodup : NoDup fiber)
    (hFiber : ∀ x, x ∈ fiber → enc.encode x = g) :
    clog fiber.length ≤ b :=
  (clog_spec fiber.length b).1
    (offshell_fiber_cardinality_le_two_pow enc g fiber hNodup hFiber)

/-! ## 3. No fixed witness width for the integer projection -/

/-- The points `(t, e.1 - t, e.2, 0)` for `t < n`. -/
private def fiberPoints (e : Vec2) : Nat → List Vec4
  | 0 => []
  | n + 1 => ((n : Int), e.1 - (n : Int), e.2, (0 : Int)) :: fiberPoints e n

private theorem fiberPoints_length (e : Vec2) (n : Nat) :
    (fiberPoints e n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fiberPoints, List.length_cons, ih]

private theorem fiberPoints_mem (e : Vec2) (n : Nat) (x : Vec4)
    (hx : x ∈ fiberPoints e n) :
    ∃ t : Nat, t < n ∧ x = ((t : Int), e.1 - (t : Int), e.2, (0 : Int)) := by
  induction n with
  | zero => cases hx
  | succ n ih =>
    cases hx with
    | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
    | tail _ hTail =>
      rcases ih hTail with ⟨t, ht, hEq⟩
      exact ⟨t, Nat.lt_succ_of_lt ht, hEq⟩

private theorem fiberPoints_nodup (e : Vec2) (n : Nat) :
    NoDup (fiberPoints e n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih⟩
    intro hMem
    rcases fiberPoints_mem e n _ hMem with ⟨t, ht, hEq⟩
    have hFirst : (n : Int) = (t : Int) := congrArg Prod.fst hEq
    omega

private theorem fiberPoints_encode (e : Vec2) (n : Nat) (x : Vec4)
    (hx : x ∈ fiberPoints e n) : linearEnc x = e := by
  rcases fiberPoints_mem e n x hx with ⟨t, _, rfl⟩
  rcases e with ⟨e1, e2⟩
  simp only [linearEnc, Prod.mk.injEq]
  constructor <;> omega

/-- Every fiber of `linearEnc` is unboundedly large: for every `e ∈ ℤ^2` and
    every natural number `n` there is a duplicate-free list of `n` points
    `x ∈ ℤ^4`, each with `linearEnc x = e`. -/
theorem linear_fiber_unbounded (e : Vec2) (n : Nat) :
    ∃ fiber : List Vec4,
      NoDup fiber ∧ fiber.length = n ∧ ∀ x, x ∈ fiber → linearEnc x = e :=
  ⟨fiberPoints e n, fiberPoints_nodup e n, fiberPoints_length e n,
    fiberPoints_encode e n⟩

/-- For every width `b` there are no witness map `w : ℤ^4 → BitVec b` and
    decoder `D : ℤ^2 → BitVec b → ℤ^4` with `D (linearEnc x) (w x) = x` for
    all `x`. -/
theorem linear_no_fixed_width (b : Nat) :
    ¬ ∃ (w : Vec4 → BitVec b) (D : Vec2 → BitVec b → Vec4),
      ∀ x : Vec4, D (linearEnc x) (w x) = x := by
  rcases linear_fiber_unbounded (0, 0) (2 ^ b + 1) with
    ⟨fiber, hNodup, hLength, hFiber⟩
  exact offshell_witness_bits_impossible_below_fiber
    linearEnc (0, 0) fiber hNodup hFiber (by omega)

/-! ## 4. The integer residual -/

/-- If `linearEnc x = linearEnc y`, then `linearWit x = linearWit y` if and
    only if `x = y`. -/
theorem residual_determines (x y : Vec4) (he : linearEnc x = linearEnc y) :
    linearWit x = linearWit y ↔ x = y := by
  constructor
  · intro hw
    exact witnessed_encoding_injective linearWitnessedEncoding he hw
  · intro h
    rw [h]

/-- For every `x ∈ ℤ^4`, each coordinate of `linearEnc x` has the same parity
    as the corresponding coordinate of `linearWit x`. -/
theorem residual_parity (x : Vec4) :
    ((linearEnc x).1 - (linearWit x).1) % 2 = 0 ∧
    ((linearEnc x).2 - (linearWit x).2) % 2 = 0 := by
  simp only [linearEnc, linearWit]
  constructor <;> omega

/-- Converse of `residual_parity`: if `e, w ∈ ℤ^2` have equal parity in each
    coordinate, then some `x ∈ ℤ^4` has `linearEnc x = e` and
    `linearWit x = w`. -/
theorem residual_parity_converse (e w : Vec2)
    (h1 : (e.1 - w.1) % 2 = 0) (h2 : (e.2 - w.2) % 2 = 0) :
    ∃ x : Vec4, linearEnc x = e ∧ linearWit x = w := by
  refine ⟨linearDec e w, ?_, ?_⟩
  · rcases e with ⟨e1, e2⟩
    rcases w with ⟨w1, w2⟩
    simp only [linearEnc, linearDec, Prod.mk.injEq] at h1 h2 ⊢
    constructor <;> omega
  · rcases e with ⟨e1, e2⟩
    rcases w with ⟨w1, w2⟩
    simp only [linearWit, linearDec, Prod.mk.injEq] at h1 h2 ⊢
    constructor <;> omega

end Satori.Width
