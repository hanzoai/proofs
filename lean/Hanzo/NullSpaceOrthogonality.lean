/-
  Null-Space Orthogonal Subspace Projection (HIP-0019, HIP-1491)

  Exact algebraic proof over any ordered commutative ring `R` (covering `ℤ`, `ℚ`,
  and `ℝ` simultaneously, with an explicit verified instance for `Int`) for the
  null-space weight update projector:
      P_null(Δ) = Δ - Δ U U^T
  where `U ∈ R^{n × r}` has orthonormal columns (`U^T U = I_r`).

  Machine-checked theorems:
  1. Exact orthogonality: `P_null(Δ) U = 0`
  2. Idempotency: `P_null(P_null(Δ)) = P_null(Δ)`
  3. Zero-interference on anchor inputs: `(W + P_null(Δ)) x = W x` for every `x ∈ span(U)`
  4. Frobenius orthogonality: `⟨P_null(Δ), Δ U U^T⟩_F = 0`
  5. Pythagorean decomposition: `‖Δ‖_F^2 = ‖P_null(Δ)‖_F^2 + ‖Δ U U^T‖_F^2`
  6. Non-expansiveness: `‖P_null(Δ)‖_F^2 ≤ ‖Δ‖_F^2`
-/

namespace Hanzo.NullSpaceOrthogonality

/-- Minimal ordered commutative ring interface (satisfied by `Int`, `ℚ`, and `ℝ`). -/
class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  le : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg_self : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  sq_nonneg : ∀ a, le zero (mul a a)

instance : OrderedCommRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  sub := Int.sub
  mul := Int.mul
  le := Int.le
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg_self := fun a => by show a + (-a) = 0; omega
  sub_eq_add_neg := fun a b => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  mul_neg := Int.mul_neg
  neg_mul := Int.neg_mul
  le_refl := Int.le_refl
  le_trans := fun _ _ _ => Int.le_trans
  add_le_add := fun _ _ _ _ => Int.add_le_add
  sq_nonneg := fun a => by
    show (0 : Int) ≤ a * a
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -a := by omega
      have hsq : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← hsq]
      exact Int.mul_nonneg hneg hneg

section Algebra

variable {R : Type} [OrderedCommRing R]

local notation "𝟘" => OrderedCommRing.zero (R := R)
local notation "𝟙" => OrderedCommRing.one (R := R)
local infixl:65 " ⊞ " => OrderedCommRing.add
local infixl:65 " ⊟ " => OrderedCommRing.sub
local infixl:70 " ⊠ " => OrderedCommRing.mul
local infix:50 " ≼ " => OrderedCommRing.le

private theorem sub_self_eq_zero (a : R) : a ⊟ a = 𝟘 := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.add_neg_self]

private theorem sub_zero_eq (a : R) : a ⊟ 𝟘 = a := by
  rw [OrderedCommRing.sub_eq_add_neg]
  have hneg0 : OrderedCommRing.neg (𝟘 : R) = 𝟘 := by
    have h := OrderedCommRing.add_neg_self (𝟘 : R)
    rw [OrderedCommRing.zero_add] at h
    exact h
  rw [hneg0, OrderedCommRing.add_zero]

private theorem right_distrib_sub (a b c : R) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.right_distrib,
      OrderedCommRing.neg_mul, ← OrderedCommRing.sub_eq_add_neg]

private theorem sub_add_cancel (a b : R) : (a ⊟ b) ⊞ b = a := by
  rw [OrderedCommRing.sub_eq_add_neg, OrderedCommRing.add_assoc,
      OrderedCommRing.add_comm (OrderedCommRing.neg b) b,
      OrderedCommRing.add_neg_self, OrderedCommRing.add_zero]

private theorem le_add_of_nonneg (a b : R) (hb : 𝟘 ≼ b) : a ≼ a ⊞ b := by
  have h := OrderedCommRing.add_le_add a a 𝟘 b (OrderedCommRing.le_refl a) hb
  rw [OrderedCommRing.add_zero] at h
  exact h

/-- Finite sum `∑_{i=0}^{n-1} f(i)` in `R`. -/
def sumR : Nat → (Nat → R) → R
  | 0, _ => 𝟘
  | n + 1, f => sumR n f ⊞ f n

private theorem sumR_zero (n : Nat) : sumR n (fun _ => (𝟘 : R)) = 𝟘 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumR, ih, OrderedCommRing.add_zero]

private theorem sumR_congr (n : Nat) (f g : Nat → R) (h : ∀ i < n, f i = g i) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumR_add (n : Nat) (f g : Nat → R) :
    sumR n (fun i => f i ⊞ g i) = sumR n f ⊞ sumR n g := by
  induction n with
  | zero => simp only [sumR, OrderedCommRing.add_zero]
  | succ k ih =>
    simp only [sumR, ih]
    rw [OrderedCommRing.add_assoc, OrderedCommRing.add_assoc]
    have hswap : sumR k g ⊞ (f k ⊞ g k) = f k ⊞ (sumR k g ⊞ g k) := by
      rw [← OrderedCommRing.add_assoc, OrderedCommRing.add_comm (sumR k g) (f k),
          OrderedCommRing.add_assoc]
    rw [hswap]

private theorem sumR_neg (n : Nat) (f : Nat → R) :
    sumR n (fun i => OrderedCommRing.neg (f i)) = OrderedCommRing.neg (sumR n f) := by
  have hsum : sumR n f ⊞ sumR n (fun i => OrderedCommRing.neg (f i)) = 𝟘 := by
    rw [← sumR_add]
    have h0 : sumR n (fun i => f i ⊞ OrderedCommRing.neg (f i)) = sumR n (fun _ => 𝟘) :=
      sumR_congr n _ _ (fun i _ => OrderedCommRing.add_neg_self (f i))
    rw [h0, sumR_zero]
  have hstep : OrderedCommRing.neg (sumR n f) ⊞ (sumR n f ⊞ sumR n (fun i => OrderedCommRing.neg (f i))) =
               OrderedCommRing.neg (sumR n f) ⊞ 𝟘 := by rw [hsum]
  rw [← OrderedCommRing.add_assoc, OrderedCommRing.add_comm (OrderedCommRing.neg (sumR n f)),
      OrderedCommRing.add_neg_self, OrderedCommRing.zero_add, OrderedCommRing.add_zero] at hstep
  exact hstep

private theorem sumR_sub (n : Nat) (f g : Nat → R) :
    sumR n (fun i => f i ⊟ g i) = sumR n f ⊟ sumR n g := by
  have hrew : sumR n (fun i => f i ⊟ g i) = sumR n (fun i => f i ⊞ OrderedCommRing.neg (g i)) :=
    sumR_congr n _ _ (fun i _ => OrderedCommRing.sub_eq_add_neg _ _)
  rw [hrew, sumR_add, sumR_neg, ← OrderedCommRing.sub_eq_add_neg]

private theorem sumR_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumR n (fun i => c ⊠ f i) = c ⊠ sumR n f := by
  induction n with
  | zero => simp only [sumR, OrderedCommRing.mul_zero]
  | succ k ih =>
    simp only [sumR, ih, OrderedCommRing.left_distrib]

private theorem sumR_mul_right (n : Nat) (f : Nat → R) (c : R) :
    sumR n (fun i => f i ⊠ c) = sumR n f ⊠ c := by
  induction n with
  | zero => simp only [sumR, OrderedCommRing.zero_mul]
  | succ k ih =>
    simp only [sumR, ih, OrderedCommRing.right_distrib]

private theorem sumR_swap (m n : Nat) (f : Nat → Nat → R) :
    sumR m (fun i => sumR n (fun j => f i j)) = sumR n (fun j => sumR m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumR, sumR_zero]
  | succ k ih =>
    simp only [sumR, ih, ← sumR_add]

private theorem sumR_nonneg (n : Nat) (f : Nat → R) (h : ∀ i < n, 𝟘 ≼ f i) :
    𝟘 ≼ sumR n f := by
  induction n with
  | zero => exact OrderedCommRing.le_refl 𝟘
  | succ k ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    have hadd := OrderedCommRing.add_le_add 𝟘 (sumR k f) 𝟘 (f k) h1 h2
    rw [OrderedCommRing.zero_add] at hadd
    exact hadd

/-- Kronecker delta `δ_{a, b}` in `R`. -/
def deltaR (a b : Nat) : R := if a = b then 𝟙 else 𝟘

private theorem sumR_delta_right (n : Nat) (f : Nat → R) (a : Nat) (ha : a < n) :
    sumR n (fun b => f b ⊠ deltaR b a) = f a := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumR]
    by_cases hka : k = a
    · subst hka
      have hprev : sumR k (fun b => f b ⊠ deltaR b k) = sumR k (fun _ => 𝟘) := by
        apply sumR_congr
        intro i hi
        have hne : i ≠ k := by omega
        simp [deltaR, hne, OrderedCommRing.mul_zero]
      rw [hprev, sumR_zero, OrderedCommRing.zero_add]
      simp [deltaR, OrderedCommRing.mul_one]
    · have ha' : a < k := by omega
      rw [ih ha']
      simp [deltaR, hka, OrderedCommRing.mul_zero, OrderedCommRing.add_zero]

-- ── Matrix Operations & Null-Space Projector ─────────────────

abbrev Mat (R : Type) := Nat → Nat → R
abbrev Vec (R : Type) := Nat → R

def matMul (k : Nat) (A B : Mat R) : Mat R :=
  fun i j => sumR k (fun t => A i t ⊠ B t j)

def transpose (A : Mat R) : Mat R :=
  fun i j => A j i

def matAdd (A B : Mat R) : Mat R :=
  fun i j => A i j ⊞ B i j

def matSub (A B : Mat R) : Mat R :=
  fun i j => A i j ⊟ B i j

def matVec (n : Nat) (A : Mat R) (x : Vec R) : Vec R :=
  fun i => sumR n (fun j => A i j ⊠ x j)

/-- Orthonormal column basis `U ∈ R^{n × r}`: `U^T U = I_r`. -/
def IsOrthonormal (n r : Nat) (U : Mat R) : Prop :=
  ∀ a < r, ∀ b < r, matMul n (transpose U) U a b = deltaR a b

/-- Projection onto the column span of `U`: `Proj_U(Δ) = (Δ U) U^T`. -/
def projSpan (n r : Nat) (Δ U : Mat R) : Mat R :=
  matMul r (matMul n Δ U) (transpose U)

/-- Null-space orthogonal projector: `P_null(Δ) = Δ - Δ U U^T`. -/
def pNull (n r : Nat) (Δ U : Mat R) : Mat R :=
  matSub Δ (projSpan n r Δ U)

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i<m} ∑_{j<n} A_{ij}^2`. -/
def frobSq (m n : Nat) (A : Mat R) : R :=
  sumR m (fun i => sumR n (fun j => A i j ⊠ A i j))

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i<m} ∑_{j<n} A_{ij} B_{ij}`. -/
def frobInner (m n : Nat) (A B : Mat R) : R :=
  sumR m (fun i => sumR n (fun j => A i j ⊠ B i j))

/-- Key identity: `(Δ U U^T) U = Δ U` when `U^T U = I_r`. -/
private theorem projSpan_mul_U (n r : Nat) (Δ U : Mat R)
    (horth : IsOrthonormal n r U) (i a : Nat) (ha : a < r) :
    matMul n (projSpan n r Δ U) U i a = matMul n Δ U i a := by
  let DU := matMul n Δ U
  change sumR n (fun t => sumR r (fun b => DU i b ⊠ U t b) ⊠ U t a) = DU i a
  have hpull : sumR n (fun t => sumR r (fun b => DU i b ⊠ U t b) ⊠ U t a) =
               sumR n (fun t => sumR r (fun b => (DU i b ⊠ U t b) ⊠ U t a)) :=
    sumR_congr n _ _ (fun t _ => (sumR_mul_right r _ _).symm)
  rw [hpull, sumR_swap]
  have hinner : sumR r (fun b => sumR n (fun t => (DU i b ⊠ U t b) ⊠ U t a)) =
                sumR r (fun b => DU i b ⊠ deltaR b a) := by
    apply sumR_congr
    intro b hb
    have hassoc : sumR n (fun t => (DU i b ⊠ U t b) ⊠ U t a) =
                  sumR n (fun t => DU i b ⊠ (U t b ⊠ U t a)) :=
      sumR_congr n _ _ (fun t _ => OrderedCommRing.mul_assoc _ _ _)
    rw [hassoc, sumR_mul_left]
    have hu := horth b hb a ha
    unfold matMul transpose at hu
    rw [hu]
  rw [hinner]
  exact sumR_delta_right r (fun b => DU i b) a ha

/-- **Theorem 1 (exact orthogonality):** for any orthonormal column basis `U`
    (`U^T U = I_r`), `P_null(Δ) U = 0` entrywise. -/
theorem pNull_orthogonal (n r : Nat) (Δ U : Mat R)
    (horth : IsOrthonormal n r U) (i a : Nat) (ha : a < r) :
    matMul n (pNull n r Δ U) U i a = 𝟘 := by
  unfold matMul pNull matSub
  have hdist : sumR n (fun t => (Δ i t ⊟ projSpan n r Δ U i t) ⊠ U t a) =
               sumR n (fun t => (Δ i t ⊠ U t a) ⊟ (projSpan n r Δ U i t ⊠ U t a)) :=
    sumR_congr n _ _ (fun t _ => right_distrib_sub _ _ _)
  rw [hdist, sumR_sub]
  have hproj := projSpan_mul_U n r Δ U horth i a ha
  unfold matMul at hproj
  rw [hproj, sub_self_eq_zero]

/-- **Theorem 2 (idempotency):** applying the null-space projector twice
    equals applying it once: `P_null(P_null(Δ)) = P_null(Δ)`. -/
theorem pNull_idempotent (n r : Nat) (Δ U : Mat R)
    (horth : IsOrthonormal n r U) (i j : Nat) :
    pNull n r (pNull n r Δ U) U i j = pNull n r Δ U i j := by
  change pNull n r Δ U i j ⊟ sumR r (fun b => matMul n (pNull n r Δ U) U i b ⊠ transpose U b j) =
         pNull n r Δ U i j
  have hzero : sumR r (fun b => matMul n (pNull n r Δ U) U i b ⊠ transpose U b j) = 𝟘 := by
    have hcongr : sumR r (fun b => matMul n (pNull n r Δ U) U i b ⊠ transpose U b j) =
                  sumR r (fun _ => 𝟘) := by
      apply sumR_congr
      intro b hb
      rw [pNull_orthogonal n r Δ U horth i b hb, OrderedCommRing.zero_mul]
    rw [hcongr, sumR_zero]
  rw [hzero, sub_zero_eq]

/-- **Theorem 3 (zero-interference on anchor span):** for ANY weight matrix `W`,
    update `Δ`, and anchor input `x = U c ∈ span(U)`, updating `W` by `P_null(Δ)`
    produces the EXACT same activation output `(W + P_null(Δ)) x = W x`. -/
theorem pNull_zero_interference (n r : Nat) (W Δ U : Mat R) (c : Vec R)
    (horth : IsOrthonormal n r U) (i : Nat) :
    matVec n (matAdd W (pNull n r Δ U)) (matVec r U c) i =
    matVec n W (matVec r U c) i := by
  unfold matVec matAdd
  have hdist : sumR n (fun j => (W i j ⊞ pNull n r Δ U i j) ⊠ sumR r (fun a => U j a ⊠ c a)) =
               sumR n (fun j => W i j ⊠ sumR r (fun a => U j a ⊠ c a)) ⊞
               sumR n (fun j => pNull n r Δ U i j ⊠ sumR r (fun a => U j a ⊠ c a)) := by
    have h1 : sumR n (fun j => (W i j ⊞ pNull n r Δ U i j) ⊠ sumR r (fun a => U j a ⊠ c a)) =
              sumR n (fun j => (W i j ⊠ sumR r (fun a => U j a ⊠ c a)) ⊞
                               (pNull n r Δ U i j ⊠ sumR r (fun a => U j a ⊠ c a))) :=
      sumR_congr n _ _ (fun j _ => OrderedCommRing.right_distrib _ _ _)
    rw [h1, sumR_add]
  rw [hdist]
  have hnull : sumR n (fun j => pNull n r Δ U i j ⊠ sumR r (fun a => U j a ⊠ c a)) = 𝟘 := by
    have hpull : sumR n (fun j => pNull n r Δ U i j ⊠ sumR r (fun a => U j a ⊠ c a)) =
                 sumR n (fun j => sumR r (fun a => (pNull n r Δ U i j ⊠ U j a) ⊠ c a)) := by
      apply sumR_congr
      intro j _
      rw [← sumR_mul_left]
      exact sumR_congr r _ _ (fun a _ => (OrderedCommRing.mul_assoc _ _ _).symm)
    rw [hpull, sumR_swap]
    have h0 : sumR r (fun a => sumR n (fun j => (pNull n r Δ U i j ⊠ U j a) ⊠ c a)) =
              sumR r (fun _ => 𝟘) := by
      apply sumR_congr
      intro a ha
      rw [sumR_mul_right]
      have ho := pNull_orthogonal n r Δ U horth i a ha
      unfold matMul at ho
      rw [ho, OrderedCommRing.zero_mul]
    rw [h0, sumR_zero]
  rw [hnull, OrderedCommRing.add_zero]

/-- **Theorem 4 (Frobenius orthogonality):** the null-space projection `P_null(Δ)`
    is Frobenius-orthogonal to the anchor-span component `Δ U U^T`. -/
theorem pNull_frob_orthogonal (m n r : Nat) (Δ U : Mat R)
    (horth : IsOrthonormal n r U) :
    frobInner m n (pNull n r Δ U) (projSpan n r Δ U) = 𝟘 := by
  unfold frobInner
  have hrow : ∀ i < m, sumR n (fun j => pNull n r Δ U i j ⊠ projSpan n r Δ U i j) = 𝟘 := by
    intro i _
    let DU := matMul n Δ U
    change sumR n (fun j => pNull n r Δ U i j ⊠ sumR r (fun a => DU i a ⊠ U j a)) = 𝟘
    have hpull : sumR n (fun j => pNull n r Δ U i j ⊠ sumR r (fun a => DU i a ⊠ U j a)) =
                 sumR n (fun j => sumR r (fun a => (pNull n r Δ U i j ⊠ U j a) ⊠ DU i a)) := by
      apply sumR_congr
      intro j _
      rw [← sumR_mul_left]
      apply sumR_congr
      intro a _
      rw [OrderedCommRing.mul_comm (DU i a) (U j a), ← OrderedCommRing.mul_assoc]
    rw [hpull, sumR_swap]
    have h0 : sumR r (fun a => sumR n (fun j => (pNull n r Δ U i j ⊠ U j a) ⊠ DU i a)) =
              sumR r (fun _ => 𝟘) := by
      apply sumR_congr
      intro a ha
      rw [sumR_mul_right]
      have ho := pNull_orthogonal n r Δ U horth i a ha
      unfold matMul at ho
      rw [ho, OrderedCommRing.zero_mul]
    rw [h0, sumR_zero]
  have hall : sumR m (fun i => sumR n (fun j => pNull n r Δ U i j ⊠ projSpan n r Δ U i j)) =
              sumR m (fun _ => 𝟘) := sumR_congr m _ _ hrow
  rw [hall, sumR_zero]

/-- **Theorem 5 (Pythagorean Frobenius decomposition):**
    `‖Δ‖_F^2 = ‖P_null(Δ)‖_F^2 + ‖Δ U U^T‖_F^2`. -/
theorem pNull_pythagorean (m n r : Nat) (Δ U : Mat R)
    (horth : IsOrthonormal n r U) :
    frobSq m n Δ = frobSq m n (pNull n r Δ U) ⊞ frobSq m n (projSpan n r Δ U) := by
  let A := pNull n r Δ U
  let B := projSpan n r Δ U
  have hdecomp : ∀ i j, Δ i j = A i j ⊞ B i j := fun i j => (sub_add_cancel (Δ i j) (B i j)).symm
  have hexpand : ∀ i j, Δ i j ⊠ Δ i j =
      ((A i j ⊠ A i j) ⊞ (B i j ⊠ B i j)) ⊞ ((A i j ⊠ B i j) ⊞ (A i j ⊠ B i j)) := by
    intro i j
    rw [hdecomp i j, OrderedCommRing.right_distrib,
        OrderedCommRing.left_distrib, OrderedCommRing.left_distrib,
        OrderedCommRing.mul_comm (B i j) (A i j)]
    rw [OrderedCommRing.add_assoc, OrderedCommRing.add_assoc,
        ← OrderedCommRing.add_assoc (A i j ⊠ B i j) (A i j ⊠ B i j) (B i j ⊠ B i j),
        OrderedCommRing.add_comm ((A i j ⊠ B i j) ⊞ (A i j ⊠ B i j)) (B i j ⊠ B i j),
        ← OrderedCommRing.add_assoc]
  unfold frobSq
  have h1 : sumR m (fun i => sumR n (fun j => Δ i j ⊠ Δ i j)) =
            sumR m (fun i => sumR n (fun j =>
              ((A i j ⊠ A i j) ⊞ (B i j ⊠ B i j)) ⊞ ((A i j ⊠ B i j) ⊞ (A i j ⊠ B i j)))) :=
    sumR_congr m _ _ (fun i _ => sumR_congr n _ _ (fun j _ => hexpand i j))
  rw [h1]
  have hinner : ∀ i < m,
      sumR n (fun j => ((A i j ⊠ A i j) ⊞ (B i j ⊠ B i j)) ⊞ ((A i j ⊠ B i j) ⊞ (A i j ⊠ B i j))) =
      (sumR n (fun j => A i j ⊠ A i j) ⊞ sumR n (fun j => B i j ⊠ B i j)) ⊞
      (sumR n (fun j => A i j ⊠ B i j) ⊞ sumR n (fun j => A i j ⊠ B i j)) := by
    intro i _
    rw [sumR_add, sumR_add, sumR_add]
  rw [sumR_congr m _ _ hinner, sumR_add, sumR_add, sumR_add]
  have horthF : sumR m (fun i => sumR n (fun j => A i j ⊠ B i j)) = 𝟘 :=
    pNull_frob_orthogonal m n r Δ U horth
  rw [horthF, OrderedCommRing.add_zero, OrderedCommRing.add_zero]

/-- **Theorem 6 (non-expansiveness):** projecting any gradient/weight update `Δ`
    into the anchor null space NEVER increases its squared Frobenius norm:
    `‖P_null(Δ)‖_F^2 ≤ ‖Δ‖_F^2`. -/
theorem pNull_non_expansive (m n r : Nat) (Δ U : Mat R)
    (horth : IsOrthonormal n r U) :
    frobSq m n (pNull n r Δ U) ≼ frobSq m n Δ := by
  rw [pNull_pythagorean m n r Δ U horth]
  have hnn : 𝟘 ≼ frobSq m n (projSpan n r Δ U) := by
    unfold frobSq
    exact sumR_nonneg m _ (fun i _ => sumR_nonneg n _ (fun j _ => OrderedCommRing.sq_nonneg _))
  exact le_add_of_nonneg _ _ hnn

end Algebra

end Hanzo.NullSpaceOrthogonality
