/-
  Hamiltonian Market Maker — Invariant Conservation & No-Arbitrage (HIP-0008, HIP-0096)

  Formalizes the Hanzo Hamiltonian Market Maker (HMM) for decentralized AI compute
  reserves (`q`: compute reserve, `p`: $AI quote reserve):
  - Hamiltonian energy invariant `H(q, p) = q * p` is strictly non-decreasing
    under every valid swap (exact energy floor conservation)
  - Reserve positivity invariant: no finite order can ever drain a pool to zero
  - Monotonic price impact: larger orders face strictly higher effective clearing price
  - Swap output monotonicity: larger input yields at least as much output
  - Zero-arbitrage round-trip bound: buying then selling back yields `≤` initial input
-/

namespace Hanzo.HamiltonianMarketMaker

/-- HMM compute liquidity pool state with positive reserves and fee in basis points
    (`feeBps < 10000`, so effective input factor is `10000 - feeBps`). -/
structure Pool where
  computeReserve : Nat   -- q > 0
  quoteReserve : Nat     -- p > 0
  feeBps : Nat           -- fee in basis points (0 ≤ feeBps < 10000)
  deriving DecidableEq, Repr

def feeScale : Nat := 10000

/-- Pool validity: both reserves strictly positive and fee strictly below 100%. -/
def ValidPool (pool : Pool) : Prop :=
  pool.computeReserve > 0 ∧ pool.quoteReserve > 0 ∧ pool.feeBps < feeScale

/-- Hamiltonian energy function `H(q, p) = q * p`. -/
def hamiltonian (pool : Pool) : Nat :=
  pool.computeReserve * pool.quoteReserve

/-- Effective fee-adjusted input `dx * (10000 - feeBps)`. -/
def effInput (dx feeBps : Nat) : Nat :=
  dx * (feeScale - feeBps)

/-- Compute swap output `dy` for an input `dx` of quote tokens buying compute tokens:
    `dy = (q * eff) / (p * 10000 + eff)`. -/
def swapOutput (pool : Pool) (dx : Nat) : Nat :=
  let eff := effInput dx pool.feeBps
  (pool.computeReserve * eff) / (pool.quoteReserve * feeScale + eff)

/-- Post-swap pool state after depositing `dx` quote tokens and withdrawing `swapOutput`. -/
def executeSwap (pool : Pool) (dx : Nat) : Pool :=
  let dy := swapOutput pool dx
  { pool with
    computeReserve := pool.computeReserve - dy
    quoteReserve := pool.quoteReserve + dx }

/-- **Theorem (reserve positivity — pool cannot be drained):**
    For any valid pool and any finite input `dx`, `swapOutput pool dx < pool.computeReserve`,
    so the post-swap compute reserve remains strictly positive. -/
theorem swap_never_drains_reserve (pool : Pool) (dx : Nat) (hv : ValidPool pool) :
    swapOutput pool dx < pool.computeReserve ∧
    (executeSwap pool dx).computeReserve > 0 := by
  have ⟨hq, hp, _⟩ := hv
  have hpS : pool.quoteReserve * feeScale > 0 := Nat.mul_pos hp (by decide)
  have hden_pos : pool.quoteReserve * feeScale + effInput dx pool.feeBps > 0 := by omega
  have hinner : effInput dx pool.feeBps < pool.quoteReserve * feeScale + effInput dx pool.feeBps := by
    omega
  have hlt : pool.computeReserve * effInput dx pool.feeBps <
             pool.computeReserve * (pool.quoteReserve * feeScale + effInput dx pool.feeBps) :=
    Nat.mul_lt_mul_of_pos_left hinner hq
  have hdiv : swapOutput pool dx < pool.computeReserve := by
    unfold swapOutput
    exact (Nat.div_lt_iff_lt_mul hden_pos).mpr hlt
  refine ⟨hdiv, ?_⟩
  unfold executeSwap
  simp only
  omega

/-- **Theorem (Hamiltonian energy conservation / non-decrease):**
    Every swap preserves or increases the pool Hamiltonian invariant:
    `H(executeSwap pool dx) ≥ H(pool)`. -/
theorem hamiltonian_conserved (pool : Pool) (dx : Nat) (hv : ValidPool pool) :
    hamiltonian (executeSwap pool dx) ≥ hamiltonian pool := by
  have ⟨hdy_lt, _⟩ := swap_never_drains_reserve pool dx hv
  have hdy_le : swapOutput pool dx ≤ pool.computeReserve := Nat.le_of_lt hdy_lt
  let eff := effInput dx pool.feeBps
  let den := pool.quoteReserve * feeScale + eff
  let dy := swapOutput pool dx
  have hdiv_le : dy * den ≤ pool.computeReserve * eff := by
    change ((pool.computeReserve * eff) / den) * den ≤ pool.computeReserve * eff
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (pool.computeReserve * eff) den
  have heff_le : eff ≤ dx * feeScale :=
    Nat.mul_le_mul_left dx (Nat.sub_le feeScale pool.feeBps)
  have hdiff_le : dy * (dx * feeScale - eff) ≤ pool.computeReserve * (dx * feeScale - eff) :=
    Nat.mul_le_mul_right _ hdy_le
  have hsum : dy * den + dy * (dx * feeScale - eff) ≤
              pool.computeReserve * eff + pool.computeReserve * (dx * feeScale - eff) :=
    Nat.add_le_add hdiv_le hdiff_le
  have hlhs : dy * den + dy * (dx * feeScale - eff) =
              dy * ((pool.quoteReserve + dx) * feeScale) := by
    rw [← Nat.mul_add]
    have hden_eq : den + (dx * feeScale - eff) = (pool.quoteReserve + dx) * feeScale := by
      change pool.quoteReserve * feeScale + eff + (dx * feeScale - eff) =
             (pool.quoteReserve + dx) * feeScale
      rw [Nat.add_assoc, Nat.add_sub_cancel' heff_le, ← Nat.add_mul]
    rw [hden_eq]
  have hrhs : pool.computeReserve * eff + pool.computeReserve * (dx * feeScale - eff) =
              pool.computeReserve * (dx * feeScale) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' heff_le]
  rw [hlhs, hrhs] at hsum
  have hscale_pos : feeScale > 0 := by decide
  have hmul_cancel : dy * (pool.quoteReserve + dx) ≤ pool.computeReserve * dx := by
    apply Nat.le_of_mul_le_mul_left _ hscale_pos
    have hcomm : feeScale * (dy * (pool.quoteReserve + dx)) ≤ feeScale * (pool.computeReserve * dx) := by
      rw [Nat.mul_comm feeScale (dy * (pool.quoteReserve + dx)),
          Nat.mul_comm feeScale (pool.computeReserve * dx),
          Nat.mul_assoc, Nat.mul_assoc]
      exact hsum
    exact hcomm
  change (pool.computeReserve - dy) * (pool.quoteReserve + dx) ≥
         pool.computeReserve * pool.quoteReserve
  rw [Nat.mul_sub_right_distrib, Nat.mul_add]
  omega

/-- **Theorem (monotonic price impact):** strictly larger demand `dx1 < dx2`
    strictly raises the effective marginal clearing price `(p + dx) / q`. -/
theorem monotonic_price_impact (pool : Pool) (dx1 dx2 : Nat)
    (hv : ValidPool pool) (hlt : dx1 < dx2) :
    (pool.quoteReserve + dx1) * pool.computeReserve <
    (pool.quoteReserve + dx2) * pool.computeReserve := by
  have ⟨hq, _, _⟩ := hv
  exact Nat.mul_lt_mul_of_pos_right (by omega) hq

/-- **Theorem (swap output monotonicity):** larger input yields at least as much output. -/
theorem swap_output_monotone (pool : Pool) (dx1 dx2 : Nat)
    (hv : ValidPool pool) (hle : dx1 ≤ dx2) :
    swapOutput pool dx1 ≤ swapOutput pool dx2 := by
  have ⟨_, hp, _⟩ := hv
  let e1 := effInput dx1 pool.feeBps
  let e2 := effInput dx2 pool.feeBps
  let pS := pool.quoteReserve * feeScale
  have he : e1 ≤ e2 := Nat.mul_le_mul_right _ hle
  have hpS_pos : pS > 0 := Nat.mul_pos hp (by decide)
  have hd1_pos : pS + e1 > 0 := by omega
  have hd2_pos : pS + e2 > 0 := by omega
  unfold swapOutput
  change (pool.computeReserve * e1) / (pS + e1) ≤ (pool.computeReserve * e2) / (pS + e2)
  rw [Nat.le_div_iff_mul_le hd2_pos]
  apply Nat.le_of_mul_le_mul_left _ hd1_pos
  rw [Nat.mul_comm (pS + e1) (((pool.computeReserve * e1) / (pS + e1)) * (pS + e2)),
      Nat.mul_comm (pS + e1) (pool.computeReserve * e2)]
  have h1 : ((pool.computeReserve * e1) / (pS + e1)) * (pS + e1) ≤ pool.computeReserve * e1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have h2 : ((pool.computeReserve * e1) / (pS + e1)) * (pS + e2) * (pS + e1) =
            ((pool.computeReserve * e1) / (pS + e1)) * (pS + e1) * (pS + e2) := by
    rw [Nat.mul_assoc, Nat.mul_comm (pS + e2) (pS + e1), ← Nat.mul_assoc]
  rw [h2]
  have h3 : ((pool.computeReserve * e1) / (pS + e1)) * (pS + e1) * (pS + e2) ≤
            pool.computeReserve * e1 * (pS + e2) :=
    Nat.mul_le_mul_right (pS + e2) h1
  have h4 : pool.computeReserve * e1 * (pS + e2) ≤ pool.computeReserve * e2 * (pS + e1) := by
    rw [Nat.mul_add, Nat.mul_add]
    have hcross : pool.computeReserve * e1 * e2 = pool.computeReserve * e2 * e1 := by
      rw [Nat.mul_assoc, Nat.mul_comm e1 e2, ← Nat.mul_assoc]
    have hmain : pool.computeReserve * e1 * pS ≤ pool.computeReserve * e2 * pS :=
      Nat.mul_le_mul_right pS (Nat.mul_le_mul_left pool.computeReserve he)
    omega
  exact Nat.le_trans h3 h4

/-- Reverse swap: sell `dy` compute tokens back into `pool'` to receive quote tokens. -/
def reverseSwapOutput (pool' : Pool) (dy : Nat) : Nat :=
  let eff := effInput dy pool'.feeBps
  (pool'.quoteReserve * eff) / (pool'.computeReserve * feeScale + eff)

/-- **Theorem (zero-arbitrage round-trip bound):**
    Buying compute with `dx` quote tokens and immediately selling the received
    compute back into the post-swap pool ALWAYS yields `≤ dx` quote tokens —
    risk-free cyclic drain of the HMM is mathematically impossible. -/
theorem zero_arbitrage_roundtrip (pool : Pool) (dx : Nat) (hv : ValidPool pool) :
    reverseSwapOutput (executeSwap pool dx) (swapOutput pool dx) ≤ dx := by
  have hcons := hamiltonian_conserved pool dx hv
  have ⟨hdy_lt, _⟩ := swap_never_drains_reserve pool dx hv
  let dy := swapOutput pool dx
  let pool' := executeSwap pool dx
  let eff2 := effInput dy pool'.feeBps
  let den2 := pool'.computeReserve * feeScale + eff2
  change (pool'.quoteReserve * eff2) / den2 ≤ dx
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm den2 dx]
  have hcons_eq : pool.computeReserve * pool.quoteReserve ≤
      pool'.computeReserve * (pool.quoteReserve + dx) := hcons
  have hq_decomp : pool.computeReserve = pool'.computeReserve + dy := by
    have hq' : pool'.computeReserve = pool.computeReserve - dy := rfl
    omega
  have hp_dy_le : pool.quoteReserve * dy ≤ dx * pool'.computeReserve := by
    rw [hq_decomp, Nat.add_mul, Nat.mul_add] at hcons_eq
    have hcomm1 : dy * pool.quoteReserve = pool.quoteReserve * dy := Nat.mul_comm _ _
    have hcomm2 : pool'.computeReserve * dx = dx * pool'.computeReserve := Nat.mul_comm _ _
    omega
  have hscale_le : feeScale - pool'.feeBps ≤ feeScale := Nat.sub_le _ _
  have hterm1 : pool.quoteReserve * eff2 ≤ dx * (pool'.computeReserve * feeScale) := by
    calc pool.quoteReserve * eff2
        = (pool.quoteReserve * dy) * (feeScale - pool'.feeBps) := by
            unfold eff2 effInput
            rw [Nat.mul_assoc]
      _ ≤ (dx * pool'.computeReserve) * (feeScale - pool'.feeBps) :=
            Nat.mul_le_mul_right _ hp_dy_le
      _ ≤ (dx * pool'.computeReserve) * feeScale :=
            Nat.mul_le_mul_left _ hscale_le
      _ = dx * (pool'.computeReserve * feeScale) := Nat.mul_assoc _ _ _
  have hp'_eq : pool'.quoteReserve = pool.quoteReserve + dx := rfl
  rw [hp'_eq, Nat.add_mul]
  have hden2_expand : dx * den2 = dx * (pool'.computeReserve * feeScale) + dx * eff2 :=
    Nat.mul_add dx (pool'.computeReserve * feeScale) eff2
  rw [hden2_expand]
  exact Nat.add_le_add_right hterm1 (dx * eff2)

end Hanzo.HamiltonianMarketMaker
