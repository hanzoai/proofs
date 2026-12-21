/-
  Agent GRPO Training — Group Relative Policy Optimization (HIP-0019)

  Machine-checked invariants for Group Relative Policy Optimization (GRPO)
  using exact integer / fixed-point arithmetic (zero floating-point axioms):
  - Group relative advantage centering sums identically to zero
  - Clipped surrogate ratio stays within `[scale - eps, scale + eps]`
  - Conservative PPO/GRPO min-surrogate is bounded above by unclipped surrogate
  - Non-negative KL penalty preserves trust-region upper bound
  - Monotone policy gating guarantees non-decreasing verified surrogate objective
-/

namespace Agent.GRPO

/-- Exact scaled centered advantage for reward `r_i` inside a group of size `G`
    with total group reward `S = sum rs`: `A_i = G * r_i - S`.
    Using `Int` preserves exact zero-sum without division rounding error. -/
def groupSum (rs : List Int) : Int :=
  rs.foldl (· + ·) 0

def centeredAdvantages (rs : List Int) : List Int :=
  let g : Int := Int.ofNat rs.length
  let s : Int := groupSum rs
  rs.map (fun r => g * r - s)

private theorem foldl_add_shift (xs : List Int) (init : Int) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + x), ih x]
    omega

private theorem sum_map_linear (xs : List Int) (g s : Int) :
    groupSum (xs.map (fun r => g * r - s)) =
      g * groupSum xs - Int.ofNat xs.length * s := by
  induction xs with
  | nil => simp [groupSum]
  | cons x tl ih =>
    unfold groupSum at *
    simp only [List.map_cons, List.foldl_cons, List.length_cons, Int.zero_add]
    rw [foldl_add_shift (tl.map (fun r => g * r - s)) (g * x - s)]
    rw [foldl_add_shift tl x]
    rw [ih]
    have hnat : Int.ofNat (tl.length + 1) = Int.ofNat tl.length + 1 := rfl
    rw [hnat, Int.mul_add, Int.add_mul, Int.one_mul]
    omega

/-- **Theorem (zero-sum group relative advantages):**
    For any reward group `rs`, the sum of centered group relative advantages
    is identically zero. -/
theorem centered_advantages_sum_zero (rs : List Int) :
    groupSum (centeredAdvantages rs) = 0 := by
  unfold centeredAdvantages
  rw [sum_map_linear]
  omega

/-- Clipping operator on scaled policy ratio `ratio` around `scale` (e.g. 10000 = 1.0)
    with clipping radius `eps ≥ 0`. -/
def clipRatio (ratio scale eps : Int) : Int :=
  min (max ratio (scale - eps)) (scale + eps)

/-- **Theorem (clip lower bound):** clipped ratio is never below `scale - eps`. -/
theorem clip_ge_lower (ratio scale eps : Int) (heps : 0 ≤ eps) :
    scale - eps ≤ clipRatio ratio scale eps := by
  unfold clipRatio
  omega

/-- **Theorem (clip upper bound):** clipped ratio is never above `scale + eps`. -/
theorem clip_le_upper (ratio scale eps : Int) :
    clipRatio ratio scale eps ≤ scale + eps := by
  unfold clipRatio
  omega

/-- **Theorem (clip identity inside trust region):** if `ratio` lies in
    `[scale - eps, scale + eps]`, clipping is the identity. -/
theorem clip_id_in_range (ratio scale eps : Int)
    (hlo : scale - eps ≤ ratio) (hhi : ratio ≤ scale + eps) :
    clipRatio ratio scale eps = ratio := by
  unfold clipRatio
  omega

/-- GRPO pessimistic clipped surrogate objective for a single trajectory. -/
def grpoSurrogate (ratio adv scale eps : Int) : Int :=
  min (ratio * adv) (clipRatio ratio scale eps * adv)

/-- **Theorem (conservative bound):** the GRPO surrogate never exceeds
    the unclipped importance-sampled objective. -/
theorem surrogate_le_unclipped (ratio adv scale eps : Int) :
    grpoSurrogate ratio adv scale eps ≤ ratio * adv := by
  unfold grpoSurrogate
  omega

/-- **Theorem (clipped bound):** the GRPO surrogate never exceeds
    the clipped objective. -/
theorem surrogate_le_clipped (ratio adv scale eps : Int) :
    grpoSurrogate ratio adv scale eps ≤ clipRatio ratio scale eps * adv := by
  unfold grpoSurrogate
  omega

/-- **Theorem (positive-advantage upper cap):** when advantage `adv ≥ 0`,
    policy ratio inflation above `scale + eps` cannot raise the GRPO surrogate
    beyond `(scale + eps) * adv`. -/
theorem positive_adv_capped (ratio adv scale eps : Int) (hadv : 0 ≤ adv) :
    grpoSurrogate ratio adv scale eps ≤ (scale + eps) * adv := by
  have h1 : grpoSurrogate ratio adv scale eps ≤ clipRatio ratio scale eps * adv :=
    surrogate_le_clipped ratio adv scale eps
  have h2 : clipRatio ratio scale eps ≤ scale + eps := clip_le_upper ratio scale eps
  have h3 : clipRatio ratio scale eps * adv ≤ (scale + eps) * adv :=
    Int.mul_le_mul_of_nonneg_right h2 hadv
  omega

/-- KL-regularized GRPO objective with non-negative coefficient `beta` and KL term `kl`. -/
def grpoObjective (surrogate beta kl : Int) : Int :=
  surrogate - beta * kl

/-- **Theorem (KL penalty monotonicity):** for `beta ≥ 0` and `kl ≥ 0`,
    KL regularization never inflates the objective above the surrogate. -/
theorem kl_penalty_reduces_obj (surrogate beta kl : Int)
    (hb : 0 ≤ beta) (hkl : 0 ≤ kl) :
    grpoObjective surrogate beta kl ≤ surrogate := by
  unfold grpoObjective
  have hprod : 0 ≤ beta * kl := Int.mul_nonneg hb hkl
  omega

/-- Policy checkpoint accepted only if KL-regularized objective improves or holds. -/
structure PolicyState where
  step : Nat
  objective : Int
  deriving DecidableEq, Repr

def grpoStep (cur : PolicyState) (candidateObj : Int) : PolicyState :=
  if candidateObj ≥ cur.objective then
    { step := cur.step + 1, objective := candidateObj }
  else
    { step := cur.step + 1, objective := cur.objective }

/-- **Theorem (monotonic policy improvement):** gated GRPO updates never
    regress the verified policy objective across arbitrary training steps. -/
theorem grpo_step_monotone (cur : PolicyState) (cand : Int) :
    cur.objective ≤ (grpoStep cur cand).objective := by
  unfold grpoStep
  split
  · rename_i h
    simpa using h
  · exact Int.le_refl cur.objective

end Agent.GRPO
