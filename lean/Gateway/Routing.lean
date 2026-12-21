/-
  LLM Gateway Routing Invariants (HIP-0008, HIP-0119)

  Formalizes request routing across heterogeneous LLM providers in `hanzo/gateway`:
  - Circuit-breaker safety: unhealthy providers are never selected
  - Fallback availability: if at least one provider is healthy, routing succeeds
  - Weighted load-balancing optimality: selected provider minimizes weighted load
    `load * other.weight ≤ other.load * weight` among all healthy providers
  - Zero-starvation: an idle healthy provider with positive weight is preferred
    over any loaded provider
-/

namespace Gateway.Routing

/-- An upstream LLM provider endpoint in the gateway pool. -/
structure Provider where
  id : Nat
  weight : Nat     -- configured capacity weight (≥ 1 for active routing)
  load : Nat       -- active in-flight requests
  healthy : Bool   -- circuit breaker health state
  deriving DecidableEq, Repr

/-- Weighted load comparison: `p1` is at least as lightly loaded per unit weight
    as `p2` iff `p1.load * p2.weight ≤ p2.load * p1.weight`. -/
def lighterOrEq (p1 p2 : Provider) : Bool :=
  decide (p1.load * p2.weight ≤ p2.load * p1.weight)

/-- Pick the better of two healthy candidates. -/
def pickBetter (a b : Provider) : Provider :=
  if lighterOrEq a b then a else b

/-- Fold over a list of healthy providers to select the minimum weighted-load endpoint. -/
def selectBest : List Provider → Option Provider
  | [] => none
  | p :: rest =>
    match selectBest rest with
    | none => some p
    | some best => some (pickBetter p best)

/-- Route a request across a provider pool by filtering healthy providers with
    positive weight and selecting the minimum weighted-load provider. -/
def isEligible (p : Provider) : Bool :=
  p.healthy && decide (p.weight > 0)

def route (pool : List Provider) : Option Provider :=
  selectBest (pool.filter isEligible)

/-- Helper: `selectBest` always returns a member of the input list. -/
private theorem selectBest_mem : ∀ (ps : List Provider) (p : Provider),
    selectBest ps = some p → p ∈ ps
  | [], _, h => by simp [selectBest] at h
  | x :: xs, p, h => by
    unfold selectBest at h
    cases hs : selectBest xs with
    | none =>
      simp [hs] at h
      cases h
      exact List.Mem.head xs
    | some best =>
      simp [hs] at h
      unfold pickBetter at h
      split at h
      · cases h; exact List.Mem.head xs
      · have hm := selectBest_mem xs best hs
        cases h
        exact List.Mem.tail x hm

/-- Helper: `selectBest` succeeds on every non-empty list. -/
private theorem selectBest_isSome : ∀ (ps : List Provider),
    ps ≠ [] → ∃ p, selectBest ps = some p
  | [], h => absurd rfl h
  | x :: xs, _ => by
    unfold selectBest
    cases hs : selectBest xs with
    | none => exact ⟨x, rfl⟩
    | some best => exact ⟨pickBetter x best, rfl⟩

/-- **Theorem (circuit-breaker safety):** any provider selected by `route`
    is guaranteed to be healthy and have positive weight. -/
theorem route_only_healthy (pool : List Provider) (p : Provider)
    (h : route pool = some p) :
    p.healthy = true ∧ p.weight > 0 := by
  have hmem : p ∈ pool.filter isEligible := selectBest_mem _ p h
  have helig : isEligible p = true := (List.mem_filter.mp hmem).2
  have ⟨hh, hw⟩ := Bool.and_eq_true _ _ |>.mp helig
  exact ⟨hh, of_decide_eq_true hw⟩

/-- **Theorem (fallback availability):** if at least one provider in the pool
    is healthy with positive weight, `route` always succeeds and returns a
    healthy provider (guaranteed availability under partial provider failure). -/
theorem fallback_availability (pool : List Provider) (q : Provider)
    (hq_mem : q ∈ pool) (hq_healthy : q.healthy = true) (hq_w : q.weight > 0) :
    ∃ p, route pool = some p ∧ p.healthy = true := by
  have helig : isEligible q = true := by
    simp [isEligible, hq_healthy, hq_w]
  have hq_filt : q ∈ pool.filter isEligible :=
    List.mem_filter.mpr ⟨hq_mem, helig⟩
  have hne : pool.filter isEligible ≠ [] := by
    intro hemp
    rw [hemp] at hq_filt
    cases hq_filt
  have ⟨p, hp⟩ := selectBest_isSome (pool.filter isEligible) hne
  exact ⟨p, hp, (route_only_healthy pool p hp).1⟩

/-- **Theorem (all-unhealthy fails closed):** if no provider is healthy,
    routing returns `none` rather than forwarding to a broken upstream. -/
theorem all_unhealthy_returns_none (pool : List Provider)
    (h : ∀ p ∈ pool, p.healthy = false) :
    route pool = none := by
  have hemp : pool.filter isEligible = [] := by
    cases hf : pool.filter isEligible with
    | nil => rfl
    | cons x xs =>
      have hmem : x ∈ pool.filter isEligible := by rw [hf]; exact List.Mem.head xs
      have ⟨hxp, hxe⟩ := List.mem_filter.mp hmem
      have hfalse := h x hxp
      simp [isEligible, hfalse] at hxe
  simp [route, hemp, selectBest]

/-- Cross-multiplication transitivity for positive-weight providers. -/
private theorem weighted_trans (a b c : Provider)
    (hb : b.weight > 0)
    (h1 : a.load * b.weight ≤ b.load * a.weight)
    (h2 : b.load * c.weight ≤ c.load * b.weight) :
    a.load * c.weight ≤ c.load * a.weight := by
  have hm1 : a.load * b.weight * c.weight ≤ b.load * a.weight * c.weight :=
    Nat.mul_le_mul_right c.weight h1
  have hm2 : b.load * c.weight * a.weight ≤ c.load * b.weight * a.weight :=
    Nat.mul_le_mul_right a.weight h2
  have heq1 : b.load * a.weight * c.weight = b.load * c.weight * a.weight := by
    rw [Nat.mul_assoc, Nat.mul_comm a.weight c.weight, ← Nat.mul_assoc]
  have heq2 : a.load * b.weight * c.weight = b.weight * (a.load * c.weight) := by
    rw [Nat.mul_comm a.load b.weight, Nat.mul_assoc]
  have heq3 : c.load * b.weight * a.weight = b.weight * (c.load * a.weight) := by
    rw [Nat.mul_comm c.load b.weight, Nat.mul_assoc]
  have hcomb : b.weight * (a.load * c.weight) ≤ b.weight * (c.load * a.weight) := by
    rw [← heq2, ← heq3]
    exact Nat.le_trans hm1 (heq1 ▸ hm2)
  exact Nat.le_of_mul_le_mul_left hcomb hb

private theorem selectBest_optimal : ∀ (ps : List Provider) (p : Provider),
    (∀ x ∈ ps, x.weight > 0) →
    selectBest ps = some p →
    ∀ q ∈ ps, p.load * q.weight ≤ q.load * p.weight
  | [], _, _, h, _, hq => by cases hq
  | x :: xs, p, hw, h, q, hq => by
    unfold selectBest at h
    cases hs : selectBest xs with
    | none =>
      simp [hs] at h
      cases h
      cases hq with
      | head => exact Nat.le_refl _
      | tail _ hqxs =>
        have hne : xs ≠ [] := by intro he; rw [he] at hqxs; cases hqxs
        have ⟨b, hb⟩ := selectBest_isSome xs hne
        rw [hs] at hb; cases hb
    | some best =>
      simp [hs] at h
      have hbest_mem : best ∈ xs := selectBest_mem xs best hs
      have hw_xs : ∀ y ∈ xs, y.weight > 0 := fun y hy => hw y (List.Mem.tail x hy)
      have hbest_opt := selectBest_optimal xs best hw_xs hs
      have hxw : x.weight > 0 := hw x (List.Mem.head xs)
      have hbw : best.weight > 0 := hw_xs best hbest_mem
      unfold pickBetter at h
      split at h
      · rename_i hle
        cases h
        have hxb : x.load * best.weight ≤ best.load * x.weight := of_decide_eq_true hle
        cases hq with
        | head => exact Nat.le_refl _
        | tail _ hqxs => exact weighted_trans x best q hbw hxb (hbest_opt q hqxs)
      · rename_i hgt
        have hbx : best.load * x.weight ≤ x.load * best.weight := by
          unfold lighterOrEq at hgt
          have hnot : ¬ (x.load * best.weight ≤ best.load * x.weight) := by
            intro hle; exact hgt (decide_eq_true hle)
          omega
        cases h
        cases hq with
        | head => exact hbx
        | tail _ hqxs => exact hbest_opt q hqxs

/-- **Theorem (weighted load-balancing fairness):** the routed provider minimizes
    weighted load `load / weight` across every eligible provider in the pool. -/
theorem route_weighted_fair (pool : List Provider) (p q : Provider)
    (hroute : route pool = some p)
    (hq_mem : q ∈ pool) (hq_healthy : q.healthy = true) (hq_w : q.weight > 0) :
    p.load * q.weight ≤ q.load * p.weight := by
  have hw : ∀ x ∈ pool.filter isEligible, x.weight > 0 := by
    intro x hx
    have helig := (List.mem_filter.mp hx).2
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp helig).2
  have hqf : q ∈ pool.filter isEligible :=
    List.mem_filter.mpr ⟨hq_mem, by simp [isEligible, hq_healthy, hq_w]⟩
  exact selectBest_optimal (pool.filter isEligible) p hw hroute q hqf

/-- **Theorem (zero starvation for idle providers):** if an eligible provider `q`
    has `load = 0`, any selected provider must also have `load = 0`. -/
theorem idle_provider_no_starvation (pool : List Provider) (p q : Provider)
    (hroute : route pool = some p)
    (hq_mem : q ∈ pool) (hq_healthy : q.healthy = true)
    (hq_w : q.weight > 0) (hq_idle : q.load = 0) :
    p.load = 0 := by
  have hfair := route_weighted_fair pool p q hroute hq_mem hq_healthy hq_w
  rw [hq_idle, Nat.zero_mul] at hfair
  have hzero : p.load * q.weight = 0 := Nat.eq_zero_of_le_zero hfair
  cases Nat.mul_eq_zero.mp hzero with
  | inl hp0 => exact hp0
  | inr hqw0 => omega

end Gateway.Routing
