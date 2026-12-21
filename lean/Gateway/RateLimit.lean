/-
  Rate Limiting Fairness

  Token bucket rate limiting. Fair across tenants.
  No single tenant can starve others.

  Properties:
  - Fairness: each tenant with sufficient tokens passes
  - No starvation: below-quota requests always pass
  - Burst cap: refill never exceeds bucket capacity
  - Recovery: refill never loses tokens for in-capacity buckets
  - Multi-tenant isolation: consuming from tenant A never alters tenant B
-/

namespace Gateway.RateLimit

structure TokenBucket where
  tokens : Nat        -- current tokens
  capacity : Nat      -- max tokens (burst size)
  refillRate : Nat    -- tokens per second
  deriving DecidableEq, Repr

def tryConsume (b : TokenBucket) (cost : Nat) : Option TokenBucket :=
  if cost ≤ b.tokens then some { b with tokens := b.tokens - cost }
  else none

def refill (b : TokenBucket) (seconds : Nat) : TokenBucket :=
  { b with tokens := min (b.tokens + seconds * b.refillRate) b.capacity }

/-- FAIRNESS: If you have tokens, request passes -/
theorem has_tokens_passes (b : TokenBucket) (cost : Nat)
    (h : cost ≤ b.tokens) :
    (tryConsume b cost).isSome = true := by
  simp [tryConsume, h]

/-- RATE LIMITED: Insufficient tokens → blocked -/
theorem no_tokens_blocked (b : TokenBucket) (cost : Nat)
    (h : cost > b.tokens) :
    tryConsume b cost = none := by
  have hnot : ¬ (cost ≤ b.tokens) := by omega
  simp [tryConsume, hnot]

/-- BURST: Bucket never exceeds capacity -/
theorem refill_capped (b : TokenBucket) (seconds : Nat) :
    (refill b seconds).tokens ≤ b.capacity := by
  simp [refill, Nat.min_le_right]

/-- RECOVERY: Refill never loses tokens for any bucket at or under capacity -/
theorem refill_increases (b : TokenBucket) (seconds : Nat)
    (hb : b.tokens ≤ b.capacity) :
    (refill b seconds).tokens ≥ b.tokens := by
  simp only [refill]
  exact Nat.le_min.mpr ⟨Nat.le_add_right _ _, hb⟩

/-- CONSUMPTION DECREASES: Positive-cost consumption strictly reduces tokens -/
theorem consume_decreases (b b' : TokenBucket) (cost : Nat)
    (h : tryConsume b cost = some b') (hc : cost > 0) :
    b'.tokens < b.tokens := by
  unfold tryConsume at h
  split at h
  · cases h
    show b.tokens - cost < b.tokens
    omega
  · cases h

/-- Multi-tenant rate limiter state mapping tenant IDs to independent buckets. -/
abbrev TenantLimiter := Nat → TokenBucket

def consumeTenant (lim : TenantLimiter) (tenant cost : Nat) : Option TenantLimiter :=
  match tryConsume (lim tenant) cost with
  | none => none
  | some b' => some (fun t => if t = tenant then b' else lim t)

/-- TENANT ISOLATION: Traffic from tenant `t1` never depletes tenant `t2`'s bucket. -/
theorem tenant_isolation (lim lim' : TenantLimiter) (t1 t2 cost : Nat)
    (hne : t1 ≠ t2) (h : consumeTenant lim t1 cost = some lim') :
    lim' t2 = lim t2 := by
  unfold consumeTenant at h
  cases hc : tryConsume (lim t1) cost with
  | none => simp [hc] at h
  | some b' =>
    simp [hc] at h
    cases h
    have hne' : t2 ≠ t1 := fun heq => hne heq.symm
    simp [hne']

end Gateway.RateLimit
