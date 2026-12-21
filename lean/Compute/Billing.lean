/-
  Compute Billing Protocol (HIP-0025)

  Agent wallet RPC billing. Every API call costs $AI.
  Pre-paid balance, per-call deduction, rate limiting, exact balance conservation.
-/

namespace Compute.Billing

/-- Billing account state -/
structure Account where
  balance : Nat          -- $AI balance (in smallest unit)
  totalSpent : Nat       -- lifetime spend
  callsThisSecond : Nat  -- rate limit counter
  rateLimit : Nat        -- max calls per second
  deriving DecidableEq, Repr

/-- API call with cost -/
structure APICall where
  method : String
  cost : Nat             -- cost in $AI
  computeUnits : Nat     -- compute consumed
  deriving DecidableEq, Repr

/-- Execute a billed API call -/
def executeCall (a : Account) (c : APICall) : Option Account :=
  if decide (c.cost ≤ a.balance) && decide (a.callsThisSecond < a.rateLimit) then
    some { a with
      balance := a.balance - c.cost
      totalSpent := a.totalSpent + c.cost
      callsThisSecond := a.callsThisSecond + 1 }
  else none

/-- PREPAID: Insufficient balance → rejected -/
theorem insufficient_balance_rejected (a : Account) (c : APICall)
    (h : c.cost > a.balance) :
    executeCall a c = none := by
  have hnot : ¬ (c.cost ≤ a.balance) := by omega
  simp [executeCall, hnot]

/-- RATE LIMITED: Exceeded rate → rejected -/
theorem rate_limited (a : Account) (c : APICall)
    (h : a.callsThisSecond ≥ a.rateLimit) :
    executeCall a c = none := by
  have hnot : ¬ (a.callsThisSecond < a.rateLimit) := by omega
  simp [executeCall, hnot]

/-- BALANCE CONSERVATION: balance + totalSpent is invariant across every call -/
theorem balance_conservation (a a' : Account) (c : APICall)
    (h : executeCall a c = some a') :
    a'.balance + a'.totalSpent = a.balance + a.totalSpent := by
  unfold executeCall at h
  split at h
  · rename_i hcond
    cases h
    have hcost : c.cost ≤ a.balance := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).1
    show a.balance - c.cost + (a.totalSpent + c.cost) = a.balance + a.totalSpent
    omega
  · cases h

/-- BALANCE DECREASES: Each positive-cost call strictly reduces balance -/
theorem balance_decreases (a a' : Account) (c : APICall)
    (h : executeCall a c = some a') (hc : c.cost > 0) :
    a'.balance < a.balance := by
  unfold executeCall at h
  split at h
  · rename_i hcond
    cases h
    have hcost : c.cost ≤ a.balance := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).1
    show a.balance - c.cost < a.balance
    omega
  · cases h

/-- SPEND MONOTONE: totalSpent only increases -/
theorem spend_monotone (a a' : Account) (c : APICall)
    (h : executeCall a c = some a') :
    a'.totalSpent ≥ a.totalSpent := by
  unfold executeCall at h
  split at h
  · cases h
    show a.totalSpent + c.cost ≥ a.totalSpent
    omega
  · cases h

/-- FREE CALLS: Zero-cost calls succeed under rate limit without reducing balance -/
theorem free_call_preserves (a : Account) (c : APICall)
    (hc : c.cost = 0) (hr : a.callsThisSecond < a.rateLimit) :
    ∃ a', executeCall a c = some a' ∧ a'.balance = a.balance := by
  refine ⟨{ a with
      balance := a.balance - c.cost
      totalSpent := a.totalSpent + c.cost
      callsThisSecond := a.callsThisSecond + 1 }, ?_, ?_⟩
  · simp [executeCall, hc, hr]
  · simp [hc]

end Compute.Billing
