/-
  Agent Identity and Wallet Binding (HIP-0025, HIP-0026)

  Each agent has a cryptographic identity bound 1:1 to a wallet.
  The identity determines what the agent can sign, attest, and spend.

  Properties:
  - Identity binding: injective registry maps wallet public key 1:1 to agent ID
  - Spending limits: agent has a per-session budget
  - Over-budget rejected: overspend is a no-op
  - Inductive session safety: arbitrary spend sequences stay within budget
-/

namespace Agent.Identity

/-- Agent identity: unique id, bound wallet public key, OIDC token hash,
    and a per-session spending budget (denominated in $AI). -/
structure AgentIdentity where
  agentId       : Nat
  walletPK      : Nat
  iamToken      : Nat
  sessionBudget : Nat
  deriving DecidableEq, Repr

/-- Cumulative spending record for an identity within a session. -/
structure SpendRecord where
  identity : AgentIdentity
  spent    : Nat
  deriving DecidableEq, Repr

/-- Permission predicate: the agent has room for another spend. -/
def canSpend (r : SpendRecord) (amount : Nat) : Prop :=
  r.spent + amount ≤ r.identity.sessionBudget

instance (r : SpendRecord) (amount : Nat) : Decidable (canSpend r amount) :=
  inferInstanceAs (Decidable (r.spent + amount ≤ r.identity.sessionBudget))

/-- Execute a spend: if within budget, record it; otherwise no-op. -/
def spend (r : SpendRecord) (amount : Nat) : SpendRecord :=
  if canSpend r amount then
    { r with spent := r.spent + amount }
  else r

/-- Execute a sequence of spend requests in order. -/
def spendBatch (r : SpendRecord) (amounts : List Nat) : SpendRecord :=
  amounts.foldl spend r

/-- A fresh session for an identity: nothing spent yet. -/
def freshSession (id : AgentIdentity) : SpendRecord := ⟨id, 0⟩

/-- **Theorem (budget enforcement):** cumulative spending never exceeds
    the session budget, given the prior-state invariant. -/
theorem spend_within_budget (r : SpendRecord) (amount : Nat)
    (hprior : r.spent ≤ r.identity.sessionBudget) :
    (spend r amount).spent ≤ r.identity.sessionBudget := by
  unfold spend
  split
  · rename_i h
    exact h
  · exact hprior

/-- **Theorem (inductive batch safety):** starting from a fresh session,
    any sequence of spend requests respects the session budget. -/
theorem batch_within_budget (r : SpendRecord) (amounts : List Nat)
    (hprior : r.spent ≤ r.identity.sessionBudget) :
    (spendBatch r amounts).spent ≤ r.identity.sessionBudget := by
  induction amounts generalizing r with
  | nil => exact hprior
  | cons a rest ih =>
    unfold spendBatch at *
    simp only [List.foldl_cons]
    have hstep : (spend r a).spent ≤ (spend r a).identity.sessionBudget := by
      have hid : (spend r a).identity = r.identity := by
        unfold spend; split <;> rfl
      rw [hid]
      exact spend_within_budget r a hprior
    have hid : (spend r a).identity = r.identity := by
      unfold spend; split <;> rfl
    have hres := ih (spend r a) hstep
    simpa [hid] using hres

theorem fresh_batch_within_budget (id : AgentIdentity) (amounts : List Nat) :
    (spendBatch (freshSession id) amounts).spent ≤ id.sessionBudget := by
  exact batch_within_budget (freshSession id) amounts (Nat.zero_le _)

/-- **Theorem (over-budget rejected):** an overspend is a no-op. -/
theorem overspend_rejected (r : SpendRecord) (amount : Nat)
    (h : r.spent + amount > r.identity.sessionBudget) :
    spend r amount = r := by
  unfold spend
  have hnot : ¬ canSpend r amount := by unfold canSpend; omega
  simp [hnot]

/-- **Theorem (monotone spending):** cumulative spent is non-decreasing. -/
theorem spent_monotone (r : SpendRecord) (amount : Nat) :
    r.spent ≤ (spend r amount).spent := by
  unfold spend
  split
  · exact Nat.le_add_right r.spent amount
  · exact Nat.le_refl r.spent

/-- **Theorem:** any amount within budget is spendable from a fresh session. -/
theorem fresh_can_spend (id : AgentIdentity) (amount : Nat)
    (h : amount ≤ id.sessionBudget) :
    canSpend (freshSession id) amount := by
  unfold canSpend freshSession
  simpa using h

/-- Identity registry enforcing 1:1 binding between wallet public keys and agent IDs. -/
structure IdentityRegistry where
  entries : List AgentIdentity
  uniqueWallet : ∀ a1 ∈ entries, ∀ a2 ∈ entries, a1.walletPK = a2.walletPK → a1.agentId = a2.agentId

/-- **Theorem (1:1 wallet binding):** two registered identities with the same
    wallet public key must belong to the same agent ID. -/
theorem registered_wallet_unique (reg : IdentityRegistry) (a1 a2 : AgentIdentity)
    (h1 : a1 ∈ reg.entries) (h2 : a2 ∈ reg.entries)
    (hw : a1.walletPK = a2.walletPK) :
    a1.agentId = a2.agentId :=
  reg.uniqueWallet a1 h1 a2 h2 hw

end Agent.Identity
