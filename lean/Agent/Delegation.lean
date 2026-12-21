/-
  Multi-Agent Delegation Model (HIP-0010)

  When agents spawn sub-agents, authority narrows monotonically.
  A parent cannot grant more authority than it has, and strictly
  decrementing delegation depth prevents infinite or circular chains.
-/

namespace Agent.Delegation

/-- Agent identity -/
structure AgentId where
  id : Nat
  deriving DecidableEq, Repr

/-- Agent authority level (capability budget) -/
structure AuthLevel where
  tools : Nat      -- bitmask of permitted tools
  budget : Nat     -- coeffect budget
  depth : Nat      -- remaining delegation depth
  deriving DecidableEq, Repr

/-- A delegation record: parent → child with scoped authority -/
structure DelegationRecord where
  parent : AgentId
  child : AgentId
  parentAuth : AuthLevel
  childAuth : AuthLevel

/-- Delegation step relation: child auth is strictly narrower in depth
    and bounded in tools & budget. -/
def isValidStep (parentAuth childAuth : AuthLevel) : Prop :=
  childAuth.tools &&& parentAuth.tools = childAuth.tools ∧
  childAuth.budget ≤ parentAuth.budget ∧
  childAuth.depth < parentAuth.depth

/-- Delegation record validity -/
def isValidDelegation (d : DelegationRecord) : Prop :=
  isValidStep d.parentAuth d.childAuth

/-- Create a valid delegation (always narrows) -/
def delegate (parent : AuthLevel) (childTools childBudget : Nat) : AuthLevel :=
  { tools := childTools &&& parent.tools    -- intersect with parent
  , budget := min childBudget parent.budget -- cap at parent budget
  , depth := parent.depth - 1 }             -- decrement depth

/-- Idempotence of bitwise AND on naturals. -/
private theorem land_idem (n : Nat) : n &&& n = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and]

/-- Associativity of bitwise AND on naturals. -/
private theorem land_assoc (a b c : Nat) : (a &&& b) &&& c = a &&& (b &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and, Bool.and_assoc]

/-- Delegated tools are subset of parent: `(ct &&& pt) &&& pt = ct &&& pt`. -/
theorem delegate_tools_subset (parent : AuthLevel) (ct cb : Nat) :
    (delegate parent ct cb).tools &&& parent.tools = (delegate parent ct cb).tools := by
  show (ct &&& parent.tools) &&& parent.tools = ct &&& parent.tools
  rw [land_assoc, land_idem]

/-- Delegated budget doesn't exceed parent. -/
theorem delegate_budget_bounded (parent : AuthLevel) (ct cb : Nat) :
    (delegate parent ct cb).budget ≤ parent.budget := by
  unfold delegate
  exact Nat.min_le_right cb parent.budget

/-- Delegated depth is strictly less than parent when `parent.depth > 0`. -/
theorem delegate_depth_decreases (parent : AuthLevel) (ct cb : Nat)
    (h : parent.depth > 0) :
    (delegate parent ct cb).depth < parent.depth := by
  simp [delegate]
  omega

/-- `delegate` produces a valid delegation step whenever `parent.depth > 0`. -/
theorem delegate_is_valid (parent : AuthLevel) (ct cb : Nat)
    (h : parent.depth > 0) :
    isValidStep parent (delegate parent ct cb) :=
  ⟨delegate_tools_subset parent ct cb,
   delegate_budget_bounded parent ct cb,
   delegate_depth_decreases parent ct cb h⟩

/-- Zero depth means no further delegation can decrease depth. -/
theorem zero_depth_no_delegation (a : AuthLevel) (h : a.depth = 0) :
    ¬ ∃ child, isValidStep a child := by
  intro ⟨child, _, _, hlt⟩
  omega

/-- Delegation is transitive: grandchild auth ≤ grandparent auth. -/
theorem transitive_budget (gp parent child : AuthLevel)
    (h1 : parent.budget ≤ gp.budget)
    (h2 : child.budget ≤ parent.budget) :
    child.budget ≤ gp.budget := by
  omega

/-- Valid delegation chain: every adjacent pair satisfies `isValidStep`. -/
inductive ValidChain : List AuthLevel → Prop where
  | single (a : AuthLevel) : ValidChain [a]
  | step (a b : AuthLevel) (rest : List AuthLevel)
      (hv : isValidStep a b) (ht : ValidChain (b :: rest)) :
      ValidChain (a :: b :: rest)

/-- **Theorem (bounded chain length):** any valid delegation chain starting at
    `root` has length at most `root.depth + 1` (prohibiting infinite or
    circular delegation chains). -/
theorem depth_bounds_chain (root : AuthLevel) (rest : List AuthLevel)
    (hc : ValidChain (root :: rest)) :
    (root :: rest).length ≤ root.depth + 1 := by
  induction rest generalizing root with
  | nil => simp
  | cons b tl ih =>
    cases hc with
    | step _ _ _ hv ht =>
      have hsub := ih b ht
      have hlt : b.depth < root.depth := hv.2.2
      simp only [List.length_cons] at hsub ⊢
      omega

end Agent.Delegation
