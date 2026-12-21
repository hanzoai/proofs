/-
  Agent Safety Properties (HIP-0010, HIP-0300)

  An agent has capabilities (tool set), a coeffect budget, and a
  delegation flag. Safety means agents cannot invoke tools outside
  their declared tool set, cannot exceed their coeffect budget, and
  cannot delegate more authority than they themselves hold.
-/

namespace Agent.Safety

/-- MCP canonical tool identifiers. -/
inductive Tool where
  | fs | exec | code | git | fetch | workspace
  | think | memory | plan | tasks | mode | browser
  deriving DecidableEq, Repr

/-- Decidable capability set over tools. -/
abbrev ToolSet := Tool → Bool

/-- Capability intersection. -/
def ToolSet.inter (a b : ToolSet) : ToolSet := fun t => a t && b t

/-- Capability subset relation. -/
def ToolSet.subset (a b : ToolSet) : Prop := ∀ t, a t = true → b t = true

/-- An agent's capabilities: the tools it may call, its coeffect budget,
    and whether it is allowed to delegate. -/
structure AgentCaps where
  tools        : ToolSet
  maxCoeffects : Nat
  canDelegate  : Bool

/-- A tool invocation request: which tool and at what coeffect cost. -/
structure ToolRequest where
  tool         : Tool
  coeffectCost : Nat
  deriving DecidableEq, Repr

/-- A request is permitted when the tool is in the capability set and
    the coeffect cost is within the agent's budget. -/
def isPermitted (caps : AgentCaps) (req : ToolRequest) : Prop :=
  caps.tools req.tool = true ∧ req.coeffectCost ≤ caps.maxCoeffects

/-- **Theorem:** a permitted request uses a tool from the capability set. -/
theorem permitted_tool_in_caps
    {caps : AgentCaps} {req : ToolRequest} (h : isPermitted caps req) :
    caps.tools req.tool = true := h.1

/-- **Theorem:** a permitted request respects the coeffect budget. -/
theorem permitted_within_budget
    {caps : AgentCaps} {req : ToolRequest} (h : isPermitted caps req) :
    req.coeffectCost ≤ caps.maxCoeffects := h.2

/-- Delegation: a parent grants a child a subset of its tools and a
    budget capped at the parent's own budget. No re-delegation by
    default — the child cannot itself delegate further. -/
def delegate (parent : AgentCaps) (childTools : ToolSet)
    (childBudget : Nat) : AgentCaps :=
  { tools        := ToolSet.inter childTools parent.tools
    maxCoeffects := min childBudget parent.maxCoeffects
    canDelegate  := false }

/-- **Theorem (tool narrowing):** any tool the delegate may call is a
    tool the parent could also call. -/
theorem delegate_narrows_tools
    (parent : AgentCaps) (ct : ToolSet) (cb : Nat) (t : Tool)
    (h : (delegate parent ct cb).tools t = true) : parent.tools t = true := by
  unfold delegate ToolSet.inter at h
  exact (Bool.and_eq_true _ _ |>.mp h).2

/-- **Theorem (budget narrowing):** the delegate's budget is at most
    the parent's budget. -/
theorem delegate_narrows_budget
    (parent : AgentCaps) (ct : ToolSet) (cb : Nat) :
    (delegate parent ct cb).maxCoeffects ≤ parent.maxCoeffects := by
  unfold delegate
  exact Nat.min_le_right cb parent.maxCoeffects

/-- **Theorem (delegated permission soundness):** any request permitted
    for a delegate is also permitted for the parent. -/
theorem delegate_request_safe
    (parent : AgentCaps) (ct : ToolSet) (cb : Nat) (req : ToolRequest)
    (h : isPermitted (delegate parent ct cb) req) :
    isPermitted parent req := by
  constructor
  · exact delegate_narrows_tools parent ct cb req.tool h.1
  · exact Nat.le_trans h.2 (delegate_narrows_budget parent ct cb)

/-- **Theorem (no re-delegation):** delegates cannot themselves delegate. -/
theorem delegate_no_redelegate
    (parent : AgentCaps) (ct : ToolSet) (cb : Nat) :
    (delegate parent ct cb).canDelegate = false := rfl

end Agent.Safety
