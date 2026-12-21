/-
  MCP Tool Permission Lattice & Causal Ordering (HIP-0300)

  Models the Model Context Protocol tool surface as a Boolean permission
  lattice with subset ordering, plus causal invocation sequence tracking
  and duplicate-nonce (exactly-once) delivery guards.
-/

namespace Agent.MCP

/-- A tool is identified by a natural-number index. -/
abbrev ToolId := Nat

/-- Permission set: characteristic predicate of tool ids the holder may call. -/
abbrev Permissions := ToolId → Bool

/-- No permissions: deny everything. -/
def Permissions.none : Permissions := fun _ => false

/-- Full permissions: allow every tool. -/
def Permissions.all : Permissions := fun _ => true

/-- Subset ordering on permission sets. -/
def Permissions.subset (a b : Permissions) : Prop :=
  ∀ t, a t = true → b t = true

/-- Lattice meet (intersection). -/
def Permissions.meet (a b : Permissions) : Permissions :=
  fun t => a t && b t

/-- Lattice join (union). -/
def Permissions.join (a b : Permissions) : Permissions :=
  fun t => a t || b t

/-- A principal *has* tool `t` iff `p t = true`. -/
def Permissions.has (p : Permissions) (t : ToolId) : Prop := p t = true

/-- **Theorem:** `Permissions.none` is the bottom of the lattice. -/
theorem none_le_all (p : Permissions) : Permissions.subset Permissions.none p := by
  intro t ht
  simp [Permissions.none] at ht

/-- **Theorem:** `Permissions.all` is the top of the lattice. -/
theorem all_ge_any (p : Permissions) : Permissions.subset p Permissions.all := by
  intro t _
  rfl

/-- **Theorem:** meet (intersection) is a lower bound on the left. -/
theorem meet_le_left (a b : Permissions) : Permissions.subset (Permissions.meet a b) a := by
  intro t ht
  exact (Bool.and_eq_true _ _ |>.mp ht).1

/-- **Theorem:** meet is a lower bound on the right. -/
theorem meet_le_right (a b : Permissions) : Permissions.subset (Permissions.meet a b) b := by
  intro t ht
  exact (Bool.and_eq_true _ _ |>.mp ht).2

/-- **Theorem:** meet is commutative. -/
theorem meet_comm (a b : Permissions) : Permissions.meet a b = Permissions.meet b a := by
  funext t
  exact Bool.and_comm (a t) (b t)

/-- **Theorem (monotone delegation):** if a child holds a subset of the
    parent's permissions, every tool the child may call is one the
    parent may also call. -/
theorem fewer_permissions_safe
    (parent child : Permissions) (h : Permissions.subset child parent)
    (t : ToolId) (hc : child.has t) : parent.has t :=
  h t hc

/-- An MCP invocation message carrying a causal sequence number and unique nonce. -/
structure MCPMessage where
  seq : Nat
  nonce : Nat
  tool : ToolId
  deriving DecidableEq, Repr

/-- Session state enforcing strictly increasing sequence numbers (causal ordering)
    and non-repeating nonces (exactly-once delivery). -/
structure MCPSession where
  lastSeq : Nat
  seenNonces : List Nat
  perms : Permissions

/-- Accept a message iff permitted, causally ordered (`seq > lastSeq`), and unseen nonce. -/
def acceptMessage (s : MCPSession) (m : MCPMessage) : Option MCPSession :=
  if s.perms m.tool && decide (m.seq > s.lastSeq) && !(s.seenNonces.contains m.nonce) then
    some { s with lastSeq := m.seq, seenNonces := m.nonce :: s.seenNonces }
  else
    none

/-- **Theorem (causal monotonicity):** every accepted MCP message strictly
    advances the session's causal sequence watermark. -/
theorem accepted_advances_seq (s s' : MCPSession) (m : MCPMessage)
    (h : acceptMessage s m = some s') :
    s'.lastSeq > s.lastSeq ∧ s'.lastSeq = m.seq := by
  unfold acceptMessage at h
  split at h
  · rename_i hcond
    cases h
    have h1 := (Bool.and_eq_true _ _ |>.mp hcond).1
    have h2 := (Bool.and_eq_true _ _ |>.mp h1).2
    have hgt : m.seq > s.lastSeq := of_decide_eq_true h2
    exact ⟨hgt, rfl⟩
  · cases h

/-- **Theorem (exactly-once replay rejection):** once a message is accepted,
    replaying the same message is deterministically rejected. -/
theorem replay_rejected (s s' : MCPSession) (m : MCPMessage)
    (h : acceptMessage s m = some s') :
    acceptMessage s' m = none := by
  have ⟨_, hseq⟩ := accepted_advances_seq s s' m h
  unfold acceptMessage
  have hnot : ¬ (m.seq > s'.lastSeq) := by omega
  simp [hnot]

/-- **Theorem (unauthorized tool rejected):** a message invoking a tool outside
    the session's permission set is always rejected. -/
theorem unauthorized_tool_rejected (s : MCPSession) (m : MCPMessage)
    (h : s.perms m.tool = false) :
    acceptMessage s m = none := by
  simp [acceptMessage, h]

end Agent.MCP
