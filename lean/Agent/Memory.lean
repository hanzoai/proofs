/-
  Agent Persistent Memory Correctness

  Agents have persistent memory across sessions.
  Memory is content-addressed, versioned, append-only, and owner-scoped.
-/

namespace Agent.Memory

structure MemoryEntry where
  hash : Nat
  agentId : Nat
  version : Nat
  content : Nat    -- hash of content
  deriving DecidableEq, Repr

structure MemoryStore where
  entries : List MemoryEntry
  owner : Nat
  deriving DecidableEq, Repr

def write (s : MemoryStore) (e : MemoryEntry) : MemoryStore :=
  if e.agentId = s.owner then
    { s with entries := e :: s.entries }
  else s  -- wrong agent, rejected

def read (s : MemoryStore) (agentId hash : Nat) : Option MemoryEntry :=
  if agentId = s.owner then
    s.entries.find? (fun e => e.hash == hash)
  else none

/-- SCOPED: Can't write to another agent's memory -/
theorem scoped_write (s : MemoryStore) (e : MemoryEntry)
    (h : e.agentId ≠ s.owner) :
    write s e = s := by
  simp [write, h]

/-- SCOPED: Can't read another agent's memory -/
theorem scoped_read (s : MemoryStore) (agentId hash : Nat)
    (h : agentId ≠ s.owner) :
    read s agentId hash = none := by
  simp [read, h]

/-- APPEND-ONLY: Writing by the owner strictly adds one entry -/
theorem write_grows (s : MemoryStore) (e : MemoryEntry)
    (h : e.agentId = s.owner) :
    (write s e).entries.length = s.entries.length + 1 := by
  simp [write, h]

/-- DURABILITY: Writing never deletes any previously stored entry -/
theorem write_preserves_existing (s : MemoryStore) (e old : MemoryEntry)
    (h_mem : old ∈ s.entries) :
    old ∈ (write s e).entries := by
  unfold write
  split
  · exact List.Mem.tail e h_mem
  · exact h_mem

/-- READ-AFTER-WRITE: An owner immediately retrieves the exact entry just written -/
theorem read_after_write (s : MemoryStore) (e : MemoryEntry)
    (h : e.agentId = s.owner) :
    read (write s e) s.owner e.hash = some e := by
  simp [write, read, h]

/-- EMPTY STORE: A newly initialized store has zero entries and rejects reads -/
theorem empty_no_entries (owner hash : Nat) :
    (⟨[], owner⟩ : MemoryStore).entries.length = 0 ∧
    read ⟨[], owner⟩ owner hash = none := by
  simp [read]

end Agent.Memory
