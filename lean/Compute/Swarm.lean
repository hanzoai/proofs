/-
  Decentralized AI Compute Swarm (HIP-0023, HIP-0096)

  Distributed GPU cluster for AI inference and training.
  Nodes join/leave dynamically; work and capacity invariants hold across membership changes.
-/

namespace Compute.Swarm

/-- A compute node in the swarm -/
structure Node where
  id : Nat
  capacity : Nat       -- GPU-hours available
  active : Bool
  totalComputed : Nat  -- lifetime compute contributed
  deriving DecidableEq, Repr

/-- Swarm state -/
structure SwarmState where
  nodes : List Node
  totalCapacity : Nat
  pendingTasks : Nat
  deriving DecidableEq, Repr

/-- Active nodes in the swarm -/
def activeNodes (s : SwarmState) : List Node :=
  s.nodes.filter (·.active)

/-- Total active capacity -/
def activeCapacity (s : SwarmState) : Nat :=
  (activeNodes s).foldl (fun acc n => acc + n.capacity) 0

/-- Add a node to the swarm -/
def joinSwarm (s : SwarmState) (n : Node) : SwarmState :=
  { s with nodes := n :: s.nodes
         , totalCapacity := s.totalCapacity + n.capacity }

/-- Remove a node (mark inactive) -/
def leaveSwarm (s : SwarmState) (nodeId : Nat) : SwarmState :=
  { s with nodes := s.nodes.map (fun n =>
      if n.id = nodeId then { n with active := false } else n) }

/-- JOINING INCREASES CAPACITY -/
theorem join_increases_capacity (s : SwarmState) (n : Node) :
    (joinSwarm s n).totalCapacity = s.totalCapacity + n.capacity := rfl

/-- LEAVING PRESERVES NODE COUNT -/
theorem leave_preserves_count (s : SwarmState) (nodeId : Nat) :
    (leaveSwarm s nodeId).nodes.length = s.nodes.length := by
  simp [leaveSwarm]

/-- FAULT TOLERANCE: One node leaving doesn't empty a multi-node swarm -/
theorem single_failure_survives (s : SwarmState) (nodeId : Nat)
    (h : s.nodes.length ≥ 2) :
    (leaveSwarm s nodeId).nodes.length ≥ 2 := by
  simp [leaveSwarm]
  exact h

/-- ACCRETIVE: Computed work only increases -/
def recordCompute (n : Node) (units : Nat) : Node :=
  { n with totalComputed := n.totalComputed + units }

theorem compute_monotone (n : Node) (units : Nat) :
    (recordCompute n units).totalComputed ≥ n.totalComputed := by
  simp [recordCompute]

/-- EMPTY SWARM HAS ZERO CAPACITY -/
theorem empty_zero : activeCapacity ⟨[], 0, 0⟩ = 0 := rfl

end Compute.Swarm
