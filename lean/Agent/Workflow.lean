/-
  Multi-Agent Workflow Correctness

  Workflows are DAGs of agent tasks. Each task has a pre-condition
  (dependencies completed) and post-condition (outputs attested).

  Properties:
  - Tasks execute only when dependencies are met
  - Workflow completion implies all tasks completed or failed
  - Failed tasks never produce attested outputs
  - Disjoint partition bound: completedCount + failedCount ≤ total tasks
-/

namespace Agent.Workflow

/-- Task status -/
inductive Status where
  | pending
  | running
  | completed (outputHash : Nat)
  | failed (reason : String)
  deriving DecidableEq, Repr

/-- A workflow task -/
structure Task where
  id : Nat
  deps : List Nat     -- IDs of tasks this depends on
  status : Status
  deriving DecidableEq, Repr

/-- A workflow: list of tasks forming a DAG -/
structure Workflow where
  tasks : List Task
  deriving DecidableEq, Repr

/-- Is a task ready to execute? (all deps completed) -/
def isReady (w : Workflow) (t : Task) : Bool :=
  t.deps.all fun depId =>
    (w.tasks.find? (fun x => x.id == depId)).any fun dep =>
      match dep.status with
      | .completed _ => true
      | _ => false

/-- Is the workflow complete? (all tasks completed or failed) -/
def isComplete (w : Workflow) : Bool :=
  w.tasks.all fun t =>
    match t.status with
    | .completed _ | .failed _ => true
    | _ => false

/-- A task with no dependencies is always ready -/
theorem no_deps_always_ready (w : Workflow) (t : Task)
    (h : t.deps = []) :
    isReady w t = true := by
  simp [isReady, h]

/-- Empty workflow is complete -/
theorem empty_complete : isComplete ⟨[]⟩ = true := rfl

/-- Completed task has an output hash -/
def outputOf (t : Task) : Option Nat :=
  match t.status with
  | .completed h => some h
  | _ => none

/-- Failed tasks have no output -/
theorem failed_no_output (t : Task) (r : String)
    (h : t.status = .failed r) :
    outputOf t = none := by
  simp [outputOf, h]

/-- Pending tasks have no output -/
theorem pending_no_output (t : Task) (h : t.status = .pending) :
    outputOf t = none := by
  simp [outputOf, h]

/-- Completed tasks have an attested output hash -/
theorem completed_has_output (t : Task) (hash : Nat)
    (h : t.status = .completed hash) :
    outputOf t = some hash := by
  simp [outputOf, h]

/-- Count completed tasks -/
def completedCount (w : Workflow) : Nat :=
  (w.tasks.filter fun t => match t.status with
    | .completed _ => true | _ => false).length

/-- Count failed tasks -/
def failedCount (w : Workflow) : Nat :=
  (w.tasks.filter fun t => match t.status with
    | .failed _ => true | _ => false).length

/-- Auxiliary disjoint-count lemma on task lists. -/
private theorem disjoint_counts_le (ts : List Task) :
    (ts.filter fun t => match t.status with | .completed _ => true | _ => false).length +
    (ts.filter fun t => match t.status with | .failed _ => true | _ => false).length
    ≤ ts.length := by
  induction ts with
  | nil => simp
  | cons hd tl ih =>
    cases h : hd.status <;> simp [List.filter, h] <;> omega

/-- **Theorem (tight disjoint partition bound):** because `.completed` and
    `.failed` are mutually exclusive states, `completedCount + failedCount`
    never exceeds `w.tasks.length`. -/
theorem complete_accounts_all (w : Workflow) :
    completedCount w + failedCount w ≤ w.tasks.length :=
  disjoint_counts_le w.tasks

/-- **Theorem (complete workflow exact partition):** when a workflow is
    complete, every task is either completed or failed, so
    `completedCount + failedCount = w.tasks.length`. -/
private theorem complete_exact_aux (ts : List Task)
    (h : ts.all (fun t => match t.status with | .completed _ | .failed _ => true | _ => false) = true) :
    (ts.filter fun t => match t.status with | .completed _ => true | _ => false).length +
    (ts.filter fun t => match t.status with | .failed _ => true | _ => false).length
    = ts.length := by
  induction ts with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hs : hd.status with
    | pending => simp [hs] at h
    | running => simp [hs] at h
    | completed hash =>
      have htl := ih h.2
      simp [List.filter, hs]
      omega
    | failed r =>
      have htl := ih h.2
      simp [List.filter, hs]
      omega

theorem complete_exact_partition (w : Workflow) (h : isComplete w = true) :
    completedCount w + failedCount w = w.tasks.length :=
  complete_exact_aux w.tasks h

end Agent.Workflow
