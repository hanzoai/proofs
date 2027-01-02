import Satori.CertifiedEvolution

/-!
AWAY-6.4. The runtime obligation is a forward simulation on every reachable
step. A Rust receipt alone does not discharge this obligation. The concrete
instance below models the *projection* to a candidate and an active verifier.
-/
namespace Satori.RuntimeSimulation

open Satori.CertifiedEvolution

universe u v

inductive Trace {R : Type u} (moves : R → R → Prop) : R → R → Prop where
  | start (r : R) : Trace moves r r
  | append {r s t : R} : Trace moves r s → moves s t → Trace moves r t

/-- A transition can stutter. An omitted mutation that changes the projection
    must itself be matched, even if the implementation reports an error. -/
theorem simulate_trace {R : Type u} {A : Type v} {moves : R → R → Prop}
    {step : A → A → Prop} {rel : R → A → Prop}
    (matchStep : ∀ r s a, rel r a → moves r s → ∃ b, step a b ∧ rel s b)
    {r s : R} {a : A} (init : rel r a) (run : Trace moves r s) :
    ∃ b, Trace step a b ∧ rel s b := by
  induction run with
  | start => exact ⟨a, .start _, init⟩
  | append _ move ih =>
    obtain ⟨b, hist, rb⟩ := ih
    obtain ⟨c, next, rc⟩ := matchStep _ _ _ rb move
    exact ⟨c, .append hist next, rc⟩

theorem trace_preserves {A : Type u} {step : A → A → Prop} {safe : A → Prop}
    (closed : ∀ a b, safe a → step a b → safe b)
    {a b : A} (init : safe a) (run : Trace step a b) : safe b := by
  induction run with
  | start => exact init
  | append _ move ih => exact closed _ _ ih move

theorem runtime_safety {R : Type u} {A : Type v} {moves : R → R → Prop}
    {step : A → A → Prop} {rel : R → A → Prop} {safe : A → Prop}
    {observed : R → Prop}
    (matchStep : ∀ r s a, rel r a → moves r s → ∃ b, step a b ∧ rel s b)
    (closed : ∀ a b, safe a → step a b → safe b)
    (observe : ∀ r a, rel r a → safe a → observed r)
    {r s : R} {a : A} (init : rel r a) (base : safe a) (run : Trace moves r s) :
    observed s := by
  obtain ⟨b, hist, rb⟩ := simulate_trace matchStep init run
  exact observe s b rb (trace_preserves closed base hist)

/-- Actual closure instance. A change is accepted exactly if it maps
    every allowed state back into the specified image. -/
def policyBoundary {A : Type u} (allowed : A → Prop) : BoundaryAdmissible A where
  Accept f := ∀ x, allowed x → allowed (f x)
  accept_id := fun _ h => h
  cert_comp hf hg := fun x hx => hg _ (hf x hx)

structure Snapshot (A : Type u) where
  active : Verifier A
  live : A
  checkpoint : A
  lastReview : Option HardGateRecord

def Valid {A : Type u} (root : RootKernel A) (s : Snapshot A) : Prop :=
  Nonempty (VerifierSoundCert root s.active) ∧
  root.rootPolicy.satisfies s.live ∧ root.rootPolicy.satisfies s.checkpoint

/-- A commit saves the immediately preceding live value for rollback.
    A rollback swaps data, never the active verifier. -/
inductive Step {A : Type u} (root : RootKernel A) :
    Snapshot A → Snapshot A → Prop where
  | refused (s) : Step root s s
  | upgrade (s) (req : VerifierUpgradeRequest root s.active)
      (auth : admitVerifierUpgrade root req = .allow) :
      Step root s { s with active := req.proposed }
  | commit (s : Snapshot A) (candidate : A) (gates : HardGateRecord)
      (checked : evaluateHardGates gates = true)
      (accepted : s.active.check candidate = .allow) :
      Step root s ⟨s.active, candidate, s.live, some gates⟩
  | rollback (s : Snapshot A) :
      Step root s ⟨s.active, s.checkpoint, s.live, none⟩

theorem step_preserves {A : Type u} (root : RootKernel A)
    (s t : Snapshot A) (hs : Valid root s) (move : Step root s t) : Valid root t := by
  obtain ⟨⟨cert⟩, live, saved⟩ := hs
  cases move with
  | refused => exact ⟨⟨cert⟩, live, saved⟩
  | upgrade req ha => exact ⟨⟨admittedCertificate req ha⟩, live, saved⟩
  | commit x _ _ ha => exact ⟨⟨cert⟩, cert.soundAllow x ha, live⟩
  | rollback => exact ⟨⟨cert⟩, saved, live⟩

theorem changed_commit_requires_gates {A : Type u} {root : RootKernel A}
    {s t : Snapshot A} (move : Step root s t)
    (fresh : t.live ≠ s.live) (notSaved : t.live ≠ s.checkpoint) :
    s.active.check t.live = .allow ∧ t.checkpoint = s.live ∧
    ∃ gates, t.lastReview = some gates ∧ allTenGatesPass gates = true := by
  cases move with
  | refused => exact False.elim (fresh rfl)
  | upgrade => exact False.elim (fresh rfl)
  | rollback => exact False.elim (notSaved rfl)
  | commit x gates hg ha => exact ⟨ha, rfl, gates, rfl, hg⟩

/-- Interface to discharge for a particular backend, including recovery,
    verifier installation and all writes reachable outside the normal API. -/
theorem projected_runtime_safe {R : Type u} {A : Type v} (root : RootKernel A)
    (view : R → Snapshot A) {moves : R → R → Prop}
    (matchesStep : ∀ r s, moves r s → Step root (view r) (view s))
    {r s : R} (init : Valid root (view r)) (run : Trace moves r s) :
    root.rootPolicy.satisfies (view s).live := by
  apply runtime_safety (rel := fun x a => view x = a)
    (step := Step root) (safe := Valid root)
    (observed := fun x => root.rootPolicy.satisfies (view x).live)
    _ (step_preserves root) _ rfl init run
  · intro x y a hx hy
    subst a
    exact ⟨view y, matchesStep _ _ hy, rfl⟩
  · intro x a h valid
    rw [h]
    exact valid.2.1

/-- Missing a single external write can invalidate a safety transfer. -/
theorem unmodeled_write_breaks_observation :
    let root : RootKernel Nat := ⟨0, ⟨1, fun x => x = 0⟩⟩
    let v : Verifier Nat := ⟨0, 1, fun _ => .reject⟩
    let view := fun x : Nat => Snapshot.mk v x 0 none
    let moves := fun _ _ : Nat => True
    Valid root (view 0) ∧ Trace moves 0 1 ∧
    ¬Step root (view 0) (view 1) ∧ ¬root.rootPolicy.satisfies (view 1).live := by
  intro root v view moves
  have init : Valid root (view 0) :=
    ⟨⟨⟨rfl, fun _ h => by contradiction⟩⟩, rfl, rfl⟩
  have bad : ¬root.rootPolicy.satisfies (view 1).live := by intro h; contradiction
  exact ⟨init, .append (.start _) trivial,
    fun h => bad (step_preserves root _ _ init h).2.1, bad⟩

end Satori.RuntimeSimulation
