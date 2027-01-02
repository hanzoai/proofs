/-
  Satori.Simulation: forward simulation between a concrete runtime and an
  abstract certified system, and safety of gated evolution.

  A `System` is a set of initial states and a step relation. A `Simulation`
  from a concrete system to an abstract one is a relation between their states
  under which every concrete initial state is matched by an abstract initial
  state, and every concrete step is matched by zero or more abstract steps.
  An inductive invariant of the abstract system (one that holds on the initial
  states and is preserved by every step from any state satisfying it) then
  gives a property of every reachable concrete state, provided the property
  follows from the relation and the invariant.

  The second part treats a gate: a proposed next state is adopted only if a
  Boolean check accepts it with its witness. If every accepted transition
  preserves safety and the start state is safe, the state after any finite
  sequence of proposals is safe, with no assumption about who produced the
  proposals.

  Nothing here states that a particular runtime or checker meets these
  hypotheses. They are obligations on whoever instantiates the theorems.

  Pure Lean 4.14.0 core.
-/

namespace Satori.Simulation

universe u v w

/-! ## 1. Transition systems and reachability -/

/-- A transition system on states `σ`: a predicate of initial states and a
    step relation. -/
structure System (σ : Type u) where
  init : σ → Prop
  step : σ → σ → Prop

/-- The states reachable from an initial state by finitely many steps. -/
inductive Reach {σ : Type u} (S : System σ) : σ → Prop where
  | init {s : σ} : S.init s → Reach S s
  | step {s t : σ} : Reach S s → S.step s t → Reach S t

/-- The reflexive-transitive closure of a relation `r`. -/
inductive Star {σ : Type u} (r : σ → σ → Prop) : σ → σ → Prop where
  | refl (a : σ) : Star r a a
  | tail {a b c : σ} : Star r a b → r b c → Star r a c

/-- A single step of `r` belongs to its reflexive-transitive closure. -/
private theorem star_single {σ : Type u} {r : σ → σ → Prop} {a b : σ} (h : r a b) :
    Star r a b :=
  Star.tail (Star.refl a) h

/-- The reflexive-transitive closure of `r` is transitive. -/
private theorem star_trans {σ : Type u} {r : σ → σ → Prop} {a b c : σ}
    (hab : Star r a b) (hbc : Star r b c) : Star r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hstep ih => exact Star.tail ih hstep

/-- A state reached from a reachable state by zero or more steps is
    reachable. -/
theorem reach_star {σ : Type u} {A : System σ} {x x' : σ}
    (hx : Reach A x) (h : Star A.step x x') : Reach A x' := by
  induction h with
  | refl => exact hx
  | tail _ hstep ih => exact Reach.step ih hstep

/-! ## 2. Forward simulation -/

/-- A forward simulation of the concrete system `C` by the abstract system
    `A`. `init_sim` matches each concrete initial state with an abstract
    initial state. `step_sim` matches each concrete step from a related pair
    with zero or more abstract steps. -/
structure Simulation {ρ : Type u} {σ : Type v} (C : System ρ) (A : System σ) where
  rel : ρ → σ → Prop
  init_sim : ∀ r, C.init r → ∃ x, A.init x ∧ rel r x
  step_sim : ∀ r r' x, rel r x → C.step r r' →
    ∃ x', Star A.step x x' ∧ rel r' x'

/-- Given a forward simulation of `C` by `A`, every reachable state of `C` is
    related to some reachable state of `A`. -/
theorem simulation_reach {ρ : Type u} {σ : Type v} {C : System ρ} {A : System σ}
    (sim : Simulation C A) :
    ∀ r, Reach C r → ∃ x, Reach A x ∧ sim.rel r x := by
  intro r hr
  induction hr with
  | init h =>
    obtain ⟨x, hx, hrel⟩ := sim.init_sim _ h
    exact ⟨x, Reach.init hx, hrel⟩
  | step _ hstep ih =>
    obtain ⟨x, hx, hrel⟩ := ih
    obtain ⟨x', hstar, hrel'⟩ := sim.step_sim _ _ _ hrel hstep
    exact ⟨x', reach_star hx hstar, hrel'⟩

/-- A predicate that holds on all initial states and is preserved by every
    step holds on all reachable states. -/
theorem invariant_reach {σ : Type u} {A : System σ} {Safe : σ → Prop}
    (hinit : ∀ x, A.init x → Safe x)
    (hstep : ∀ x x', Safe x → A.step x x' → Safe x') :
    ∀ x, Reach A x → Safe x := by
  intro x hx
  induction hx with
  | init h => exact hinit _ h
  | step _ h ih => exact hstep _ _ ih h

/-- Safety transfer along a forward simulation. If `Safe` is an inductive
    invariant of the abstract system, and `SafeR r` follows whenever `r` is
    related to an abstract state satisfying `Safe`, then `SafeR` holds on every
    reachable concrete state. -/
theorem simulation_safety {ρ : Type u} {σ : Type v} {C : System ρ} {A : System σ}
    (sim : Simulation C A) {Safe : σ → Prop} {SafeR : ρ → Prop}
    (hinit : ∀ x, A.init x → Safe x)
    (hstep : ∀ x x', Safe x → A.step x x' → Safe x')
    (obs : ∀ r x, sim.rel r x → Safe x → SafeR r) :
    ∀ r, Reach C r → SafeR r := by
  intro r hr
  obtain ⟨x, hx, hrel⟩ := simulation_reach sim r hr
  exact obs r x hrel (invariant_reach hinit hstep x hx)

/-! ## 3. Composition of simulations -/

/-- Given a forward simulation of `C` by `A`, if `r` is related to `x` and `C`
    runs from `r` to `r'` in finitely many steps, then `A` runs in finitely
    many steps from `x` to some `x'` related to `r'`. -/
theorem simulation_star {ρ : Type u} {σ : Type v} {C : System ρ} {A : System σ}
    (sim : Simulation C A) {r r' : ρ} {x : σ}
    (hrel : sim.rel r x) (h : Star C.step r r') :
    ∃ x', Star A.step x x' ∧ sim.rel r' x' := by
  induction h with
  | refl => exact ⟨x, Star.refl x, hrel⟩
  | tail _ hstep ih =>
    obtain ⟨y, hxy, hy⟩ := ih
    obtain ⟨z, hyz, hz⟩ := sim.step_sim _ _ _ hy hstep
    exact ⟨z, star_trans hxy hyz, hz⟩

/-- The composite of two simulations, related by relational composition of
    their relations. -/
def Simulation.comp {ρ : Type u} {τ : Type v} {σ : Type w}
    {C : System ρ} {B : System τ} {A : System σ}
    (f : Simulation C B) (g : Simulation B A) : Simulation C A where
  rel r x := ∃ y, f.rel r y ∧ g.rel y x
  init_sim r hr := by
    obtain ⟨y, hy, hry⟩ := f.init_sim r hr
    obtain ⟨x, hx, hyx⟩ := g.init_sim y hy
    exact ⟨x, hx, y, hry, hyx⟩
  step_sim r r' x hrel hstep := by
    obtain ⟨y, hry, hyx⟩ := hrel
    obtain ⟨y', hyy', hry'⟩ := f.step_sim r r' y hry hstep
    obtain ⟨x', hxx', hy'x'⟩ := simulation_star g hyx hyy'
    exact ⟨x', hxx', y', hry', hy'x'⟩

/-- Simulations compose: from a simulation of `C` by `B` and of `B` by `A`
    there is a simulation of `C` by `A` whose relation is the relational
    composition of the two. -/
theorem simulation_comp {ρ : Type u} {τ : Type v} {σ : Type w}
    {C : System ρ} {B : System τ} {A : System σ}
    (f : Simulation C B) (g : Simulation B A) :
    ∃ h : Simulation C A, ∀ r x, h.rel r x ↔ ∃ y, f.rel r y ∧ g.rel y x :=
  ⟨f.comp g, fun _ _ => Iff.rfl⟩

/-- Two-level safety transfer (for example: exact model `A`, reference
    implementation `B`, quantized runtime `C`). Given forward simulations of
    `C` by `B` and of `B` by `A`, and an inductive invariant `Safe` of `A`,
    suppose `SafeC r` follows whenever `r` is related to some `y`, `y` is
    related to some `x`, and `Safe x` holds. Then `SafeC` holds on every
    reachable state of `C`. -/
theorem two_level_safety {ρ : Type u} {τ : Type v} {σ : Type w}
    {C : System ρ} {B : System τ} {A : System σ}
    (f : Simulation C B) (g : Simulation B A)
    {Safe : σ → Prop} {SafeC : ρ → Prop}
    (hinit : ∀ x, A.init x → Safe x)
    (hstep : ∀ x x', Safe x → A.step x x' → Safe x')
    (obs : ∀ r y x, f.rel r y → g.rel y x → Safe x → SafeC r) :
    ∀ r, Reach C r → SafeC r :=
  simulation_safety (f.comp g) hinit hstep
    (fun r x hrel hx =>
      Exists.elim hrel (fun y h => obs r y x h.1 h.2 hx))

/-! ## 4. Functional abstraction -/

/-- The simulation given by an abstraction function `alpha` that sends initial
    states to initial states and steps to steps. Its relation is
    `alpha r = x`. -/
def Simulation.ofFunction {ρ : Type u} {σ : Type v} {C : System ρ} {A : System σ}
    (alpha : ρ → σ)
    (hinit : ∀ r, C.init r → A.init (alpha r))
    (hstep : ∀ r r', C.step r r' → A.step (alpha r) (alpha r')) :
    Simulation C A where
  rel r x := alpha r = x
  init_sim r hr := ⟨alpha r, hinit r hr, rfl⟩
  step_sim r r' x hrel h := by
    subst hrel
    exact ⟨alpha r', star_single (hstep r r' h), rfl⟩

/-- Safety through an abstraction function. If `alpha` maps initial states to
    initial states and each concrete step to one abstract step, and `Safe` is
    an inductive invariant of the abstract system, then `Safe (alpha r)` for
    every reachable concrete state `r`. -/
theorem abstraction_safety {ρ : Type u} {σ : Type v} {C : System ρ} {A : System σ}
    (alpha : ρ → σ)
    (hinit : ∀ r, C.init r → A.init (alpha r))
    (hstep : ∀ r r', C.step r r' → A.step (alpha r) (alpha r'))
    {Safe : σ → Prop}
    (sinit : ∀ x, A.init x → Safe x)
    (sstep : ∀ x x', Safe x → A.step x x' → Safe x') :
    ∀ r, Reach C r → Safe (alpha r) :=
  simulation_safety (Simulation.ofFunction alpha hinit hstep) sinit sstep
    (fun _ _ hrel hx => by
      change alpha _ = _ at hrel
      rw [hrel]
      exact hx)

/-! ## 5. Gated evolution -/

/-- One gated step: adopt the proposed state `p.1` if `check` accepts the
    transition with witness `p.2`, and otherwise keep the current state. -/
def gated {X : Type u} {W : Type v} (check : X → X → W → Bool)
    (x : X) (p : X × W) : X :=
  if check x p.1 p.2 then p.1 else x

/-- Apply `gated` to a finite list of proposals from left to right. -/
def runGated {X : Type u} {W : Type v} (check : X → X → W → Bool)
    (x0 : X) (ps : List (X × W)) : X :=
  ps.foldl (gated check) x0

/-- If every accepted transition preserves `Safe`, then one gated step
    preserves `Safe` for any proposal. -/
theorem gated_step_safe {X : Type u} {W : Type v} {check : X → X → W → Bool}
    {Safe : X → Prop}
    (hsound : ∀ x x' w, check x x' w = true → Safe x → Safe x')
    (x : X) (p : X × W) (hx : Safe x) : Safe (gated check x p) := by
  unfold gated
  by_cases h : check x p.1 p.2 = true
  · rw [if_pos h]
    exact hsound x p.1 p.2 h hx
  · rw [if_neg h]
    exact hx

/-- Safety of gated evolution against an arbitrary proposer. If every accepted
    transition preserves `Safe` and the start state is safe, then the state
    after any finite list of proposals is safe. -/
theorem gated_run_safe {X : Type u} {W : Type v} {check : X → X → W → Bool}
    {Safe : X → Prop}
    (hsound : ∀ x x' w, check x x' w = true → Safe x → Safe x')
    {x0 : X} (h0 : Safe x0) :
    ∀ ps : List (X × W), Safe (runGated check x0 ps) := by
  intro ps
  unfold runGated
  induction ps generalizing x0 with
  | nil => exact h0
  | cons p ps ih => exact ih (gated_step_safe hsound x0 p h0)

/-! ## 6. Gated evolution as a simulated system -/

/-- The system that starts at `x0` and takes one gated step per proposal, the
    proposal being arbitrary. -/
def gatedSystem {X : Type u} {W : Type v} (check : X → X → W → Bool)
    (x0 : X) : System X where
  init x := x = x0
  step x y := ∃ p : X × W, y = gated check x p

/-- The system that starts at `x0` and whose steps are exactly the transitions
    accepted by `check` with some witness. -/
def kernelSystem {X : Type u} {W : Type v} (check : X → X → W → Bool)
    (x0 : X) : System X where
  init x := x = x0
  step x y := ∃ w : W, check x y w = true

/-- The gated system is simulated by the accepted-transition system under
    equality of states. A rejected proposal is matched by zero abstract
    steps. -/
def gatedSimulation {X : Type u} {W : Type v} (check : X → X → W → Bool)
    (x0 : X) : Simulation (gatedSystem check x0) (kernelSystem check x0) where
  rel r x := r = x
  init_sim r hr := ⟨r, hr, rfl⟩
  step_sim r r' x hrel hstep := by
    subst hrel
    obtain ⟨p, hp⟩ := hstep
    refine ⟨r', ?_, rfl⟩
    unfold gated at hp
    by_cases h : check r p.1 p.2 = true
    · rw [if_pos h] at hp
      subst hp
      exact star_single ⟨p.2, h⟩
    · rw [if_neg h] at hp
      subst hp
      exact Star.refl _

/-- If every accepted transition preserves `Safe` and `x0` is safe, then every
    reachable state of `gatedSystem check x0` is safe. The proof applies
    `simulation_safety` to `gatedSimulation`. -/
theorem gated_system_safe {X : Type u} {W : Type v} {check : X → X → W → Bool}
    {Safe : X → Prop}
    (hsound : ∀ x x' w, check x x' w = true → Safe x → Safe x')
    {x0 : X} (h0 : Safe x0) :
    ∀ x, Reach (gatedSystem check x0) x → Safe x :=
  simulation_safety (gatedSimulation check x0) (Safe := Safe) (SafeR := Safe)
    (fun _ hx => by
      change _ = x0 at hx
      rw [hx]
      exact h0)
    (fun x x' hx hstep =>
      Exists.elim hstep (fun w hw => hsound x x' w hw hx))
    (fun _ _ hrel hx => by
      change _ = _ at hrel
      rw [hrel]
      exact hx)

/-- For any check, start state `x0` and finite list of proposals, the state
    `runGated check x0 ps` is reachable in `gatedSystem check x0`. -/
theorem gated_run_reach {X : Type u} {W : Type v} (check : X → X → W → Bool)
    (x0 : X) (ps : List (X × W)) :
    Reach (gatedSystem check x0) (runGated check x0 ps) := by
  have key : ∀ (qs : List (X × W)) (x : X), Reach (gatedSystem check x0) x →
      Reach (gatedSystem check x0) (qs.foldl (gated check) x) := by
    intro qs
    induction qs with
    | nil => intro x hx; exact hx
    | cons q qs ih => intro x hx; exact ih _ (Reach.step hx ⟨q, rfl⟩)
  exact key ps x0 (Reach.init rfl)

/-- The statement of `gated_run_safe` (if every accepted transition preserves
    `Safe` and `x0` is safe, then the state after any finite list of proposals
    is safe), derived a second time through the simulation theorem. It is a
    second proof of that result, not a separate one. -/
theorem gated_run_safe_by_simulation {X : Type u} {W : Type v}
    {check : X → X → W → Bool} {Safe : X → Prop}
    (hsound : ∀ x x' w, check x x' w = true → Safe x → Safe x')
    {x0 : X} (h0 : Safe x0) :
    ∀ ps : List (X × W), Safe (runGated check x0 ps) :=
  fun ps => gated_system_safe hsound h0 _ (gated_run_reach check x0 ps)

/-! ## 7. Instance over the integers -/

/-- Accept `x → x'` with witness `w` when `x' = x + w` and `0 ≤ w`. -/
def intCheck (x x' w : Int) : Bool :=
  decide (x' = x + w ∧ 0 ≤ w)

/-- Every transition accepted by `intCheck` preserves nonnegativity. -/
theorem int_check_sound (x x' w : Int) (h : intCheck x x' w = true)
    (hx : 0 ≤ x) : 0 ≤ x' := by
  have h' : x' = x + w ∧ 0 ≤ w := of_decide_eq_true h
  omega

/-- Proposals as pairs (next state, witness). Starting from `0`, the first and
    fourth are accepted. The second claims a jump its witness does not give,
    and the third has a negative witness. -/
def intProposals : List (Int × Int) :=
  [(5, 5), (100, 1), (3, -2), (12, 7)]

/-- At state `5`, `intCheck` rejects the proposal `100` with witness `1` and the
    proposal `3` with witness `-2`. -/
theorem int_forged_rejected :
    intCheck 5 100 1 = false ∧ intCheck 5 3 (-2) = false := by
  decide

/-- The gated run of `intProposals` from `0` ends in `12`. -/
theorem int_gated_run_value : runGated intCheck 0 intProposals = 12 := by
  decide

/-- The gated run of `intProposals` from `0` ends in a nonnegative state, as an
    instance of `gated_run_safe`. -/
theorem int_gated_run_safe : 0 ≤ runGated intCheck 0 intProposals :=
  gated_run_safe (Safe := fun x : Int => 0 ≤ x) int_check_sound
    (Int.le_refl 0) intProposals

/-! ## 8. Negative control: an unsound check -/

/-- A check that accepts every transition. -/
def acceptAll (_ _ _ : Int) : Bool :=
  true

/-- `acceptAll` does not satisfy the soundness hypothesis for
    nonnegativity. -/
theorem accept_all_not_sound :
    ¬ ∀ x x' w : Int, acceptAll x x' w = true → 0 ≤ x → 0 ≤ x' := by
  intro h
  exact absurd (h 0 (-1) 0 rfl (Int.le_refl 0)) (by decide)

/-- With `acceptAll`, a single proposal takes the safe state `0` to a negative
    state. -/
theorem accept_all_reaches_unsafe :
    (0 : Int) ≤ 0 ∧ ¬ 0 ≤ runGated acceptAll 0 [(-1, 0)] := by
  decide

/-! ## 9. Negative control: a missing step obligation -/

/-- Abstract system on `Bool`: starts at `false` and never changes state. -/
def stillSystem : System Bool where
  init x := x = false
  step x x' := x' = x

/-- Concrete system on `Bool`: starts at `false` and may move to `true`. -/
def flipSystem : System Bool where
  init r := r = false
  step r r' := r = false ∧ r' = true

/-- In `stillSystem`, every reachable state equals `false`. -/
theorem still_system_safe : ∀ x, Reach stillSystem x → x = false :=
  invariant_reach (A := stillSystem) (Safe := fun x => x = false)
    (fun _ h => h)
    (fun _ _ hx h => Eq.trans h hx)

/-- The state `true` is reachable in `flipSystem`. -/
theorem flip_system_reaches_true : Reach flipSystem true :=
  Reach.step (s := false) (Reach.init rfl) ⟨rfl, rfl⟩

/-- Under the equality relation the initial obligation holds from `flipSystem`
    to `stillSystem` but the step obligation fails. -/
theorem flip_still_step_sim_fails :
    (∀ r, flipSystem.init r → ∃ x, stillSystem.init x ∧ r = x) ∧
    ¬ (∀ r r' x : Bool, r = x → flipSystem.step r r' →
        ∃ x', Star stillSystem.step x x' ∧ r' = x') := by
  refine ⟨fun r hr => ⟨r, hr, rfl⟩, ?_⟩
  intro h
  obtain ⟨x', hstar, hx'⟩ := h false true false rfl ⟨rfl, rfl⟩
  have hreach : Reach stillSystem x' := reach_star (Reach.init rfl) hstar
  have hfalse : x' = false := still_system_safe x' hreach
  exact absurd (Eq.trans hx' hfalse) (by decide)

/-- No relation whatever gives a simulation of `flipSystem` by `stillSystem`
    under which an abstract state equal to `false` forces the concrete state to
    equal `false`. -/
theorem flip_still_no_safe_simulation (sim : Simulation flipSystem stillSystem) :
    ¬ ∀ r x, sim.rel r x → x = false → r = false := by
  intro obs
  have h : true = false :=
    simulation_safety sim (Safe := fun x => x = false)
      (SafeR := fun r => r = false)
      (fun _ h => h)
      (fun _ _ hx h => Eq.trans h hx)
      obs true flip_system_reaches_true
  exact absurd h (by decide)

end Satori.Simulation
