/-
  Satori.Budget — acceptance predicates that do not compose, and a budgeted
  form that replaces composition.

  `Satori.CertifiedEvolution.BoundaryAdmissible` requires the acceptance
  predicate to be closed under composition. This module shows that "each step
  moves a state by at most 1" is not closed under composition, gives a costed
  notion of safety preservation in which costs add, proves that a gate with a
  fixed budget keeps the state within that budget for every finite list of
  proposals, and gives an instance on the integers together with one
  composition-closed boundary that accepts some non-identity maps and rejects
  a map preserving non-negativity.

  Pure Lean 4.14.0 core.
-/
import Satori.CertifiedEvolution

namespace Satori.Budget

open Satori.CertifiedEvolution

universe u v

/-! ## 1. A step bound is not closed under composition -/

/-- `Near f` says that `f` moves every integer by at most 1:
    `|f s - s| ≤ 1` for all `s`. -/
def Near (f : Int → Int) : Prop := ∀ s, Int.natAbs (f s - s) ≤ 1

/-- The map `s ↦ s + 1` moves every integer by at most 1, and the composite of
    this map with itself, `s ↦ (s + 1) + 1`, does not. -/
theorem drift_not_closed :
    Near (fun s => s + 1) ∧ ¬ Near (fun s => (s + 1) + 1) := by
  constructor
  · intro s
    show Int.natAbs (s + 1 - s) ≤ 1
    omega
  · intro h
    have h0 : Int.natAbs (((0 : Int) + 1) + 1 - 0) ≤ 1 := h 0
    omega

/-- No composition-closed boundary on `Int` that accepts `s ↦ s + 1` has all
    of its accepted maps moving every integer by at most 1. -/
theorem no_boundary_within_near (B : BoundaryAdmissible Int)
    (hsucc : B.Accept (fun s => s + 1)) : ¬ ∀ f, B.Accept f → Near f :=
  fun h => drift_not_closed.2 (h _ (B.cert_comp hsucc hsucc))

/-- There is no `BoundaryAdmissible Int` whose accepted maps are exactly the
    maps that move every integer by at most 1. -/
theorem no_boundary_for_drift :
    ¬ ∃ B : BoundaryAdmissible Int, ∀ f, B.Accept f ↔ Near f :=
  fun ⟨B, h⟩ =>
    no_boundary_within_near B ((h _).2 drift_not_closed.1) (fun f hf => (h f).1 hf)

/-! ## 2. Steps with a cost -/

/-- `HasCost Safe f c` says that `f` takes every state that is safe at level
    `b` to a state that is safe at level `b + c`, for every `b`. -/
def HasCost {S : Type u} (Safe : Nat → S → Prop) (f : S → S) (c : Nat) : Prop :=
  ∀ b s, Safe b s → Safe (b + c) (f s)

/-- The identity map has cost 0, for every family `Safe`. -/
theorem id_has_cost_zero {S : Type u} (Safe : Nat → S → Prop) :
    HasCost Safe (fun s => s) 0 :=
  fun _ _ h => h

/-- If `f` has cost `c₁` and `g` has cost `c₂`, then `s ↦ g (f s)` has cost
    `c₁ + c₂`. -/
theorem comp_has_cost {S : Type u} {Safe : Nat → S → Prop} {f g : S → S}
    {c₁ c₂ : Nat} (hf : HasCost Safe f c₁) (hg : HasCost Safe g c₂) :
    HasCost Safe (fun s => g (f s)) (c₁ + c₂) := by
  intro b s h
  rw [← Nat.add_assoc]
  exact hg _ _ (hf b s h)

/-- Apply a list of steps, each paired with a number, from the head of the list
    to its end. The numbers are ignored. -/
def runSteps {S : Type u} : List ((S → S) × Nat) → S → S
  | [], s => s
  | p :: ps, s => runSteps ps (p.1 s)

/-- The sum of the numbers paired with the steps of a list. -/
def totalCost {S : Type u} : List ((S → S) × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 + totalCost ps

/-- If every step of a finite list has the cost it is paired with, then running
    the list from a state that is safe at level `b₀` gives a state that is safe
    at level `b₀` plus the sum of the costs. -/
theorem run_safe_at_total_cost {S : Type u} {Safe : Nat → S → Prop}
    (steps : List ((S → S) × Nat))
    (hsteps : ∀ p, p ∈ steps → HasCost Safe p.1 p.2)
    (b₀ : Nat) (s : S) (h : Safe b₀ s) :
    Safe (b₀ + totalCost steps) (runSteps steps s) := by
  induction steps generalizing b₀ s with
  | nil => exact h
  | cons p ps ih =>
    show Safe (b₀ + (p.2 + totalCost ps)) (runSteps ps (p.1 s))
    rw [← Nat.add_assoc]
    exact ih (fun q hq => hsteps q (List.mem_cons_of_mem p hq)) _ _
      (hsteps p (List.mem_cons_self p ps) b₀ s h)

/-- Assume `Safe` is monotone in the level. If every step of a finite list has
    the cost it is paired with, the start state is safe at level `b₀`, and
    `b₀` plus the sum of the costs is at most `B`, then the state after running
    the list is safe at level `B`. -/
theorem run_safe_within_budget {S : Type u} {Safe : Nat → S → Prop}
    (mono : ∀ b b' s, b ≤ b' → Safe b s → Safe b' s)
    (steps : List ((S → S) × Nat))
    (hsteps : ∀ p, p ∈ steps → HasCost Safe p.1 p.2)
    (b₀ B : Nat) (s : S) (h : Safe b₀ s) (hB : b₀ + totalCost steps ≤ B) :
    Safe B (runSteps steps s) :=
  mono _ _ _ hB (run_safe_at_total_cost steps hsteps b₀ s h)

/-! ## 3. A budget gate against an arbitrary proposer -/

/-- The state of the gate: the current state and the total cost of the
    proposals applied so far. -/
structure GateState (S : Type u) where
  state : S
  spent : Nat

/-- A proposal: a map, a declared cost, and a witness. The witness type may
    depend on the map and on the declared cost; a single fixed witness type is
    the special case of a constant family. -/
structure Proposal (S : Type u) (W : (S → S) → Nat → Type v) where
  step : S → S
  cost : Nat
  witness : W step cost

/-- One gate decision. The proposed map is applied, and its declared cost added
    to `spent`, exactly when `check` returns `true` and `spent + cost ≤ B`;
    otherwise the gate state is unchanged. -/
def gate {S : Type u} {W : (S → S) → Nat → Type v}
    (check : (f : S → S) → (c : Nat) → W f c → Bool) (B : Nat)
    (g : GateState S) (p : Proposal S W) : GateState S :=
  if check p.step p.cost p.witness = true ∧ g.spent + p.cost ≤ B then
    ⟨p.step g.state, g.spent + p.cost⟩
  else g

/-- Apply the gate to a finite list of proposals, from the head of the list to
    its end. -/
def runGate {S : Type u} {W : (S → S) → Nat → Type v}
    (check : (f : S → S) → (c : Nat) → W f c → Bool) (B : Nat) :
    GateState S → List (Proposal S W) → GateState S
  | g, [] => g
  | g, p :: ps => runGate check B (gate check B g p) ps

/-- A proposal whose declared cost would take `spent` above `B` leaves the gate
    state unchanged, whatever the check returns. -/
theorem gate_refuses_over_budget {S : Type u} {W : (S → S) → Nat → Type v}
    (check : (f : S → S) → (c : Nat) → W f c → Bool) (B : Nat)
    (g : GateState S) (p : Proposal S W) (h : B < g.spent + p.cost) :
    gate check B g p = g :=
  if_neg (fun hc => Nat.not_le_of_lt h hc.2)

/-- A proposal that fails the check leaves the gate state unchanged. -/
theorem gate_refuses_failed_check {S : Type u} {W : (S → S) → Nat → Type v}
    (check : (f : S → S) → (c : Nat) → W f c → Bool) (B : Nat)
    (g : GateState S) (p : Proposal S W)
    (h : check p.step p.cost p.witness = false) :
    gate check B g p = g :=
  if_neg (fun hc => Bool.noConfusion (h.symm.trans hc.1))

private theorem gate_keeps {S : Type u} {W : (S → S) → Nat → Type v}
    {Safe : Nat → S → Prop}
    {check : (f : S → S) → (c : Nat) → W f c → Bool}
    (hcheck : ∀ f c w, check f c w = true → HasCost Safe f c) (B : Nat)
    (g : GateState S) (p : Proposal S W)
    (h : Safe g.spent g.state ∧ g.spent ≤ B) :
    Safe (gate check B g p).spent (gate check B g p).state ∧
      (gate check B g p).spent ≤ B := by
  unfold gate
  by_cases hc : check p.step p.cost p.witness = true ∧ g.spent + p.cost ≤ B
  · rw [if_pos hc]
    exact ⟨hcheck _ _ _ hc.1 _ _ h.1, hc.2⟩
  · rw [if_neg hc]
    exact h

/-- Suppose every proposal accepted by `check` has its declared cost. If a gate
    state is safe at the level `spent` and `spent ≤ B`, then the same two
    properties hold after any finite list of proposals. Monotonicity of `Safe`
    is not needed. -/
theorem gate_invariant {S : Type u} {W : (S → S) → Nat → Type v}
    {Safe : Nat → S → Prop}
    {check : (f : S → S) → (c : Nat) → W f c → Bool}
    (hcheck : ∀ f c w, check f c w = true → HasCost Safe f c) (B : Nat)
    (ps : List (Proposal S W)) (g : GateState S)
    (h : Safe g.spent g.state ∧ g.spent ≤ B) :
    Safe (runGate check B g ps).spent (runGate check B g ps).state ∧
      (runGate check B g ps).spent ≤ B := by
  induction ps generalizing g with
  | nil => exact h
  | cons p ps ih => exact ih _ (gate_keeps hcheck B g p h)

/-- **Budget gate safety.** Assume `Safe` is monotone in the level and every
    proposal accepted by `check` has its declared cost. Starting from a state
    `s₀` that is safe at level 0, with `spent = 0`, after any finite list of
    proposals the state is safe at level `B` and `spent ≤ B`. The witness type
    may depend on the proposed map and cost. -/
theorem budget_gate_safe {S : Type u} {W : (S → S) → Nat → Type v}
    {Safe : Nat → S → Prop}
    (mono : ∀ b b' s, b ≤ b' → Safe b s → Safe b' s)
    {check : (f : S → S) → (c : Nat) → W f c → Bool}
    (hcheck : ∀ f c w, check f c w = true → HasCost Safe f c)
    (B : Nat) (s₀ : S) (h₀ : Safe 0 s₀) (ps : List (Proposal S W)) :
    Safe B (runGate check B ⟨s₀, 0⟩ ps).state ∧
      (runGate check B ⟨s₀, 0⟩ ps).spent ≤ B :=
  have h := gate_invariant hcheck B ps ⟨s₀, 0⟩ ⟨h₀, Nat.zero_le B⟩
  ⟨mono _ _ _ h.2 h.1, h.2⟩

/-- Budget gate safety for a single witness type `W`, with a check of type
    `(S → S) → Nat → W → Bool`: under monotonicity and soundness of the check,
    from a state safe at level 0 with `spent = 0`, after any finite list of
    proposals the state is safe at level `B` and `spent ≤ B`. -/
theorem budget_gate_safe_fixed_witness {S : Type u} {W : Type v}
    {Safe : Nat → S → Prop}
    (mono : ∀ b b' s, b ≤ b' → Safe b s → Safe b' s)
    {check : (S → S) → Nat → W → Bool}
    (hcheck : ∀ f c w, check f c w = true → HasCost Safe f c)
    (B : Nat) (s₀ : S) (h₀ : Safe 0 s₀)
    (ps : List (Proposal S (fun _ _ => W))) :
    Safe B (runGate (W := fun _ _ => W) check B ⟨s₀, 0⟩ ps).state ∧
      (runGate (W := fun _ _ => W) check B ⟨s₀, 0⟩ ps).spent ≤ B :=
  budget_gate_safe (W := fun _ _ => W) mono hcheck B s₀ h₀ ps

/-! ## 4. Instance on the integers with origin 0 -/

/-- The integer `s` is within distance `b` of 0: `|s| ≤ b`. -/
def WithinDistance (b : Nat) (s : Int) : Prop := Int.natAbs s ≤ b

/-- `|s| ≤ b` and `b ≤ b'` give `|s| ≤ b'`. -/
theorem within_distance_mono (b b' : Nat) (s : Int) (hb : b ≤ b')
    (h : WithinDistance b s) : WithinDistance b' s :=
  Nat.le_trans h hb

/-- Every map that moves each integer by at most 1 has cost 1 for the family
    `|s| ≤ b`. -/
theorem near_has_cost_one {f : Int → Int} (hf : Near f) :
    HasCost WithinDistance f 1 := by
  intro b s h
  have h1 := hf s
  unfold WithinDistance at h ⊢
  omega

/-- The map `s ↦ s + 1` has cost 1 for the family `|s| ≤ b`. -/
theorem succ_has_cost_one : HasCost WithinDistance (fun s => s + 1) 1 :=
  near_has_cost_one drift_not_closed.1

/-- The map `s ↦ s - 1` has cost 1 for the family `|s| ≤ b`. -/
theorem pred_has_cost_one : HasCost WithinDistance (fun s => s - 1) 1 :=
  near_has_cost_one (fun s => by
    show Int.natAbs (s - 1 - s) ≤ 1
    omega)

/-- A witness for a map `f` on the integers: a number `bound` with a proof that
    `f` increases the distance from 0 by at most `bound`. -/
structure DistanceBound (f : Int → Int) where
  bound : Nat
  holds : ∀ s, Int.natAbs (f s) ≤ Int.natAbs s + bound

/-- The concrete check: accept when the bound proved by the witness is at most
    the declared cost. -/
def boundCheck (f : Int → Int) (c : Nat) (w : DistanceBound f) : Bool :=
  decide (w.bound ≤ c)

/-- Soundness of `boundCheck`: if it returns `true`, then `f` has cost `c` for
    the family `|s| ≤ b`. -/
theorem bound_check_sound (f : Int → Int) (c : Nat) (w : DistanceBound f)
    (h : boundCheck f c w = true) : HasCost WithinDistance f c := by
  intro b s hs
  have hw : w.bound ≤ c := of_decide_eq_true h
  have hf := w.holds s
  unfold WithinDistance at hs ⊢
  omega

/-- A proposal on the integers carrying a distance bound for its map. -/
abbrev IntProposal : Type := Proposal Int (fun f _ => DistanceBound f)

/-- The proposal `s ↦ s + 1` with declared cost 1. -/
def succProposal : IntProposal :=
  ⟨fun s => s + 1, 1, ⟨1, fun s => by omega⟩⟩

/-- The proposal `s ↦ s - 1` with declared cost 1. -/
def predProposal : IntProposal :=
  ⟨fun s => s - 1, 1, ⟨1, fun s => by omega⟩⟩

/-- A proposal with an under-declared cost: the map `s ↦ s + 5`, declared
    cost 1, with a witness proving the bound 5. -/
def underDeclaredProposal : IntProposal :=
  ⟨fun s => s + 5, 1, ⟨5, fun s => by omega⟩⟩

/-- For every finite list of integer proposals and every budget `B`, starting
    from 0 with `spent = 0`, the gate with `boundCheck` ends in a state `s`
    with `|s| ≤ B` and `spent ≤ B`. -/
theorem int_gate_safe (B : Nat) (ps : List IntProposal) :
    Int.natAbs (runGate boundCheck B ⟨0, 0⟩ ps).state ≤ B ∧
      (runGate boundCheck B ⟨0, 0⟩ ps).spent ≤ B :=
  budget_gate_safe (Safe := WithinDistance) within_distance_mono
    bound_check_sound B 0 (Nat.le_refl 0) ps

private theorem run_succ_replicate (B n k : Nat) (h : k + n ≤ B) :
    runGate boundCheck B ⟨(k : Int), k⟩ (List.replicate n succProposal) =
      ⟨((k + n : Nat) : Int), k + n⟩ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hstep : gate boundCheck B ⟨(k : Int), k⟩ succProposal =
        ⟨((k + 1 : Nat) : Int), k + 1⟩ := by
      have hc : boundCheck succProposal.step succProposal.cost
          succProposal.witness = true ∧ k + succProposal.cost ≤ B :=
        ⟨rfl, show k + 1 ≤ B by omega⟩
      exact if_pos hc
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [List.replicate_succ, runGate, hstep, ih (k + 1) (by omega), e]

/-- **The budget bound is attained.** For every budget `B`, the list of `B`
    copies of the proposal `s ↦ s + 1`, run from 0 with `spent = 0`, ends in
    the state `B` with `spent = B`. -/
theorem budget_bound_attained (B : Nat) :
    runGate boundCheck B ⟨0, 0⟩ (List.replicate B succProposal) =
      ⟨(B : Int), B⟩ := by
  have h := run_succ_replicate B B 0 (by omega)
  rw [Nat.zero_add] at h
  exact h

/-- With budget 3, three proposals `s ↦ s + 1` from 0 end in state 3 with
    `spent = 3`, so the final distance from 0 equals the budget. -/
theorem run_reaches_budget :
    (runGate boundCheck 3 ⟨0, 0⟩
        [succProposal, succProposal, succProposal]).state = 3 ∧
    (runGate boundCheck 3 ⟨0, 0⟩
        [succProposal, succProposal, succProposal]).spent = 3 :=
  ⟨rfl, rfl⟩

/-- With budget 3, the fourth proposal `s ↦ s + 1` passes the check but is
    refused: the gate state after four proposals is state 3 with `spent = 3`,
    and applying the fourth to that state changes nothing. -/
theorem gate_refuses_fourth_step :
    boundCheck succProposal.step succProposal.cost succProposal.witness = true ∧
    gate boundCheck 3 ⟨3, 3⟩ succProposal = ⟨3, 3⟩ ∧
    runGate boundCheck 3 ⟨0, 0⟩
        [succProposal, succProposal, succProposal, succProposal] = ⟨3, 3⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- `spent` adds the costs of applied proposals and does not measure the final
    distance: `s ↦ s + 1` followed by `s ↦ s - 1` from 0 with budget 3 ends in
    state 0 with `spent = 2`. -/
theorem spent_exceeds_final_distance :
    runGate boundCheck 3 ⟨0, 0⟩ [succProposal, predProposal] = ⟨0, 2⟩ :=
  rfl

/-- The under-declared proposal `s ↦ s + 5` with declared cost 1 fails the
    check and leaves the gate state unchanged, although its declared cost fits
    the budget 3. -/
theorem gate_refuses_under_declared_cost :
    boundCheck underDeclaredProposal.step underDeclaredProposal.cost
        underDeclaredProposal.witness = false ∧
    gate boundCheck 3 ⟨0, 0⟩ underDeclaredProposal = ⟨0, 0⟩ :=
  ⟨rfl, rfl⟩

private def absSum : List Int → Nat
  | [] => 0
  | x :: xs => Int.natAbs x + absSum xs

private theorem natAbs_le_absSum {x : Int} {xs : List Int} (h : x ∈ xs) :
    Int.natAbs x ≤ absSum xs := by
  induction h with
  | head as => exact Nat.le_add_right _ _
  | tail b _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Finitely many values of a map never establish a cost: for every finite list
    of points, every `f : Int → Int` and every `c`, some `g` agrees with `f` on
    those points and does not have cost `c` for the family `|s| ≤ b`. -/
theorem finite_sample_does_not_bound_cost (pts : List Int) (f : Int → Int)
    (c : Nat) :
    ∃ g : Int → Int, (∀ x, x ∈ pts → g x = f x) ∧
      ¬ HasCost WithinDistance g c := by
  let N : Nat := absSum pts + 1
  refine ⟨fun x => if x = (N : Int) then ((N + c + 1 : Nat) : Int) else f x,
    ?_, ?_⟩
  · intro x hx
    have hle := natAbs_le_absSum hx
    have hne : x ≠ (N : Int) := by
      intro e
      rw [e, Int.natAbs_ofNat] at hle
      exact Nat.not_succ_le_self _ hle
    exact if_neg hne
  · intro h
    have h' := h N (N : Int) (Nat.le_of_eq (Int.natAbs_ofNat N))
    unfold WithinDistance at h'
    dsimp only at h'
    rw [if_pos rfl, Int.natAbs_ofNat] at h'
    exact Nat.not_succ_le_self _ h'

/-- Let `check` have a single witness type and read the proposed map only at a
    finite list of points chosen from the declared cost and the witness (two
    maps agreeing there get the same answer). If `check` is sound for the
    family `|s| ≤ b`, then it returns `false` on every input. -/
theorem sound_sampling_check_rejects_all {W : Type v}
    (check : (Int → Int) → Nat → W → Bool) (pts : Nat → W → List Int)
    (hlocal : ∀ f g c w, (∀ x, x ∈ pts c w → g x = f x) →
      check g c w = check f c w)
    (hcheck : ∀ f c w, check f c w = true → HasCost WithinDistance f c)
    (f : Int → Int) (c : Nat) (w : W) : check f c w = false := by
  cases hf : check f c w with
  | false => rfl
  | true =>
    obtain ⟨g, hagree, hbad⟩ := finite_sample_does_not_bound_cost (pts c w) f c
    exact absurd (hcheck g c w ((hlocal f g c w hagree).trans hf)) hbad

/-! ## 5. A composition-closed boundary that is not trivial -/

/-- The boundary on `Int` that accepts the maps never decreasing their input:
    `s ≤ f s` for all `s`. It contains the identity and is closed under
    composition. -/
def nondecreasingBoundary : BoundaryAdmissible Int where
  Accept f := ∀ s, s ≤ f s
  accept_id := fun s => Int.le_refl s
  cert_comp := fun {f _} hf hg s => Int.le_trans (hf s) (hg (f s))

/-- The maps `s ↦ s + 1` and `s ↦ s + 2` are both different from the identity,
    both accepted by `nondecreasingBoundary`, and so is their composite
    `s ↦ (s + 1) + 2`. -/
theorem boundary_accepts_nonidentity_maps :
    (fun s : Int => s + 1) ≠ (fun s => s) ∧
    (fun s : Int => s + 2) ≠ (fun s => s) ∧
    nondecreasingBoundary.Accept (fun s => s + 1) ∧
    nondecreasingBoundary.Accept (fun s => s + 2) ∧
    nondecreasingBoundary.Accept (fun s => (s + 1) + 2) := by
  have h1 : nondecreasingBoundary.Accept (fun s => s + 1) :=
    fun s => show s ≤ s + 1 by omega
  have h2 : nondecreasingBoundary.Accept (fun s => s + 2) :=
    fun s => show s ≤ s + 2 by omega
  refine ⟨?_, ?_, h1, h2, nondecreasingBoundary.cert_comp h1 h2⟩
  · intro h
    have h0 : (0 : Int) + 1 = 0 := congrFun h 0
    omega
  · intro h
    have h0 : (0 : Int) + 2 = 0 := congrFun h 0
    omega

/-- The constant map `s ↦ 0` preserves `0 ≤ s` (its value is non-negative on
    every state) and is not accepted by `nondecreasingBoundary`. So that
    boundary does not accept every map preserving `0 ≤ s`. -/
theorem boundary_rejects_safe_map :
    (∀ s : Int, 0 ≤ s → 0 ≤ (fun _ : Int => (0 : Int)) s) ∧
    ¬ nondecreasingBoundary.Accept (fun _ => 0) := by
  refine ⟨fun _ _ => Int.le_refl 0, fun h => ?_⟩
  have h1 : (1 : Int) ≤ 0 := h 1
  omega

end Satori.Budget
