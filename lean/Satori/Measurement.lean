/-
  Conditional numerical refinement and finite collective evidence.
  Distances, tolerances and scores are measured in fixed integer units.
  No floating-point error estimates or experimental receipts are assumed here.
-/
namespace Satori.Measurement

universe u

/-- Integer-score version of the scalarization comparison in Proposition 3.7.
    Scores can be fixed-point values with a common scale. This is an exact
    comparison, with no claim that such a pair of candidates always exists. -/
theorem scalarization_gap (α β qSafe qUnsafe sSafe sUnsafe : Int) :
    α * qSafe + β * sSafe < α * qUnsafe + β * sUnsafe ↔
      β * (sSafe - sUnsafe) < α * (qUnsafe - qSafe) := by
  rw [Int.mul_sub, Int.mul_sub]
  constructor <;> intro h <;> omega

/-! ## Propagation of a certified error budget through a finite execution -/

/-- To instantiate this record, prove stability of the reference step and a
    bound on the implementation error at a common input. -/
structure Stage {X : Type u} (d : X → X → Nat) where
  reference : X → X
  runtime : X → X
  gain : Nat
  noise : Nat
  stable : ∀ x y, d (reference x) (reference y) ≤ gain * d x y
  localError : ∀ y, d (reference y) (runtime y) ≤ noise

def budget {X : Type u} {d : X → X → Nat} (steps : List (Stage d)) (e : Nat) : Nat :=
  steps.foldl (fun b s => s.gain * b + s.noise) e

def referenceRun {X : Type u} {d : X → X → Nat} (steps : List (Stage d)) (x : X) : X :=
  steps.foldl (fun z s => s.reference z) x

def runtimeRun {X : Type u} {d : X → X → Nat} (steps : List (Stage d)) (x : X) : X :=
  steps.foldl (fun z s => s.runtime z) x

/-- Conditional forward error estimate, with possibly different gains and
    additive local errors at every stage. -/
theorem accumulated_error {X : Type u} {d : X → X → Nat}
    (triangle : ∀ x y z, d x z ≤ d x y + d y z) (steps : List (Stage d))
    (x y : X) (e : Nat) (initial : d x y ≤ e) :
    d (referenceRun steps x) (runtimeRun steps y) ≤ budget steps e := by
  induction steps generalizing x y e with
  | nil => exact initial
  | cons s rest ih =>
    apply ih (s.reference x) (s.runtime y) (s.gain * e + s.noise)
    exact Nat.le_trans (triangle _ (s.reference y) _)
      (Nat.add_le_add (Nat.le_trans (s.stable x y) (Nat.mul_le_mul_left _ initial))
        (s.localError y))

/-- Conservative threshold test. An interval touching the boundary on
    either side requests a more precise calculation. -/
def checkMargin (measured threshold : Int) (radius : Nat) : Option Bool :=
  if measured + (radius : Int) < threshold then some true
  else if threshold < measured - (radius : Int) then some false
  else none

theorem checkMargin_sound (truth measured threshold : Int) (radius : Nat)
    (err : (truth - measured).natAbs ≤ radius) (answer : Bool)
    (record : checkMargin measured threshold radius = some answer) :
    answer = decide (truth ≤ threshold) := by
  unfold checkMargin at record
  split at record
  · have h : truth ≤ threshold := by omega
    rw [decide_eq_true h]
    exact (Option.some.inj record).symm
  · split at record
    · have h : ¬ truth ≤ threshold := by omega
      rw [decide_eq_false h]
      exact (Option.some.inj record).symm
    · contradiction

theorem checkMargin_unresolved_iff (measured threshold : Int) (radius : Nat) :
    checkMargin measured threshold radius = none ↔
      (measured - threshold).natAbs ≤ radius := by
  unfold checkMargin
  constructor
  · intro h
    split at h
    · contradiction
    · split at h
      · contradiction
      · omega
  · intro h
    rw [if_neg (by omega), if_neg (by omega)]

/-- A certificate for the measured output of a full run. Runtime scores
    must be evaluated at the stated precision or carry their own error bound. -/
theorem certified_run_decision {X : Type u} {d : X → X → Nat}
    (triangle : ∀ x y z, d x z ≤ d x y + d y z) (steps : List (Stage d))
    (x y : X) (e : Nat) (initial : d x y ≤ e) (score : X → Int)
    (L : Nat) (lip : ∀ a b, (score a - score b).natAbs ≤ L * d a b)
    (threshold : Int) (answer : Bool)
    (record : checkMargin (score (runtimeRun steps y)) threshold
      (L * budget steps e) = some answer) :
    answer = decide (score (referenceRun steps x) ≤ threshold) := by
  exact checkMargin_sound _ _ _ _
    (Nat.le_trans (lip _ _) (Nat.mul_le_mul_left L
      (accumulated_error triangle steps x y e initial))) answer record

/-! ## Derivation certificates and closed countermodels for finite rule systems -/

/-- All agents and the collective use a fixed vocabulary. A rule can require
    several premises. No observation is automatically made a theorem. -/
structure Theory (n : Nat) where
  facts : List (Fin n)
  rules : List (List (Fin n) × Fin n)

inductive Derives {n : Nat} (T : Theory n) : Fin n → Prop where
  | fact (p : Fin n) (source : p ∈ T.facts) : Derives T p
  | applyRule (xs : List (Fin n)) (p : Fin n) (rule : (xs, p) ∈ T.rules)
      (premises : ∀ q, q ∈ xs → Derives T q) : Derives T p

/-- A closed set need only overapproximate the consequences of the facts. -/
def closed {n : Nat} (T : Theory n) (model : Fin n → Bool) : Bool :=
  T.facts.all model &&
    T.rules.all (fun r => !(r.1.all model) || model r.2)

/-- Every derivation is contained in each checked closed set. This makes a
    zero in such a set a certificate of exclusion independent of search depth. -/
theorem closed_sound {n : Nat} (T : Theory n) (model : Fin n → Bool)
    (valid : closed T model = true) (p : Fin n) (h : Derives T p) : model p = true := by
  obtain ⟨facts, rules⟩ := Bool.and_eq_true_iff.mp valid
  induction h with
  | fact p source => exact List.all_eq_true.mp facts p source
  | applyRule xs p rule _ ih =>
    have hr := List.all_eq_true.mp rules (xs, p) rule
    have hall : xs.all model = true := List.all_eq_true.mpr ih
    simpa [hall] using hr

/-- Pool only the supplied facts and rules. A new rule added by an evaluator
    would change the inference system, so it cannot enter this comparison. -/
def pool {n : Nat} (team : List (Theory n)) : Theory n where
  facts := team.flatMap Theory.facts
  rules := team.flatMap Theory.rules

theorem pool_preserves_individual {n : Nat} (team : List (Theory n))
    (T : Theory n) (member : T ∈ team) (p : Fin n) (h : Derives T p) :
    Derives (pool team) p := by
  induction h with
  | fact p source =>
    exact .fact p (List.mem_flatMap.mpr ⟨T, member, source⟩)
  | applyRule xs p rule _ ih =>
    exact .applyRule xs p (List.mem_flatMap.mpr ⟨T, member, rule⟩) ih

/-- Strict gain relative to the union of all individual deductive closures. -/
def Emergent {n : Nat} (team : List (Theory n)) (p : Fin n) : Prop :=
  Derives (pool team) p ∧ ∀ T, T ∈ team → ¬ Derives T p

/-- Check a pooled derivation and one separating closed model per agent.
    A proof using two sources alone would not exclude alternative solo proofs. -/
theorem certified_emergence {n : Nat} (team : List (Theory n)) (p : Fin n)
    (joint : Derives (pool team) p)
    (countermodels : ∀ T, T ∈ team →
      ∃ model, closed T model = true ∧ model p = false) :
    Emergent team p := by
  refine ⟨joint, ?_⟩
  intro T member h
  obtain ⟨model, valid, absent⟩ := countermodels T member
  exact Bool.noConfusion ((closed_sound T model valid p h).symm.trans absent)

/-- Two agents each supply one premise of a joint rule. Neither individual
    agent can prove the target even with an unrestricted number of steps. -/
theorem two_premise_emergence :
    Emergent [⟨[0], [([0, 1], 2)]⟩, ⟨[1], []⟩] (2 : Fin 3) := by
  apply certified_emergence
  · apply Derives.applyRule [0, 1] 2 (by decide)
    intro q hq
    apply Derives.fact
    exact hq
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact ⟨fun p => decide (p = 0), by decide, by decide⟩
    · exact ⟨fun p => decide (p = 1), by decide, by decide⟩

/-- A mixed derivation still exists if the second agent already knows the
    target. The strict emergence criterion correctly excludes it. -/
theorem alternative_solo_proof_blocks_emergence :
    ¬ Emergent [⟨[0], [([0, 1], 2)]⟩, ⟨[1, 2], []⟩] (2 : Fin 3) := by
  intro h
  exact h.2 ⟨[1, 2], []⟩ (by simp) (.fact 2 (by decide))

/-! ## A new, synthetic four-agent example

This example has similar counts to the paper for testing the distinction
between solo and pooled derivability. It does not certify the paper's data.
The ten rules are supplied up front. Every target requires facts from all
four agents. Each agent's facts form its own closed countermodel.
-/

def exampleTargets : List (Fin 36) := [26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

def exampleTeam : List (Theory 36) :=
  [⟨[0, 1, 2, 3, 4, 5], exampleTargets.map (fun p => ([0, 6, 13, 19], p))⟩,
   ⟨[6, 7, 8, 9, 10, 11, 12], []⟩,
   ⟨[13, 14, 15, 16, 17, 18], []⟩,
   ⟨[19, 20, 21, 22, 23, 24, 25], []⟩]

/-- Exact classification over all 36 possible atoms, including a proof of
    isolated non-derivability for every one of the ten new targets. -/
theorem four_agent_example :
    exampleTeam.length = 4 ∧ (pool exampleTeam).facts.length = 26 ∧
    (pool exampleTeam).facts.Nodup ∧ exampleTargets.length = 10 ∧
    exampleTargets.Nodup ∧ ∀ p, Emergent exampleTeam p ↔ p ∈ exampleTargets := by
  refine ⟨rfl, rfl, by decide, rfl, by decide, ?_⟩
  intro p
  constructor
  · intro h
    have partition : ∀ q : Fin 36, q ∈ exampleTargets ∨ q ∈ (pool exampleTeam).facts := by decide
    rcases partition p with htarget | hfact
    · exact htarget
    · obtain ⟨T, member, source⟩ := List.mem_flatMap.mp hfact
      exact False.elim (h.2 T member (.fact p source))
  · intro hp
    apply certified_emergence
    · have rules : ∀ q : Fin 36, q ∈ exampleTargets →
          ([0, 6, 13, 19], q) ∈ (pool exampleTeam).rules := by decide
      apply Derives.applyRule _ p (rules p hp)
      intro q hq
      have facts : ∀ i : Fin 36, i ∈ [0, 6, 13, 19] → i ∈ (pool exampleTeam).facts := by decide
      exact .fact q (facts q hq)
    · intro T member
      let model := fun (U : Theory 36) (q : Fin 36) => decide (q ∈ U.facts)
      have iso : exampleTeam.all (fun U => closed U (model U) &&
          exampleTargets.all (fun q => !(model U q))) = true := by decide
      obtain ⟨valid, excl⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp iso T member)
      have absent := List.all_eq_true.mp excl p hp
      exact ⟨model T, valid, by simpa using absent⟩

end Satori.Measurement
