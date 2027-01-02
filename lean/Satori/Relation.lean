/-
  Relations as witnesses.

  `Satori.WitnessAlgebra.CheckedWitnessSystem` and
  `Satori.CertifiedEvolution.BoundaryAdmissible` take their closure under
  identity and composition as structure fields. This module builds instances
  in which those laws are proved from definitions.

  A witness for a transition `f : S → S` is a relation `R : S → S → Prop`, and
  it is valid when `R s (f s)` holds for every state `s`. Witnesses compose by
  relational composition. The module then treats invariants as witnesses,
  gives an executable checker for Boolean-valued relations, and derives a
  boundary acceptance predicate from any checked witness system. The checker
  evaluates a caller-supplied list of states; its correctness theorems assume
  that the list contains every state.

  For the relation system the derived predicate accepts every transition
  (`spec_accepts_all`); it restricts only when `Valid` does. For a general
  system `C` its closure laws are those assumed in `C`.

  Pure Lean 4.14.0 core.
-/

import Satori.WitnessAlgebra
import Satori.CertifiedEvolution

namespace Satori.Relation

open Satori.WitnessAlgebra
open Satori.CertifiedEvolution

universe u v

/-! ## 1. Specifications as witnesses -/

/-- Relational composition in witness order: `comp wg wf` relates `s` to `t`
    when some `m` has `wf s m` and `wg m t`. The second argument acts first. -/
def comp {S : Type u} (wg wf : S → S → Prop) : S → S → Prop :=
  fun s t => ∃ m, wf s m ∧ wg m t

/-- Equality is a left unit for relational composition. -/
theorem comp_eq_left {S : Type u} (w : S → S → Prop) : comp Eq w = w := by
  funext s t
  apply propext
  constructor
  · rintro ⟨m, hw, rfl⟩
    exact hw
  · intro hw
    exact ⟨t, hw, rfl⟩

/-- Equality is a right unit for relational composition. -/
theorem comp_eq_right {S : Type u} (w : S → S → Prop) : comp w Eq = w := by
  funext s t
  apply propext
  constructor
  · rintro ⟨m, rfl, hw⟩
    exact hw
  · intro hw
    exact ⟨s, rfl, hw⟩

/-- Relational composition is associative. -/
theorem comp_assoc {S : Type u} (w1 w2 w3 : S → S → Prop) :
    comp (comp w1 w2) w3 = comp w1 (comp w2 w3) := by
  funext s t
  apply propext
  constructor
  · rintro ⟨m, h3, n, h2, h1⟩
    exact ⟨n, ⟨m, h3, h2⟩, h1⟩
  · rintro ⟨n, ⟨m, h3, h2⟩, h1⟩
    exact ⟨m, h3, n, h2, h1⟩

/-- The monoid of binary relations on `S` under relational composition, with
    equality as unit. -/
def relMonoid (S : Type u) : WitnessMonoid (S → S → Prop) where
  wId := Eq
  wComp := comp
  wId_left := comp_eq_left
  wId_right := comp_eq_right
  wComp_assoc := comp_assoc

/-- A relation `R` is valid for `f` when `R s (f s)` holds for every `s`. -/
def Holds {S : Type u} (f : S → S) (R : S → S → Prop) : Prop :=
  ∀ s, R s (f s)

/-- Equality is a valid witness for the identity transition. -/
theorem holds_id {S : Type u} : Holds (fun s : S => s) Eq :=
  fun _ => rfl

/-- If `wf` is valid for `f` and `wg` is valid for `g`, then `comp wg wf` is
    valid for `g` after `f`. -/
theorem holds_comp {S : Type u} {f g : S → S} {wf wg : S → S → Prop}
    (hf : Holds f wf) (hg : Holds g wg) :
    Holds (fun s => g (f s)) (comp wg wf) :=
  fun s => ⟨f s, hf s, hg (f s)⟩

/-- The checked witness system whose witnesses are relations on `S`. Both
    closure fields are the theorems `holds_id` and `holds_comp`. -/
def specSystem (S : Type u) : CheckedWitnessSystem S (S → S → Prop) where
  monoid := relMonoid S
  Valid := Holds
  valid_id := holds_id
  valid_comp := holds_comp

/-! ## 2. The graph of a transition -/

/-- The graph of `f`: `t` is the image of `s`. -/
def graph {S : Type u} (f : S → S) : S → S → Prop :=
  fun s t => t = f s

/-- The graph of `f` is a valid witness for `f`, and it implies every valid
    witness for `f` pointwise. -/
theorem graph_least {S : Type u} (f : S → S) :
    (specSystem S).Valid f (graph f) ∧
    ∀ R, (specSystem S).Valid f R → ∀ s t, graph f s t → R s t := by
  refine ⟨fun _ => rfl, ?_⟩
  intro R hR s t ht
  cases ht
  exact hR s

/-- A relation is valid for `f` exactly when the graph of `f` implies it. -/
theorem valid_iff_graph_implies {S : Type u} (f : S → S) (R : S → S → Prop) :
    (specSystem S).Valid f R ↔ ∀ s t, graph f s t → R s t :=
  ⟨fun hR => (graph_least f).2 R hR, fun h s => h s (f s) rfl⟩

/-- A valid witness remains valid after weakening it pointwise. -/
theorem valid_weaken {S : Type u} {f : S → S} {R R' : S → S → Prop}
    (hR : (specSystem S).Valid f R) (hRR' : ∀ s t, R s t → R' s t) :
    (specSystem S).Valid f R' :=
  fun s => hRR' s (f s) (hR s)

/-- The composite of two graphs is the graph of the composite transition. -/
theorem comp_graph {S : Type u} (f g : S → S) :
    comp (graph g) (graph f) = graph (fun s => g (f s)) := by
  funext s t
  apply propext
  constructor
  · rintro ⟨m, hm, ht⟩
    cases hm
    exact ht
  · intro ht
    exact ⟨f s, rfl, ht⟩

/-! ## 3. Invariants as witnesses -/

/-- The relation stating that `Safe` passes from the first state to the
    second. -/
def InvRel {S : Type u} (Safe : S → Prop) : S → S → Prop :=
  fun s t => Safe s → Safe t

/-- `InvRel Safe` is valid for `f` exactly when `f` preserves `Safe`. This is
    an unfolding of the definitions: the two sides are definitionally equal. -/
theorem invariant_valid_iff {S : Type u} (f : S → S) (Safe : S → Prop) :
    (specSystem S).Valid f (InvRel Safe) ↔ ∀ s, Safe s → Safe (f s) :=
  Iff.rfl

/-- If two relations each imply `InvRel Safe`, so does their composite. -/
theorem comp_implies_invariant {S : Type u} {Safe : S → Prop}
    {wf wg : S → S → Prop}
    (hf : ∀ s t, wf s t → InvRel Safe s t)
    (hg : ∀ s t, wg s t → InvRel Safe s t) :
    ∀ s t, comp wg wf s t → InvRel Safe s t := by
  rintro s t ⟨m, h1, h2⟩ hs
  exact hg m t h2 (hf s m h1 hs)

/-- A witnessed morphism whose witness implies `InvRel Safe`, viewed as a
    certified transition for `Safe`. -/
def certifiedOfWitnessed {S : Type u} {Safe : S → Prop}
    (m : WitnessedMorphism (specSystem S))
    (h : ∀ s t, m.wit s t → InvRel Safe s t) :
    CertifiedTransition S Safe where
  step := m.fn
  preserves := fun s hs => h s (m.fn s) (m.valid s) hs

/-- The identity witnessed morphism has a witness implying `InvRel Safe`, and
    its certified transition is `id_transition`. -/
theorem certified_id {S : Type u} (Safe : S → Prop) :
    ∃ h : ∀ s t, (wm_id (specSystem S)).wit s t → InvRel Safe s t,
      certifiedOfWitnessed (wm_id (specSystem S)) h = id_transition S Safe := by
  refine ⟨?_, rfl⟩
  intro s t hst hs
  cases hst
  exact hs

/-- If the witnesses of `g` and `f` each imply `InvRel Safe`, then the witness of
    `wm_comp g f` does too, and its certified transition is the composite in
    `I_safe` of those of `f` and `g`. -/
theorem certified_comp {S : Type u} {Safe : S → Prop}
    (g f : WitnessedMorphism (specSystem S))
    (hg : ∀ s t, g.wit s t → InvRel Safe s t)
    (hf : ∀ s t, f.wit s t → InvRel Safe s t) :
    ∃ h : ∀ s t, (wm_comp g f).wit s t → InvRel Safe s t,
      certifiedOfWitnessed (wm_comp g f) h =
        compose_transition (certifiedOfWitnessed f hf)
          (certifiedOfWitnessed g hg) :=
  ⟨comp_implies_invariant hf hg, rfl⟩

/-- Every certified transition for `Safe` comes from a witnessed morphism
    whose witness implies `InvRel Safe`. The witness used is `InvRel Safe`
    itself, so the witness layer adds no restriction on certified
    transitions. -/
theorem certified_has_witness {S : Type u} {Safe : S → Prop}
    (c : CertifiedTransition S Safe) :
    ∃ (m : WitnessedMorphism (specSystem S))
      (h : ∀ s t, m.wit s t → InvRel Safe s t),
      certifiedOfWitnessed m h = c :=
  ⟨⟨c.step, InvRel Safe, c.preserves⟩, fun _ _ hst => hst, rfl⟩

/-! ## 4. Executable checker for enumerated state types -/

/-- The relation denoted by a Boolean table. -/
def tableRel {S : Type u} (R : S → S → Bool) : S → S → Prop :=
  fun s t => R s t = true

/-- Evaluate the table at `(s, f s)` for every `s` in the list `states`. -/
def check {S : Type u} (states : List S) (f : S → S) (R : S → S → Bool) : Bool :=
  states.all (fun s => R s (f s))

/-- When `states` lists every state, the checker returns `true` exactly when
    the tabulated relation is a valid witness for `f`. -/
theorem check_iff {S : Type u} (states : List S) (complete : ∀ s, s ∈ states)
    (f : S → S) (R : S → S → Bool) :
    check states f R = true ↔ (specSystem S).Valid f (tableRel R) := by
  unfold check
  rw [List.all_eq_true]
  exact ⟨fun h s => h s (complete s), fun h s _ => h s⟩

/-- When `states` lists every state, the checker returns `false` exactly when
    the tabulated relation is not a valid witness for `f`. -/
theorem check_false_iff {S : Type u} (states : List S)
    (complete : ∀ s, s ∈ states) (f : S → S) (R : S → S → Bool) :
    check states f R = false ↔ ¬ (specSystem S).Valid f (tableRel R) := by
  rw [← check_iff states complete, Bool.not_eq_true]

/-- The table of the composite witness, searching `states` for the
    intermediate state. -/
def compTable {S : Type u} (states : List S) (wg wf : S → S → Bool) :
    S → S → Bool :=
  fun s t => states.any (fun m => wf s m && wg m t)

/-- When `states` lists every state, the computed table denotes the
    relational composite of the two tabulated relations. -/
theorem compTable_rel {S : Type u} (states : List S)
    (complete : ∀ s, s ∈ states) (wg wf : S → S → Bool) :
    tableRel (compTable states wg wf) = comp (tableRel wg) (tableRel wf) := by
  funext s t
  apply propext
  unfold tableRel compTable comp
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, _, hm⟩
    rw [Bool.and_eq_true] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, h1, h2⟩
    exact ⟨m, complete m, by rw [h1, h2]; rfl⟩

/-- When `states` lists every state, and `wf` passes the checker for `f` and
    `wg` passes it for `g`, the computed composite table passes it for `g`
    after `f`. -/
theorem check_comp {S : Type u} (states : List S) (complete : ∀ s, s ∈ states)
    {f g : S → S} {wf wg : S → S → Bool}
    (hf : check states f wf = true) (hg : check states g wg = true) :
    check states (fun s => g (f s)) (compTable states wg wf) = true := by
  rw [check_iff states complete, compTable_rel states complete]
  exact holds_comp ((check_iff states complete f wf).mp hf)
    ((check_iff states complete g wg).mp hg)

/-! ## 5. Acceptance derived from witnesses -/

/-- The boundary that accepts a transition when some witness of `C` is valid
    for it. Both closure fields are obtained from `C.valid_id` and
    `C.valid_comp`. -/
def boundaryOf {S : Type u} {Wit : Type v} (C : CheckedWitnessSystem S Wit) :
    BoundaryAdmissible S where
  Accept := fun f => ∃ w, C.Valid f w
  accept_id := ⟨C.monoid.wId, C.valid_id⟩
  cert_comp := fun ⟨wf, hf⟩ ⟨wg, hg⟩ =>
    ⟨C.monoid.wComp wg wf, C.valid_comp hf hg⟩

/-- A witnessed morphism whose transition preserves `Safe`, viewed as an
    admissible morphism for the derived boundary. -/
def admissibleOfWitnessed {S : Type u} {Wit : Type v}
    {C : CheckedWitnessSystem S Wit} {Safe : S → Prop}
    (m : WitnessedMorphism C) (h : ∀ s, Safe s → Safe (m.fn s)) :
    AdmissibleMorphism Safe (boundaryOf C) where
  step := m.fn
  accepted := ⟨m.wit, m.valid⟩
  preserves := h

/-- The identity witnessed morphism of `C` gives the identity admissible
    morphism `id_admissible` for the derived boundary. -/
theorem admissible_of_id {S : Type u} {Wit : Type v}
    (C : CheckedWitnessSystem S Wit) (Safe : S → Prop) :
    admissibleOfWitnessed (Safe := Safe) (wm_id C) (fun _ hs => hs) =
      id_admissible Safe (boundaryOf C) :=
  rfl

/-- For witnessed morphisms `g` and `f` of `C` whose transitions both preserve
    `Safe`, composing them and then passing to an admissible morphism equals
    passing first and composing with `compose_admissible`. -/
theorem admissible_of_comp {S : Type u} {Wit : Type v}
    {C : CheckedWitnessSystem S Wit} {Safe : S → Prop}
    (g f : WitnessedMorphism C)
    (hg : ∀ s, Safe s → Safe (g.fn s)) (hf : ∀ s, Safe s → Safe (f.fn s)) :
    admissibleOfWitnessed (wm_comp g f) (fun s hs => hg (f.fn s) (hf s hs)) =
      compose_admissible (admissibleOfWitnessed f hf)
        (admissibleOfWitnessed g hg) :=
  rfl

/-- Every admissible morphism for the derived boundary is the image of a
    witnessed morphism of `C`. -/
theorem admissible_has_witness {S : Type u} {Wit : Type v}
    {C : CheckedWitnessSystem S Wit} {Safe : S → Prop}
    (a : AdmissibleMorphism Safe (boundaryOf C)) :
    ∃ (m : WitnessedMorphism C) (h : ∀ s, Safe s → Safe (m.fn s)),
      admissibleOfWitnessed m h = a :=
  match a.accepted with
  | ⟨w, hw⟩ => ⟨⟨a.step, w, hw⟩, a.preserves, rfl⟩

/-- With relations as witnesses the derived boundary accepts every transition,
    because each transition has its graph as a valid witness. Acceptance alone
    therefore rules nothing out in `specSystem`. -/
theorem spec_accepts_all {S : Type u} (f : S → S) :
    (boundaryOf (specSystem S)).Accept f :=
  ⟨graph f, (graph_least f).1⟩

/-- A derived boundary can reject: in `intShiftSystem`, where a witness `δ` is
    valid for `f` when `f s = s + δ` for every integer `s`, doubling has no
    valid witness. -/
theorem shift_boundary_rejects_doubling :
    ¬ (boundaryOf intShiftSystem).Accept (fun s : Int => s + s) := by
  rintro ⟨w, hw⟩
  have h0 : (0 : Int) + 0 = 0 + w := hw 0
  have h1 : (1 : Int) + 1 = 1 + w := hw 1
  omega

/-! ## 6. Instances over `Fin 3` -/

/-- The three states of `Fin 3`. -/
def states3 : List (Fin 3) := [0, 1, 2]

/-- `states3` lists every element of `Fin 3`. -/
private theorem states3_complete : ∀ s : Fin 3, s ∈ states3
  | ⟨0, _⟩ => .head _
  | ⟨1, _⟩ => .tail _ (.head _)
  | ⟨2, _⟩ => .tail _ (.tail _ (.head _))

/-- The cyclic successor on `Fin 3`. -/
def rotate (s : Fin 3) : Fin 3 := s + 1

/-- Table: the second state differs from the first. -/
def movedTable (s t : Fin 3) : Bool := t != s

/-- Table: the second state equals the first. -/
def fixedTable (s t : Fin 3) : Bool := t == s

/-- Table of the graph of `rotate`. -/
def rotateTable (s t : Fin 3) : Bool := t == s + 1

/-- The relation "the state changes" passes the checker for `rotate` and is
    therefore a valid witness. -/
theorem rotate_moves :
    check states3 rotate movedTable = true ∧
    (specSystem (Fin 3)).Valid rotate (tableRel movedTable) :=
  ⟨rfl, (check_iff states3 states3_complete _ _).mp rfl⟩

/-- Negative control: the claim that `rotate` fixes every state is rejected by
    the checker and is not a valid witness. -/
theorem forged_fixed_rejected :
    check states3 rotate fixedTable = false ∧
    ¬ (specSystem (Fin 3)).Valid rotate (tableRel fixedTable) :=
  ⟨rfl, (check_false_iff states3 states3_complete _ _).mp rfl⟩

/-- The computed composite of the `rotate` table with itself relates `s` to
    exactly `s + 2`. -/
theorem rotate_twice_table :
    ∀ s t : Fin 3,
      compTable states3 rotateTable rotateTable s t = (t == s + 2) := by
  intro s t
  have hs := states3_complete s
  have ht := states3_complete t
  simp only [states3, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> rfl

/-- The computed composite table passes the checker for `rotate` applied twice
    and denotes the product of the two witnesses in `specSystem`. -/
theorem rotate_twice_witness :
    check states3 (fun s => rotate (rotate s))
      (compTable states3 rotateTable rotateTable) = true ∧
    tableRel (compTable states3 rotateTable rotateTable) =
      (specSystem (Fin 3)).monoid.wComp
        (tableRel rotateTable) (tableRel rotateTable) :=
  ⟨rfl, compTable_rel states3 states3_complete _ _⟩

/-- Exchange states `0` and `1`; state `2` stays at `2`. -/
def swapLow (s : Fin 3) : Fin 3 :=
  if s = 0 then 1 else if s = 1 then 0 else 2

/-- The graph of `swapLow` implies the invariant "the state is not `2`". -/
private theorem swapLow_graph_invariant :
    ∀ s t, graph swapLow s t → InvRel (fun s : Fin 3 => s ≠ 2) s t := by
  intro s t ht hs
  cases ht
  have h := states3_complete s
  simp only [states3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · decide
  · decide
  · exact absurd rfl hs

/-- The certified transition for "the state is not `2`" obtained by applying
    `certifiedOfWitnessed` to `swapLow` with its graph as witness. -/
def swapCertified : CertifiedTransition (Fin 3) (fun s => s ≠ 2) :=
  certifiedOfWitnessed ⟨swapLow, graph swapLow, (graph_least swapLow).1⟩
    swapLow_graph_invariant

/-- For the invariant "the state is not `2`" on `Fin 3`: it is a valid witness
    for `swapLow`; `swapLow` does not send every state into it, so preservation
    depends on the premise that the starting state satisfies it; the graph of
    `swapLow` implies it; and the graph of `rotate` does not. -/
theorem fin3_invariant_instance :
    (specSystem (Fin 3)).Valid swapLow (InvRel (fun s => s ≠ 2)) ∧
    ¬ (∀ s, swapLow s ≠ 2) ∧
    (∀ s t, graph swapLow s t → InvRel (fun s : Fin 3 => s ≠ 2) s t) ∧
    ¬ (∀ s t, graph rotate s t → InvRel (fun s : Fin 3 => s ≠ 2) s t) := by
  refine ⟨swapCertified.preserves, ?_, swapLow_graph_invariant, ?_⟩
  · intro h
    exact h 2 rfl
  · intro h
    exact h 1 2 rfl (by decide) rfl

end Satori.Relation
