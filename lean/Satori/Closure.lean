/-
  Satori — collective derivability with checkable certificates of individual
  non-derivability.

  A theory is a finite list of axioms and a finite list of Horn rules. An atom
  is called emergent for a list of theories when the pooled theory derives it
  and no single member does. To support such a claim this module gives evidence
  on both sides: a derivation in the pooled theory, and for every member a set
  of atoms that is closed under that member and omits the atom. Boolean-valued
  sets can be checked for closedness by enumerating the axioms and rules.

  Only soundness is proved for the Boolean check: an accepted set that omits an
  atom shows that the atom is not derivable. It is not proved that every
  non-derivable atom has such a Boolean-valued set, and no procedure that
  decides derivability is given.

  Pure Lean 4.14.0 core.
-/

import Satori.ArtificialSociety

namespace Satori.Closure

universe u

/-! ## 1. Theories, derivability and closed sets -/

/-- A finite Horn theory over atoms `A`: a list of axioms and a list of rules,
    each rule being a list of premises together with one conclusion. -/
structure Theory (A : Type u) where
  axioms : List A
  rules : List (List A × A)

/-- `Derives T a`: the atom `a` is among the axioms of `T`, or it is the conclusion of a
    rule of `T` all of whose premises are derivable in `T`. -/
inductive Derives {A : Type u} (T : Theory A) : A → Prop where
  | ax (a : A) (h : a ∈ T.axioms) : Derives T a
  | rule (ps : List A) (c : A) (hr : (ps, c) ∈ T.rules)
      (hp : ∀ p, p ∈ ps → Derives T p) : Derives T c

/-- A set `S` of atoms is closed under `T` when it contains all axioms of `T`
    and contains the conclusion of every rule of `T` whose premises it
    contains. -/
def Closed {A : Type u} (T : Theory A) (S : A → Prop) : Prop :=
  (∀ a, a ∈ T.axioms → S a) ∧
  (∀ ps c, (ps, c) ∈ T.rules → (∀ p, p ∈ ps → S p) → S c)

/-- The union of two theories: axioms and rules are concatenated. -/
def union {A : Type u} (T1 T2 : Theory A) : Theory A where
  axioms := T1.axioms ++ T2.axioms
  rules := T1.rules ++ T2.rules

/-- The union of all theories in a list. The empty list gives the theory with no
    axioms and no rules. -/
def pool {A : Type u} (Ts : List (Theory A)) : Theory A :=
  Ts.foldr union ⟨[], []⟩

/-- `phi` is emergent for `Ts` when the pooled theory derives it and no member
    of `Ts` derives it on its own. -/
def Emergent {A : Type u} (Ts : List (Theory A)) (phi : A) : Prop :=
  Derives (pool Ts) phi ∧ ∀ T, T ∈ Ts → ¬ Derives T phi

/-! ## 2. Closed sets as certificates -/

/-- Every atom derivable in `T` belongs to every set closed under `T`. -/
theorem closed_sound {A : Type u} (T : Theory A) (S : A → Prop)
    (hS : Closed T S) : ∀ a, Derives T a → S a := by
  intro a h
  induction h with
  | ax a h => exact hS.1 a h
  | rule ps c hr _ ih => exact hS.2 ps c hr ih

/-- The set of atoms derivable in `T` is closed under `T`. -/
private theorem derives_closed {A : Type u} (T : Theory A) : Closed T (Derives T) :=
  ⟨fun a h => Derives.ax a h, fun ps c hr hp => Derives.rule ps c hr hp⟩

/-- `phi` is not derivable in `T` exactly when some set closed under `T` omits
    `phi`. The set is an arbitrary predicate on atoms. The witness used is the
    set of derivable atoms; no decision procedure is claimed. -/
theorem nonderivable_iff_certificate {A : Type u} (T : Theory A) (phi : A) :
    ¬ Derives T phi ↔ ∃ S : A → Prop, Closed T S ∧ ¬ S phi := by
  constructor
  · intro h
    exact ⟨Derives T, derives_closed T, h⟩
  · intro ⟨S, hS, hphi⟩ hd
    exact hphi (closed_sound T S hS phi hd)

/-! ## 3. Boolean certificates -/

/-- Decide closedness of a Boolean-valued set by enumerating the axioms and the
    rules of `T`. -/
def checkClosed {A : Type u} (T : Theory A) (S : A → Bool) : Bool :=
  T.axioms.all S && T.rules.all (fun r => !(r.1.all S) || S r.2)

/-- The enumeration returns `true` exactly when the set `{a | S a = true}` is
    closed under `T`. -/
theorem checkClosed_iff {A : Type u} (T : Theory A) (S : A → Bool) :
    checkClosed T S = true ↔ Closed T (fun a => S a = true) := by
  unfold checkClosed Closed
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro ⟨hax, hru⟩
    refine ⟨hax, ?_⟩
    intro ps c hr hp
    have h : (!(ps.all S) || S c) = true := hru (ps, c) hr
    have hps : ps.all S = true := List.all_eq_true.mpr hp
    rw [hps] at h
    exact h
  · intro ⟨hax, hru⟩
    refine ⟨hax, ?_⟩
    intro r hr
    show (!(r.1.all S) || S r.2) = true
    cases hps : r.1.all S with
    | false => rfl
    | true => exact hru r.1 r.2 hr (List.all_eq_true.mp hps)

/-- If the enumeration accepts `S`, then `{a | S a = true}` is closed under
    `T`. -/
theorem checkClosed_sound {A : Type u} (T : Theory A) (S : A → Bool)
    (h : checkClosed T S = true) : Closed T (fun a => S a = true) :=
  (checkClosed_iff T S).mp h

/-- A Boolean set accepted by the enumeration that assigns `false` to `phi`
    certifies that `T` does not derive `phi`. -/
theorem nonderivable_of_checkClosed {A : Type u} (T : Theory A) (S : A → Bool)
    (phi : A) (h : checkClosed T S = true) (hphi : S phi = false) :
    ¬ Derives T phi := by
  intro hd
  have ht : S phi = true :=
    closed_sound T (fun a => S a = true) (checkClosed_sound T S h) phi hd
  rw [hphi] at ht
  exact Bool.noConfusion ht

/-! ## 4. Monotonicity and pooling -/

/-- If all axioms and all rules of `T1` occur in `T2`, then every atom
    derivable in `T1` is derivable in `T2`. -/
theorem derives_of_subset {A : Type u} (T1 T2 : Theory A)
    (hax : ∀ a, a ∈ T1.axioms → a ∈ T2.axioms)
    (hru : ∀ r, r ∈ T1.rules → r ∈ T2.rules) (a : A)
    (h : Derives T1 a) : Derives T2 a := by
  induction h with
  | ax a h => exact Derives.ax a (hax a h)
  | rule ps c hr _ ih => exact Derives.rule ps c (hru (ps, c) hr) ih

/-- An atom derivable in `T1` is derivable in the union of `T1` and `T2`. -/
theorem derives_union_left {A : Type u} (T1 T2 : Theory A) (a : A)
    (h : Derives T1 a) : Derives (union T1 T2) a :=
  derives_of_subset T1 (union T1 T2)
    (fun _ hx => List.mem_append_left T2.axioms hx)
    (fun _ hx => List.mem_append_left T2.rules hx) a h

/-- An atom derivable in `T2` is derivable in the union of `T1` and `T2`. -/
theorem derives_union_right {A : Type u} (T1 T2 : Theory A) (a : A)
    (h : Derives T2 a) : Derives (union T1 T2) a :=
  derives_of_subset T2 (union T1 T2)
    (fun _ hx => List.mem_append_right T1.axioms hx)
    (fun _ hx => List.mem_append_right T1.rules hx) a h

/-- An atom is among the axioms of the pooled theory exactly when it is among
    the axioms of some member. -/
private theorem mem_pool_axioms {A : Type u} (Ts : List (Theory A)) (a : A) :
    a ∈ (pool Ts).axioms ↔ ∃ T, T ∈ Ts ∧ a ∈ T.axioms := by
  induction Ts with
  | nil =>
    constructor
    · intro h
      cases h
    · intro ⟨_, hT, _⟩
      cases hT
  | cons T0 Ts ih =>
    show a ∈ T0.axioms ++ (pool Ts).axioms ↔ _
    rw [List.mem_append, ih]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨T0, List.mem_cons_self T0 Ts, h⟩
      | inr h =>
        obtain ⟨T, hT, ha⟩ := h
        exact ⟨T, List.mem_cons_of_mem T0 hT, ha⟩
    · intro ⟨T, hT, ha⟩
      cases List.mem_cons.mp hT with
      | inl h => exact Or.inl (h ▸ ha)
      | inr h => exact Or.inr ⟨T, h, ha⟩

/-- A rule belongs to the pooled theory exactly when it belongs to some
    member. -/
private theorem mem_pool_rules {A : Type u} (Ts : List (Theory A)) (r : List A × A) :
    r ∈ (pool Ts).rules ↔ ∃ T, T ∈ Ts ∧ r ∈ T.rules := by
  induction Ts with
  | nil =>
    constructor
    · intro h
      cases h
    · intro ⟨_, hT, _⟩
      cases hT
  | cons T0 Ts ih =>
    show r ∈ T0.rules ++ (pool Ts).rules ↔ _
    rw [List.mem_append, ih]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨T0, List.mem_cons_self T0 Ts, h⟩
      | inr h =>
        obtain ⟨T, hT, hr⟩ := h
        exact ⟨T, List.mem_cons_of_mem T0 hT, hr⟩
    · intro ⟨T, hT, hr⟩
      cases List.mem_cons.mp hT with
      | inl h => exact Or.inl (h ▸ hr)
      | inr h => exact Or.inr ⟨T, h, hr⟩

/-- An atom derivable by a member of `Ts` is derivable in the pooled theory. -/
theorem derives_pool {A : Type u} (Ts : List (Theory A)) (T : Theory A)
    (hT : T ∈ Ts) (a : A) (h : Derives T a) : Derives (pool Ts) a :=
  derives_of_subset T (pool Ts)
    (fun x hx => (mem_pool_axioms Ts x).mpr ⟨T, hT, hx⟩)
    (fun r hr => (mem_pool_rules Ts r).mpr ⟨T, hT, hr⟩) a h

/-! ## 5. Certificates of emergence and the pooled-baseline control -/

/-- If the pooled theory derives `phi` and every member has a Boolean set that
    passes the closedness check and omits `phi`, then `phi` is emergent. -/
theorem emergence_certificate {A : Type u} (Ts : List (Theory A)) (phi : A)
    (hpool : Derives (pool Ts) phi)
    (hcert : ∀ T, T ∈ Ts → ∃ S : A → Bool,
      checkClosed T S = true ∧ S phi = false) :
    Emergent Ts phi := by
  refine ⟨hpool, ?_⟩
  intro T hT
  obtain ⟨S, hS, hphi⟩ := hcert T hT
  exact nonderivable_of_checkClosed T S phi hS hphi

/-- If one member `T0` contains the axioms and rules of every member, then the
    pooled theory and `T0` derive the same atoms. -/
theorem derives_pool_iff_of_contains_all {A : Type u} (Ts : List (Theory A))
    (T0 : Theory A) (h0 : T0 ∈ Ts)
    (hax : ∀ T, T ∈ Ts → ∀ a, a ∈ T.axioms → a ∈ T0.axioms)
    (hru : ∀ T, T ∈ Ts → ∀ r, r ∈ T.rules → r ∈ T0.rules) (a : A) :
    Derives (pool Ts) a ↔ Derives T0 a := by
  constructor
  · intro h
    refine derives_of_subset (pool Ts) T0 ?_ ?_ a h
    · intro x hx
      obtain ⟨T, hT, hxT⟩ := (mem_pool_axioms Ts x).mp hx
      exact hax T hT x hxT
    · intro r hr
      obtain ⟨T, hT, hrT⟩ := (mem_pool_rules Ts r).mp hr
      exact hru T hT r hrT
  · exact derives_pool Ts T0 h0 a

/-- If one member of `Ts` contains the axioms and rules of every member, then no
    atom is emergent for `Ts`. -/
theorem no_emergence_when_one_contains_all {A : Type u} (Ts : List (Theory A))
    (T0 : Theory A) (h0 : T0 ∈ Ts)
    (hax : ∀ T, T ∈ Ts → ∀ a, a ∈ T.axioms → a ∈ T0.axioms)
    (hru : ∀ T, T ∈ Ts → ∀ r, r ∈ T.rules → r ∈ T0.rules) (phi : A) :
    ¬ Emergent Ts phi := by
  intro ⟨hpool, hnone⟩
  exact hnone T0 h0
    ((derives_pool_iff_of_contains_all Ts T0 h0 hax hru phi).mp hpool)

/-! ## 6. A three-agent example -/

/-- Five atoms for the example. -/
inductive Letter where
  | a
  | b
  | c
  | d
  | e
  deriving DecidableEq, Repr

/-- Knows `a` and the rule `a → b`. -/
def first : Theory Letter := ⟨[Letter.a], [([Letter.a], Letter.b)]⟩

/-- Knows only the rule `b → c`. -/
def second : Theory Letter := ⟨[], [([Letter.b], Letter.c)]⟩

/-- Knows `d` and the two-premise rule `c, d → e`. -/
def third : Theory Letter := ⟨[Letter.d], [([Letter.c, Letter.d], Letter.e)]⟩

/-- The three example agents. -/
def agents : List (Theory Letter) := [first, second, third]

/-- The certificate set `{a, b}` for the first agent. -/
def firstSet : Letter → Bool
  | .a => true
  | .b => true
  | _ => false

/-- The empty certificate set for the second agent. -/
def secondSet : Letter → Bool := fun _ => false

/-- The certificate set `{d}` for the third agent. -/
def thirdSet : Letter → Bool
  | .d => true
  | _ => false

/-- Each of the three certificate sets passes the closedness check of its agent
    and omits both `c` and `e`. -/
theorem example_certificates :
    (checkClosed first firstSet = true ∧
      firstSet .c = false ∧ firstSet .e = false) ∧
    (checkClosed second secondSet = true ∧
      secondSet .c = false ∧ secondSet .e = false) ∧
    (checkClosed third thirdSet = true ∧
      thirdSet .c = false ∧ thirdSet .e = false) := by
  decide

/-- The first agent derives `b` on its own. -/
theorem first_derives_b : Derives first .b := by
  refine Derives.rule [Letter.a] Letter.b (by decide) ?_
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact Derives.ax Letter.a (by decide)

/-- The pooled theory of the three agents derives `c`. -/
theorem pool_derives_c : Derives (pool agents) .c := by
  have hb : Derives (pool agents) .b :=
    derives_pool agents first (List.mem_cons_self _ _) .b first_derives_b
  refine Derives.rule [Letter.b] Letter.c (by decide) ?_
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact hb

/-- The pooled theory of the three agents derives `e`. -/
theorem pool_derives_e : Derives (pool agents) .e := by
  have hd : Derives (pool agents) .d := Derives.ax Letter.d (by decide)
  refine Derives.rule [Letter.c, Letter.d] Letter.e (by decide) ?_
  intro p hp
  cases List.mem_cons.mp hp with
  | inl h =>
    rw [h]
    exact pool_derives_c
  | inr h =>
    rw [List.mem_singleton.mp h]
    exact hd

/-- The atom `c` is emergent for the three agents. -/
theorem example_c_emergent : Emergent agents .c := by
  refine emergence_certificate agents .c pool_derives_c ?_
  intro T hT
  simp only [agents, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hT
  rcases hT with h | h | h <;> subst h
  · exact ⟨firstSet, example_certificates.1.1, rfl⟩
  · exact ⟨secondSet, example_certificates.2.1.1, rfl⟩
  · exact ⟨thirdSet, example_certificates.2.2.1, rfl⟩

/-- The atom `e` is emergent for the three agents. -/
theorem example_e_emergent : Emergent agents .e := by
  refine emergence_certificate agents .e pool_derives_e ?_
  intro T hT
  simp only [agents, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hT
  rcases hT with h | h | h <;> subst h
  · exact ⟨firstSet, example_certificates.1.1, rfl⟩
  · exact ⟨secondSet, example_certificates.2.1.1, rfl⟩
  · exact ⟨thirdSet, example_certificates.2.2.1, rfl⟩

/-- Two different atoms, `c` and `e`, are emergent for the three agents. This
    puts `example_c_emergent` and `example_e_emergent` together. -/
theorem two_emergent_atoms :
    Letter.c ≠ Letter.e ∧ Emergent agents .c ∧ Emergent agents .e :=
  ⟨by decide, example_c_emergent, example_e_emergent⟩

/-- The atom `b`, derivable by the first agent alone, is derivable in the pooled
    theory but is not emergent. -/
theorem example_b_not_emergent :
    Derives (pool agents) .b ∧ ¬ Emergent agents .b :=
  ⟨derives_pool agents first (List.mem_cons_self _ _) .b first_derives_b,
   fun h => h.2 first (List.mem_cons_self _ _) first_derives_b⟩

/-! ## 7. Connection with `Satori.ArtificialSociety` -/

/-- View an `EpistemicAgent` as a theory: each rule `(a, b)` becomes the rule
    with premise list `[a]` and conclusion `b`. -/
def embed (ag : ArtificialSociety.EpistemicAgent) :
    Theory ArtificialSociety.Atom :=
  ⟨ag.knownAxioms, ag.rules.map (fun r => ([r.1], r.2))⟩

/-- An agent derives an atom exactly when its associated theory does. -/
theorem embed_derives_iff (ag : ArtificialSociety.EpistemicAgent)
    (x : ArtificialSociety.Atom) :
    ArtificialSociety.Derives ag x ↔ Derives (embed ag) x := by
  constructor
  · intro h
    induction h with
    | ax a h => exact Derives.ax a h
    | mp a b hr _ ih =>
      refine Derives.rule [a] b (List.mem_map.mpr ⟨(a, b), hr, rfl⟩) ?_
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact ih
  · intro h
    induction h with
    | ax a h => exact ArtificialSociety.Derives.ax a h
    | rule ps c hr _ ih =>
      obtain ⟨r, hrm, heq⟩ := List.mem_map.mp hr
      injection heq with hps hc
      subst hps
      subst hc
      exact ArtificialSociety.Derives.mp r.1 r.2 hrm
        (ih r.1 (List.mem_singleton.mpr rfl))

/-- The theory of a composed society is the union of the theories of its two
    agents. -/
theorem embed_compose (X Y : ArtificialSociety.EpistemicAgent) :
    embed (ArtificialSociety.SocietyCompose X Y) =
      union (embed X) (embed Y) := by
  simp only [embed, union, ArtificialSociety.SocietyCompose, List.map_append]

/-- The atom `R` is emergent for the theories of the Formalist and Geometer
    agents, shown by a pooled derivation and one Boolean certificate each. -/
theorem formalist_geometer_emergence :
    Emergent [embed ArtificialSociety.AgentFormalist,
      embed ArtificialSociety.AgentGeometer] ArtificialSociety.Atom.R := by
  refine emergence_certificate _ _ ?_ ?_
  · have hP : Derives (pool [embed ArtificialSociety.AgentFormalist,
        embed ArtificialSociety.AgentGeometer]) ArtificialSociety.Atom.P :=
      Derives.ax _ (by decide)
    have hQ : Derives (pool [embed ArtificialSociety.AgentFormalist,
        embed ArtificialSociety.AgentGeometer]) ArtificialSociety.Atom.Q := by
      refine Derives.rule [ArtificialSociety.Atom.P] _ (by decide) ?_
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact hP
    refine Derives.rule [ArtificialSociety.Atom.Q] _ (by decide) ?_
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact hQ
  · intro T hT
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hT
    rcases hT with h | h <;> subst h
    · exact ⟨fun x => decide (x ≠ ArtificialSociety.Atom.R),
        by decide, by decide⟩
    · exact ⟨fun _ => false, by decide, rfl⟩

/-- Stated with the derivability relation of `Satori.ArtificialSociety`: neither
    the Formalist nor the Geometer agent derives `R`, and their composition
    does. This is the same statement as
    `ArtificialSociety.emergent_collective_epistemology`, derived again here from
    the emergence certificate above. -/
theorem society_emergence_from_certificate :
    ¬ ArtificialSociety.Derives ArtificialSociety.AgentFormalist
        ArtificialSociety.Atom.R ∧
    ¬ ArtificialSociety.Derives ArtificialSociety.AgentGeometer
        ArtificialSociety.Atom.R ∧
    ArtificialSociety.Derives
      (ArtificialSociety.SocietyCompose ArtificialSociety.AgentFormalist
        ArtificialSociety.AgentGeometer) ArtificialSociety.Atom.R := by
  have h := formalist_geometer_emergence
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    exact h.2 _ (List.mem_cons_self _ _) ((embed_derives_iff _ _).mp hd)
  · intro hd
    exact h.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
      ((embed_derives_iff _ _).mp hd)
  · apply (embed_derives_iff _ _).mpr
    rw [embed_compose]
    refine derives_of_subset _ _ ?_ ?_ _ h.1
    · intro x hx
      simpa only [pool, union, List.foldr, List.append_nil] using hx
    · intro r hr
      simpa only [pool, union, List.foldr, List.append_nil] using hr

end Satori.Closure
