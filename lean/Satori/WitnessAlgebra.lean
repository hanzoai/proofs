/-
  A Witness Is All You Need — Witnessed Morphism Category & Goguen–Burstall
  Witness-Carrying Logical Institutions

  Pure Lean 4.14.0 (zero external dependencies, zero Classical.choice,
  zero custom axioms, complete constructive proofs).

  Formalizes:
    1. Witnessed Morphisms & Witness Algebra (§1–§2):
       - Checked witness spaces `W(p) = { w | V(p, w) = true }`
       - Associative unital witness monoids `(W, w_id, ⋆)`
       - Witnessed morphism category `(S, WitnessedMorphism)` with checked
         composition `(g, w_g) ∘ (f, w_f) = (g ∘ f, w_g ⋆ w_f)`, identity,
         associativity, negative control (invalid witness rejected), and
         concrete non-vacuous instance.
    2. Goguen–Burstall Logical Institutions & Witness Translations (§5):
       - `Institution = (Sign, Sen, Mod, ⊨)`
       - `WitnessedInstitution` with sound witness checkers
       - `InstitutionTranslation` preserving the Goguen–Burstall satisfaction
         condition `M' ⊨_{Φ(Σ)} α_Σ(φ) ↔ β_Σ(M') ⊨_Σ φ` and translating
         witnesses soundly across distinct foundational logics, plus
         compositional closure, negative control, and concrete non-vacuous
         instance.
-/

namespace Satori.WitnessAlgebra

universe u v w z

/-! ## 1. Checked Witness Spaces & Witnessed Morphism Category (§1–§2) -/

/-- A checked witness space over propositions `PropId` and witness terms `Wit`:
    `check p w = true` certifies that `w` is an accepted witness for `p`. -/
structure WitnessSpace (PropId : Type u) (Wit : Type v) where
  check : PropId → Wit → Bool

/-- Membership in the accepted witness set `W(p) = { w | V(p, w) = true }`. -/
def InWitnessSet {PropId : Type u} {Wit : Type v}
    (WS : WitnessSpace PropId Wit) (p : PropId) (w : Wit) : Prop :=
  WS.check p w = true

/-- Unital associative witness algebra `(Wit, w_id, ⋆)` governing witness
    composition across sequential morphisms. -/
structure WitnessMonoid (Wit : Type v) where
  wId : Wit
  wComp : Wit → Wit → Wit
  wId_left : ∀ w, wComp wId w = w
  wId_right : ∀ w, wComp w wId = w
  wComp_assoc : ∀ w1 w2 w3, wComp (wComp w1 w2) w3 = wComp w1 (wComp w2 w3)

/-- A checked witness composition system over state space `S` and witness
    monoid `M`: pairs a witness validity predicate `Valid : (S → S) → Wit → Prop`
    with closure under identity (`valid_id`) and checked composition
    (`valid_comp : Valid f w_f → Valid g w_g → Valid (g ∘ f) (w_g ⋆ w_f)`). -/
structure CheckedWitnessSystem (S : Type u) (Wit : Type v) where
  monoid : WitnessMonoid Wit
  Valid : (S → S) → Wit → Prop
  valid_id : Valid (fun s => s) monoid.wId
  valid_comp : ∀ {f g : S → S} {wf wg : Wit},
    Valid f wf → Valid g wg → Valid (fun s => g (f s)) (monoid.wComp wg wf)

/-- A witnessed endomorphism `(f, w_f)` in the witnessed morphism category:
    pairs a transformation `fn : S → S` with a witness `wit : Wit` and a
    machine-checked validity certificate `valid : C.Valid fn wit`. -/
structure WitnessedMorphism {S : Type u} {Wit : Type v}
    (C : CheckedWitnessSystem S Wit) where
  fn : S → S
  wit : Wit
  valid : C.Valid fn wit

/-- Identity witnessed morphism `(id, w_id)`. -/
def wm_id {S : Type u} {Wit : Type v}
    (C : CheckedWitnessSystem S Wit) : WitnessedMorphism C where
  fn := fun s => s
  wit := C.monoid.wId
  valid := C.valid_id

/-- Checked composition of witnessed morphisms:
    `(g, w_g) ∘ (f, w_f) = (g ∘ f, w_g ⋆ w_f)`. -/
def wm_comp {S : Type u} {Wit : Type v} {C : CheckedWitnessSystem S Wit}
    (g f : WitnessedMorphism C) : WitnessedMorphism C where
  fn := fun s => g.fn (f.fn s)
  wit := C.monoid.wComp g.wit f.wit
  valid := C.valid_comp f.valid g.valid

/-- **Theorem (AWAY-1.1 — Checked Witness Composition Soundness):**
    If `(f, w_f)` and `(g, w_g)` are valid witnessed morphisms, then their
    composite `(g ∘ f, w_g ⋆ w_f)` is validly certified by `C.Valid`. -/
theorem witnessed_morphism_comp_valid {S : Type u} {Wit : Type v}
    {C : CheckedWitnessSystem S Wit}
    (g f : WitnessedMorphism C) :
    C.Valid (fun s => g.fn (f.fn s)) (C.monoid.wComp g.wit f.wit) :=
  (wm_comp g f).valid

/-- **Theorem (AWAY-2.1 — Left Identity Law for Witnessed Morphisms):**
    `(id, w_id) ∘ (f, w_f) = (f, w_f)`. -/
theorem witnessed_morphism_id_left {S : Type u} {Wit : Type v}
    {C : CheckedWitnessSystem S Wit}
    (f : WitnessedMorphism C) :
    wm_comp (wm_id C) f = f := by
  cases f with
  | mk fn wit valid =>
    simp only [wm_comp, wm_id, C.monoid.wId_left]

/-- **Theorem (AWAY-2.1 — Right Identity Law for Witnessed Morphisms):**
    `(f, w_f) ∘ (id, w_id) = (f, w_f)`. -/
theorem witnessed_morphism_id_right {S : Type u} {Wit : Type v}
    {C : CheckedWitnessSystem S Wit}
    (f : WitnessedMorphism C) :
    wm_comp f (wm_id C) = f := by
  cases f with
  | mk fn wit valid =>
    simp only [wm_comp, wm_id, C.monoid.wId_right]

/-- **Theorem (AWAY-2.1 — Associativity of Witnessed Morphism Composition):**
    `((h, w_h) ∘ (g, w_g)) ∘ (f, w_f) = (h, w_h) ∘ ((g, w_g) ∘ (f, w_f))`. -/
theorem witnessed_morphism_assoc {S : Type u} {Wit : Type v}
    {C : CheckedWitnessSystem S Wit}
    (h g f : WitnessedMorphism C) :
    wm_comp (wm_comp h g) f = wm_comp h (wm_comp g f) := by
  cases h
  cases g
  cases f
  simp only [wm_comp, C.monoid.wComp_assoc]

/-! ### Concrete Non-Vacuous Instance & Negative Control for Witness Algebra -/

/-- Additive integer shift witness monoid `(Int, 0, +)` certifying exact
    displacement `f s = s + δ`. -/
def intShiftMonoid : WitnessMonoid Int where
  wId := 0
  wComp := fun wg wf => wg + wf
  wId_left := fun w => Int.zero_add w
  wId_right := fun w => Int.add_zero w
  wComp_assoc := fun w1 w2 w3 => Int.add_assoc w1 w2 w3

/-- Concrete checked witness system over `Int`: witness `δ` certifies `f` iff
    `∀ s, f s = s + δ`. -/
def intShiftSystem : CheckedWitnessSystem Int Int where
  monoid := intShiftMonoid
  Valid := fun f δ => ∀ s, f s = s + δ
  valid_id := fun s => (Int.add_zero s).symm
  valid_comp := fun {f g wf wg} hf hg s => by
    dsimp only [intShiftMonoid] at hf hg ⊢
    rw [hg (f s), hf s, Int.add_assoc, Int.add_comm wf wg]

/-- Concrete checked witness space testing whether an integer witness `w`
    correctly certifies `f 0 = w` on a finite shift tag. -/
def shiftCheckSpace : WitnessSpace Int Int where
  check := fun target w => target == w

/-- **Theorem (Negative Control — Invalid Witness Deterministically Rejected):**
    A forged displacement witness (`δ = 99` for `f s = s + 5`) fails both the
    boolean witness-space checker and semantic validity in `intShiftSystem`. -/
theorem witnessed_invalid_rejected :
    shiftCheckSpace.check 5 99 = false ∧
    ¬ intShiftSystem.Valid (fun s => s + 5) 99 := by
  refine ⟨rfl, ?_⟩
  intro hValid
  have h0 : (0 : Int) + 5 = 0 + 99 := hValid 0
  omega

/-- **Theorem (Non-Vacuity — Concrete Witnessed Morphism Composition):**
    Composing `(+3, 3)` followed by `(+7, 7)` in `intShiftSystem` produces
    a valid composite witnessed morphism with witness `10` mapping `4 ↦ 14`. -/
theorem witnessed_morphism_concrete_nonvacuous :
    let m1 : WitnessedMorphism intShiftSystem := ⟨fun s => s + 3, 3, fun _ => rfl⟩
    let m2 : WitnessedMorphism intShiftSystem := ⟨fun s => s + 7, 7, fun _ => rfl⟩
    let m12 := wm_comp m2 m1
    m12.wit = 10 ∧
    m12.fn 4 = 14 ∧
    intShiftSystem.Valid m12.fn m12.wit :=
  ⟨rfl, rfl, (wm_comp ⟨fun s => s + 7, 7, fun _ => rfl⟩ ⟨fun s => s + 3, 3, fun _ => rfl⟩).valid⟩

/-! ## 2. Goguen–Burstall Logical Institutions & Witness Translations (§5) -/

/-- A Goguen–Burstall logical institution `I = (Sign, Sen, Mod, ⊨)` abstracting
    over arbitrary foundational logics (type theory, first-order logic, SMT,
    geometric algebra, etc.) without forcing a single universal logic.

    This is the discrete-signature special case: `Sign` is a type of signatures
    with no signature morphisms. The general notion is in `Satori.Signature`. -/
structure Institution where
  Sign : Type u
  Sen : Sign → Type v
  Mod : Sign → Type w
  Sat : (sig : Sign) → Mod sig → Sen sig → Prop

/-- Semantic validity (entailment from the empty theory) in institution `I`:
    sentence `φ` holds in every `sig`-model. -/
def InstValid (I : Institution.{u, v, w}) (sig : I.Sign) (φ : I.Sen sig) : Prop :=
  ∀ M : I.Mod sig, I.Sat sig M φ

/-- A witnessed logical institution equipping `I` with a witness carrier `Wit`
    and a sound external witness checker `Check : (sig : Sign) → Sen sig → Wit → Prop`. -/
structure WitnessedInstitution where
  inst : Institution.{u, v, w}
  Wit : Type z
  Check : (sig : inst.Sign) → inst.Sen sig → Wit → Prop
  check_sound : ∀ sig φ w, Check sig φ w → InstValid inst sig φ

/-- A witness-carrying institution translation (comorphism) `Φ : WI1 → WI2`
    between two potentially distinct logical institutions:
    - translates signatures `sigMap : sig₁ ↦ sig₂`,
    - translates sentences `senMap : Sen₁(sig₁) → Sen₂(Φ(sig₁))`,
    - contravariantly reduces models `modReduct : Mod₂(Φ(sig₁)) → Mod₁(sig₁)`,
    - satisfies the **Goguen–Burstall Satisfaction Condition**:
      `M₂ ⊨_{Φ(sig)} senMap(φ)  ↔  modReduct(M₂) ⊨_{sig} φ`,
    - and translates checked witnesses `witMap : Wit₁ → Wit₂` preserving
      checker acceptance. -/
structure InstitutionTranslation
    (WI1 : WitnessedInstitution.{u, v, w, z})
    (WI2 : WitnessedInstitution.{u, v, w, z}) where
  sigMap : WI1.inst.Sign → WI2.inst.Sign
  senMap : (sig : WI1.inst.Sign) → WI1.inst.Sen sig → WI2.inst.Sen (sigMap sig)
  modReduct : (sig : WI1.inst.Sign) → WI2.inst.Mod (sigMap sig) → WI1.inst.Mod sig
  satisfaction : ∀ (sig : WI1.inst.Sign) (M2 : WI2.inst.Mod (sigMap sig)) (φ : WI1.inst.Sen sig),
    WI2.inst.Sat (sigMap sig) M2 (senMap sig φ) ↔ WI1.inst.Sat sig (modReduct sig M2) φ
  witMap : WI1.Wit → WI2.Wit
  wit_sound : ∀ (sig : WI1.inst.Sign) (φ : WI1.inst.Sen sig) (w : WI1.Wit),
    WI1.Check sig φ w → WI2.Check (sigMap sig) (senMap sig φ) (witMap w)

/-- Composition of two witness-carrying institution translations `Ψ ∘ Φ`. -/
def instTransComp
    {WI1 WI2 WI3 : WitnessedInstitution.{u, v, w, z}}
    (Ψ : InstitutionTranslation WI2 WI3)
    (Φ : InstitutionTranslation WI1 WI2) :
    InstitutionTranslation WI1 WI3 where
  sigMap := fun sig => Ψ.sigMap (Φ.sigMap sig)
  senMap := fun sig φ => Ψ.senMap (Φ.sigMap sig) (Φ.senMap sig φ)
  modReduct := fun sig M3 => Φ.modReduct sig (Ψ.modReduct (Φ.sigMap sig) M3)
  satisfaction := fun sig M3 φ =>
    Iff.trans
      (Ψ.satisfaction (Φ.sigMap sig) M3 (Φ.senMap sig φ))
      (Φ.satisfaction sig (Ψ.modReduct (Φ.sigMap sig) M3) φ)
  witMap := fun w => Ψ.witMap (Φ.witMap w)
  wit_sound := fun sig φ w hw =>
    Ψ.wit_sound (Φ.sigMap sig) (Φ.senMap sig φ) (Φ.witMap w) (Φ.wit_sound sig φ w hw)

/-- **Theorem (AWAY-5.1 (i) — Institution Translation Preserves Semantic Entailment):**
    By the Goguen–Burstall satisfaction condition, any sentence `φ` valid across
    all `sig`-models of `WI1` translates to a sentence `Φ.senMap sig φ` valid across
    all `Φ.sigMap sig`-models of `WI2`. -/
theorem institution_translation_preserves_entailment
    {WI1 WI2 : WitnessedInstitution.{u, v, w, z}}
    (Φ : InstitutionTranslation WI1 WI2)
    (sig : WI1.inst.Sign) (φ : WI1.inst.Sen sig)
    (hValid : InstValid WI1.inst sig φ) :
    InstValid WI2.inst (Φ.sigMap sig) (Φ.senMap sig φ) := by
  intro M2
  exact (Φ.satisfaction sig M2 φ).mpr (hValid (Φ.modReduct sig M2))

/-- **Theorem (AWAY-5.1 (ii) — Witness-Carrying Institution Translation Soundness):**
    Translating a checked witness `w` for `φ` in `WI1` along `Φ` yields BOTH
    a valid checker witness `Φ.witMap w` in `WI2` AND unconditional semantic
    validity of `Φ.senMap sig φ` in `WI2` (unifying witnesses without requiring
    a single universal foundational logic). -/
theorem institution_witness_translation_sound
    {WI1 WI2 : WitnessedInstitution.{u, v, w, z}}
    (Φ : InstitutionTranslation WI1 WI2)
    (sig : WI1.inst.Sign) (φ : WI1.inst.Sen sig) (w : WI1.Wit)
    (hw : WI1.Check sig φ w) :
    WI2.Check (Φ.sigMap sig) (Φ.senMap sig φ) (Φ.witMap w) ∧
    InstValid WI2.inst (Φ.sigMap sig) (Φ.senMap sig φ) := by
  have hw2 : WI2.Check (Φ.sigMap sig) (Φ.senMap sig φ) (Φ.witMap w) :=
    Φ.wit_sound sig φ w hw
  exact ⟨hw2, WI2.check_sound (Φ.sigMap sig) (Φ.senMap sig φ) (Φ.witMap w) hw2⟩

/-- **Theorem (AWAY-5.1 (iii) — Compositional Closure of Institution Translations):**
    Composing institution translations `Ψ ∘ Φ` preserves both the Goguen–Burstall
    satisfaction condition and sound witness transport from `WI1` to `WI3`. -/
theorem institution_translation_comp_preserves_satisfaction
    {WI1 WI2 WI3 : WitnessedInstitution.{u, v, w, z}}
    (Ψ : InstitutionTranslation WI2 WI3)
    (Φ : InstitutionTranslation WI1 WI2)
    (sig : WI1.inst.Sign) (M3 : WI3.inst.Mod (Ψ.sigMap (Φ.sigMap sig)))
    (φ : WI1.inst.Sen sig) :
    WI3.inst.Sat (Ψ.sigMap (Φ.sigMap sig)) M3 (Ψ.senMap (Φ.sigMap sig) (Φ.senMap sig φ)) ↔
    WI1.inst.Sat sig (Φ.modReduct sig (Ψ.modReduct (Φ.sigMap sig) M3)) φ :=
  (instTransComp Ψ Φ).satisfaction sig M3 φ

/-! ### Concrete Non-Vacuous Institution Translation & Negative Control -/

/-- Concrete Institution 1: Boolean tautology institution over `Bool` valuations. -/
def boolInst : WitnessedInstitution.{0, 0, 0, 0} where
  inst := {
    Sign := Unit
    Sen := fun _ => Bool → Bool
    Mod := fun _ => Bool
    Sat := fun _ b f => f b = true
  }
  Wit := Bool
  Check := fun _ f w => w = true ∧ f false = true ∧ f true = true
  check_sound := fun _ f w hw M => by
    rcases hw with ⟨_, hf, ht⟩
    cases M with
    | false => exact hf
    | true => exact ht

/-- Concrete Institution 2: Natural-number parity institution where models are
    `Nat` and sentences evaluate over parity `n % 2 == 0`. -/
def parityInst : WitnessedInstitution.{0, 0, 0, 0} where
  inst := {
    Sign := Unit
    Sen := fun _ => Nat → Bool
    Mod := fun _ => Nat
    Sat := fun _ n p => p n = true
  }
  Wit := Nat
  Check := fun _ p w => w = 1 ∧ ∀ n : Nat, p n = true
  check_sound := fun _ _ _ hw M => hw.2 M

/-- Concrete witness-carrying institution translation from Boolean logic into
    integer parity logic (`modReduct n = (n % 2 == 0)`). -/
def boolToParityTranslation : InstitutionTranslation boolInst parityInst where
  sigMap := fun _ => ()
  senMap := fun _ (f : Bool → Bool) => fun (n : Nat) => f (n % 2 == 0)
  modReduct := fun _ (n : Nat) => (n % 2 == 0)
  satisfaction := fun _ _ _ => Iff.rfl
  witMap := fun (b : Bool) => if b then (1 : Nat) else (0 : Nat)
  wit_sound := fun _ f w hw => by
    rcases hw with ⟨hwTrue, hf, ht⟩
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hwTrue]
      rfl
    · intro n
      dsimp only
      cases hPar : (n % 2 == 0) with
      | false => exact hf
      | true => exact ht

/-- **Theorem (Negative Control — Unsound Sentence Rejected by Institution Checker):**
    The non-tautological sentence `id : Bool → Bool` cannot be accepted by
    `boolInst.Check` and fails satisfaction at countermodel `false`. -/
theorem institution_negative_control_unsound_rejected :
    (¬ ∃ w, boolInst.Check () (fun b => b) w) ∧
    ¬ boolInst.inst.Sat () false (fun b => b) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hf, _⟩
    cases hf
  · intro hSat
    cases hSat

/-- **Theorem (Non-Vacuity — Concrete Witnessed Institution Translation):**
    The Boolean tautology `b ↦ b || !b` with witness `true` translates via
    `boolToParityTranslation` to a checked witness `1` certifying universal
    validity in `parityInst` across all `n : Nat`. -/
theorem institution_concrete_nonvacuous :
    let taut : Bool → Bool := fun b => b || !b
    parityInst.Check () (boolToParityTranslation.senMap () taut)
      (boolToParityTranslation.witMap true) ∧
    InstValid parityInst.inst () (boolToParityTranslation.senMap () taut) :=
  institution_witness_translation_sound boolToParityTranslation ()
    (fun b => b || !b) true ⟨rfl, rfl, rfl⟩

end Satori.WitnessAlgebra
