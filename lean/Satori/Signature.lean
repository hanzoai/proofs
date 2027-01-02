/-
  Institutions over a category of signatures.

  An institution in the sense of Goguen and Burstall consists of a category of
  signatures, sentences translated covariantly along signature morphisms,
  models reduced contravariantly, and a satisfaction relation that is
  invariant under this change of notation (the satisfaction condition).

  Here the models over a signature form a type; morphisms between models are
  not represented.

  This module proves:
    * validity and entailment from a finite list of premises are preserved by
      sentence translation along a signature morphism;
    * comorphisms between institutions have identities and composites, and
      preserve validity and entailment;
    * along a comorphism equipped with a witness map that preserves acceptance,
      a witness accepted by a sound checker yields an accepted witness for the
      translated sentence, which is therefore valid;
    * a `Satori.WitnessAlgebra.Institution`, whose signatures form a bare type,
      gives an institution over a discrete signature category with the same
      validity, and an `InstitutionTranslation` gives a witnessed comorphism
      between two such institutions;
    * propositional logic with variable renaming is an institution whose
      signature category is not discrete.

  Lean 4 core only.
-/
import Satori.WitnessAlgebra

namespace Satori.Signature

open Satori.WitnessAlgebra

universe u h v w z u₁ h₁ v₁ w₁ z₁ u₂ h₂ v₂ w₂ z₂ u₃ h₃ v₃ w₃ z₃

/-! ## Signature categories and institutions -/

/-- A category of signatures. Composition is written in diagrammatic order:
    `comp s t` is `s` followed by `t`. -/
structure SigCat where
  Obj : Type u
  Hom : Obj → Obj → Type h
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (s : Hom a b), comp (id a) s = s
  comp_id : ∀ {a b : Obj} (s : Hom a b), comp s (id b) = s
  assoc : ∀ {a b c d : Obj} (r : Hom a b) (s : Hom b c) (t : Hom c d),
    comp (comp r s) t = comp r (comp s t)

/-- An institution: a signature category, a covariant sentence functor, a
    contravariant model functor (on objects given by types) and a satisfaction
    relation obeying the satisfaction condition. -/
structure Inst where
  Sig : SigCat.{u, h}
  Sen : Sig.Obj → Type v
  senMap : {a b : Sig.Obj} → Sig.Hom a b → Sen a → Sen b
  senMap_id : ∀ {a : Sig.Obj} (phi : Sen a), senMap (Sig.id a) phi = phi
  senMap_comp : ∀ {a b c : Sig.Obj} (s : Sig.Hom a b) (t : Sig.Hom b c) (phi : Sen a),
    senMap (Sig.comp s t) phi = senMap t (senMap s phi)
  Mod : Sig.Obj → Type w
  reduct : {a b : Sig.Obj} → Sig.Hom a b → Mod b → Mod a
  reduct_id : ∀ {a : Sig.Obj} (M : Mod a), reduct (Sig.id a) M = M
  reduct_comp : ∀ {a b c : Sig.Obj} (s : Sig.Hom a b) (t : Sig.Hom b c) (M : Mod c),
    reduct (Sig.comp s t) M = reduct s (reduct t M)
  Sat : (a : Sig.Obj) → Mod a → Sen a → Prop
  sat_cond : ∀ {a b : Sig.Obj} (s : Sig.Hom a b) (M : Mod b) (phi : Sen a),
    Sat b M (senMap s phi) ↔ Sat a (reduct s M) phi

/-- A sentence is valid when every model of its signature satisfies it. -/
def Valid (I : Inst.{u, h, v, w}) (a : I.Sig.Obj) (phi : I.Sen a) : Prop :=
  ∀ M : I.Mod a, I.Sat a M phi

/-- `Gamma` entails `phi` when every model satisfying all members of the list
    `Gamma` satisfies `phi`. -/
def Entails (I : Inst.{u, h, v, w}) (a : I.Sig.Obj) (Gamma : List (I.Sen a))
    (phi : I.Sen a) : Prop :=
  ∀ M : I.Mod a, (∀ g, g ∈ Gamma → I.Sat a M g) → I.Sat a M phi

/-- In any institution, the translation of a valid sentence along a signature
    morphism is valid. -/
theorem valid_translate (I : Inst.{u, h, v, w}) {a b : I.Sig.Obj} (s : I.Sig.Hom a b)
    (phi : I.Sen a) (hv : Valid I a phi) : Valid I b (I.senMap s phi) :=
  fun M => (I.sat_cond s M phi).mpr (hv (I.reduct s M))

/-- In any institution and for a signature morphism from `a` to `b`: if the
    finite list `Gamma` entails `phi` over `a`, then the translated list entails
    the translated sentence over `b`. -/
theorem entails_translate (I : Inst.{u, h, v, w}) {a b : I.Sig.Obj} (s : I.Sig.Hom a b)
    (Gamma : List (I.Sen a)) (phi : I.Sen a) (he : Entails I a Gamma phi) :
    Entails I b (Gamma.map (I.senMap s)) (I.senMap s phi) :=
  fun M hM =>
    (I.sat_cond s M phi).mpr
      (he (I.reduct s M) (fun g hg =>
        (I.sat_cond s M g).mp (hM (I.senMap s g) (List.mem_map_of_mem (I.senMap s) hg))))

/-! ## Comorphisms -/

/-- A functor between signature categories. -/
structure SigFun (S : SigCat.{u₁, h₁}) (T : SigCat.{u₂, h₂}) where
  obj : S.Obj → T.Obj
  map : {a b : S.Obj} → S.Hom a b → T.Hom (obj a) (obj b)
  map_id : ∀ a : S.Obj, map (S.id a) = T.id (obj a)
  map_comp : ∀ {a b c : S.Obj} (s : S.Hom a b) (t : S.Hom b c),
    map (S.comp s t) = T.comp (map s) (map t)

/-- The identity functor on a signature category. -/
def SigFun.refl (S : SigCat.{u, h}) : SigFun S S where
  obj := fun a => a
  map := fun s => s
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of signature functors: `F` followed by `G`. -/
def SigFun.trans {S : SigCat.{u₁, h₁}} {T : SigCat.{u₂, h₂}} {U : SigCat.{u₃, h₃}}
    (F : SigFun S T) (G : SigFun T U) : SigFun S U where
  obj := fun a => G.obj (F.obj a)
  map := fun s => G.map (F.map s)
  map_id := fun a => (congrArg G.map (F.map_id a)).trans (G.map_id (F.obj a))
  map_comp := fun s t =>
    (congrArg G.map (F.map_comp s t)).trans (G.map_comp (F.map s) (F.map t))

/-- A comorphism from `I` to `J`: a signature functor, a natural translation of
    sentences `alpha`, a natural reduction of models `beta` in the opposite
    direction, and the satisfaction condition relating them. -/
structure Comorphism (I : Inst.{u₁, h₁, v₁, w₁}) (J : Inst.{u₂, h₂, v₂, w₂}) where
  F : SigFun I.Sig J.Sig
  alpha : (a : I.Sig.Obj) → I.Sen a → J.Sen (F.obj a)
  alpha_natural : ∀ {a b : I.Sig.Obj} (s : I.Sig.Hom a b) (phi : I.Sen a),
    alpha b (I.senMap s phi) = J.senMap (F.map s) (alpha a phi)
  beta : (a : I.Sig.Obj) → J.Mod (F.obj a) → I.Mod a
  beta_natural : ∀ {a b : I.Sig.Obj} (s : I.Sig.Hom a b) (M : J.Mod (F.obj b)),
    beta a (J.reduct (F.map s) M) = I.reduct s (beta b M)
  sat_cond : ∀ (a : I.Sig.Obj) (M : J.Mod (F.obj a)) (phi : I.Sen a),
    J.Sat (F.obj a) M (alpha a phi) ↔ I.Sat a (beta a M) phi

/-- The identity comorphism. -/
def Comorphism.refl (I : Inst.{u, h, v, w}) : Comorphism I I where
  F := SigFun.refl I.Sig
  alpha := fun _ phi => phi
  alpha_natural := fun _ _ => rfl
  beta := fun _ M => M
  beta_natural := fun _ _ => rfl
  sat_cond := fun _ _ _ => Iff.rfl

section Composition

variable {I : Inst.{u₁, h₁, v₁, w₁}} {J : Inst.{u₂, h₂, v₂, w₂}}
  {K : Inst.{u₃, h₃, v₃, w₃}}

/-- For comorphisms `P` from `I` to `J` and `Q` from `J` to `K`, the composite
    sentence translation of `P` followed by `Q` is natural in the signature. -/
theorem comp_alpha_natural (P : Comorphism I J) (Q : Comorphism J K)
    {a b : I.Sig.Obj} (s : I.Sig.Hom a b) (phi : I.Sen a) :
    Q.alpha (P.F.obj b) (P.alpha b (I.senMap s phi)) =
      K.senMap (Q.F.map (P.F.map s)) (Q.alpha (P.F.obj a) (P.alpha a phi)) :=
  (congrArg (Q.alpha (P.F.obj b)) (P.alpha_natural s phi)).trans
    (Q.alpha_natural (P.F.map s) (P.alpha a phi))

/-- For comorphisms `P` from `I` to `J` and `Q` from `J` to `K`, the composite
    model reduction of `P` followed by `Q` is natural in the signature. -/
theorem comp_beta_natural (P : Comorphism I J) (Q : Comorphism J K)
    {a b : I.Sig.Obj} (s : I.Sig.Hom a b) (M : K.Mod (Q.F.obj (P.F.obj b))) :
    P.beta a (Q.beta (P.F.obj a) (K.reduct (Q.F.map (P.F.map s)) M)) =
      I.reduct s (P.beta b (Q.beta (P.F.obj b) M)) :=
  (congrArg (P.beta a) (Q.beta_natural (P.F.map s) M)).trans
    (P.beta_natural s (Q.beta (P.F.obj b) M))

/-- For comorphisms `P` from `I` to `J` and `Q` from `J` to `K`, the composite
    sentence translation and model reduction of `P` followed by `Q` satisfy the
    satisfaction condition. -/
theorem comp_sat_cond (P : Comorphism I J) (Q : Comorphism J K) (a : I.Sig.Obj)
    (M : K.Mod (Q.F.obj (P.F.obj a))) (phi : I.Sen a) :
    K.Sat (Q.F.obj (P.F.obj a)) M (Q.alpha (P.F.obj a) (P.alpha a phi)) ↔
      I.Sat a (P.beta a (Q.beta (P.F.obj a) M)) phi :=
  (Q.sat_cond (P.F.obj a) M (P.alpha a phi)).trans
    (P.sat_cond a (Q.beta (P.F.obj a) M) phi)

/-- Composition of comorphisms: `P` followed by `Q`. -/
def Comorphism.trans (P : Comorphism I J) (Q : Comorphism J K) : Comorphism I K where
  F := P.F.trans Q.F
  alpha := fun a phi => Q.alpha (P.F.obj a) (P.alpha a phi)
  alpha_natural := fun s phi => comp_alpha_natural P Q s phi
  beta := fun a M => P.beta a (Q.beta (P.F.obj a) M)
  beta_natural := fun s M => comp_beta_natural P Q s M
  sat_cond := fun a M phi => comp_sat_cond P Q a M phi

end Composition

/-- A comorphism sends valid sentences to valid sentences. -/
theorem comorphism_valid {I : Inst.{u₁, h₁, v₁, w₁}} {J : Inst.{u₂, h₂, v₂, w₂}}
    (P : Comorphism I J) (a : I.Sig.Obj) (phi : I.Sen a) (hv : Valid I a phi) :
    Valid J (P.F.obj a) (P.alpha a phi) :=
  fun M => (P.sat_cond a M phi).mpr (hv (P.beta a M))

/-- A comorphism preserves entailment from a finite list of premises: if
    `Gamma` entails `phi` over `a`, then the translated list entails the
    translation of `phi` over the image of `a`. -/
theorem comorphism_entails {I : Inst.{u₁, h₁, v₁, w₁}} {J : Inst.{u₂, h₂, v₂, w₂}}
    (P : Comorphism I J) (a : I.Sig.Obj) (Gamma : List (I.Sen a)) (phi : I.Sen a)
    (he : Entails I a Gamma phi) :
    Entails J (P.F.obj a) (Gamma.map (P.alpha a)) (P.alpha a phi) :=
  fun M hM =>
    (P.sat_cond a M phi).mpr
      (he (P.beta a M) (fun g hg =>
        (P.sat_cond a M g).mp (hM (P.alpha a g) (List.mem_map_of_mem (P.alpha a) hg))))

/-! ## Witness checkers -/

/-- A witness checker for `I` that is sound: an accepted witness for a sentence
    implies that the sentence is valid. -/
structure Checker (I : Inst.{u, h, v, w}) where
  Wit : Type z
  Check : (a : I.Sig.Obj) → I.Sen a → Wit → Prop
  sound : ∀ (a : I.Sig.Obj) (phi : I.Sen a) (x : Wit), Check a phi x → Valid I a phi

/-- A comorphism together with a map of witnesses under which accepted witnesses
    remain accepted for the translated sentence. -/
structure WitnessedComorphism {I : Inst.{u₁, h₁, v₁, w₁}} {J : Inst.{u₂, h₂, v₂, w₂}}
    (C : Checker.{u₁, h₁, v₁, w₁, z₁} I) (D : Checker.{u₂, h₂, v₂, w₂, z₂} J)
    extends Comorphism I J where
  witMap : (a : I.Sig.Obj) → C.Wit → D.Wit
  wit_sound : ∀ (a : I.Sig.Obj) (phi : I.Sen a) (x : C.Wit),
    C.Check a phi x → D.Check (F.obj a) (alpha a phi) (witMap a x)

/-- For a witnessed comorphism between checkers `C` and `D`: a witness that `C`
    accepts for `phi` is mapped to a witness that `D` accepts for the
    translation of `phi`, and, since `D` is sound, that translation is valid in
    the target. -/
theorem witness_transport {I : Inst.{u₁, h₁, v₁, w₁}} {J : Inst.{u₂, h₂, v₂, w₂}}
    {C : Checker.{u₁, h₁, v₁, w₁, z₁} I} {D : Checker.{u₂, h₂, v₂, w₂, z₂} J}
    (P : WitnessedComorphism C D) (a : I.Sig.Obj) (phi : I.Sen a) (x : C.Wit)
    (hx : C.Check a phi x) :
    D.Check (P.F.obj a) (P.alpha a phi) (P.witMap a x) ∧
      Valid J (P.F.obj a) (P.alpha a phi) :=
  ⟨P.wit_sound a phi x hx,
    D.sound _ _ _ (P.wit_sound a phi x hx)⟩

/-- The identity witnessed comorphism. -/
def WitnessedComorphism.refl {I : Inst.{u, h, v, w}} (C : Checker.{u, h, v, w, z} I) :
    WitnessedComorphism C C where
  toComorphism := Comorphism.refl I
  witMap := fun _ x => x
  wit_sound := fun _ _ _ hx => hx

/-- Composition of witnessed comorphisms: `P` followed by `Q`. -/
def WitnessedComorphism.trans
    {I : Inst.{u₁, h₁, v₁, w₁}} {J : Inst.{u₂, h₂, v₂, w₂}} {K : Inst.{u₃, h₃, v₃, w₃}}
    {C : Checker.{u₁, h₁, v₁, w₁, z₁} I} {D : Checker.{u₂, h₂, v₂, w₂, z₂} J}
    {E : Checker.{u₃, h₃, v₃, w₃, z₃} K}
    (P : WitnessedComorphism C D) (Q : WitnessedComorphism D E) :
    WitnessedComorphism C E where
  toComorphism := P.toComorphism.trans Q.toComorphism
  witMap := fun a x => Q.witMap (P.F.obj a) (P.witMap a x)
  wit_sound := fun a phi x hx =>
    Q.wit_sound (P.F.obj a) (P.alpha a phi) (P.witMap a x) (P.wit_sound a phi x hx)

/-! ## The discrete case: institutions over a bare type of signatures -/

/-- The discrete category on a type: a morphism from `a` to `b` is a proof of
    `a = b`. -/
def discreteCat (X : Type u) : SigCat.{u, 0} where
  Obj := X
  Hom := fun a b => PLift (a = b)
  id := fun _ => ⟨rfl⟩
  comp := fun s t => ⟨s.down.trans t.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Transport of a family of types along a morphism of the discrete category. -/
def discreteMap {X : Type u} (P : X → Type v) : {a b : X} → PLift (a = b) → P a → P b
  | _, _, ⟨rfl⟩, x => x

/-- Transport of a family of types against a morphism of the discrete
    category. -/
def discreteReduct {X : Type u} (P : X → Type v) : {a b : X} → PLift (a = b) → P b → P a
  | _, _, ⟨rfl⟩, x => x

/-- The institution over the discrete signature category obtained from a
    `Satori.WitnessAlgebra.Institution`. -/
def ofInstitution (I : Institution.{u, v, w}) : Inst.{u, 0, v, w} where
  Sig := discreteCat I.Sign
  Sen := I.Sen
  senMap := fun s phi => discreteMap I.Sen s phi
  senMap_id := fun _ => rfl
  senMap_comp := fun ⟨p⟩ ⟨q⟩ _ => by cases p; cases q; rfl
  Mod := I.Mod
  reduct := fun s M => discreteReduct I.Mod s M
  reduct_id := fun _ => rfl
  reduct_comp := fun ⟨p⟩ ⟨q⟩ _ => by cases p; cases q; rfl
  Sat := I.Sat
  sat_cond := fun ⟨p⟩ _ _ => by cases p; exact Iff.rfl

/-- Validity in the discrete institution is validity in the original
    institution. -/
private theorem discrete_valid_iff (I : Institution.{u, v, w}) (a : I.Sign) (phi : I.Sen a) :
    Valid (ofInstitution I) a phi ↔ InstValid I a phi :=
  Iff.rfl

/-- The sound checker of a witnessed institution is a checker for the
    associated discrete institution. -/
def ofWitnessed (W : WitnessedInstitution.{u, v, w, z}) :
    Checker (ofInstitution W.inst) where
  Wit := W.Wit
  Check := W.Check
  sound := W.check_sound

/-- An `InstitutionTranslation` is a witnessed comorphism between the
    associated discrete institutions. -/
def ofTranslation {W₁ W₂ : WitnessedInstitution.{u, v, w, z}}
    (T : InstitutionTranslation W₁ W₂) :
    WitnessedComorphism (ofWitnessed W₁) (ofWitnessed W₂) where
  F := {
    obj := T.sigMap
    map := fun s => ⟨congrArg T.sigMap s.down⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  alpha := T.senMap
  alpha_natural := fun ⟨p⟩ _ => by cases p; rfl
  beta := T.modReduct
  beta_natural := fun ⟨p⟩ _ => by cases p; rfl
  sat_cond := T.satisfaction
  witMap := fun _ x => T.witMap x
  wit_sound := T.wit_sound

/-- The map `ofTranslation` sends `instTransComp` to composition of witnessed
    comorphisms. -/
theorem of_translation_comp {W₁ W₂ W₃ : WitnessedInstitution.{u, v, w, z}}
    (T₂ : InstitutionTranslation W₂ W₃) (T₁ : InstitutionTranslation W₁ W₂) :
    ofTranslation (instTransComp T₂ T₁) = (ofTranslation T₁).trans (ofTranslation T₂) :=
  rfl

/-- A concrete transport along `boolToParityTranslation`: the checked Boolean
    tautology `b || !b` yields an accepted witness and a valid sentence in the
    parity institution. -/
theorem discrete_witness_example :
    let taut : Bool → Bool := fun b => b || !b
    (ofWitnessed parityInst).Check ()
        ((ofTranslation boolToParityTranslation).alpha () taut)
        ((ofTranslation boolToParityTranslation).witMap () true) ∧
      Valid (ofInstitution parityInst.inst) ()
        ((ofTranslation boolToParityTranslation).alpha () taut) :=
  witness_transport (ofTranslation boolToParityTranslation) ()
    (fun b => b || !b) true ⟨rfl, rfl, rfl⟩

/-! ## Propositional logic -/

/-- Propositional formulas over the variables `Fin n`, built from variables,
    negation and conjunction. -/
inductive Formula (n : Nat) : Type where
  | var (i : Fin n) : Formula n
  | neg (p : Formula n) : Formula n
  | conj (p q : Formula n) : Formula n

/-- Renaming of variables along `f : Fin n → Fin m`. -/
def Formula.rename {n m : Nat} (f : Fin n → Fin m) : Formula n → Formula m
  | .var i => .var (f i)
  | .neg p => .neg (p.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)

/-- The truth value of a formula under a valuation. -/
def Formula.eval {n : Nat} (x : Fin n → Bool) : Formula n → Bool
  | .var i => x i
  | .neg p => !(p.eval x)
  | .conj p q => p.eval x && q.eval x

/-- Renaming along the identity function leaves a formula unchanged. -/
private theorem rename_id {n : Nat} (p : Formula n) : p.rename (fun i => i) = p := by
  induction p with
  | var i => rfl
  | neg p ih => simp only [Formula.rename, ih]
  | conj p q ihp ihq => simp only [Formula.rename, ihp, ihq]

/-- Renaming along a composite function is renaming twice. -/
private theorem rename_comp {n m k : Nat} (f : Fin n → Fin m) (g : Fin m → Fin k)
    (p : Formula n) : p.rename (fun i => g (f i)) = (p.rename f).rename g := by
  induction p with
  | var i => rfl
  | neg p ih => simp only [Formula.rename, ih]
  | conj p q ihp ihq => simp only [Formula.rename, ihp, ihq]

/-- Evaluating a renamed formula equals evaluating the original formula under
    the valuation precomposed with the renaming. -/
private theorem eval_rename {n m : Nat} (f : Fin n → Fin m) (x : Fin m → Bool)
    (p : Formula n) : (p.rename f).eval x = p.eval (fun i => x (f i)) := by
  induction p with
  | var i => rfl
  | neg p ih => simp only [Formula.rename, Formula.eval, ih]
  | conj p q ihp ihq => simp only [Formula.rename, Formula.eval, ihp, ihq]

/-- The signature category of propositional logic: objects are natural numbers
    and morphisms from `n` to `m` are functions `Fin n → Fin m`. -/
def propCat : SigCat.{0, 0} where
  Obj := Nat
  Hom := fun n m => Fin n → Fin m
  id := fun _ i => i
  comp := fun s t i => t (s i)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Propositional logic as an institution. Sentences are formulas, models are
    valuations, the model reduct is precomposition and satisfaction is
    evaluation to `true`. -/
def propInst : Inst.{0, 0, 0, 0} where
  Sig := propCat
  Sen := Formula
  senMap := fun s p => p.rename s
  senMap_id := fun p => rename_id p
  senMap_comp := fun s t p => rename_comp s t p
  Mod := fun n => Fin n → Bool
  reduct := fun s x i => x (s i)
  reduct_id := fun _ => rfl
  reduct_comp := fun _ _ _ => rfl
  Sat := fun _ x p => p.eval x = true
  sat_cond := fun s x p => by
    show (p.rename s).eval x = true ↔ p.eval (fun i => x (s i)) = true
    rw [eval_rename]

/-- The propositional signature category is not discrete: there are two
    different morphisms from the signature `1` to the different signature `2`. -/
theorem prop_not_discrete :
    ∃ s t : propInst.Sig.Hom (1 : Nat) (2 : Nat), s ≠ t ∧ (1 : Nat) ≠ 2 :=
  ⟨fun _ => (0 : Fin 2), fun _ => (1 : Fin 2),
    fun e => absurd (congrFun e (0 : Fin 1)) (by decide), by decide⟩

/-- The formula `¬(x₀ ∧ ¬x₀)` over one variable is valid. -/
theorem prop_noncontradiction_valid :
    Valid propInst (1 : Nat)
      (Formula.neg (.conj (.var (0 : Fin 1)) (.neg (.var 0)))) := by
  intro x
  show (!(x (0 : Fin 1) && !(x 0))) = true
  cases x (0 : Fin 1) <;> rfl

/-- Renaming `x₀` to `x₁` in a signature with two variables: the formula
    `¬(x₁ ∧ ¬x₁)` is valid, by `valid_translate`. -/
theorem prop_valid_renamed :
    Valid propInst (2 : Nat)
      (Formula.neg (.conj (.var (1 : Fin 2)) (.neg (.var 1)))) :=
  valid_translate propInst (a := (1 : Nat)) (b := (2 : Nat)) (fun _ => (1 : Fin 2)) _
    prop_noncontradiction_valid

/-- Over two variables, the premise `x₀ ∧ x₁` entails `x₀`. -/
theorem prop_conj_entails_left :
    Entails propInst (2 : Nat) [Formula.conj (.var (0 : Fin 2)) (.var (1 : Fin 2))]
      (Formula.var (0 : Fin 2)) := by
  intro x hx
  have hc : (x (0 : Fin 2) && x (1 : Fin 2)) = true := hx _ (List.Mem.head _)
  show x (0 : Fin 2) = true
  revert hc
  cases x (0 : Fin 2) with
  | false => intro hc; exact hc
  | true => intro _; rfl

/-- Renaming `x₀` to `x₂` and `x₁` to `x₀` in a signature with three variables:
    the premise `x₂ ∧ x₀` entails `x₂`, by `entails_translate`. -/
theorem prop_entails_renamed :
    Entails propInst (3 : Nat) [Formula.conj (.var (2 : Fin 3)) (.var (0 : Fin 3))]
      (Formula.var (2 : Fin 3)) :=
  entails_translate propInst (a := (2 : Nat)) (b := (3 : Nat))
    (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else (0 : Fin 3)) _ _
    prop_conj_entails_left

/-- The converse of `valid_translate` fails: `¬(x₀ ∧ ¬x₁)` is not valid over two
    variables, but its translation along the renaming that identifies both
    variables is valid over one variable. -/
theorem prop_translate_not_reflecting :
    let p : Formula 2 := .neg (.conj (.var 0) (.neg (.var 1)))
    let s : Fin 2 → Fin 1 := fun _ => 0
    ¬ Valid propInst (2 : Nat) p ∧ Valid propInst (1 : Nat) (p.rename s) := by
  refine ⟨?_, ?_⟩
  · intro hv
    have h1 := hv (fun i : Fin 2 => decide (i = 0))
    exact absurd h1 (by
      show ¬ (!(decide ((0 : Fin 2) = 0) && !(decide ((1 : Fin 2) = 0)))) = true
      decide)
  · exact prop_noncontradiction_valid

end Satori.Signature
