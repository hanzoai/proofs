/-
  Satori — Horn filling in the nerve of a category

  Pure Lean 4.14.0 core (zero external dependencies).

  States horn filling on the standard footing of the nerve of a category:
    §1  categories with diagrammatic composition and 2-simplices of the nerve;
    §2  inner 2-horns have exactly one filler; the two inner 3-horns are
        filled (this is associativity);
    §3  outer 2-horns need not have a filler, and may have more than one;
    §4  in a groupoid, outer 2-horns have exactly one filler;
    §5  the one-object category of witnessed morphisms
        (`Satori.WitnessAlgebra`);
    §6  the category of valid edges over `Vec4` (`Satori.HornDescent`),
        whose 2-simplices are exactly the fillers `IsFiller`, and which has
        exactly one morphism between any two objects.

  Scope: only horns of dimension 2 and 3 are treated, as equations between
  morphisms. The nerve is not constructed as a simplicial set.
-/

import Satori.WitnessAlgebra
import Satori.HornDescent

namespace Satori.Nerve

open Satori.WitnessAlgebra
open Satori.WitnessEncoding
open Satori.HornDescent

universe u v

/-! ## 1. Categories and 2-simplices of the nerve -/

/-- A category. Composition is written in diagrammatic order: `comp f g` is
    `f` followed by `g`. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- The edges `f01`, `f12`, `f02` bound a 2-simplex of the nerve of `C`:
    `f02` is the composite of `f01` followed by `f12`. -/
def IsSimplex2 (C : Cat.{u, v}) {x0 x1 x2 : C.Obj}
    (f01 : C.Hom x0 x1) (f12 : C.Hom x1 x2) (f02 : C.Hom x0 x2) : Prop :=
  f02 = C.comp f01 f12

/-- A 2-simplex of the nerve of `C`: three objects, three edges, and the
    equation `f02 = comp f01 f12`. -/
structure Simplex2 (C : Cat.{u, v}) where
  x0 : C.Obj
  x1 : C.Obj
  x2 : C.Obj
  f01 : C.Hom x0 x1
  f12 : C.Hom x1 x2
  f02 : C.Hom x0 x2
  comm : IsSimplex2 C f01 f12 f02

/-! ## 2. Inner horns -/

/-- Every inner 2-horn (a composable pair `f01`, `f12`) has exactly one filler:
    the composite completes a 2-simplex, and any two edges completing a
    2-simplex are equal. Both parts are immediate from the definition of
    `IsSimplex2`; in the nerve of a category this fact carries no more than
    the existence of composites. -/
theorem inner_horn2_unique (C : Cat.{u, v}) {x0 x1 x2 : C.Obj}
    (f01 : C.Hom x0 x1) (f12 : C.Hom x1 x2) :
    IsSimplex2 C f01 f12 (C.comp f01 f12) ∧
      ∀ g g' : C.Hom x0 x2,
        IsSimplex2 C f01 f12 g → IsSimplex2 C f01 f12 g' → g = g' :=
  ⟨rfl, fun _ _ hg hg' => Eq.trans hg (Eq.symm hg')⟩

/-- Inner 3-horn with face 1 missing: if the faces `012`, `123` and `013` are
    2-simplices, then so is the face `023`. The missing face is forced, since
    its three edges already belong to the horn. -/
theorem inner_horn3_face1 (C : Cat.{u, v}) {x0 x1 x2 x3 : C.Obj}
    {f01 : C.Hom x0 x1} {f12 : C.Hom x1 x2} {f23 : C.Hom x2 x3}
    {f02 : C.Hom x0 x2} {f13 : C.Hom x1 x3} {f03 : C.Hom x0 x3}
    (h012 : IsSimplex2 C f01 f12 f02)
    (h123 : IsSimplex2 C f12 f23 f13)
    (h013 : IsSimplex2 C f01 f13 f03) :
    IsSimplex2 C f02 f23 f03 := by
  unfold IsSimplex2 at *
  rw [h013, h123, h012, C.assoc]

/-- Inner 3-horn with face 2 missing: if the faces `012`, `123` and `023` are
    2-simplices, then so is the face `013`. The missing face is forced, since
    its three edges already belong to the horn. -/
theorem inner_horn3_face2 (C : Cat.{u, v}) {x0 x1 x2 x3 : C.Obj}
    {f01 : C.Hom x0 x1} {f12 : C.Hom x1 x2} {f23 : C.Hom x2 x3}
    {f02 : C.Hom x0 x2} {f13 : C.Hom x1 x3} {f03 : C.Hom x0 x3}
    (h012 : IsSimplex2 C f01 f12 f02)
    (h123 : IsSimplex2 C f12 f23 f13)
    (h023 : IsSimplex2 C f02 f23 f03) :
    IsSimplex2 C f01 f13 f03 := by
  unfold IsSimplex2 at *
  rw [h023, h012, h123, C.assoc]

/-! ## 3. Outer horns need not fill -/

/-- The one-object category of a monoid `(M, one, mul)`, given the two unit
    laws and associativity; composition `comp f g` is `mul f g`. -/
def monoidCat (M : Type v) (one : M) (mul : M → M → M)
    (one_mul : ∀ a, mul one a = a) (mul_one : ∀ a, mul a one = a)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) : Cat.{0, v} where
  Obj := Unit
  Hom := fun _ _ => M
  id := fun _ => one
  comp := fun f g => mul f g
  id_comp := fun f => one_mul f
  comp_id := fun f => mul_one f
  assoc := fun f g h => mul_assoc f g h

/-- The one-object category of the monoid `(Nat, +, 0)`. -/
def natAddCat : Cat.{0, 0} :=
  monoidCat Nat 0 (fun a b => a + b) Nat.zero_add Nat.add_zero Nat.add_assoc

/-- The one-object category of the monoid `(Nat, *, 1)`. -/
def natMulCat : Cat.{0, 0} :=
  monoidCat Nat 1 (fun a b => a * b) Nat.one_mul Nat.mul_one Nat.mul_assoc

/-- In the nerve of `(Nat, +, 0)` the outer horn with `f01 = 1` and `f02 = 0`
    has no filler: no `f12` satisfies `0 = 1 + f12`. Background, not formalized
    here: nerves of categories have unique inner-horn fillers but need not be
    Kan complexes. This module treats only horns of dimension 2 and 3 and does
    not construct the nerve as a simplicial set. -/
theorem outer_horn2_no_filler :
    ¬ ∃ f12 : natAddCat.Hom () (),
      IsSimplex2 natAddCat (x0 := ()) (x1 := ()) (x2 := ())
        (1 : Nat) f12 (0 : Nat) := by
  rintro ⟨f12, h⟩
  have h' : (0 : Nat) = 1 + (show Nat from f12) := h
  omega

/-- In the nerve of `(Nat, *, 1)` the outer horn with `f01 = 0` and `f02 = 0`
    has two distinct fillers. -/
theorem outer_horn2_two_fillers :
    ∃ a b : natMulCat.Hom () (), a ≠ b ∧
      IsSimplex2 natMulCat (x0 := ()) (x1 := ()) (x2 := ())
        (0 : Nat) a (0 : Nat) ∧
      IsSimplex2 natMulCat (x0 := ()) (x1 := ()) (x2 := ())
        (0 : Nat) b (0 : Nat) := by
  refine ⟨(0 : Nat), (1 : Nat), ?_, ?_, ?_⟩
  · intro h
    have h' : (0 : Nat) = 1 := h
    omega
  · exact (Nat.zero_mul 0).symm
  · exact (Nat.zero_mul 1).symm

/-! ## 4. Groupoids fill outer horns -/

/-- Inverse data making the category `C` a groupoid. -/
structure Groupoid (C : Cat.{u, v}) where
  inv : {x y : C.Obj} → C.Hom x y → C.Hom y x
  comp_inv : ∀ {x y : C.Obj} (f : C.Hom x y), C.comp f (inv f) = C.id x
  inv_comp : ∀ {x y : C.Obj} (f : C.Hom x y), C.comp (inv f) f = C.id y

/-- In a groupoid every outer horn with face 0 missing (edges `f01`, `f02`)
    has exactly one filler: `comp (inv f01) f02` completes a 2-simplex, and any
    two edges completing one are equal. -/
theorem groupoid_outer_horn2_face0_unique {C : Cat.{u, v}} (G : Groupoid C)
    {x0 x1 x2 : C.Obj} (f01 : C.Hom x0 x1) (f02 : C.Hom x0 x2) :
    IsSimplex2 C f01 (C.comp (G.inv f01) f02) f02 ∧
      ∀ g g' : C.Hom x1 x2,
        IsSimplex2 C f01 g f02 → IsSimplex2 C f01 g' f02 → g = g' := by
  have key : ∀ g : C.Hom x1 x2, IsSimplex2 C f01 g f02 →
      g = C.comp (G.inv f01) f02 := by
    intro g hg
    unfold IsSimplex2 at hg
    rw [hg, ← C.assoc, G.inv_comp, C.id_comp]
  refine ⟨?_, fun g g' hg hg' => (key g hg).trans (key g' hg').symm⟩
  unfold IsSimplex2
  rw [← C.assoc, G.comp_inv, C.id_comp]

/-- In a groupoid every outer horn with face 2 missing (edges `f12`, `f02`)
    has exactly one filler: `comp f02 (inv f12)` completes a 2-simplex, and any
    two edges completing one are equal. -/
theorem groupoid_outer_horn2_face2_unique {C : Cat.{u, v}} (G : Groupoid C)
    {x0 x1 x2 : C.Obj} (f12 : C.Hom x1 x2) (f02 : C.Hom x0 x2) :
    IsSimplex2 C (C.comp f02 (G.inv f12)) f12 f02 ∧
      ∀ g g' : C.Hom x0 x1,
        IsSimplex2 C g f12 f02 → IsSimplex2 C g' f12 f02 → g = g' := by
  have key : ∀ g : C.Hom x0 x1, IsSimplex2 C g f12 f02 →
      g = C.comp f02 (G.inv f12) := by
    intro g hg
    unfold IsSimplex2 at hg
    rw [hg, C.assoc, G.comp_inv, C.comp_id]
  refine ⟨?_, fun g g' hg hg' => (key g hg).trans (key g' hg').symm⟩
  unfold IsSimplex2
  rw [C.assoc, G.inv_comp, C.comp_id]

/-- The one-object category of the group `(Int, +, 0)`. -/
def intAddCat : Cat.{0, 0} :=
  monoidCat Int 0 (fun a b => a + b) Int.zero_add Int.add_zero Int.add_assoc

/-- Negation as inverse data for `intAddCat`; this shows that the groupoid
    hypothesis of the two theorems above is satisfiable. -/
def intAddGroupoid : Groupoid intAddCat where
  inv := fun f => Int.neg f
  comp_inv := fun f => Int.add_right_neg f
  inv_comp := fun f => Int.add_left_neg f

/-! ## 5. Witnessed morphisms -/

/-- The one-object category whose morphisms are the witnessed morphisms of `C`;
    `comp f g` (first `f`, then `g`) is `wm_comp g f`. -/
def witnessedCat {S : Type u} {Wit : Type v} (C : CheckedWitnessSystem S Wit) :
    Cat.{0, max u v} where
  Obj := Unit
  Hom := fun _ _ => WitnessedMorphism C
  id := fun _ => wm_id C
  comp := fun f g => wm_comp g f
  id_comp := fun f => witnessed_morphism_id_right f
  comp_id := fun f => witnessed_morphism_id_left f
  assoc := fun f g h => (witnessed_morphism_assoc h g f).symm

/-- Every composable pair `f`, `g` of witnessed morphisms has exactly one
    filler `h` in the nerve of `witnessedCat C`, and the witness of `h` is the
    monoid product `wComp g.wit f.wit`. -/
theorem witnessed_inner_horn2_unique {S : Type u} {Wit : Type v}
    (C : CheckedWitnessSystem S Wit) (f g : WitnessedMorphism C) :
    ∃ h : WitnessedMorphism C,
      IsSimplex2 (witnessedCat C) (x0 := ()) (x1 := ()) (x2 := ()) f g h ∧
      h.wit = C.monoid.wComp g.wit f.wit ∧
      ∀ k : WitnessedMorphism C,
        IsSimplex2 (witnessedCat C) (x0 := ()) (x1 := ()) (x2 := ()) f g k →
          k = h :=
  ⟨wm_comp g f, rfl, rfl, fun _ hk => hk⟩

/-! ## 6. Edge records -/

/-- For all vertices `x0`, `x1`, `x2` in `Vec4` and all edges `f01`, `f12`,
    `f02`: `IsFiller` holds exactly when `f01` is valid from `x0` to `x1`,
    `f12` is valid from `x1` to `x2`, and `f02 = composeEdge f01 f12`. -/
theorem isFiller_iff_composeEdge (x0 x1 x2 : Vec4) (f01 f12 f02 : Edge) :
    IsFiller x0 x1 x2 f01 f12 f02 ↔
      ValidEdge x0 x1 f01 ∧ ValidEdge x1 x2 f12 ∧
        f02 = composeEdge f01 f12 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1,
      horn_filler_unique h (constructive_horn_filler h.1 h.2.1)⟩
  · rintro ⟨h01, h12, rfl⟩
    exact constructive_horn_filler h01 h12

/-- The edge with zero displacement and zero residual. -/
def idEdge : Edge := ⟨(0, 0), (0, 0)⟩

private theorem v2Add_assoc (a b c : Vec2) :
    v2Add (v2Add a b) c = v2Add a (v2Add b c) := by
  simp only [v2Add, Int.add_assoc]

private theorem v2Add_zero (a : Vec2) : v2Add a (0, 0) = a := by
  simp only [v2Add, Int.add_zero]

private theorem zero_v2Add (a : Vec2) : v2Add (0, 0) a = a := by
  simp only [v2Add, Int.zero_add]

/-- `composeEdge` is associative on all edges; validity is not required. -/
theorem composeEdge_assoc (f g h : Edge) :
    composeEdge (composeEdge f g) h = composeEdge f (composeEdge g h) := by
  simp only [composeEdge, v2Add_assoc]

/-- `idEdge` is a left identity for `composeEdge` on all edges. -/
theorem composeEdge_id_left (f : Edge) : composeEdge idEdge f = f := by
  simp only [composeEdge, idEdge, zero_v2Add]

/-- `idEdge` is a right identity for `composeEdge` on all edges. -/
theorem composeEdge_id_right (f : Edge) : composeEdge f idEdge = f := by
  simp only [composeEdge, idEdge, v2Add_zero]

/-- If `f` is valid from `x0` to `x1` and `g` is valid from `x1` to `x2`,
    then `composeEdge f g` is valid from `x0` to `x2`. -/
theorem validEdge_composeEdge {x0 x1 x2 : Vec4} {f g : Edge}
    (hf : ValidEdge x0 x1 f) (hg : ValidEdge x1 x2 g) :
    ValidEdge x0 x2 (composeEdge f g) := by
  refine ⟨?_, ?_⟩
  · show v2Add (linearEnc x0) (v2Add f.delta g.delta) = linearEnc x2
    rw [← v2Add_assoc, hf.1, hg.1]
  · show v2Add (linearWit x0) (v2Add f.res g.res) = linearWit x2
    rw [← v2Add_assoc, hf.2, hg.2]

/-- The identity edge is valid at every vertex. -/
theorem validEdge_idEdge (x : Vec4) : ValidEdge x x idEdge :=
  ⟨v2Add_zero (linearEnc x), v2Add_zero (linearWit x)⟩

/-- The category with objects `Vec4` and, as morphisms from `x` to `y`, the
    edges valid from `x` to `y`. -/
def edgeCat : Cat.{0, 0} where
  Obj := Vec4
  Hom := fun x y => { f : Edge // ValidEdge x y f }
  id := fun x => ⟨idEdge, validEdge_idEdge x⟩
  comp := fun f g => ⟨composeEdge f.val g.val,
    validEdge_composeEdge f.property g.property⟩
  id_comp := fun f => Subtype.ext (composeEdge_id_left f.val)
  comp_id := fun f => Subtype.ext (composeEdge_id_right f.val)
  assoc := fun f g h => Subtype.ext (composeEdge_assoc f.val g.val h.val)

/-- The fillers of `Satori.HornDescent` are exactly the 2-simplices of the
    nerve of `edgeCat`: `IsFiller` holds if and only if all three edges are
    valid and, as morphisms of `edgeCat`, they bound a 2-simplex. -/
theorem isFiller_iff_simplex2 (x0 x1 x2 : Vec4) (f01 f12 f02 : Edge) :
    IsFiller x0 x1 x2 f01 f12 f02 ↔
      ∃ (h01 : ValidEdge x0 x1 f01) (h12 : ValidEdge x1 x2 f12)
        (h02 : ValidEdge x0 x2 f02),
        IsSimplex2 edgeCat (x0 := x0) (x1 := x1) (x2 := x2)
          ⟨f01, h01⟩ ⟨f12, h12⟩ ⟨f02, h02⟩ := by
  rw [isFiller_iff_composeEdge]
  constructor
  · rintro ⟨h01, h12, rfl⟩
    exact ⟨h01, h12, validEdge_composeEdge h01 h12, rfl⟩
  · rintro ⟨h01, h12, _, h⟩
    exact ⟨h01, h12, congrArg Subtype.val h⟩

/-- Between any two objects of `edgeCat` there is exactly one morphism: a valid
    edge is determined by its endpoints. Filler uniqueness for these edge
    records therefore comes from the endpoints alone. -/
theorem edgeCat_hom_unique (x y : Vec4) :
    Nonempty (edgeCat.Hom x y) ∧ ∀ f g : edgeCat.Hom x y, f = g := by
  have key : ∀ a b c : Vec2, v2Add a c = b → c = v2Sub b a := by
    intro a b c h
    subst h
    simp only [v2Add, v2Sub]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  have back : ∀ a b : Vec2, v2Add a (v2Sub b a) = b := by
    intro a b
    simp only [v2Add, v2Sub]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨⟨⟨⟨v2Sub (linearEnc y) (linearEnc x), v2Sub (linearWit y) (linearWit x)⟩,
    back _ _, back _ _⟩⟩, ?_⟩
  rintro ⟨⟨d, r⟩, hd, hr⟩ ⟨⟨d', r'⟩, hd', hr'⟩
  apply Subtype.ext
  show Edge.mk d r = Edge.mk d' r'
  rw [show d = _ from key _ _ _ hd, show r = _ from key _ _ _ hr,
    show d' = _ from key _ _ _ hd', show r' = _ from key _ _ _ hr']

end Satori.Nerve
