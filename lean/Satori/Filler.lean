/-
  Satori.Filler — exact statements about the concrete edge records and the
  three-chart gluing used in `Satori.HornDescent`.

  Edges: between any two vertices in `Vec4` there is exactly one valid edge.
  Consequences for 2-horns (inner and outer), for the geometry-only filler
  predicate, and for filler-existence questions under an extra constraint are
  recorded here.

  Charts: three local sections over `{0,1}`, `{1,2}`, `{2,3,0}` come from a
  global witness exactly when they agree on the three overlaps, and that global
  witness is unique.
-/

import Satori.HornDescent

namespace Satori.Filler

open Satori.WitnessEncoding
open Satori.HornDescent

/-! ## 1. Valid edges -/

/-- The edge whose components are the differences of the encodings and of the
    residuals of the two vertices. -/
private def differenceEdge (x y : Vec4) : Edge :=
  ⟨v2Sub (linearEnc y) (linearEnc x), v2Sub (linearWit y) (linearWit x)⟩

private theorem differenceEdge_valid (x y : Vec4) :
    ValidEdge x y (differenceEdge x y) := by
  constructor
  · simp only [differenceEdge, v2Add, v2Sub, Prod.ext_iff]
    constructor <;> omega
  · simp only [differenceEdge, v2Add, v2Sub, Prod.ext_iff]
    constructor <;> omega

private theorem validEdge_eq {x y : Vec4} {g h : Edge}
    (hg : ValidEdge x y g) (hh : ValidEdge x y h) : g = h := by
  have hd := hg.1.trans hh.1.symm
  have hr := hg.2.trans hh.2.symm
  cases g with
  | mk gd gr =>
    cases h with
    | mk kd kr =>
      simp only [v2Add, Prod.ext_iff] at hd hr
      simp only [Edge.mk.injEq, Prod.ext_iff]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- For all vertices `x y : Vec4` there is a valid edge from `x` to `y`, and any
    two valid edges from `x` to `y` are equal. Hence vertices and valid edges
    form the indiscrete groupoid on `Vec4`: exactly one arrow between any two
    objects. -/
theorem edge_exists_unique :
    (∀ x y : Vec4, ∃ g : Edge, ValidEdge x y g) ∧
    (∀ (x y : Vec4) (g h : Edge), ValidEdge x y g → ValidEdge x y h → g = h) :=
  ⟨fun x y => ⟨differenceEdge x y, differenceEdge_valid x y⟩,
   fun _ _ _ _ hg hh => validEdge_eq hg hh⟩

/-! ## 2. Horns -/

/-- If `f01` is a valid edge from `x0` to `x1` and `f12` is a valid edge from
    `x1` to `x2`, then `composeEdge f01 f12` is a valid edge from `x0` to `x2`,
    and every valid edge from `x0` to `x2` equals it. -/
theorem compose_valid {x0 x1 x2 : Vec4} {f01 f12 : Edge}
    (h01 : ValidEdge x0 x1 f01) (h12 : ValidEdge x1 x2 f12) :
    ValidEdge x0 x2 (composeEdge f01 f12) ∧
    ∀ g : Edge, ValidEdge x0 x2 g → g = composeEdge f01 f12 := by
  have hc : ValidEdge x0 x2 (composeEdge f01 f12) := by
    have he01 := h01.1
    have hw01 := h01.2
    have he12 := h12.1
    have hw12 := h12.2
    simp only [v2Add, Prod.ext_iff] at he01 hw01 he12 hw12
    constructor
    · simp only [composeEdge, v2Add, Prod.ext_iff]
      exact ⟨by omega, by omega⟩
    · simp only [composeEdge, v2Add, Prod.ext_iff]
      exact ⟨by omega, by omega⟩
  exact ⟨hc, fun _ hg => validEdge_eq hg hc⟩

/-- Outer horn at vertex `x0`. Given valid edges `f01` from `x0` to `x1` and
    `f02` from `x0` to `x2`, there is a valid edge `f12` from `x1` to `x2` with
    `f02 = composeEdge f01 f12`, and every valid edge from `x1` to `x2` equals
    `f12`.

    In this example every 2-horn, inner or outer, fills uniquely, so the example
    cannot distinguish inner horns from outer horns. -/
theorem outer_horn_source_fills_uniquely {x0 x1 x2 : Vec4} {f01 f02 : Edge}
    (h01 : ValidEdge x0 x1 f01) (h02 : ValidEdge x0 x2 f02) :
    ∃ f12 : Edge, ValidEdge x1 x2 f12 ∧ f02 = composeEdge f01 f12 ∧
      ∀ g : Edge, ValidEdge x1 x2 g → g = f12 :=
  ⟨differenceEdge x1 x2, differenceEdge_valid x1 x2,
   (compose_valid h01 (differenceEdge_valid x1 x2)).2 f02 h02,
   fun _ hg => validEdge_eq hg (differenceEdge_valid x1 x2)⟩

/-- Outer horn at vertex `x2`. Given valid edges `f12` from `x1` to `x2` and
    `f02` from `x0` to `x2`, there is a valid edge `f01` from `x0` to `x1` with
    `f02 = composeEdge f01 f12`, and every valid edge from `x0` to `x1` equals
    `f01`.

    In this example every 2-horn, inner or outer, fills uniquely, so the example
    cannot distinguish inner horns from outer horns. -/
theorem outer_horn_target_fills_uniquely {x0 x1 x2 : Vec4} {f12 f02 : Edge}
    (h12 : ValidEdge x1 x2 f12) (h02 : ValidEdge x0 x2 f02) :
    ∃ f01 : Edge, ValidEdge x0 x1 f01 ∧ f02 = composeEdge f01 f12 ∧
      ∀ g : Edge, ValidEdge x0 x1 g → g = f01 :=
  ⟨differenceEdge x0 x1, differenceEdge_valid x0 x1,
   (compose_valid (differenceEdge_valid x0 x1) h12).2 f02 h02,
   fun _ hg => validEdge_eq hg (differenceEdge_valid x0 x1)⟩

/-! ## 3. The geometry-only filler predicate -/

/-- For every valid horn (`f01` valid from `x0` to `x1`, `f12` valid from `x1`
    to `x2`) there are two distinct edges `a` and `b` that both satisfy
    `IsProjectedFiller x0 x1 x2 f01 f12`, where `a` is a valid edge from `x0` to
    `x2` and `b` is not. So the projected predicate never determines its filler
    on a valid horn: it does not constrain the residual component. -/
theorem projected_never_unique {x0 x1 x2 : Vec4} {f01 f12 : Edge}
    (h01 : ValidEdge x0 x1 f01) (h12 : ValidEdge x1 x2 f12) :
    ∃ a b : Edge,
      IsProjectedFiller x0 x1 x2 f01 f12 a ∧
      IsProjectedFiller x0 x1 x2 f01 f12 b ∧
      a ≠ b ∧ ValidEdge x0 x2 a ∧ ¬ ValidEdge x0 x2 b := by
  have hc := (compose_valid h01 h12).1
  let b : Edge :=
    ⟨(composeEdge f01 f12).delta,
     v2Add (composeEdge f01 f12).res (1, 0)⟩
  have hne : composeEdge f01 f12 ≠ b := by
    intro h
    have hr : (composeEdge f01 f12).res.1 = (composeEdge f01 f12).res.1 + 1 :=
      congrArg (fun e : Edge => e.res.1) h
    omega
  exact ⟨composeEdge f01 f12, b, ⟨h01, h12, rfl⟩, ⟨h01, h12, rfl⟩, hne, hc,
    fun hb => hne (validEdge_eq hc hb)⟩

/-! ## 4. Fillers under an extra constraint -/

/-- For a valid horn and any predicate `P` on edges, there is no `f` with both
    `IsFiller x0 x1 x2 f01 f12 f` and `P f` if and only if `P` fails at
    `composeEdge f01 f12`. -/
theorem obstruction_criterion {x0 x1 x2 : Vec4} {f01 f12 : Edge}
    (h01 : ValidEdge x0 x1 f01) (h12 : ValidEdge x1 x2 f12)
    (P : Edge → Prop) :
    (¬ ∃ f : Edge, IsFiller x0 x1 x2 f01 f12 f ∧ P f) ↔
      ¬ P (composeEdge f01 f12) := by
  have hc := constructive_horn_filler h01 h12
  constructor
  · intro hno hP
    exact hno ⟨composeEdge f01 f12, hc, hP⟩
  · intro hnP ⟨f, hf, hP⟩
    have hEq : f = composeEdge f01 f12 := horn_filler_unique hf hc
    exact hnP (hEq ▸ hP)

/-! ## 5. Three-chart gluing -/

/-- Local sections `s1`, `s2`, `s3` are the restrictions of some global witness
    if and only if they agree on the three overlaps
    (`CocycleCompatible s1 s2 s3`). -/
theorem three_chart_iff (s1 : SecU1) (s2 : SecU2) (s3 : SecU3) :
    (∃ G : Global4, resU1 G = s1 ∧ resU2 G = s2 ∧ resU3 G = s3) ↔
      CocycleCompatible s1 s2 s3 := by
  constructor
  · intro ⟨G, h1, h2, h3⟩
    subst h1 h2 h3
    exact ⟨rfl, rfl, rfl⟩
  · intro hC
    exact ⟨canonicalGlue s1 s2 s3, sheaf_gluing_existence hC⟩

/-- Two global witnesses that both restrict to `s1`, `s2`, `s3` are equal. No
    compatibility hypothesis is needed. -/
theorem three_chart_unique {s1 : SecU1} {s2 : SecU2} {s3 : SecU3}
    {G H : Global4}
    (hG : resU1 G = s1 ∧ resU2 G = s2 ∧ resU3 G = s3)
    (hH : resU1 H = s1 ∧ resU2 H = s2 ∧ resU3 H = s3) : G = H :=
  sheaf_locality (hG.1.trans hH.1.symm) (hG.2.1.trans hH.2.1.symm)
    (hG.2.2.trans hH.2.2.symm)

/-- If `s1` and `s2` assign different values to the shared slot `1`, then no
    global witness restricts to `s1`, `s2` and `s3`. -/
theorem three_chart_overlap_obstruction {s1 : SecU1} {s2 : SecU2} {s3 : SecU3}
    (hne : s1.u1_1 ≠ s2.u2_1) :
    ¬ ∃ G : Global4, resU1 G = s1 ∧ resU2 G = s2 ∧ resU3 G = s3 :=
  fun h => hne ((three_chart_iff s1 s2 s3).mp h).1

end Satori.Filler
