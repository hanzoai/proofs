{-# OPTIONS --cubical --safe #-}

-- ============================================================================
-- Zen 8 / Satori — Canonical Horn Problem: semantic-reconstruction-001
-- ============================================================================
-- Formalizes Spec §6 (Horn-Filling Problem), §8 (Obstructions as first-class
-- negated filler types), and §14 (Collective Horn Registry task specification)
-- using genuine Cubical Agda `PathP` squares and `hcomp` fillers.
--
-- Checker status: cubical-agda-ci-pending (requires Agda >= 2.6.4 --cubical)
-- Registry entry: registry/horns/semantic-reconstruction-001.yaml
-- Cross-checked in:
--   - lean/Satori/HornDescent.lean (Lean 4.14.0 verified)
--   - satori/horns/fillers/finite_horn_filler_and_obstruction.smt2 (Z3 5.5.0 verified)
-- ============================================================================

module horns.definitions.SemanticReconstruction001 where

open import foundations.cubical.Prelude
open import witnesses.reconstruction.WitnessEncoding

-- ----------------------------------------------------------------------------
-- 1. Dimension-2 Horn Boundary (Lambda^2_1 -> A) with Semantic Constraint
-- ----------------------------------------------------------------------------
-- Vertices v0, v1, v2 : A; present 1-faces p01 : v0 ≡ v1 (d2) and
-- p12 : v1 ≡ v2 (d0); missing 1-face d1 : v0 ≡ v2 subject to semantic
-- fidelity predicate `constraint`.
record Horn2 {ℓ ℓP : Level} (A : Set ℓ) : Set (ℓ ⊔ lsuc ℓP) where
  field
    v0         : A
    v1         : A
    v2         : A
    face01     : v0 ≡ v1
    face12     : v1 ≡ v2
    constraint : (v0 ≡ v2) → Set ℓP

-- Constructive 2-simplex filler (h_bar : Delta^2 -> A) extending `h`:
--   - missingFace : v0 ≡ v2
--   - coherence   : 2-cube square PathP (λ i → v0 ≡ face12 i) face01 missingFace
--                   witnessing boundary agreement on all edges of the square
--   - fidelity    : proof that missingFace satisfies h.constraint
record Filler2 {ℓ ℓP : Level} {A : Set ℓ} (h : Horn2 {ℓP = ℓP} A) : Set (ℓ ⊔ ℓP) where
  open Horn2 h
  field
    missingFace : v0 ≡ v2
    coherence   : PathP (λ i → v0 ≡ face12 i) face01 missingFace
    fidelity    : constraint missingFace

-- First-class Mathematical Obstruction (Spec §8): constructive refutation
-- proving no coherent filler satisfying the semantic constraint can exist.
Obstruction2 : ∀ {ℓ ℓP : Level} {A : Set ℓ} → Horn2 {ℓP = ℓP} A → Set (ℓ ⊔ ℓP)
Obstruction2 h = ¬ Filler2 h

-- ----------------------------------------------------------------------------
-- 2. Constructive Kan Filler via Cubical `hcomp`
-- ----------------------------------------------------------------------------
-- Given any Horn2 whose constraint holds on `face01 ∙ face12`, cubical Kan
-- composition constructs the explicit 2-cube filler square `coherence`.
canonical-filler2 :
  ∀ {ℓ ℓP : Level} {A : Set ℓ} (h : Horn2 {ℓP = ℓP} A)
  → Horn2.constraint h (Horn2.face01 h ∙ Horn2.face12 h)
  → Filler2 h
canonical-filler2 h fid = record
  { missingFace = p ∙ q
  ; coherence   = λ j i →
      hcomp (λ k → λ { (i = i0) → x0
                     ; (i = i1) → q (j ∧ k)
                     ; (j = i0) → p i
                     })
            (p i)
  ; fidelity    = fid
  }
  where
    open Horn2 h renaming (v0 to x0 ; face01 to p ; face12 to q)

-- Obstruction theorem: any horn whose semantic constraint is uninhabited on
-- every candidate path v0 ≡ v2 admits a formal Obstruction2 certificate.
incompatible-constraint-obstruction2 :
  ∀ {ℓ ℓP : Level} {A : Set ℓ} (h : Horn2 {ℓP = ℓP} A)
  → ((p : Horn2.v0 h ≡ Horn2.v2 h) → ¬ Horn2.constraint h p)
  → Obstruction2 h
incompatible-constraint-obstruction2 h refute fl =
  refute (Filler2.missingFace fl) (Filler2.fidelity fl)

-- ----------------------------------------------------------------------------
-- 3. Dimension-3 Horn Boundary (Open 3-Cube / Lambda^3_k Boundary)
-- ----------------------------------------------------------------------------
-- Formalizes higher-order coherence for `semantic-reconstruction-001` (dim = 3):
-- given a compatible boundary of 2-squares (bottom, left, right, front, back),
-- a 3-filler supplies the top 2-square (missing_face = 1) plus a 3-cube cell.
Square : ∀ {ℓ} {A : Set ℓ} {a00 a01 a10 a11 : A}
       → (a00 ≡ a01) → (a10 ≡ a11) → (a00 ≡ a10) → (a01 ≡ a11) → Set ℓ
Square top bot left right = PathP (λ i → left i ≡ right i) top bot

record Horn3 {ℓ : Level} (A : Set ℓ) : Set ℓ where
  field
    a000 a001 a010 a011 : A
    a100 a101 a110 a111 : A
    e00 : a000 ≡ a001
    e01 : a010 ≡ a011
    e10 : a100 ≡ a101
    e11 : a110 ≡ a111
    f00 : a000 ≡ a010
    f01 : a001 ≡ a011
    f10 : a100 ≡ a110
    f11 : a101 ≡ a111
    g00 : a000 ≡ a100
    g01 : a001 ≡ a101
    g10 : a010 ≡ a110
    g11 : a011 ≡ a111
    -- Five present 2-faces of the open 3-cube (missing top face at k = i1)
    faceBottom : Square e00 e01 f00 f01
    faceLeft   : Square f00 f10 g00 g10
    faceRight  : Square f01 f11 g01 g11
    faceFront  : Square e00 e10 g00 g01
    faceBack   : Square e01 e11 g10 g11

record Filler3 {ℓ : Level} {A : Set ℓ} (h : Horn3 A) : Set ℓ where
  open Horn3 h
  field
    missingTop : Square e10 e11 f10 f11
    cube3      : PathP
                   (λ k → PathP (λ j → faceLeft k j ≡ faceRight k j)
                                (faceFront k)
                                (faceBack k))
                   faceBottom
                   missingTop

Obstruction3 : ∀ {ℓ : Level} {A : Set ℓ} → Horn3 A → Set ℓ
Obstruction3 h = ¬ Filler3 h

-- ----------------------------------------------------------------------------
-- 4. Semantic Reconstruction Lifting Problem (Spec §4 + §6)
-- ----------------------------------------------------------------------------
-- Given a WitnessedEncoding (E, W, D) and a 2-horn in the witness-augmented
-- image Σ G W, decoding transports the horn into L while preserving exact
-- vertex reconstruction D(E_tilde(x)) ≡ x.
record SemanticLiftingProblem {ℓL ℓG ℓW ℓP : Level}
       (L : Set ℓL) (G : Set ℓG) (W : G → Set ℓW)
       (enc : WitnessedEncoding L G W)
       : Set (ℓL ⊔ ℓG ⊔ ℓW ⊔ lsuc ℓP) where
  open WitnessedEncoding enc
  field
    x0 x1 x2   : L
    imgFace01  : encodeAugmented x0 ≡ encodeAugmented x1
    imgFace12  : encodeAugmented x1 ≡ encodeAugmented x2
    constraint : (x0 ≡ x2) → Set ℓP

  inducedHorn : Horn2 {ℓP = ℓP} L
  inducedHorn = record
    { v0         = x0
    ; v1         = x1
    ; v2         = x2
    ; face01     = augmented-injective imgFace01
    ; face12     = augmented-injective imgFace12
    ; constraint = constraint
    }

  -- Whenever the semantic constraint holds on the composed lifted path,
  -- WitnessedEncoding constructively fills the semantic reconstruction horn.
  lift-filler :
    constraint (augmented-injective imgFace01 ∙ augmented-injective imgFace12)
    → Filler2 inducedHorn
  lift-filler = canonical-filler2 inducedHorn
