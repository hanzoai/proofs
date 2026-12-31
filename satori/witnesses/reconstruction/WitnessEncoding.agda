{-# OPTIONS --cubical --safe #-}

-- ============================================================================
-- Zen 8 / Satori — Witness-Augmented Semantic Encoding in Cubical Agda
-- ============================================================================
-- Formalizes Spec §2 (Lexicon) and §4 (Witness-Augmented Encoding):
--   E_tilde(x) = (E(x), W(x)),   D(E_tilde(x)) ≡ x   (cubical path equality)
-- and Spec §8 (Non-Injectivity Obstruction when residual witness W is dropped).
--
-- Checker status: cubical-agda-ci-pending (requires Agda >= 2.6.4 --cubical)
-- Cross-checked in:
--   - lean/Satori/WitnessEncoding.lean (Lean 4.14.0 verified)
--   - satori/witnesses/reconstruction/witness_retraction.smt2 (Z3 5.5.0 verified)
-- ============================================================================

module witnesses.reconstruction.WitnessEncoding where

open import foundations.cubical.Prelude

-- Semantic Lexicon object in category L (Spec §2)
record Lexicon (ℓ : Level) : Set (lsuc ℓ) where
  field
    Concept   : Set ℓ
    compose   : Concept → Concept → Concept
    unit      : Concept
    unit-left : (x : Concept) → compose unit x ≡ x

-- Target Geometric Substrate in G_k (Spec §3)
record GeometricSpace (ℓ : Level) : Set (lsuc ℓ) where
  field
    Point : Set ℓ
    zeroP : Point

-- Dependent Fibered Witness-Augmented Encoding (Spec §4):
--   E : L → G
--   W : G → Set ℓw      (off-shell residual fiber over encoded image)
--   w : (x : L) → W (E x)
--   D : (g : G) → W g → L
--   retraction : (x : L) → D (E x) (w x) ≡ x
record WitnessedEncoding {ℓL ℓG ℓW : Level}
       (L : Set ℓL) (G : Set ℓG) (W : G → Set ℓW)
       : Set (ℓL ⊔ ℓG ⊔ ℓW) where
  field
    encode     : L → G
    witness    : (x : L) → W (encode x)
    decode     : (g : G) → W g → L
    retraction : (x : L) → decode (encode x) (witness x) ≡ x

  -- Paired augmented map E_tilde : L → Σ G W
  encodeAugmented : L → Σ G W
  encodeAugmented x = encode x , witness x

  -- Uncurried decoder D_tilde : Σ G W → L
  decodeAugmented : Σ G W → L
  decodeAugmented (g , w) = decode g w

  -- Theorem: Exact cubical path retraction D_tilde (E_tilde x) ≡ x
  augmented-retraction : (x : L) → decodeAugmented (encodeAugmented x) ≡ x
  augmented-retraction = retraction

  -- Theorem: Witness-augmented encoding is injective (path-level)
  augmented-injective : ∀ {x y : L}
                      → encodeAugmented x ≡ encodeAugmented y
                      → x ≡ y
  augmented-injective {x} {y} p =
    sym (retraction x) ∙ cong decodeAugmented p ∙ retraction y

-- Retraction type for a bare (witness-free) lossy encoder E : L → G
Retraction : ∀ {ℓL ℓG : Level} {L : Set ℓL} {G : Set ℓG} (E : L → G) → Set (ℓL ⊔ ℓG)
Retraction {L = L} {G = G} E = Σ (G → L) (λ D0 → (x : L) → D0 (E x) ≡ x)

-- Obstruction Theorem (Spec §8): Any collision E x ≡ E y with ¬ (x ≡ y)
-- constructively refutes the existence of a witness-free retraction.
collision-refutes-retraction :
  ∀ {ℓL ℓG : Level} {L : Set ℓL} {G : Set ℓG} (E : L → G)
  → (x y : L) → E x ≡ E y → ¬ (x ≡ y) → ¬ Retraction E
collision-refutes-retraction E x y eq neq (D0 , ret) =
  neq (sym (ret x) ∙ cong D0 eq ∙ ret y)

-- Concrete finite semantic space (Nat × Nat) with lossy projection fst
-- and exact off-shell residual witness snd:
lossyProj : (Nat × Nat) → Nat
lossyProj (a , _) = a

exactResidualEncoding : WitnessedEncoding (Nat × Nat) Nat (λ _ → Nat)
exactResidualEncoding = record
  { encode     = lossyProj
  ; witness    = λ (_ , b) → b
  ; decode     = λ a b → (a , b)
  ; retraction = λ _ → refl
  }

-- Concrete obstruction proof: lossyProj admits no witness-free retraction
lossyProj-obstruction : ¬ Retraction lossyProj
lossyProj-obstruction =
  collision-refutes-retraction
    lossyProj
    (0 , 0)
    (0 , 1)
    refl
    (λ p → zero≠suc (cong snd p))
