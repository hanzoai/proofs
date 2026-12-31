{-# OPTIONS --cubical --safe #-}

-- ============================================================================
-- Zen 8 / Satori — Minimal Self-Contained Cubical Agda Prelude
-- ============================================================================
-- Checker status: cubical-agda-ci-pending (requires Agda >= 2.6.4 --cubical)
-- Uses only Agda Cubical built-ins so the Satori formalization checks in CI
-- without external library version drift.
-- ============================================================================

module foundations.cubical.Prelude where

open import Agda.Primitive public
open import Agda.Primitive.Cubical public
  renaming
    ( primIMin       to _∧_
    ; primIMax       to _∨_
    ; primINeg       to ~_
    ; primHComp      to hcomp
    ; primTransp     to transp
    ; isOneEmpty     to empty
    )
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Cubical.Sub public
open import Agda.Builtin.Sigma public
open import Agda.Builtin.Nat public

infix 4 _≡_
infixl 30 _∙_
infixr 2 _×_
infix 3 ¬_

_≡_ : ∀ {ℓ} {A : Set ℓ} → A → A → Set ℓ
_≡_ {A = A} = PathP (λ _ → A)

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym p = λ i → p (~ i)

cong : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y : A}
     → x ≡ y → f x ≡ f y
cong f p = λ i → f (p i)

funExt : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → Set ℓ'} {f g : (x : A) → B x}
       → ((x : A) → f x ≡ g x) → f ≡ g
funExt h = λ i x → h x i

-- Cubical path composition via homogeneous Kan composition (hcomp)
_∙_ : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q = λ i → hcomp (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (p i)

-- Transport along a path of types
subst : ∀ {ℓ ℓ'} {A : Set ℓ} (P : A → Set ℓ') {x y : A}
      → x ≡ y → P x → P y
subst P p px = transp (λ i → P (p i)) i0 px

-- Empty type and constructive negation (basis of formal Obstructions, Spec §8)
data ⊥ : Set where

⊥-elim : ∀ {ℓ} {A : Set ℓ} → ⊥ → A
⊥-elim ()

¬_ : ∀ {ℓ} → Set ℓ → Set ℓ
¬ A = A → ⊥

-- Product type
_×_ : ∀ {ℓ ℓ'} → Set ℓ → Set ℓ' → Set (ℓ ⊔ ℓ')
A × B = Σ A (λ _ → B)

-- Homotopy fiber of a map f : A → B over b : B
Fiber : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} (f : A → B) (b : B) → Set (ℓ ⊔ ℓ')
Fiber {A = A} f b = Σ A (λ a → f a ≡ b)

-- Contractibility (existence + uniqueness up to cubical path)
isContr : ∀ {ℓ} → Set ℓ → Set ℓ
isContr A = Σ A (λ center → (x : A) → center ≡ x)

-- Non-zero / zero Peano discrimination for concrete obstruction witnesses
data Unit : Set where
  tt : Unit

isZero : Nat → Set
isZero zero    = Unit
isZero (suc _) = ⊥

zero≠suc : ∀ {n : Nat} → ¬ (zero ≡ suc n)
zero≠suc p = subst isZero p tt
