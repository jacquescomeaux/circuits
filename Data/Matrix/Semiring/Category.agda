{-# OPTIONS --without-K --safe #-}

open import Algebra using (Semiring)
open import Level using (Level; 0ℓ; _⊔_)

module Data.Matrix.Semiring.Category {c ℓ : Level} (R : Semiring c ℓ) where

module R = Semiring R

import Data.Matrix.Typed.CMonCategory as CM

open import Categories.Category using (Category)
open import Categories.Category.Helper using (categoryHelper)
open import Category.CMonoidEnriched using (CM-Category)
open import Data.Matrix.Core R.setoid using (Matrix; _≋_; ≋-isEquiv)
open import Data.Matrix.Monoid R.+-monoid using (𝟎; _[+]_)
open import Data.Matrix.Raw using (_∥_; _≑_)
open import Data.Matrix.Semiring.Transform R using ([_]_; _[_]; I)
open import Data.Nat using (ℕ)
open import Data.Unit using (⊤)
open import Data.Vec using (Vec)
open import Data.Vector.Core R.setoid using (Vector; _≊_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open R
open Vec
open ℕ

private

  cm-category : CM-Category 0ℓ c ℓ
  cm-category = record
      { Obj = ⊤
      ; Hom = λ _ _ → +-commutativeMonoid
      ; id = 1#
      ; _∘_ = _*_
      ; assoc = *-assoc _ _ _
      ; sym-assoc = sym (*-assoc _ _ _)
      ; identityˡ = *-identityˡ _
      ; identityʳ = *-identityʳ _
      ; identity² = *-identityˡ _
      ; ∘-resp-≈ = *-cong
      ; +-resp-∘ = λ {f = f} {g h k} → trans (*-congˡ (distribʳ h f g)) (distribˡ k (f * h) (g * h))
      ; 0-resp-∘ = λ {A} {B} {C} {D} {h = h} {k} → trans (*-congˡ (zeroˡ h)) (zeroʳ k)
      }

  variable
    n m p q r : ℕ
    A B C D E : ℕ

  record Interface : Set (c ⊔ ℓ) where
    infixr 9 _·_ _·′_
    field
      _·_ : Matrix m p → Matrix n m → Matrix n p
      _·′_ : Matrix m p → Matrix n m → Matrix n p
      ·-·′ : (M : Matrix m p) (N : Matrix n m) → M · N ≡ M ·′ N
      ·-[] : (M : Matrix n m) (N : Matrix m p) (V : Vector n) → (N · M) [ V ] ≊ N [ M [ V ] ]
      []-· : (V : Vector p) (M : Matrix n m) (N : Matrix m p) → [ V ] (N · M) ≊ [ [ V ] N ] M
      ·-∥ : (M : Matrix p q) (N : Matrix m p) (P : Matrix n p) → M · (N ∥ P) ≡ M · N ∥ M · P
      ≑-· : (M : Matrix n p) (N : Matrix n q) (P : Matrix m n) → (M ≑ N) · P ≡ (M · P) ≑ (N · P)
      ∥-·-≑ : (W : Matrix n p) (X : Matrix m p) (Y : Matrix q n) (Z : Matrix q m) → (W ∥ X) · (Y ≑ Z) ≋ (W · Y) [+] (X · Z)
      ≑-·-∥ : (W : Matrix n m) (X : Matrix n p) (Y : Matrix q n) (Z : Matrix r n) → (W ≑ X) · (Y ∥ Z) ≡ (W · Y) ∥ (W · Z) ≑ (X · Y) ∥ (X · Z)
      ·-resp-≋ : {X X′ : Matrix n p} {Y Y′ : Matrix m n} → X ≋ X′ → Y ≋ Y′ → X · Y ≋ X′ · Y′
      ·-assoc : {f : Matrix n m} {g : Matrix m p} {h : Matrix p q} → (h · g) · f ≋ h · g · f
      ·-Iˡ : {f : Matrix n m} → I · f ≋ f
      ·-Iʳ : {f : Matrix n m} → f · I ≋ f
      ·-𝟎ʳ : (M : Matrix n m) → M · 𝟎 {p} ≋ 𝟎
      ·-𝟎ˡ : (M : Matrix n m) → 𝟎 {m} {p} · M ≋ 𝟎
      ·-[+]ˡ : (W : Matrix m p) (Y Z : Matrix n m) → W · (Y [+] Z) ≋ (W · Y) [+] (W · Z)
      ·-[+]ʳ : (W : Matrix n m) (Y Z : Matrix m p) → (Y [+] Z) · W ≋ (Y · W) [+] (Z · W)

open Interface record { CM cm-category } public

-- The category of matrices over a rig
Mat : Category 0ℓ c (c ⊔ ℓ)
Mat = categoryHelper record
    { Obj = ℕ
    ; _⇒_ = Matrix
    ; _≈_ = _≋_
    ; id = I
    ; _∘_ = _·_
    ; assoc = λ {A B C D f g h} → ·-assoc {f = f} {g} {h}
    ; identityˡ = ·-Iˡ
    ; identityʳ = ·-Iʳ
    ; equiv = ≋-isEquiv
    ; ∘-resp-≈ = ·-resp-≋
    }
