{-# OPTIONS --without-K --safe #-}

open import Algebra using (Semiring)
open import Level using (Level; 0ℓ; _⊔_)

module Data.Matrix.Semiring.Transform {c ℓ : Level} (R : Semiring c ℓ) where

module R = Semiring R

import Data.Matrix.Typed.CMonCategory.Transform as OT

open import Category.CMonoidEnriched using (CM-Category)
open import Data.Matrix.Core R.setoid using (Matrix; _≋_ ; module ≋)
open import Data.Matrix.Monoid R.+-monoid using (𝟎)
open import Data.Matrix.Raw using (_ᵀ; _∷ₕ_; []ᵥ; []ₕ; mapₕ; mapᵥ; ∷ₕⁿ; ∷ᵥⁿ ; _∥_ ; _≑_)
open import Data.Nat using (ℕ)
open import Data.Unit using (⊤)
open import Data.Vec using (Vec; _++_)
open import Data.Vector.Core R.setoid using (Vector; Vectorₛ; module ≊; _≊_)
open import Data.Vector.Monoid R.+-monoid using (_⊕_) renaming (⟨ε⟩ to ⟨0⟩)
open import Data.Vector.Raw using (⟨⟩)
open import Data.Vector.Semiring R using (_∙_; _⟨_⟩)
open import Relation.Binary.PropositionalEquality using (_≡_)

open R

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
    n m p : ℕ
    A B C D : ℕ

  record Interface : Set (c ⊔ ℓ) where
    field
      _[_] : Matrix n m → Vector n → Vector m
      [_]_ : Vector m → Matrix n m → Vector n
      -[-]-cong : {x y : Vector n} (A : Matrix n m) → x ≊ y → A [ x ] ≊ A [ y ]
      -[-]-cong₁ : {M M′ : Matrix n m} → M ≋ M′ → (V : Vector n) → M [ V ] ≊ M′ [ V ]
      [-]--cong : {x y : Vector m} {A B : Matrix n m} → x ≊ y → A ≋ B → [ x ] A ≊ [ y ] B
      [-]-[]ᵥ : (V : Vector A) → [ V ] []ᵥ ≡ ⟨⟩
      [-]-[]ₕ : (V : Vector 0) → [ V ] []ₕ ≡ ⟨0⟩ {n}
      -[⊕] : (M : Matrix A B) (V W : Vector A) → M [ V ⊕ W ] ≊ (M [ V ]) ⊕ (M [ W ])
      I : Matrix n n
      Iᵀ : I ᵀ ≡ I {n}
      I-∥-≑ : I {A} ∥ 𝟎 ≑ 𝟎 ∥ I {B} ≡ I
      -[-]ᵀ : (A : Matrix m p) (B : Matrix n m) → ∷ᵥⁿ (mapᵥ (A [_]) B) ≡ ∷ₕⁿ (mapₕ ([_] B) A)
      []-∙ : (V : Vector m) (M : Matrix n m) (W : Vector n) → [ V ] M ∙ W ≈ V ∙ M [ W ]
      [-]I : {n : ℕ} (V : Vector n) → [ V ] I ≊ V
      I[-] : {n : ℕ} (V : Vector n) → I [ V ] ≊ V
      map--[-]-I : (M : Matrix n m) → ∷ᵥⁿ (mapₕ (M [_]) I) ≋ M ᵀ
      [-]--∥ : (V : Vector C) (M : Matrix A C) (N : Matrix B C) → [ V ] (M ∥ N) ≡ ([ V ] M) ++ ([ V ] N)
      ≑--[-] : (V : Vector A) (M : Matrix A B) (N : Matrix A C) → (M ≑ N) [ V ] ≡ M [ V ] ++ N [ V ]
      ∙-++ : (W Y : Vector A) (X Z : Vector B) → (W ++ X) ∙ (Y ++ Z) ≈ W ∙ Y + X ∙ Z
      [++]-≑ : (V : Vector B) (W : Vector C) (M : Matrix A B) (N : Matrix A C) → [ V ++ W ] (M ≑ N) ≊ [ V ] M ⊕ [ W ] N
      ∥-[++] : (V : Vector A) (W : Vector B) (M : Matrix A C) (N : Matrix B C) → (M ∥ N) [ V ++ W ] ≊ M [ V ] ⊕ N [ W ]
      [⟨⟩]-[]ₕ : [ ⟨⟩ ] ([]ₕ {n = A}) ≡ ⟨0⟩ {A}
      [-]-𝟎 : (V : Vector A) →  [ V ] (𝟎 {B}) ≊ ⟨0⟩
      𝟎-[-] : (V : Vector A) → (𝟎 {A} {B}) [ V ] ≊ ⟨0⟩
      [⟨0⟩]- : (M : Matrix A B) → [ ⟨0⟩ ] M ≊ ⟨0⟩
      -[⟨0⟩] : (M : Matrix A B) → M [ ⟨0⟩ ] ≊ ⟨0⟩

open Interface record { OT cm-category } public
