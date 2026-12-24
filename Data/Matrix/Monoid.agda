{-# OPTIONS --without-K --safe #-}

open import Algebra using (Monoid)
open import Level using (Level; _⊔_; 0ℓ)

module Data.Matrix.Monoid {c ℓ : Level} (M : Monoid c ℓ) where

module M = Monoid M

import Data.Matrix.Typed.Category as OC renaming (⟨id⟩∷ₕ𝟎 to ⟨ε⟩∷ₕ𝟎; ⟨id⟩∷ᵥ𝟎 to ⟨ε⟩∷ᵥ𝟎)

open import Categories.Category.Construction.MonoidAsCategory using (MonoidAsCategory)
open import Data.Matrix.Core M.setoid using (Matrix; _≋_)
open import Data.Matrix.Raw as Raw using (_ᵀ; _∷ₕ_; _∷ᵥ_; _≑_; _∥_)
open import Data.Nat using (ℕ)
open import Data.Vector.Monoid M using (⟨ε⟩)
open import Relation.Binary.PropositionalEquality using (_≡_)

open M

private

  variable
    A B C : ℕ

  record Interface : Set (c ⊔ ℓ) where
    field
      𝟎 : Matrix A B
      𝟎ᵀ : 𝟎 ᵀ ≡ 𝟎 {A} {B}
      𝟎≑𝟎 : 𝟎 {A} {B} ≑ 𝟎 {A} {C} ≡ 𝟎
      ⟨ε⟩∷ₕ𝟎 : ⟨ε⟩ ∷ₕ 𝟎 {A} {B} ≡ 𝟎
      ⟨ε⟩∷ᵥ𝟎 : ⟨ε⟩ ∷ᵥ 𝟎 {A} {B} ≡ 𝟎
      𝟎∥𝟎 : 𝟎 {A} {C} ∥ 𝟎 {B} {C} ≡ 𝟎
      _[+]_ : Matrix A B → Matrix A B → Matrix A B
      [+]-cong : {M M′ N N′ : Matrix A B} → M ≋ M′ → N ≋ N′ → M [+] N ≋ M′ [+] N′
      [+]-𝟎ˡ : (M : Matrix A B) → 𝟎 [+] M ≋ M
      [+]-𝟎ʳ : (M : Matrix A B) → M [+] 𝟎 ≋ M

open Interface record { OC (MonoidAsCategory 0ℓ M) } public
