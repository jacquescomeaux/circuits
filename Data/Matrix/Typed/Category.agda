{-# OPTIONS --without-K --safe #-}

open import Categories.Category using (Category)
open import Level using (Level)

module Data.Matrix.Typed.Category {o ℓ e : Level} (𝒞 : Category o ℓ e) where

module 𝒞 = Category 𝒞

import Data.Matrix.Core as Core
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open import Data.Matrix.Raw as Raw using (Matrix; _ᵀ; _∷ₕ_; _∷ᵥ_; []ᵥ; _≑_; _∥_; []ᵥ-!; []ᵥ-∥; ∷ₕ-∥; ∷ᵥⁿ)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; replicate; zipWith)
open import Data.Vec.Properties using (zipWith-replicate)
open import Data.Vector.Typed.Category 𝒞 using (⟨id⟩; _⊚_; ⊚-cong; ⊚-identityˡ; ⊚-identityʳ)
open import Data.Vector.Properties using (zipWith-cong′)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; module ≡-Reasoning)

open 𝒞
open Vec
open ℕ

private
  variable
    A B C : ℕ
    W X Y Z : Obj

module _ {X Y : Obj} where

  open Core (hom-setoid {X} {Y}) public using (_≋_)

opaque

  𝟎 : Matrix (X ⇒ X) A B
  𝟎 {B = B} = ∷ᵥⁿ (replicate B ⟨id⟩)

  opaque

    unfolding []ᵥ

    𝟎ᵀ : 𝟎 ᵀ ≡ 𝟎 {X} {A} {B}
    𝟎ᵀ {A = zero} = ≡.refl
    𝟎ᵀ {A = suc A} = let open ≡-Reasoning in begin
        ⟨id⟩ ∷ₕ (𝟎 ᵀ) ≡⟨ ≡.cong (⟨id⟩ ∷ₕ_) 𝟎ᵀ ⟩
        ⟨id⟩ ∷ₕ 𝟎     ≡⟨ zipWith-replicate _∷_ id ⟨id⟩ ⟩
        𝟎             ∎

  opaque

    unfolding _≑_

    𝟎≑𝟎 : 𝟎 {X} {A} {B} ≑ 𝟎 {X} {A} {C} ≡ 𝟎
    𝟎≑𝟎 {B = zero} = ≡.refl
    𝟎≑𝟎 {B = suc B} = ≡.cong (⟨id⟩ ∷_) (𝟎≑𝟎 {B = B})

  opaque

    unfolding _∷ₕ_

    ⟨id⟩∷ₕ𝟎 : ⟨id⟩ ∷ₕ 𝟎 {X} {A} {B} ≡ 𝟎
    ⟨id⟩∷ₕ𝟎 {A = A} {zero} = ≡.refl
    ⟨id⟩∷ₕ𝟎 {A = A} {suc B} = ≡.cong (⟨id⟩ ∷_) ⟨id⟩∷ₕ𝟎

    opaque

      unfolding _∷ᵥ_

      ⟨id⟩∷ᵥ𝟎 : ⟨id⟩ ∷ᵥ 𝟎 {X} {A} {B} ≡ 𝟎
      ⟨id⟩∷ᵥ𝟎 = ≡.refl

𝟎∥𝟎 : 𝟎 {X} {A} {C} ∥ 𝟎 {X} {B} {C} ≡ 𝟎
𝟎∥𝟎 {X} {zero} {C} rewrite []ᵥ-! (𝟎 {X} {0} {C}) = []ᵥ-∥ 𝟎
𝟎∥𝟎 {X} {suc A} {C} {B} = begin
    𝟎 ∥ 𝟎                   ≡⟨ ≡.cong (_∥ 𝟎) (⟨id⟩∷ₕ𝟎 {X} {A} {C}) ⟨
    (⟨id⟩ ∷ₕ 𝟎 {X} {A}) ∥ 𝟎 ≡⟨ ∷ₕ-∥ ⟨id⟩ 𝟎 𝟎 ⟨
    ⟨id⟩ ∷ₕ 𝟎 {X} {A} ∥ 𝟎   ≡⟨ ≡.cong (⟨id⟩ ∷ₕ_) 𝟎∥𝟎 ⟩
    ⟨id⟩ ∷ₕ 𝟎               ≡⟨ ⟨id⟩∷ₕ𝟎 ⟩
    𝟎                       ∎
  where
    open ≡-Reasoning

opaque

  unfolding _≋_

  _[+]_ : Matrix (Y ⇒ Z) A B → Matrix (X ⇒ Y) A B → Matrix (X ⇒ Z) A B
  _[+]_ = zipWith _⊚_

  [+]-cong : {M M′ : Matrix (Y ⇒ Z) A B} {N N′ : Matrix (X ⇒ Y) A B} → M ≋ M′ → N ≋ N′ → M [+] N ≋ M′ [+] N′
  [+]-cong = zipWith-cong′ ⊚-cong

  opaque

    unfolding 𝟎

    [+]-𝟎ˡ : (M : Matrix (X ⇒ Y) A B) → 𝟎 [+] M ≋ M
    [+]-𝟎ˡ [] = PW.[]
    [+]-𝟎ˡ (M₀ ∷ M) = ⊚-identityˡ M₀ PW.∷ [+]-𝟎ˡ M

    [+]-𝟎ʳ : (M : Matrix (X ⇒ Y) A B) → M [+] 𝟎 ≋ M
    [+]-𝟎ʳ [] = PW.[]
    [+]-𝟎ʳ (M₀ ∷ M) = ⊚-identityʳ M₀ PW.∷ [+]-𝟎ʳ M
