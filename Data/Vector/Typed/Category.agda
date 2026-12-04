{-# OPTIONS --without-K --safe #-}

open import Categories.Category using (Category)
open import Level using (Level; _⊔_)

module Data.Vector.Typed.Category {o ℓ e : Level} (𝒞 : Category o ℓ e) where

module 𝒞 = Category 𝒞

import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Data.Vector.Core as Core
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open import Categories.Category.Helper using (categoryHelper)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; foldr′; zipWith; replicate; _++_)
open import Data.Vector.Properties using (replicate-++)
open import Relation.Binary.PropositionalEquality using (_≡_)

open 𝒞
open Vec

private
  variable
    n m p : ℕ
    A B C D : Obj

open module Core⇒ {A B : Obj} = Core (hom-setoid {A} {B}) using (_≊_; Vector; ≊-isEquiv)

-- Pointwise composition of two vectors
_⊚_ : Vec (B ⇒ C) n → Vec (A ⇒ B) n → Vec (A ⇒ C) n
_⊚_ = zipWith 𝒞._∘_

-- Pointwise composition respects pointwise equality
⊚-cong : {V₁ V₂ : Vec (B ⇒ C) n} {W₁ W₂ : Vec (A ⇒ B) n} → V₁ ≊ V₂ → W₁ ≊ W₂ → V₁ ⊚ W₁ ≊ V₂ ⊚ W₂
⊚-cong PW.[] PW.[] = PW.[]
⊚-cong (≈v PW.∷ ≊V) (≈w PW.∷ ≊W) = ∘-resp-≈ ≈v ≈w PW.∷ ⊚-cong ≊V ≊W

⊚-assoc
    : (x : Vec (C ⇒ D) n)
      (y : Vec (B ⇒ C) n)
      (z : Vec (A ⇒ B) n)
    → (x ⊚ y) ⊚ z ≊ x ⊚ (y ⊚ z)
⊚-assoc [] [] [] = PW.[]
⊚-assoc (x₀ ∷ x) (y₀ ∷ y) (z₀ ∷ z) = assoc PW.∷ ⊚-assoc x y z

infixl 6 _⊚_

-- The identity vector
⟨id⟩ : Vec (A ⇒ A) n
⟨id⟩ {n = n} = replicate n id

⟨id⟩-++ : ⟨id⟩ {A} {n} ++ ⟨id⟩ {A} {m} ≡ ⟨id⟩
⟨id⟩-++ {n = n} {m} = replicate-++ n m id

⊚-identityˡ : (V : Vec (A ⇒ B) n) → ⟨id⟩ ⊚ V ≊ V
⊚-identityˡ [] = PW.[]
⊚-identityˡ (x ∷ V) = identityˡ PW.∷ ⊚-identityˡ V

⊚-identityʳ : (V : Vec (A ⇒ B) n) → V ⊚ ⟨id⟩ ≊ V
⊚-identityʳ [] = PW.[]
⊚-identityʳ (x ∷ V) = identityʳ PW.∷ ⊚-identityʳ V

-- A Category of vectors for each natural number
Vectors : ℕ → Category o ℓ (ℓ ⊔ e)
Vectors n = categoryHelper record
    { Obj = Obj
    ; _⇒_ = λ A B → Vec (A ⇒ B) n
    ; _≈_ = _≊_
    ; id = ⟨id⟩
    ; _∘_ = _⊚_
    ; assoc = ⊚-assoc _ _ _
    ; identityˡ = ⊚-identityˡ _
    ; identityʳ = ⊚-identityʳ _
    ; equiv = ≊-isEquiv
    ; ∘-resp-≈ = ⊚-cong
    }
