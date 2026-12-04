{-# OPTIONS --without-K --safe #-}

open import Algebra using (Monoid)
open import Level using (Level; _⊔_; 0ℓ)

module Data.Vector.Monoid {c ℓ : Level} (M : Monoid c ℓ) where

module M = Monoid M

import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Data.Vector.Typed.Category as VecCat

open import Categories.Category.Construction.MonoidAsCategory using (MonoidAsCategory)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Vec using (Vec; foldr′; _++_)
open import Data.Vector.Core M.setoid as S using (Vector; _≊_; module ≊)
open import Relation.Binary.PropositionalEquality using (_≡_)

open M
open Vec

private
  variable
    n m A B C : ℕ

open VecCat (MonoidAsCategory 0ℓ M) using (_⊚_; ⊚-cong; ⊚-assoc; ⟨id⟩; ⟨id⟩-++; ⊚-identityˡ; ⊚-identityʳ)

-- Sum the elements of a vector
sum : Vector n → M.Carrier
sum = foldr′ _∙_ ε

sum-cong : {V V′ : Vector n} → V ≊ V′ → sum V ≈ sum V′
sum-cong PW.[] = refl
sum-cong (≈x PW.∷ ≊V) = ∙-cong ≈x (sum-cong ≊V)

-- Pointwise sum of two vectors
_⊕_ : Vector n → Vector n → Vector n
_⊕_ = _⊚_

infixl 6 _⊕_

⊕-cong : {V₁ V₂ W₁ W₂ : Vector n} → V₁ ≊ V₂ → W₁ ≊ W₂ → V₁ ⊕ W₁ ≊ V₂ ⊕ W₂
⊕-cong = ⊚-cong

⊕-assoc : (x y z : Vector n) → x ⊕ y ⊕ z ≊ x ⊕ (y ⊕ z)
⊕-assoc = ⊚-assoc

-- The identity vector
⟨ε⟩ : Vector n
⟨ε⟩ = ⟨id⟩

⟨ε⟩-++ : ⟨ε⟩ {n} ++ ⟨ε⟩ {m} ≡ ⟨ε⟩
⟨ε⟩-++ {n} = ⟨id⟩-++ {n = n}

⊕-identityˡ : (V : Vector n) → ⟨ε⟩ ⊕ V ≊ V
⊕-identityˡ = ⊚-identityˡ

⊕-identityʳ : (V : Vector n) → V ⊕ ⟨ε⟩ ≊ V
⊕-identityʳ = ⊚-identityʳ

-- A monoid of vectors for each natural number
Vectorₘ : ℕ → Monoid c (c ⊔ ℓ)
Vectorₘ n = record
    { Carrier = Vector n
    ; _≈_ = _≊_
    ; _∙_ = _⊕_
    ; ε = ⟨ε⟩
    ; isMonoid = record
        { isSemigroup = record
            { isMagma = record
                { isEquivalence = ≊.isEquivalence
                ; ∙-cong = ⊕-cong
                }
            ; assoc = ⊚-assoc
            }
        ; identity = ⊕-identityˡ , ⊕-identityʳ
        }
    }
