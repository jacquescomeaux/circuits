{-# OPTIONS --without-K --safe #-}

open import Algebra using (Semiring)
open import Level using (Level; _⊔_; 0ℓ)

module Data.Vector.Semiring {c ℓ : Level} (R : Semiring c ℓ) where

module R = Semiring R

import Data.Vector.Typed.CMonCategory as CM renaming (∘-∙ˡ to *-∙ˡ; ∘-∙ʳ to *-∙ʳ)

open import Algebra using (CommutativeMonoid)
open import Algebra.Module using (Bisemimodule)
open import Category.CMonoidEnriched using (CM-Category)
open import Data.Nat using (ℕ)
open import Data.Unit using (⊤)
open import Data.Vector.CommutativeMonoid R.+-commutativeMonoid using (Vectorₘ)
open import Data.Vector.Core R.setoid using (Vector; _≊_; module ≊)
open import Data.Vector.Monoid R.+-monoid using (⟨ε⟩; _⊕_)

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
    n : ℕ

  record Interface : Set (c ⊔ ℓ) where
    infix 9 _⟨_⟩ ⟨_⟩_
    infix 8 _∙_
    field
      -- Scaling a vector from the left
      _⟨_⟩ : Carrier → Vector n → Vector n
      -⟨-⟩-cong : {r r′ : Carrier} {V V′ : Vector n} → r ≈ r′ → V ≊ V′ → r ⟨ V ⟩ ≊ r′ ⟨ V′ ⟩
      -- Scaling a vector from the right
      ⟨_⟩_ : Vector n → Carrier → Vector n
      ⟨-⟩--cong : {r r′ : Carrier} {V V′ : Vector n} → V ≊ V′ → r ≈ r′ → ⟨ V ⟩ r ≊ ⟨ V′ ⟩ r′
      -- Scaling by one from the left
      1⟨-⟩ : (V : Vector n) → 1# ⟨ V ⟩ ≊ V
      -- Scaling by one from the right
      ⟨-⟩1 : (V : Vector n) → ⟨ V ⟩ 1# ≊ V
      -- Associativity from left
      -⟨-⟩-assoc : (r s : Carrier) (V : Vector n) → (r * s) ⟨ V ⟩ ≊ r ⟨ s ⟨ V ⟩ ⟩
      -- Associativity from right
      ⟨-⟩--assoc : (V : Vector n) (r s : Carrier) → ⟨ ⟨ V ⟩ r ⟩ s ≊ ⟨ V ⟩ (r * s)
      -- Scaling by left then right
      ⟨-⟨-⟩⟩--assoc : (r : Carrier) (V : Vector n) (s : Carrier) → ⟨ r ⟨ V ⟩ ⟩ s ≊ r ⟨ ⟨ V ⟩ s ⟩
      -- Scaling by zero from the left
      0⟨-⟩ : (V : Vector n) → 0# ⟨ V ⟩ ≊ ⟨ε⟩
      -- Scaling by zero from the right
      ⟨-⟩0 : (V : Vector n) → ⟨ V ⟩ 0# ≊ ⟨ε⟩
      -- scaling the zero vector from the left
      -⟨ε⟩ : (r : Carrier) → r ⟨ ⟨ε⟩ ⟩ ≊ ⟨ε⟩ {n}
      -- scaling the zero vector from the right
      ⟨ε⟩- : (r : Carrier) → ⟨ ⟨ε⟩ ⟩ r ≊ ⟨ε⟩ {n}
      -⟨-⟩-distribʳ : (V : Vector n) (r s : Carrier) → (r + s) ⟨ V ⟩ ≊ r ⟨ V ⟩ ⊕ s ⟨ V ⟩
      -⟨-⟩-distribˡ : (r : Carrier) (V W : Vector n) → r ⟨ V ⊕ W ⟩ ≊ r ⟨ V ⟩ ⊕ r ⟨ W ⟩
      ⟨-⟩--distribˡ : (V : Vector n) (r s : Carrier) → ⟨ V ⟩ (r + s) ≊ ⟨ V ⟩ r ⊕ ⟨ V ⟩ s
      ⟨-⟩--distribʳ : (r : Carrier) (V W : Vector n) → ⟨ V ⊕ W ⟩ r ≊ ⟨ V ⟩ r ⊕ ⟨ W ⟩ r
      -- Dot product of two vectors
      _∙_ : Vector n → Vector n → Carrier
      ∙-cong : {v₁ v₂ w₁ w₂ : Vector n} → v₁ ≊ v₂ → w₁ ≊ w₂ → v₁ ∙ w₁ ≈ v₂ ∙ w₂
      ∙-zeroˡ : (V : Vector n) → ⟨ε⟩ ∙ V ≈ 0#
      ∙-zeroʳ : (V : Vector n) → V ∙ ⟨ε⟩ ≈ 0#
      ∙-distribʳ : (A B C : Vector n) → (A ⊕ B) ∙ C ≈ A ∙ C + B ∙ C
      ∙-distribˡ : (A B C : Vector n) → A ∙ (B ⊕ C) ≈ A ∙ B + A ∙ C
      *-∙ˡ : (r : Carrier) (A B : Vector n) → r * A ∙ B ≈ r ⟨ A ⟩ ∙ B
      *-∙ʳ : (A B : Vector n) (r : Carrier) → A ∙ B * r ≈ A ∙ ⟨ B ⟩ r

open Interface record { CM cm-category } public

Free-Bisemimodule : ℕ → Bisemimodule R R c (c ⊔ ℓ)
Free-Bisemimodule n = record
    { Carrierᴹ = Vector n
    ; _≈ᴹ_ = _≊_
    ; _+ᴹ_ = _⊕_
    ; _*ₗ_ = _⟨_⟩
    ; _*ᵣ_ = ⟨_⟩_
    ; 0ᴹ = ⟨ε⟩
    ; isBisemimodule = record
        { +ᴹ-isCommutativeMonoid = record { CommutativeMonoid (Vectorₘ n) }
        ; isPreleftSemimodule = record
            { *ₗ-cong = -⟨-⟩-cong
            ; *ₗ-zeroˡ = 0⟨-⟩
            ; *ₗ-distribʳ = -⟨-⟩-distribʳ
            ; *ₗ-identityˡ = 1⟨-⟩
            ; *ₗ-assoc = -⟨-⟩-assoc
            ; *ₗ-zeroʳ = -⟨ε⟩
            ; *ₗ-distribˡ = -⟨-⟩-distribˡ
            }
        ; isPrerightSemimodule = record
            { *ᵣ-cong = ⟨-⟩--cong
            ; *ᵣ-zeroʳ = ⟨-⟩0
            ; *ᵣ-distribˡ = ⟨-⟩--distribˡ
            ; *ᵣ-identityʳ = ⟨-⟩1
            ; *ᵣ-assoc = ⟨-⟩--assoc
            ; *ᵣ-zeroˡ = ⟨ε⟩-
            ; *ᵣ-distribʳ = ⟨-⟩--distribʳ
            }
        ; *ₗ-*ᵣ-assoc = ⟨-⟨-⟩⟩--assoc
        }
    }
