{-# OPTIONS --without-K --safe #-}

open import Category.CMonoidEnriched using (CM-Category; Underlying)
open import Level using (Level)

module Data.Vector.Typed.CMonCategory {o ℓ e : Level} (𝒞 : CM-Category o ℓ e) where

module 𝒞 = CM-Category 𝒞

import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Data.Vector.CommutativeMonoid as VCM
import Data.Vector.Core as Core
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open import Algebra using (CommutativeMonoid)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; map)
open import Data.Vector.Typed.Category (Underlying 𝒞) using (_⊚_; ⊚-cong)
open import Function using (flip)

open 𝒞
open Vec
open ℕ

private
  variable
    n : ℕ
    A B C D : Obj

open CommutativeMonoid using (setoid; monoid)

module _ {A B : Obj} where

  open Core (setoid (Hom A B)) public
  open VCM (Hom A B) public using (sum; sum-cong; ⟨ε⟩; _⊕_; ⊕-comm)

-- Scaling a vector from the left
_⟨_⟩ : B ⇒ C → Vec (A ⇒ B) n → Vec (A ⇒ C) n
_⟨_⟩ r = map (r ∘_)

-⟨-⟩-cong : {r r′ : B ⇒ C} {V V′ : Vec (A ⇒ B) n} → r ≈ r′ → V ≊ V′ → r ⟨ V ⟩ ≊ r′ ⟨ V′ ⟩
-⟨-⟩-cong ≈r ≊V = PW.map⁺ (∘-resp-≈ ≈r) ≊V

-- Scaling a vector from the right
⟨_⟩_ : Vec (B ⇒ C) n → A ⇒ B → Vec (A ⇒ C) n
⟨_⟩_ v r = map (_∘ r) v

⟨-⟩--cong : {r r′ : A ⇒ B} {V V′ : Vec (B ⇒ C) n} → V ≊ V′ → r ≈ r′ → ⟨ V ⟩ r ≊ ⟨ V′ ⟩ r′
⟨-⟩--cong ≊V ≈r = PW.map⁺ (flip ∘-resp-≈ ≈r) ≊V

-- Scaling by one from the left
1⟨-⟩ : (V : Vec (A ⇒ B) n) → id ⟨ V ⟩ ≊ V
1⟨-⟩ [] = PW.[]
1⟨-⟩ (x ∷ V) = identityˡ PW.∷ 1⟨-⟩ V

-- Scaling by one from the right
⟨-⟩1 : (V : Vec (A ⇒ B) n) → ⟨ V ⟩ id ≊ V
⟨-⟩1 [] = PW.[]
⟨-⟩1 (x ∷ V) = identityʳ PW.∷ ⟨-⟩1 V

-- Associativity from left
-⟨-⟩-assoc : (r : C ⇒ D) (s : B ⇒ C) (V : Vec (A ⇒ B) n) → (r ∘ s) ⟨ V ⟩ ≊ r ⟨ s ⟨ V ⟩ ⟩
-⟨-⟩-assoc r s [] = PW.[]
-⟨-⟩-assoc r s (x ∷ V) = assoc PW.∷ -⟨-⟩-assoc r s V

-- Associativity from right
⟨-⟩--assoc : (V : Vec (C ⇒ D) n) (r : B ⇒ C) (s : A ⇒ B) → ⟨ ⟨ V ⟩ r ⟩ s ≊ ⟨ V ⟩ (r ∘ s)
⟨-⟩--assoc [] r s = PW.[]
⟨-⟩--assoc (x ∷ V) r s = assoc PW.∷ ⟨-⟩--assoc V r s

-- Scaling by left then right
⟨-⟨-⟩⟩--assoc : (r : C ⇒ D) (V : Vec (B ⇒ C) n) (s : A ⇒ B) → ⟨ r ⟨ V ⟩ ⟩ s ≊ r ⟨ ⟨ V ⟩ s ⟩
⟨-⟨-⟩⟩--assoc r [] s = PW.[]
⟨-⟨-⟩⟩--assoc r (x ∷ V) s = assoc PW.∷ ⟨-⟨-⟩⟩--assoc r V s

infix 9 _⟨_⟩ ⟨_⟩_

-- Scaling by zero from the left
0⟨-⟩ : (V : Vec (A ⇒ B) n) → 0M {B} {C} ⟨ V ⟩ ≊ ⟨ε⟩
0⟨-⟩ [] = PW.[]
0⟨-⟩ {A} {B} (x ∷ V) = 0-resp-∘ˡ PW.∷ 0⟨-⟩ V

-- Scaling by zero from the right
⟨-⟩0 : (V : Vec (B ⇒ C) n) → ⟨ V ⟩ (0M {A} {B}) ≊ ⟨ε⟩
⟨-⟩0 [] = PW.[]
⟨-⟩0 (x ∷ V) = 0-resp-∘ʳ PW.∷ ⟨-⟩0 V

-- scaling the zero vector from the left
-⟨ε⟩ : (r : B ⇒ C) → r ⟨ ⟨ε⟩ {A} {B} ⟩ ≊ ⟨ε⟩ {n = n}
-⟨ε⟩ {n = zero} r = PW.[]
-⟨ε⟩ {n = suc n} r = 0-resp-∘ʳ PW.∷ -⟨ε⟩ r

-- scaling the zero vector from the right
⟨ε⟩- : (r : A ⇒ B) → ⟨ ⟨ε⟩ {B} {C} ⟩ r ≊ ⟨ε⟩ {n = n}
⟨ε⟩- {n = zero} r = PW.[]
⟨ε⟩- {n = suc n} r = 0-resp-∘ˡ PW.∷ ⟨ε⟩- r

-⟨-⟩-distribʳ : (V : Vec (A ⇒ B) n) (r s : B ⇒ C) → (r + s) ⟨ V ⟩ ≊ r ⟨ V ⟩ ⊕ s ⟨ V ⟩
-⟨-⟩-distribʳ [] r s = PW.[]
-⟨-⟩-distribʳ (x ∷ V) r s = +-resp-∘ˡ PW.∷ -⟨-⟩-distribʳ V r s

-⟨-⟩-distribˡ : (r : B ⇒ C) (V W : Vec (A ⇒ B) n) → r ⟨ V ⊕ W ⟩ ≊ r ⟨ V ⟩ ⊕ r ⟨ W ⟩
-⟨-⟩-distribˡ r [] [] = PW.[]
-⟨-⟩-distribˡ r (v ∷ V) (w ∷ W) = +-resp-∘ʳ PW.∷ -⟨-⟩-distribˡ r V W

⟨-⟩--distribˡ : (V : Vec (B ⇒ C) n) (r s : A ⇒ B) → ⟨ V ⟩ (r + s) ≊ ⟨ V ⟩ r ⊕ ⟨ V ⟩ s
⟨-⟩--distribˡ [] r s = PW.[]
⟨-⟩--distribˡ (x ∷ V) r s = +-resp-∘ʳ PW.∷ ⟨-⟩--distribˡ V r s

⟨-⟩--distribʳ : (r : A ⇒ B) (V W : Vec (B ⇒ C) n) → ⟨ V ⊕ W ⟩ r ≊ ⟨ V ⟩ r ⊕ ⟨ W ⟩ r
⟨-⟩--distribʳ r [] [] = PW.[]
⟨-⟩--distribʳ r (v ∷ V) (w ∷ W) = +-resp-∘ˡ PW.∷ ⟨-⟩--distribʳ r V W

-- Dot product of two vectors
_∙_ : Vec (B ⇒ C) n → Vec (A ⇒ B) n → A ⇒ C
_∙_ V W = sum (V ⊚ W)

∙-cong : {v₁ v₂ : Vec (B ⇒ C) n} {w₁ w₂ : Vec (A ⇒ B) n} → v₁ ≊ v₂ → w₁ ≊ w₂ → v₁ ∙ w₁ ≈ v₂ ∙ w₂
∙-cong {n} ≊v ≊w = sum-cong (⊚-cong ≊v ≊w)

infix 8 _∙_

∙-zeroˡ : (V : Vec (A ⇒ B) n) → ⟨ε⟩ ∙ V ≈ 0M {A} {C}
∙-zeroˡ [] = Equiv.refl
∙-zeroˡ {A} {C = C} (x ∷ V) = begin
    0M ∘ x + ⟨ε⟩ ∙ V  ≈⟨ +-cong 0-resp-∘ˡ (∙-zeroˡ V) ⟩
    0M + 0M           ≈⟨ +-identityˡ 0M ⟩
    0M                ∎
  where
    open ≈-Reasoning (setoid (Hom A C))

∙-zeroʳ : (V : Vec (B ⇒ C) n) → V ∙ ⟨ε⟩ ≈ 0M {A} {C}
∙-zeroʳ [] = Equiv.refl
∙-zeroʳ {C = C} {A = A} (x ∷ V) = begin
    x ∘ 0M + V ∙ ⟨ε⟩  ≈⟨ +-cong 0-resp-∘ʳ (∙-zeroʳ V) ⟩
    0M + 0M           ≈⟨ +-identityˡ 0M ⟩
    0M                ∎
  where
    open ≈-Reasoning (setoid (Hom A C))

∙-distribʳ : (X Y : Vec (B ⇒ C) n) (Z : Vec (A ⇒ B) n) → (X ⊕ Y) ∙ Z ≈ X ∙ Z + Y ∙ Z
∙-distribʳ [] [] [] = Equiv.sym (+-identityˡ 0M)
∙-distribʳ {B = B} {C = C} {A = A} (x ∷ X) (y ∷ Y) (z ∷ Z) = begin
    (x + y) ∘ z + ((X ⊕ Y) ∙ Z)       ≈⟨ +-congˡ (∙-distribʳ X Y Z) ⟩
    (x + y) ∘ z + (X ∙ Z + Y ∙ Z)     ≈⟨ +-congʳ +-resp-∘ˡ ⟩
    x ∘ z + y ∘ z + (X ∙ Z + Y ∙ Z)   ≈⟨ +-assoc _ _ _ ⟩
    x ∘ z + (y ∘ z + (X ∙ Z + Y ∙ Z)) ≈⟨ +-congˡ (+-assoc _ _ _) ⟨
    x ∘ z + (y ∘ z + X ∙ Z + Y ∙ Z)   ≈⟨ +-congˡ (+-congʳ (+-comm _ _)) ⟩
    x ∘ z + (X ∙ Z + y ∘ z + Y ∙ Z)   ≈⟨ +-congˡ (+-assoc _ _ _) ⟩
    x ∘ z + (X ∙ Z + (y ∘ z + Y ∙ Z)) ≈⟨ +-assoc _ _ _ ⟨
    x ∘ z + X ∙ Z + (y ∘ z + Y ∙ Z)   ∎
  where
    open ≈-Reasoning (setoid (Hom A C))

∙-distribˡ : (X : Vec (B ⇒ C) n) (Y Z : Vec (A ⇒ B) n) → X ∙ (Y ⊕ Z) ≈ X ∙ Y + X ∙ Z
∙-distribˡ [] [] [] = Equiv.sym (+-identityˡ 0M)
∙-distribˡ {B = B} {C = C} {A = A} (x ∷ X) (y ∷ Y) (z ∷ Z) = begin
    x ∘ (y + z) + X ∙ (Y ⊕ Z)         ≈⟨ +-congˡ (∙-distribˡ X Y Z) ⟩
    x ∘ (y + z) + (X ∙ Y + X ∙ Z)     ≈⟨ +-congʳ +-resp-∘ʳ ⟩
    x ∘ y + x ∘ z + (X ∙ Y + X ∙ Z)   ≈⟨ +-assoc _ _ _ ⟩
    x ∘ y + (x ∘ z + (X ∙ Y + X ∙ Z)) ≈⟨ +-congˡ (+-assoc _ _ _) ⟨
    x ∘ y + (x ∘ z + X ∙ Y + X ∙ Z)   ≈⟨ +-congˡ (+-congʳ (+-comm _ _)) ⟩
    x ∘ y + (X ∙ Y + x ∘ z + X ∙ Z)   ≈⟨ +-congˡ (+-assoc _ _ _) ⟩
    x ∘ y + (X ∙ Y + (x ∘ z + X ∙ Z)) ≈⟨ +-assoc _ _ _ ⟨
    x ∘ y + X ∙ Y + (x ∘ z + X ∙ Z)   ∎
  where
    open ≈-Reasoning (setoid (Hom A C))

∘-∙ˡ : (r : C ⇒ D) (X : Vec (B ⇒ C) n) (Y : Vec (A ⇒ B) n) → r ∘ (X ∙ Y) ≈ r ⟨ X ⟩ ∙ Y
∘-∙ˡ r [] [] = 0-resp-∘ʳ
∘-∙ˡ {D = D} {A = A} r (x ∷ X) (y ∷ Y) = begin
    r ∘ (x ∘ y + (X ∙ Y))       ≈⟨ +-resp-∘ʳ ⟩
    r ∘ (x ∘ y) + r ∘ (X ∙ Y)   ≈⟨ +-congʳ assoc ⟨
    (r ∘ x) ∘ y + r ∘ (X ∙ Y)   ≈⟨ +-congˡ (∘-∙ˡ r X Y )⟩
    (r ∘ x) ∘ y + r ⟨ X ⟩ ∙ Y   ∎
  where
    open ≈-Reasoning (setoid (Hom A D))

∘-∙ʳ : (X : Vec (C ⇒ D) n) (Y : Vec (B ⇒ C) n) (r : A ⇒ B) → (X ∙ Y) ∘ r ≈ X ∙ ⟨ Y ⟩ r
∘-∙ʳ [] [] r = 0-resp-∘ˡ
∘-∙ʳ {D = D} {A = A} (x ∷ X) (y ∷ Y) r = begin
    (x ∘ y + X ∙ Y) ∘ r       ≈⟨ +-resp-∘ˡ ⟩
    (x ∘ y) ∘ r + (X ∙ Y) ∘ r ≈⟨ +-congʳ assoc ⟩
    x ∘ y ∘ r + (X ∙ Y) ∘ r   ≈⟨ +-congˡ (∘-∙ʳ X Y r) ⟩
    x ∘ y ∘ r + X ∙ ⟨ Y ⟩ r   ∎
  where
    open ≈-Reasoning (setoid (Hom A D))
