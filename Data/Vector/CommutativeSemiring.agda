{-# OPTIONS --without-K --safe #-}

open import Algebra using (CommutativeSemiring)
open import Level using (Level; _⊔_)

module Data.Vector.CommutativeSemiring {c ℓ : Level} (R : CommutativeSemiring c ℓ) where

module R = CommutativeSemiring R

import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Data.Vector.Typed.CMonCategory as CM

open import Algebra.Module using (Bisemimodule; Semimodule)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec)
open import Data.Vector.Core R.setoid using (Vector; _≊_)
open import Data.Vector.Semiring R.semiring using (⟨_⟩_; _⟨_⟩; Free-Bisemimodule)

open R
open Vec

private
  variable
    n : ℕ

-- scaling on left equals scaling on right
⟨-⟩-comm : (r : Carrier) (V : Vector n) → r ⟨ V ⟩ ≊ ⟨ V ⟩ r
⟨-⟩-comm r [] = PW.[]
⟨-⟩-comm r (x ∷ V) = *-comm r x PW.∷ ⟨-⟩-comm r V

Free-Semimodule : ℕ → Semimodule R c (c ⊔ ℓ)
Free-Semimodule n = record
    { Bisemimodule (Free-Bisemimodule n)
    ; isSemimodule = record
        { isBisemimodule = record { Bisemimodule (Free-Bisemimodule n) }
        ; *ₗ-*ᵣ-coincident = ⟨-⟩-comm
        }
    }
