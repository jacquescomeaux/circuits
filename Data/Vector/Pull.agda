{-# OPTIONS --without-K --safe #-}

open import Algebra using (Monoid)
open import Level using (Level; _⊔_)

module Data.Vector.Pull {c ℓ : Level} (M : Monoid c ℓ) where

module M = Monoid M

open import Category.Instance.Setoids.SymmetricMonoidal {c} {c ⊔ ℓ} using (Setoids-×; ×-monoidal′)

open import Categories.Category.Construction.Monoids Setoids-×.monoidal using (Monoids)
open import Categories.Category.Instance.Nat using (Natop)
open import Categories.Functor using (Functor)
open import Categories.Object.Monoid Setoids-×.monoidal as Obj using (Monoid⇒)
open import Data.Fin using (Fin)
open import Data.Monoid using (module FromMonoid)
open import Data.Monoid {c} {c ⊔ ℓ} using (fromMonoid)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Vec using (Vec; zipWith; replicate; _++_; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-cong; lookup-zipWith; lookup-replicate)
open import Data.Vector.Core M.setoid as S using (Vector; _≊_; module ≊; pull)
open import Data.Vector.Monoid M using (_⊕_; ⟨ε⟩; Vectorₘ)
open import Data.Vector.Properties using (zipWith-tabulate; replicate-tabulate)
open import Function using (_⟨$⟩_; _∘_; id)
open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning; _≡_; _≗_)

private
  variable
    A B C : ℕ

open Functor
open M
open Monoid⇒
open ≡-Reasoning

Vector′ : ℕ → Obj.Monoid
Vector′ n = fromMonoid (Vectorₘ n)

pull-⊕ : {f : Fin A → Fin B} (V W : Vector B) → pull f ⟨$⟩ (V ⊕ W) ≡ (pull f ⟨$⟩ V) ⊕ (pull f ⟨$⟩ W)
pull-⊕ {A} {B} {f} V W = begin
    tabulate (λ i → lookup (zipWith _∙_ V W) (f i))                 ≡⟨ tabulate-cong (λ i → lookup-zipWith _∙_ (f i) V W) ⟩
    tabulate (λ i → lookup V (f i) ∙ lookup W (f i))                ≡⟨ zipWith-tabulate _∙_ (lookup V ∘ f) (lookup W ∘ f) ⟨
    zipWith _∙_ (tabulate (lookup V ∘ f)) (tabulate (lookup W ∘ f)) ∎

pull-⟨ε⟩ : {f : Fin A → Fin B} → pull f ⟨$⟩ ⟨ε⟩ ≡ ⟨ε⟩
pull-⟨ε⟩ {f = f} = begin
    tabulate (λ i → lookup (replicate _ ε) (f i)) ≡⟨ tabulate-cong (λ i → lookup-replicate (f i) ε) ⟩
    tabulate (λ _ → ε)                            ≡⟨ replicate-tabulate ε ⟨
    replicate _ ε                                 ∎

opaque

  unfolding FromMonoid.μ

  pullₘ : (Fin A → Fin B) → Monoid⇒ (Vector′ B) (Vector′ A)
  pullₘ f .arr = S.pull f
  pullₘ f .preserves-μ {V , W} = ≊.reflexive (pull-⊕ V W)
  pullₘ {A} {B} f .preserves-η = ≊.reflexive (pull-⟨ε⟩ {A} {B})

  pullₘ-id : {V : Vector A} → arr (pullₘ id) ⟨$⟩ V ≊ V
  pullₘ-id = S.pull-id

  pullₘ-∘
      : {f : Fin B → Fin A}
        {g : Fin C → Fin B}
        {v : Vector A}
      → arr (pullₘ (f ∘ g)) ⟨$⟩ v ≊ arr (pullₘ g) ⟨$⟩ (arr (pullₘ f) ⟨$⟩ v)
  pullₘ-∘ {f = f} {g} {v} = S.pull-∘ {f = f} {g} {v}

  pullₘ-cong
      : {f g : Fin B → Fin A}
      → f ≗ g
      → {v : Vector A}
      → arr (pullₘ f) ⟨$⟩ v ≊ arr (pullₘ g) ⟨$⟩ v
  pullₘ-cong = S.pull-cong

-- Contravariant functor from Nat to Monoids
Pullₘ : Functor Natop Monoids
Pullₘ .F₀ = Vector′
Pullₘ .F₁ = pullₘ
Pullₘ .identity = pullₘ-id
Pullₘ .homomorphism = pullₘ-∘
Pullₘ .F-resp-≈ = pullₘ-cong
