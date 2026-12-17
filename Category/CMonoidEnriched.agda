{-# OPTIONS --without-K --safe #-}
module Category.CMonoidEnriched where

-- A category where the Homs are not sets, but commutative monoids

open import Level
open import Algebra.Bundles using (CommutativeMonoid)
open import Relation.Binary using (Rel; IsEquivalence)

open import Categories.Category.Core using (Category)

record CM-Category (o ℓ e : Level) : Set (suc (o ⊔ ℓ ⊔ e)) where
  infix  4 _≈_ _⇒_
  infixr 9 _∘_
  infixl 7 _+_

  open CommutativeMonoid using (_∙_; ε; ∙-cong; comm) renaming (Carrier to ∣_∣; identityˡ to ∙-identityˡ; identityʳ to ∙-identityʳ; assoc to ∙-assoc)

  field
    Obj : Set o
    Hom : (A B : Obj) → CommutativeMonoid ℓ e

  _⇒_ : (A B : Obj) → Set ℓ
  A ⇒ B = ∣ Hom A B ∣

  _+_ : {A B : Obj} → A ⇒ B → A ⇒ B → A ⇒ B
  _+_ {A} {B} f g = _∙_ (Hom A B) f g

  0M : {A B : Obj} → A ⇒ B
  0M {A} {B} = ε (Hom A B)

  _≈_ : ∀ {A B : Obj} → Rel (A ⇒ B) e
  _≈_ {A} {B} = CommutativeMonoid._≈_ (Hom A B)

  +-cong : {A B : Obj} {f g h i : A ⇒ B} → f ≈ g → h ≈ i → f + h ≈ g + i
  +-cong {A} {B} f≈g h≈i = ∙-cong (Hom A B) f≈g h≈i

  +-identityˡ : {A B : Obj} (f : A ⇒ B) → 0M + f ≈ f
  +-identityˡ {A} {B} = ∙-identityˡ (Hom A B)

  +-identityʳ : {A B : Obj} (f : A ⇒ B) → f + 0M ≈ f
  +-identityʳ {A} {B} = ∙-identityʳ (Hom A B)

  +-assoc : {A B : Obj} (f g h : A ⇒ B) → (f + g) + h ≈ f + (g + h)
  +-assoc {A} {B} = ∙-assoc (Hom A B)

  +-comm : {A B : Obj} (f g : A ⇒ B) → f + g ≈ g + f
  +-comm {A} {B} = comm (Hom A B)

  equiv : ∀ {A B} → IsEquivalence (_≈_ {A} {B})
  equiv {A} {B} = CommutativeMonoid.isEquivalence (Hom A B)

  module Equiv {A B : Obj} = IsEquivalence (equiv {A} {B})

  +-congˡ : {A B : Obj} {f h i : A ⇒ B} → h ≈ i → f + h ≈ f + i
  +-congˡ {A} {B} h≈i = ∙-cong (Hom A B) Equiv.refl h≈i

  +-congʳ : {A B : Obj} {f g h : A ⇒ B} → f ≈ g → f + h ≈ g + h
  +-congʳ {A} {B} f≈g = ∙-cong (Hom A B) f≈g Equiv.refl

  field
    id  : ∀ {A} → A ⇒ A
    _∘_ : ∀ {A B C} → B ⇒ C → A ⇒ B → A ⇒ C
    assoc     : ∀ {A B C D} {f : A ⇒ B} {g : B ⇒ C} {h : C ⇒ D} → (h ∘ g) ∘ f ≈ h ∘ (g ∘ f)
    sym-assoc : ∀ {A B C D} {f : A ⇒ B} {g : B ⇒ C} {h : C ⇒ D} → h ∘ (g ∘ f) ≈ (h ∘ g) ∘ f
    identityˡ : ∀ {A B} {f : A ⇒ B} → id ∘ f ≈ f
    identityʳ : ∀ {A B} {f : A ⇒ B} → f ∘ id ≈ f
    identity² : ∀ {A} → id ∘ id {A} ≈ id {A}
    ∘-resp-≈  : ∀ {A B C} {f h : B ⇒ C} {g i : A ⇒ B} → f ≈ h → g ≈ i → f ∘ g ≈ h ∘ i
    +-resp-∘ : ∀ {A B C D} {f g : B ⇒ C} {h : A ⇒ B} {k : C ⇒ D} → k ∘ (f + g) ∘ h ≈ k ∘ f ∘ h + k ∘ g ∘ h
    0-resp-∘ : ∀ {A B C D} {h : A ⇒ B} {k : C ⇒ D} → k ∘ 0M ∘ h ≈ 0M

  ∘-resp-≈ˡ : ∀ {A B C} {f h : B ⇒ C} {g : A ⇒ B} → f ≈ h → f ∘ g ≈ h ∘ g
  ∘-resp-≈ˡ f≈h = ∘-resp-≈ f≈h Equiv.refl

  ∘-resp-≈ʳ : ∀ {A B C} {f : B ⇒ C} {g i : A ⇒ B} → g ≈ i → f ∘ g ≈ f ∘ i
  ∘-resp-≈ʳ g≈i = ∘-resp-≈ Equiv.refl g≈i

  +-resp-∘ˡ : ∀ {A B C} {f g : B ⇒ C} {h : A ⇒ B} → (f + g) ∘ h ≈ f ∘ h + g ∘ h
  +-resp-∘ˡ = Equiv.trans (Equiv.sym identityˡ) (Equiv.trans +-resp-∘ (+-cong identityˡ identityˡ))

  +-resp-∘ʳ : ∀ {B C D} {f g : B ⇒ C} {k : C ⇒ D} → k ∘ (f + g) ≈ k ∘ f + k ∘ g
  +-resp-∘ʳ =
      Equiv.trans
        (Equiv.trans (Equiv.sym identityʳ) assoc)
        (Equiv.trans
          +-resp-∘
          (+-cong
            (Equiv.trans sym-assoc identityʳ)
            (Equiv.trans sym-assoc identityʳ)))

  0-resp-∘ˡ : ∀ {A B C} {h : A ⇒ B} → 0M ∘ h ≈ 0M {A} {C}
  0-resp-∘ˡ = Equiv.trans (Equiv.sym identityˡ) 0-resp-∘

  0-resp-∘ʳ : ∀ {B C D} {k : C ⇒ D} → k ∘ 0M ≈ 0M {B} {D}
  0-resp-∘ʳ = Equiv.trans (Equiv.trans (Equiv.sym identityʳ) assoc) 0-resp-∘

Underlying : {o ℓ e : Level} → CM-Category o ℓ e → Category o ℓ e
Underlying C = record { CM-Category C }
