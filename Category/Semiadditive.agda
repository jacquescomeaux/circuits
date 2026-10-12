{-# OPTIONS --without-K --safe #-}

open import Level using (Level; levelOfTerm)
open import Categories.Category using (Category)

module Category.Semiadditive {o ℓ e : Level} (𝒞 : Category o ℓ e) where

import Categories.Morphism.Reasoning 𝒞 as ⇒-Reasoning
import Categories.Category.Cartesian.SymmetricMonoidal 𝒞 as CartesianSymmetricMonoidal

open import Algebra using (IsCommutativeMonoid; CommutativeMonoid)
open import Categories.Category.CMonoidEnriched using (CM-Category)
open import Categories.Category.Cartesian 𝒞 using (Cartesian)
open import Categories.Category.Cartesian.Monoidal using (module CartesianMonoidal)
open import Categories.Category.Cocartesian 𝒞 using (Cocartesian)
open import Categories.Category.Monoidal.Bundle using (MonoidalCategory; SymmetricMonoidalCategory)
open import Categories.Object.Zero 𝒞 using (Zero)
open import Category.BinaryBiproducts 𝒞 using (BinaryBiproducts)
open import Data.Product using (_,_)

private
  module 𝒞 = Category 𝒞
  variable
    A B C D : 𝒞.Obj

-- A semiadditive category has all finite biproducts
record Semiadditive : Set (levelOfTerm 𝒞) where

  field
    zero : Zero
    biproducts : BinaryBiproducts

  open Zero zero public
  open BinaryBiproducts biproducts public

  open 𝒞

  infix 8 _+_

  field
    𝟎 : A ⇒ B
    𝟎-resp-∘ : {h : A ⇒ B} {k : C ⇒ D} → k ∘ 𝟎 ∘ h ≈ 𝟎
    _+_ : A ⇒ B → A ⇒ B → A ⇒ B
    +-resp-≈ : {x y u v : A ⇒ B} → x ≈ y → u ≈ v → x + u ≈ y + v
    +-resp-∘ : {f g : B ⇒ C} {h : A ⇒ B} {k : C ⇒ D} → k ∘ (f + g) ∘ h ≈ k ∘ f ∘ h + k ∘ g ∘ h
    +-identityˡ : (f : A ⇒ B) → 𝟎 + f ≈ f
    +-identityʳ : (f : A ⇒ B) → f + 𝟎 ≈ f

  open HomReasoning
  open ⇒-Reasoning

  +-cong : {x y u v : A ⇒ B} → x ≈ y → u ≈ v → x + u ≈ y + v
  +-cong = +-resp-≈

  +-resp-∘ˡ
      : {A B C : Obj}
        {f g : A ⇒ B}
        {k : B ⇒ C}
      → k ∘ (f + g) ≈ k ∘ f + k ∘ g
  +-resp-∘ˡ {f = f} {g} {h} = begin
      h ∘ (f + g)             ≈⟨ refl⟩∘⟨ identityʳ ⟨
      h ∘ (f + g) ∘ id        ≈⟨ +-resp-∘ ⟩
      h ∘ f ∘ id + h ∘ g ∘ id ≈⟨ +-resp-≈ (refl⟩∘⟨ identityʳ) (refl⟩∘⟨ identityʳ) ⟩
      h ∘ f + h ∘ g           ∎

  𝟎-resp-∘ˡ
      : {A B C : Obj}
        {f : B ⇒ C}
      → f ∘ 𝟎 {A} {B} ≈ 𝟎
  𝟎-resp-∘ˡ {f = f} = begin
      f ∘ 𝟎       ≈⟨ refl⟩∘⟨ identityʳ ⟨
      f ∘ 𝟎 ∘ id  ≈⟨ 𝟎-resp-∘ ⟩
      𝟎           ∎

  module _ {A B : Obj} where

    π₁∘i₂≈0 : π₁ {A} {B} ∘ i₂ ≈ zero⇒
    π₁∘i₂≈0 = begin
        π₁ ∘ i₂             ≈⟨ π₁i₂-absorbˡ zero⇒ ⟨
        zero⇒ {A} ∘ π₁ ∘ i₂ ≈⟨ zero-∘ʳ (π₁ ∘ i₂) ⟩
        zero⇒               ∎

    π₂∘i₁≈0 : π₂ {A} {B} ∘ i₁ ≈ zero⇒
    π₂∘i₁≈0 = begin
        π₂ ∘ i₁             ≈⟨ π₂i₁-absorbˡ zero⇒ ⟨
        zero⇒ {A} ∘ π₂ ∘ i₁ ≈⟨ zero-∘ʳ (π₂ ∘ i₁) ⟩
        zero⇒               ∎

    𝟎≈zero⇒ : 𝟎 {A} {B} ≈ zero⇒
    𝟎≈zero⇒ = begin
        𝟎         ≈⟨ 𝟎-resp-∘ˡ ⟨
        zero⇒ ∘ 𝟎 ≈⟨ zero-∘ʳ {A} {B} 𝟎 ⟩
        zero⇒     ∎

  module _ {A B : Obj} where

    +-∇∘⟨⟩ : {f g : A ⇒ B} → f + g ≈ ∇ ∘ ⟨ f , g ⟩
    +-∇∘⟨⟩ {f} {g} = begin
        f + g                   ≈⟨ +-resp-≈ (insertˡ inject₁) (insertˡ inject₂) ⟩
        ∇ ∘ i₁ ∘ f + ∇ ∘ i₂ ∘ g ≈⟨ +-resp-∘ˡ ⟨
        ∇ ∘ (i₁ ∘ f + i₂ ∘ g)   ≈⟨ refl⟩∘⟨ ⟨⟩-unique left right ⟨
        ∇ ∘ ⟨ f , g ⟩           ∎
      where
        left : π₁ ∘ (i₁ ∘ f + i₂ ∘ g) ≈ f
        left = begin
            π₁ ∘ (i₁ ∘ f + i₂ ∘ g)    ≈⟨ +-resp-∘ˡ ⟩
            π₁ ∘ i₁ ∘ f + π₁ ∘ i₂ ∘ g ≈⟨ +-resp-≈ (cancelˡ π₁∘i₁≈id) (pullˡ π₁∘i₂≈0) ⟩
            f + zero⇒ ∘ g             ≈⟨ +-resp-≈ Equiv.refl (zero-∘ʳ g) ⟩
            f + zero⇒                 ≈⟨ +-resp-≈ Equiv.refl 𝟎≈zero⇒ ⟨
            f + 𝟎                     ≈⟨ +-identityʳ f ⟩
            f                         ∎
        right : π₂ ∘ (i₁ ∘ f + i₂ ∘ g) ≈ g
        right = begin
            π₂ ∘ (i₁ ∘ f + i₂ ∘ g)    ≈⟨ +-resp-∘ˡ ⟩
            π₂ ∘ i₁ ∘ f + π₂ ∘ i₂ ∘ g ≈⟨ +-resp-≈ (pullˡ π₂∘i₁≈0) (cancelˡ π₂∘i₂≈id) ⟩
            zero⇒ ∘ f + g             ≈⟨ +-resp-≈ (zero-∘ʳ f) Equiv.refl ⟩
            zero⇒ + g                 ≈⟨ +-resp-≈ 𝟎≈zero⇒ Equiv.refl ⟨
            𝟎 + g                     ≈⟨ +-identityˡ g ⟩
            g                         ∎

  Δ-⊕ : {X Y : Obj} → Δ {X ⊕ Y} ≈ σ₂₃ ∘ Δ ×₁ Δ
  Δ-⊕ {X} {Y} = begin
      ⟨ id , id ⟩                                     ≈⟨ ⟨⟩-cong₂ id×₁id id×₁id ⟨
      ⟨ id ×₁ id , id ×₁ id ⟩                         ≈⟨ ⟨⟩-cong₂ (×₁-cong₂ project₁ project₁) (×₁-cong₂ project₂ project₂) ⟨
      ⟨ (π₁ ∘ Δ) ×₁ (π₁ ∘ Δ) , (π₂ ∘ Δ) ×₁ (π₂ ∘ Δ) ⟩ ≈⟨ ⟨⟩-cong₂ ×₁∘×₁ ×₁∘×₁ ⟨
      ⟨ π₁ ×₁ π₁ ∘ Δ ×₁ Δ , π₂ ×₁ π₂ ∘ Δ ×₁ Δ ⟩       ≈⟨ ⟨⟩∘ ⟨
      σ₂₃ ∘ Δ ×₁ Δ                                    ∎

  ∇-⊕ : {X Y : Obj} → ∇ {X ⊕ Y} ≈ ∇ ×₁ ∇ ∘ σ₂₃
  ∇-⊕ {X} {Y} = begin
      [ id , id ]                                     ≈⟨ []-cong₂ id×₁id id×₁id ⟨
      [ id ×₁ id , id ×₁ id ]                         ≈⟨ []-cong₂ (×₁-cong₂ inject₁ inject₁) (×₁-cong₂ inject₂ inject₂) ⟨
      [ (∇ ∘ i₁) ×₁ (∇ ∘ i₁) , (∇ ∘ i₂) ×₁ (∇ ∘ i₂) ] ≈⟨ []-cong₂ ×₁∘×₁ ×₁∘×₁ ⟨
      [ ∇ ×₁ ∇ ∘ i₁ ×₁ i₁ , ∇ ×₁ ∇ ∘ i₂ ×₁ i₂ ]       ≈⟨ ∘[] ⟨
      ∇ ×₁ ∇ ∘ [ i₁ ×₁ i₁ , i₂ ×₁ i₂ ]                ≈⟨ refl⟩∘⟨ ⟨⟩-unique (∘[] ○ []-cong₂ π₁∘×₁ π₁∘×₁) (∘[] ○ []-cong₂ π₂∘×₁ π₂∘×₁) ⟨
      ∇ ×₁ ∇ ∘ ⟨ π₁ +₁ π₁ , π₂ +₁ π₂ ⟩                ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (×₁-+₁ π₁ π₁) (×₁-+₁ π₂ π₂) ⟨
      ∇ ×₁ ∇ ∘ σ₂₃                                    ∎

  module _ {A B : Obj} where

    +-assoc : (x y z : A ⇒ B) → (x + y) + z ≈ x + (y + z)
    +-assoc x y z = begin
        (x + y) + z                                 ≈⟨ +-∇∘⟨⟩ ⟩
        ∇ ∘ ⟨ x + y , z ⟩                           ≈⟨ refl⟩∘⟨ ⟨⟩-congʳ +-∇∘⟨⟩ ⟩
        ∇ ∘ ⟨ ∇ ∘ ⟨ x , y ⟩ , z ⟩                   ≈⟨ refl⟩∘⟨ first∘⟨⟩ ⟨
        ∇ ∘ ∇ ×₁ id ∘ ⟨ ⟨ x , y ⟩ , z ⟩             ≈⟨ extendʳ ∇-assoc-×₁ ⟩
        ∇ ∘ (id ×₁ ∇ ∘ assocˡ) ∘ ⟨ ⟨ x , y ⟩ , z ⟩  ≈⟨ refl⟩∘⟨ pullʳ assocˡ∘⟨⟩ ⟩
        ∇ ∘ id ×₁ ∇ ∘ ⟨ x , ⟨ y , z ⟩ ⟩             ≈⟨ refl⟩∘⟨ second∘⟨⟩ ⟩
        ∇ ∘ ⟨ x , ∇ ∘ ⟨ y , z ⟩ ⟩                   ≈⟨ refl⟩∘⟨ ⟨⟩-congˡ +-∇∘⟨⟩ ⟨
        ∇ ∘ ⟨ x , y + z ⟩                           ≈⟨ +-∇∘⟨⟩ ⟨
        x + (y + z)                                 ∎

    ∇∘+-swap : {A : Obj} → ∇ ∘ +-swap {A} ≈ ∇
    ∇∘+-swap = begin
        ∇ ∘ [ i₂ , i₁ ]     ≈⟨ ∘[] ⟩
        [ ∇ ∘ i₂ , ∇ ∘ i₁ ] ≈⟨ []-cong₂ inject₂ inject₁ ⟩
        [ id , id ]         ∎

    swap∘Δ : {A : Obj} → swap {A} ∘ Δ ≈ Δ
    swap∘Δ = begin
        ⟨ π₂ , π₁ ⟩ ∘ Δ     ≈⟨ ⟨⟩∘ ⟩
        ⟨ π₂ ∘ Δ , π₁ ∘ Δ ⟩ ≈⟨ ⟨⟩-cong₂ project₂ project₁ ⟩
        ⟨ id , id ⟩         ∎

    +-comm : (x y : A ⇒ B) → x + y ≈ y + x
    +-comm x y = begin
        x + y                   ≈⟨ +-∇∘⟨⟩ ⟩
        ∇ ∘ ⟨ x , y ⟩           ≈⟨ refl⟩∘⟨ swap∘⟨⟩ ⟨
        ∇ ∘ swap ∘ ⟨ y , x ⟩    ≈⟨ refl⟩∘⟨ swap≈+-swap ⟩∘⟨refl ⟩
        ∇ ∘ +-swap ∘ ⟨ y , x ⟩  ≈⟨ pullˡ ∇∘+-swap ⟩
        ∇ ∘ ⟨ y , x ⟩           ≈⟨ +-∇∘⟨⟩ ⟨
        y + x                   ∎

    isCM : IsCommutativeMonoid (_≈_ {A} {B}) _+_ 𝟎
    isCM = record
        { isMonoid = record
            { isSemigroup = record
                { isMagma = record
                    { isEquivalence = equiv
                    ; ∙-cong = +-resp-≈
                    }
                ; assoc = +-assoc
                }
            ; identity = +-identityˡ , +-identityʳ
            }
        ; comm = +-comm
        }

  hom : Obj → Obj → CommutativeMonoid ℓ e
  hom A B = record
      { Carrier = A ⇒ B
      ; _≈_ = _≈_
      ; _∙_ = _+_
      ; ε = 𝟎
      ; isCommutativeMonoid = isCM
      }

  cm-category : CM-Category o ℓ e
  cm-category = record
      { 𝒞
      ; Hom = hom
      ; +-resp-∘ = +-resp-∘
      ; 0-resp-∘ = 𝟎-resp-∘
      }

  cartesian : Cartesian
  cartesian = record
      { terminal = terminal
      ; products = binaryProducts
      }

  cocartesian : Cocartesian
  cocartesian = record
      { initial = initial
      ; coproducts = binaryCoproducts
      }

record SemiadditiveHelper : Set (levelOfTerm 𝒞) where

  field
    zero : Zero
    biproducts : BinaryBiproducts

  open Zero zero
  open BinaryBiproducts biproducts
  open 𝒞
  open HomReasoning
  open ⇒-Reasoning

  module _ {A B : Obj} where

    π₁∘i₂≈0 : π₁ {A} {B} ∘ i₂ ≈ zero⇒
    π₁∘i₂≈0 = begin
        π₁ ∘ i₂             ≈⟨ π₁i₂-absorbˡ zero⇒ ⟨
        zero⇒ {A} ∘ π₁ ∘ i₂ ≈⟨ zero-∘ʳ (π₁ ∘ i₂) ⟩
        zero⇒               ∎

    π₂∘i₁≈0 : π₂ {A} {B} ∘ i₁ ≈ zero⇒
    π₂∘i₁≈0 = begin
        π₂ ∘ i₁             ≈⟨ π₂i₁-absorbˡ zero⇒ ⟨
        zero⇒ {A} ∘ π₂ ∘ i₁ ≈⟨ zero-∘ʳ (π₂ ∘ i₁) ⟩
        zero⇒               ∎

-- Construct hom-set addition from biproduct
semiadditveHelper : SemiadditiveHelper → Semiadditive
semiadditveHelper sh = record
    { zero = zero
    ; biproducts = biproducts
    ; 𝟎 = zero⇒
    ; 𝟎-resp-∘ = 𝟎-resp-∘
    ; _+_ = _+_
    ; +-resp-≈ = +-cong
    ; +-resp-∘ = +-resp-∘
    ; +-identityˡ = +-identityˡ
    ; +-identityʳ = +-identityʳ
    }
  where
    open SemiadditiveHelper sh
    open Zero zero
    open BinaryBiproducts biproducts
    open 𝒞
    open HomReasoning
    open ⇒-Reasoning

    𝟎-resp-∘
        : {A B C D : Obj}
          {h : A ⇒ B}
          {k : C ⇒ D}
        → k ∘ zero⇒ ∘ h ≈ zero⇒
    𝟎-resp-∘ {h = h} {k} = begin
        k ∘ zero⇒ ∘ h ≈⟨ pullˡ (zero-∘ˡ k) ⟩
        zero⇒ ∘ h     ≈⟨ zero-∘ʳ h ⟩
        zero⇒         ∎

    infix 8 _+_

    _+_ : A ⇒ B → A ⇒ B → A ⇒ B
    f + g = ∇ ∘ ⟨ f , g ⟩

    +-cong : {x y u v : A ⇒ B} → x ≈ y → u ≈ v → x + u ≈ y + v
    +-cong eq₁ eq₂ = refl⟩∘⟨ ⟨⟩-cong₂ eq₁ eq₂

    +-resp-∘
        : {A B C D : Obj}
          {f g : B ⇒ C}
          {h : A ⇒ B}
          {k : C ⇒ D}
        → k ∘ (f + g) ∘ h ≈ k ∘ f ∘ h + k ∘ g ∘ h
    +-resp-∘ {f = f} {g} {h} {k} = begin
        k ∘ (∇ ∘ ⟨ f , g ⟩) ∘ h         ≈⟨ refl⟩∘⟨ pullʳ ⟨⟩∘ ⟩
        k ∘ ∇ ∘ ⟨ f ∘ h , g ∘ h ⟩       ≈⟨ extendʳ ⇒∇-×₁ ⟩
        ∇ ∘ k ×₁ k ∘ ⟨ f ∘ h , g ∘ h ⟩  ≈⟨ refl⟩∘⟨ ×₁∘⟨⟩ ⟩
        ∇ ∘ ⟨ k ∘ f ∘ h , k ∘ g ∘ h ⟩   ∎

    +-identityˡ : (x : A ⇒ B) → zero⇒ + x ≈ x
    +-identityˡ x = begin
        ∇ ∘ ⟨ zero⇒ , x ⟩               ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ (zero-∘ʳ x) identityˡ ⟨
        ∇ ∘ ⟨ zero⇒ ∘ x , id ∘ x ⟩      ≈⟨ refl⟩∘⟨ ⟨⟩∘ ⟨
        ∇ ∘ ⟨ zero⇒ , id ⟩ ∘ x          ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ π₁∘i₂≈0 π₂∘i₂≈id ⟩∘⟨refl ⟨
        ∇ ∘ ⟨ π₁ ∘ i₂ , π₂ ∘ i₂ ⟩ ∘ x   ≈⟨ refl⟩∘⟨ g-η ⟩∘⟨refl ⟩
        ∇ ∘ i₂ ∘ x                      ≈⟨ cancelˡ ∇-identityˡ ⟩
        x                               ∎

    +-identityʳ : (x : A ⇒ B) → x + zero⇒ ≈ x
    +-identityʳ x = begin
        ∇ ∘ ⟨ x , zero⇒ ⟩               ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ identityˡ (zero-∘ʳ x) ⟨
        ∇ ∘ ⟨ id ∘ x , zero⇒ ∘ x ⟩      ≈⟨ refl⟩∘⟨ ⟨⟩∘ ⟨
        ∇ ∘ ⟨ id , zero⇒ ⟩ ∘ x          ≈⟨ refl⟩∘⟨ ⟨⟩-cong₂ π₁∘i₁≈id π₂∘i₁≈0 ⟩∘⟨refl ⟨
        ∇ ∘ ⟨ π₁ ∘ i₁ , π₂ ∘ i₁ ⟩ ∘ x   ≈⟨ refl⟩∘⟨ g-η ⟩∘⟨refl ⟩
        ∇ ∘ i₁ ∘ x                      ≈⟨ cancelˡ ∇-identityʳ ⟩
        x                               ∎
