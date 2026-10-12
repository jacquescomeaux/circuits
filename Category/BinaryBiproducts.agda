{-# OPTIONS --without-K --safe #-}

open import Categories.Category using (Category)
open import Level using (Level; levelOfTerm)
open import Level using (_⊔_)

module Category.BinaryBiproducts {o ℓ e : Level} (𝒞 : Category o ℓ e) where

import Categories.Morphism.Reasoning as ⇒-Reasoning

open import Categories.Category.BinaryCoproducts 𝒞 using (BinaryCoproducts)
open import Categories.Category.BinaryProducts 𝒞 using (BinaryProducts)
open import Categories.Morphism.IsoEquiv 𝒞 using (_≃_; ⌞_⌟)
open import Morphism.Zero using (IsZero⇒)
open import Object.Biproduct 𝒞 using (Biproduct; Biproduct⇒Product; Biproduct⇒Coproduct)

record BinaryBiproducts : Set (levelOfTerm 𝒞) where

  infixr 7 _⊕_

  field
    biproduct : ∀ {A B} → Biproduct A B

  open Category 𝒞

  private
    module biproduct {A} {B} = Biproduct (biproduct {A} {B})

  open biproduct using (π₁∘i₁≈id; π₂∘i₂≈id; permute; 𝟎⇒; 𝟎⇐; π₁∘i₂-isZero; π₂∘i₁-isZero; ⟨⟩-unique; []-unique) public

  _⊕_ : Obj → Obj → Obj
  A ⊕ B = Biproduct.A⊕B (biproduct {A} {B})

  binaryProducts : BinaryProducts
  binaryProducts = record { product = Biproduct⇒Product biproduct }

  binaryCoproducts : BinaryCoproducts
  binaryCoproducts = record { coproduct = Biproduct⇒Coproduct biproduct }

  open BinaryProducts binaryProducts public
    hiding (_×_)
    renaming (_×₁_ to infixr 10 _×₁_; ×-comm to ⊕-comm; ×-assoc to ⊕-assoc)

  open BinaryCoproducts binaryCoproducts public
    hiding (_+_)
    renaming (_+₁_ to infixr 10 _+₁_; +-comm to ⊕-comm′; +-assoc to ⊕-assoc′)

  private
    module π₂i₁ {A} {B} = IsZero⇒ (π₂∘i₁-isZero {A} {B})
    module π₁i₂ {A} {B} = IsZero⇒ (π₁∘i₂-isZero {A} {B})

  open ⇒-Reasoning 𝒞
  open HomReasoning

  ×₁-congˡ : {A B C D : Obj} → {f : A ⇒ B} {g h : C ⇒ D} → g ≈ h → f ×₁ g ≈ f ×₁ h
  ×₁-congˡ g≈h = ×₁-cong₂ Equiv.refl g≈h

  ×₁-congʳ : {A B C D : Obj} → {f g : A ⇒ B} {h : C ⇒ D} → f ≈ g → f ×₁ h ≈ g ×₁ h
  ×₁-congʳ f≈g = ×₁-cong₂ f≈g Equiv.refl

  π₁i₂≈π₂i₁ : {A B : Obj} → π₁ ∘ i₂ ≈ π₂ {A} {B} ∘ i₁
  π₁i₂≈π₂i₁ {A} {B} = begin
      π₁ ∘ i₂                             ≈⟨ identityʳ ⟨
      (π₁ ∘ i₂) ∘ id                      ≈⟨ π₁i₂.constant id ((π₁ ∘ i₂) ∘ (π₂ ∘ i₁)) ⟩
      (π₁ ∘ i₂) ∘ ((π₁ ∘ i₂) ∘ (π₂ ∘ i₁)) ≈⟨ sym-assoc ⟩
      ((π₁ ∘ i₂) ∘ (π₁ ∘ i₂)) ∘ (π₂ ∘ i₁) ≈⟨ π₂i₁.coconstant ((π₁ ∘ i₂) ∘ (π₁ ∘ i₂)) id ⟩
      id ∘ π₂ ∘ i₁                        ≈⟨ pullˡ identityˡ ⟩
      π₂ ∘ i₁ ∎

  module _ {A B C : Obj} where

    π₁i₂-absorbˡ : (f : A ⇒ C) → f ∘ 𝟎⇐ {A} {B} ≈ 𝟎⇐
    π₁i₂-absorbˡ f = begin
        f ∘ 𝟎⇐          ≈⟨ π₁i₂.coconstant f (𝟎⇐ ∘ 𝟎⇒) ⟩
        (𝟎⇐ ∘ 𝟎⇒) ∘ 𝟎⇐  ≈⟨ assoc ⟩
        𝟎⇐ ∘ (𝟎⇒ ∘ 𝟎⇐)  ≈⟨ π₁i₂.constant (𝟎⇒ ∘ 𝟎⇐) id ⟩
        𝟎⇐ ∘ id         ≈⟨ identityʳ ⟩
        𝟎⇐              ∎

    π₁i₂-absorbʳ : (f : C ⇒ B) → 𝟎⇐ {A} {B} ∘ f ≈ 𝟎⇐
    π₁i₂-absorbʳ f = begin
        𝟎⇐ ∘ f          ≈⟨ π₁i₂.constant f (𝟎⇒ ∘ 𝟎⇐) ⟩
        𝟎⇐ ∘ 𝟎⇒ ∘ 𝟎⇐    ≈⟨ sym-assoc ⟩
        (𝟎⇐ ∘ 𝟎⇒) ∘ 𝟎⇐  ≈⟨ π₁i₂.coconstant (𝟎⇐ ∘ 𝟎⇒) id ⟩
        id ∘ 𝟎⇐         ≈⟨ identityˡ ⟩
        𝟎⇐              ∎

    π₂i₁-absorbˡ : (f : B ⇒ C) → f ∘ 𝟎⇒ {A} {B} ≈ 𝟎⇒
    π₂i₁-absorbˡ f = begin
        f ∘ 𝟎⇒          ≈⟨ π₂i₁.coconstant f (𝟎⇒ ∘ 𝟎⇐) ⟩
        (𝟎⇒ ∘ 𝟎⇐) ∘ 𝟎⇒  ≈⟨ assoc ⟩
        𝟎⇒ ∘ (𝟎⇐ ∘ 𝟎⇒)  ≈⟨ π₂i₁.constant (𝟎⇐ ∘ 𝟎⇒) id ⟩
        𝟎⇒ ∘ id         ≈⟨ identityʳ ⟩
        𝟎⇒              ∎

    π₂i₁-absorbʳ : (f : C ⇒ A) → 𝟎⇒ {A} {B} ∘ f ≈ 𝟎⇒
    π₂i₁-absorbʳ f = begin
        𝟎⇒ ∘ f          ≈⟨ π₂i₁.constant f (𝟎⇐ ∘ 𝟎⇒) ⟩
        𝟎⇒ ∘ 𝟎⇐ ∘ 𝟎⇒    ≈⟨ sym-assoc ⟩
        (𝟎⇒ ∘ 𝟎⇐) ∘ 𝟎⇒  ≈⟨ π₂i₁.coconstant (𝟎⇒ ∘ 𝟎⇐) id ⟩
        id ∘ 𝟎⇒         ≈⟨ identityˡ ⟩
        𝟎⇒              ∎

  module _ {A B C D : Obj} (f : A ⇒ B) (g : C ⇒ D) where

    π₁∘+₁ : π₁ ∘ f +₁ g ≈ f ∘ π₁
    π₁∘+₁ = begin
        π₁ ∘ [ i₁ ∘ f , i₂ ∘ g ]          ≈⟨ ∘[] ⟩
        [ π₁ ∘ i₁ ∘ f , π₁ ∘ i₂ ∘ g ]     ≈⟨ []-congˡ sym-assoc ⟩
        [ π₁ ∘ i₁ ∘ f , (π₁ ∘ i₂) ∘ g ]   ≈⟨ []-cong₂ (cancelˡ π₁∘i₁≈id) (π₁i₂-absorbʳ g) ⟩
        [ f , π₁ ∘ i₂ ]                   ≈⟨ []-cong₂ (insertʳ π₁∘i₁≈id) (Equiv.sym (π₁i₂-absorbˡ f)) ⟩
        [ (f ∘ π₁) ∘ i₁ , f ∘ π₁ ∘ i₂ ]   ≈⟨ []-congˡ sym-assoc ⟩
        [ (f ∘ π₁) ∘ i₁ , (f ∘ π₁) ∘ i₂ ] ≈⟨ +-g-η ⟩
        f ∘ π₁                            ∎

    π₂∘+₁ : π₂ ∘ f +₁ g ≈ g ∘ π₂
    π₂∘+₁ = begin
        π₂ ∘ [ i₁ ∘ f , i₂ ∘ g ]          ≈⟨ ∘[] ⟩
        [ π₂ ∘ i₁ ∘ f , π₂ ∘ i₂ ∘ g ]     ≈⟨ []-congʳ sym-assoc ⟩
        [ (π₂ ∘ i₁) ∘ f , π₂ ∘ i₂ ∘ g ]   ≈⟨ []-cong₂ (π₂i₁-absorbʳ f) (cancelˡ π₂∘i₂≈id) ⟩
        [ π₂ ∘ i₁ , g ]                   ≈⟨ []-cong₂ (Equiv.sym (π₂i₁-absorbˡ g)) (insertʳ π₂∘i₂≈id) ⟩
        [ g ∘ π₂ ∘ i₁ , (g ∘ π₂) ∘ i₂ ]   ≈⟨ []-congʳ sym-assoc ⟩
        [ (g ∘ π₂) ∘ i₁ , (g ∘ π₂) ∘ i₂ ] ≈⟨ +-g-η ⟩
        g ∘ π₂                            ∎

    ×₁-+₁ : f ×₁ g ≈ f +₁ g
    ×₁-+₁ = ⟨⟩-unique π₁∘+₁ π₂∘+₁

  module _ {A B : Obj} where

    π₁∘+-swap : π₁ ∘ +-swap ≈ π₂
    π₁∘+-swap = begin
        π₁ ∘ [ i₂ , i₁ ]      ≈⟨ ∘[] ⟩
        [ π₁ ∘ i₂ , π₁ ∘ i₁ ] ≈⟨ []-cong₂ π₁i₂≈π₂i₁ (π₁∘i₁≈id ○ Equiv.sym π₂∘i₂≈id) ⟩
        [ π₂ ∘ i₁ , π₂ ∘ i₂ ] ≈⟨ +-g-η ⟩
        π₂ ∎

    π₂∘+-swap : π₂ ∘ +-swap ≈ π₁
    π₂∘+-swap = begin
        π₂ ∘ [ i₂ , i₁ ]      ≈⟨ ∘[] ⟩
        [ π₂ ∘ i₂ , π₂ ∘ i₁ ] ≈⟨ []-cong₂ (π₁∘i₁≈id ○ Equiv.sym π₂∘i₂≈id) π₁i₂≈π₂i₁ ⟨
        [ π₁ ∘ i₁ , π₁ ∘ i₂ ] ≈⟨ +-g-η ⟩
        π₁ ∎

    swap≈+-swap : swap {A} {B} ≈ +-swap
    swap≈+-swap = begin
        ⟨ π₂ , π₁ ⟩ ≈⟨ ⟨⟩-unique π₁∘+-swap π₂∘+-swap ⟩
        [ i₂ , i₁ ] ∎

    ⊕-comm≃ : ⊕-comm {A} {B} ≃ ⊕-comm′
    ⊕-comm≃ = ⌞ swap≈+-swap ⌟

  module _ {A B C : Obj} where

    private

      lem₁ : π₁ ∘ [ i₂ , π₁ ∘ i₂ ] ≈ π₁ ∘ i₂
      lem₁ = begin
          π₁ ∘ [ i₂ , π₁ ∘ i₂ ]       ≈⟨ ∘[] ⟩
          [ π₁ ∘ i₂ , π₁ ∘ π₁ ∘ i₂ ]  ≈⟨ []-congˡ (π₁i₂-absorbˡ π₁) ⟩
          [ π₁ ∘ i₂ , π₁ ∘ i₂ ]       ≈⟨ []-unique (π₁i₂-absorbʳ i₁) (π₁i₂-absorbʳ i₂) ⟩
          π₁ ∘ i₂ ∎

      lem₂ : π₂ ∘ [ i₂ , π₁ ∘ i₂ ] ≈ π₁
      lem₂ = begin
          π₂ ∘ [ i₂ , π₁ ∘ i₂ ]       ≈⟨ ∘[] ⟩
          [ π₂ ∘ i₂ , π₂ ∘ π₁ ∘ i₂ ]  ≈⟨ []-cong₂ π₂∘i₂≈id (π₁i₂-absorbˡ π₂) ⟩
          [ id , π₁ ∘ i₂ ]            ≈⟨ []-congʳ π₁∘i₁≈id ⟨
          [ π₁ ∘ i₁ , π₁ ∘ i₂ ]       ≈⟨ +-g-η ⟩
          π₁                          ∎

      lem₃ : ⟨ π₁ , π₁ ∘ π₂ ⟩ ∘ i₁ ≈ i₁
      lem₃ = begin
          ⟨ π₁ , π₁ ∘ π₂ ⟩ ∘ i₁         ≈⟨ ⟨⟩∘ ⟩
          ⟨ π₁ ∘ i₁ , (π₁ ∘ π₂) ∘ i₁ ⟩  ≈⟨ ⟨⟩-cong₂ π₁∘i₁≈id assoc ⟩
          ⟨ id , π₁ ∘ π₂ ∘ i₁ ⟩         ≈⟨ ⟨⟩-cong₂ (Equiv.sym π₁∘i₁≈id) (π₂i₁-absorbˡ π₁) ⟩
          ⟨ π₁ ∘ i₁ , π₂ ∘ i₁ ⟩         ≈⟨ g-η ⟩
          i₁                            ∎

      lem₄ : ⟨ π₁ , π₁ ∘ π₂ ⟩ ∘ i₂ ≈ [ i₂ , π₁ ∘ i₂ ]
      lem₄ = begin
          ⟨ π₁ , π₁ ∘ π₂ ⟩ ∘ i₂         ≈⟨ ⟨⟩∘ ⟩
          ⟨ π₁ ∘ i₂ , (π₁ ∘ π₂) ∘ i₂ ⟩  ≈⟨ ⟨⟩-congˡ (cancelʳ π₂∘i₂≈id) ⟩
          ⟨ π₁ ∘ i₂ , π₁ ⟩              ≈⟨ ⟨⟩-unique lem₁ lem₂ ⟩
          [ i₂ , π₁ ∘ i₂ ]              ∎

      lem₅ : π₁ ∘ [ i₁ ∘ i₁ , [ i₁ ∘ i₂ , i₂ ] ] ≈ ⟨ π₁ , π₁ ∘ π₂ ⟩
      lem₅ = begin
          π₁ ∘ [ i₁ ∘ i₁ , [ i₁ ∘ i₂ , i₂ ] ]           ≈⟨ ∘[] ⟩
          [ π₁ ∘ i₁ ∘ i₁ , π₁ ∘ [ i₁ ∘ i₂ , i₂ ] ]      ≈⟨ []-congˡ ∘[] ⟩
          [ π₁ ∘ i₁ ∘ i₁ , [ π₁ ∘ i₁ ∘ i₂ , π₁ ∘ i₂ ] ] ≈⟨ []-cong₂ (cancelˡ π₁∘i₁≈id) ([]-congʳ (cancelˡ π₁∘i₁≈id)) ⟩
          [ i₁ , [ i₂ , π₁ ∘ i₂ ] ]                     ≈⟨ []-unique lem₃ lem₄ ⟩
          ⟨ π₁ , π₁ ∘ π₂ ⟩                              ∎

      lem₆ : π₂ ∘ [ i₁ ∘ i₁ , [ i₁ ∘ i₂ , i₂ ] ] ≈ π₂ ∘ π₂
      lem₆ = begin
          π₂ ∘ [ i₁ ∘ i₁ , [ i₁ ∘ i₂ , i₂ ] ]             ≈⟨ ∘[] ⟩
          [ π₂ ∘ i₁ ∘ i₁ , π₂ ∘ [ i₁ ∘ i₂ , i₂ ] ]        ≈⟨ []-cong₂ sym-assoc ∘[] ⟩
          [ (π₂ ∘ i₁) ∘ i₁ , [ π₂ ∘ i₁ ∘ i₂ , π₂ ∘ i₂ ] ] ≈⟨ []-cong₂ (π₂i₁-absorbʳ i₁) ([]-congʳ (sym-assoc ○ π₂i₁-absorbʳ i₂)) ⟩
          [ π₂ ∘ i₁ , [ π₂ ∘ i₁ , π₂ ∘ i₂ ] ]             ≈⟨ []-congˡ ([]-congˡ (π₂∘i₂≈id ○ Equiv.sym π₂∘i₂≈id)) ⟩
          [ π₂ ∘ i₁ , [ π₂ ∘ i₁ , π₂ ∘ i₂ ] ]             ≈⟨ []-congˡ +-g-η ⟩
          [ π₂ ∘ i₁ , π₂ ]                                ≈⟨ []-unique (assoc ○ π₂i₁-absorbˡ π₂) (cancelʳ π₂∘i₂≈id) ⟩
          π₂ ∘ π₂                                         ∎

    assocʳ≈+-assocʳ : assocʳ ≈ +-assocʳ
    assocʳ≈+-assocʳ = begin
        ⟨ ⟨ π₁ , π₁ ∘ π₂ ⟩ , π₂ ∘ π₂ ⟩  ≈⟨ ⟨⟩-unique lem₅ lem₆ ⟩
        [ i₁ ∘ i₁ , [ i₁ ∘ i₂ , i₂ ] ]  ∎

    ⊕-assoc≃ : ⊕-assoc {A} {B} {C} ≃ ⊕-assoc′
    ⊕-assoc≃ = ⌞ assocʳ≈+-assocʳ ⌟

    assocˡ≈+-assocˡ : assocˡ ≈ +-assocˡ
    assocˡ≈+-assocˡ = to-≈ ⊕-assoc≃
      where
        open _≃_

  ∇-assoc : {A : Obj} → ∇ {A} ∘ ∇ +₁ id ≈ ∇ ∘ id +₁ ∇ ∘ +-assocˡ
  ∇-assoc = begin
      ∇ ∘ ∇ +₁ id             ≈⟨ ∇∘+₁ ⟩
      [ ∇ , id ]              ≈⟨ []∘+-assocʳ ⟨
      [ id , ∇ ] ∘ +-assocˡ   ≈⟨ pushˡ (Equiv.sym ∇∘+₁) ⟩
      ∇ ∘ id +₁ ∇ ∘ +-assocˡ  ∎

  ∇-assoc-×₁ : {A : Obj} → ∇ {A} ∘ ∇ ×₁ id ≈ ∇ ∘ id ×₁ ∇ ∘ assocˡ
  ∇-assoc-×₁ = begin
      ∇ ∘ ∇ ×₁ id             ≈⟨ refl⟩∘⟨ ×₁-+₁ ∇ id ⟩
      ∇ ∘ ∇ +₁ id             ≈⟨ ∇-assoc ⟩
      ∇ ∘ id +₁ ∇ ∘ +-assocˡ  ≈⟨ refl⟩∘⟨ ×₁-+₁ id ∇ ⟩∘⟨ assocˡ≈+-assocˡ ⟨
      ∇ ∘ id ×₁ ∇ ∘ assocˡ    ∎

  Δ-assoc : {A : Obj} → id ×₁ Δ ∘ Δ {A} ≈ assocˡ ∘ Δ ×₁ id ∘ Δ
  Δ-assoc = begin
      id ×₁ Δ ∘ Δ           ≈⟨ ×₁∘Δ ⟩
      ⟨ id , Δ ⟩            ≈⟨ assocˡ∘⟨⟩ ⟨
      assocˡ ∘ ⟨ Δ , id ⟩   ≈⟨ refl⟩∘⟨ ×₁∘Δ ⟨
      assocˡ ∘ Δ ×₁ id ∘ Δ  ∎

  module _ {A : Obj} where

    ∇-identityˡ : ∇ ∘ i₂ ≈ id {A}
    ∇-identityˡ = inject₂

    ∇-identityʳ : ∇ ∘ i₁ ≈ id {A}
    ∇-identityʳ = inject₁

    Δ-identityˡ : π₂ ∘ Δ ≈ id {A}
    Δ-identityˡ = project₂

    Δ-identityʳ : π₁ ∘ Δ ≈ id {A}
    Δ-identityʳ = project₁

  ∇-comm : {A : Obj} → ∇ {A} ∘ +-swap ≈ ∇
  ∇-comm = []∘+-swap

  Δ-comm : {A : Obj} → swap ∘ Δ {A} ≈ Δ
  Δ-comm = swap∘⟨⟩

  ⇒∇ : {A B : Obj} {f : A ⇒ B} → f ∘ ∇ ≈ ∇ ∘ f +₁ f
  ⇒∇ {f = f} = begin
      f ∘ ∇       ≈⟨ ∘∇ ⟩
      [ f , f ]   ≈⟨ ∇∘+₁ ⟨
      ∇ ∘ f +₁ f  ∎

  ⇒Δ : {A B : Obj} {f : A ⇒ B} → Δ ∘ f ≈ f ×₁ f ∘ Δ
  ⇒Δ {A} {B} {f} = begin
      Δ ∘ f       ≈⟨ Δ∘ ⟩
      ⟨ f , f ⟩   ≈⟨ ×₁∘Δ ⟨
      f ×₁ f ∘ Δ  ∎

  ⇒∇-×₁ : {A B : Obj} {f : A ⇒ B} → f ∘ ∇ ≈ ∇ ∘ f ×₁ f
  ⇒∇-×₁ {f = f} = begin
      f ∘ ∇       ≈⟨ ⇒∇ ⟩
      ∇ ∘ f +₁ f  ≈⟨ refl⟩∘⟨ ×₁-+₁ f f ⟨
      ∇ ∘ f ×₁ f  ∎

  ∇∘×₁ : {A B C : Obj} {f : A ⇒ C} {g : B ⇒ C} → ∇ ∘ f ×₁ g ≈ [ f , g ]
  ∇∘×₁ {f = f} {g} = begin
      ∇ ∘ f ×₁ g  ≈⟨ refl⟩∘⟨ ×₁-+₁ f g ⟩
      ∇ ∘ f +₁ g  ≈⟨ ∇∘+₁ ⟩
      [ f , g ]   ∎

  ×₁∘first : {A B C D E : Obj} {f : B ⇒ C} {g : D ⇒ E} {h : A ⇒ B} → (f ×₁ g) ∘ first h ≈ (f ∘ h) ×₁ g
  ×₁∘first = ×₁∘×₁ ○ ×₁-cong₂ Equiv.refl identityʳ

  ×₁∘second : {A B C D E : Obj} {f : A ⇒ B} {g : D ⇒ E} {h : C ⇒ D} → (f ×₁ g) ∘ second h ≈ f ×₁ (g ∘ h)
  ×₁∘second = ×₁∘×₁ ○ ×₁-cong₂ identityʳ Equiv.refl

  -- Swap middle two of four

  σ₂₃ : {A B C D : Obj} → (A ⊕ B) ⊕ (C ⊕ D) ⇒ (A ⊕ C) ⊕ (B ⊕ D)
  σ₂₃ = ⟨ π₁ ×₁ π₁ , π₂ ×₁ π₂ ⟩

  σ₂₃-σ₂₃
      : {A B C D : Obj}
      → σ₂₃ {A} {B} {C} {D} ∘ σ₂₃ ≈ id
  σ₂₃-σ₂₃  = begin
      ⟨ π₁ ×₁ π₁ , π₂ ×₁ π₂ ⟩ ∘ σ₂₃                               ≈⟨ ⟨⟩∘ ⟩
      ⟨ π₁ ×₁ π₁ ∘ σ₂₃ , π₂ ×₁ π₂ ∘ σ₂₃ ⟩                         ≈⟨ ⟨⟩-cong₂ ×₁∘⟨⟩ ×₁∘⟨⟩ ⟩
      ⟨ ⟨ π₁ ∘ π₁ ×₁ π₁ , π₁ ∘ π₂ ×₁ π₂ ⟩ , ⟨ π₂ ∘ _ , π₂ ∘ _ ⟩ ⟩ ≈⟨ ⟨⟩-cong₂ (⟨⟩-cong₂ π₁∘×₁ π₁∘×₁) (⟨⟩-cong₂ π₂∘×₁ π₂∘×₁) ⟩
      ⟨ ⟨ π₁ ∘ π₁ , π₂ ∘ π₁ ⟩ , ⟨ π₁ ∘ π₂ , π₂ ∘ π₂ ⟩ ⟩           ≈⟨ ⟨⟩-cong₂ g-η g-η ⟩
      ⟨ π₁ , π₂ ⟩                                                 ≈⟨ η ⟩
      id                                                          ∎

  σ₂₃-×₁
      : {A A′ B B′ C C′ D D′ : Obj}
        {f : A ⇒ A′}
        {g : B ⇒ B′}
        {h : C ⇒ C′}
        {i : D ⇒ D′}
      → (f ×₁ g) ×₁ (h ×₁ i) ∘ σ₂₃ ≈ σ₂₃ ∘ (f ×₁ h) ×₁ (g ×₁ i)
  σ₂₃-×₁ {f = f} {g} {h} {i} = begin
      (f ×₁ g) ×₁ (h ×₁ i) ∘ ⟨ π₁ ×₁ π₁ , π₂ ×₁ π₂ ⟩                        ≈⟨ ×₁∘⟨⟩ ⟩
      ⟨ f ×₁ g ∘ π₁ ×₁ π₁ , h ×₁ i ∘ π₂ ×₁ π₂ ⟩                             ≈⟨ ⟨⟩-cong₂ ×₁∘×₁ ×₁∘×₁ ⟩
      ⟨ (f ∘ π₁) ×₁ (g ∘ π₁) , (h ∘ π₂) ×₁ (i ∘ π₂) ⟩                       ≈⟨ ⟨⟩-cong₂ (×₁-cong₂ π₁∘×₁ π₁∘×₁) (×₁-cong₂ π₂∘×₁ π₂∘×₁) ⟨
      ⟨ (π₁ ∘ f ×₁ h) ×₁ (π₁ ∘ g ×₁ i) , (π₂ ∘ f ×₁ h) ×₁ (π₂ ∘ g ×₁ i) ⟩   ≈⟨ ⟨⟩-cong₂ ×₁∘×₁ ×₁∘×₁ ⟨
      ⟨ π₁ ×₁ π₁ ∘ (f ×₁ h) ×₁ (g ×₁ i) , π₂ ×₁ π₂ ∘ (f ×₁ h) ×₁ (g ×₁ i) ⟩ ≈⟨ ⟨⟩∘ ⟨
      σ₂₃ ∘ (f ×₁ h) ×₁ (g ×₁ i)                                            ∎

  σ₂₃-⟨⟩
      : {X A B C D : Obj}
        {f : X ⇒ A}
        {g : X ⇒ B}
        {h : X ⇒ C}
        {i : X ⇒ D}
      → σ₂₃ ∘ ⟨ ⟨ f , g ⟩ , ⟨ h , i ⟩ ⟩ ≈ ⟨ ⟨ f , h ⟩ , ⟨ g , i ⟩ ⟩
  σ₂₃-⟨⟩ {f = f} {g} {h} {i} = begin
      σ₂₃ ∘ ⟨ ⟨ f , g ⟩ , ⟨ h , i ⟩ ⟩                                                 ≈⟨ ⟨⟩∘ ⟩
      ⟨ π₁ ×₁ π₁ ∘ ⟨ ⟨ f , g ⟩ , ⟨ h , i ⟩ ⟩ , π₂ ×₁ π₂ ∘ ⟨ ⟨ f , g ⟩ , ⟨ h , i ⟩ ⟩ ⟩ ≈⟨ ⟨⟩-cong₂ ×₁∘⟨⟩ ×₁∘⟨⟩ ⟩
      ⟨ ⟨ π₁ ∘ ⟨ f , g ⟩ , π₁ ∘ ⟨ h , i ⟩ ⟩ , ⟨ π₂ ∘ ⟨ f , g ⟩ , π₂ ∘ ⟨ h , i ⟩ ⟩ ⟩   ≈⟨ ⟨⟩-cong₂ (⟨⟩-cong₂ project₁ project₁) (⟨⟩-cong₂ project₂ project₂) ⟩
      ⟨ ⟨ f , h ⟩ , ⟨ g , i ⟩ ⟩                                                       ∎

  σ₂₃-⟨⟩-×₁
      : {X Y A B : Obj}
        {f : X ⇒ A}
        {g : Y ⇒ B}
        {h : X ⇒ A}
        {i : Y ⇒ B}
      → σ₂₃ ∘ ⟨ f ×₁ g , h ×₁ i ⟩ ≈ ⟨ f , h ⟩ ×₁ ⟨ g , i ⟩
  σ₂₃-⟨⟩-×₁ {f = f} {g} {h} {i} = begin
      σ₂₃ ∘ ⟨ f ×₁ g , h ×₁ i ⟩                     ≈⟨ σ₂₃-⟨⟩ ⟩
      ⟨ ⟨ f ∘ π₁ , h ∘ π₁ ⟩ , ⟨ g ∘ π₂ , i ∘ π₂ ⟩ ⟩ ≈⟨ ⟨⟩-cong₂ ⟨⟩∘ ⟨⟩∘ ⟨
      ⟨ ⟨ f , h ⟩ ∘ π₁ , ⟨ g , i ⟩ ∘ π₂ ⟩           ∎
