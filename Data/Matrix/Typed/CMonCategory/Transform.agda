{-# OPTIONS --without-K --safe #-}

open import Level using (Level; 0ℓ; _⊔_)
open import Relation.Binary using (Setoid; Rel; IsEquivalence)
open import Category.CMonoidEnriched using (CM-Category; Underlying)

module Data.Matrix.Typed.CMonCategory.Transform {o ℓ e : Level} (𝒞 : CM-Category o ℓ e) where

module 𝒞 = CM-Category 𝒞

import Data.Matrix.Core as MC
import Data.Matrix.Monoid as MM renaming (⟨ε⟩∷ᵥ𝟎 to ⟨0⟩∷ᵥ𝟎; ⟨ε⟩∷ₕ𝟎 to ⟨0⟩∷ₕ𝟎)
import Data.Matrix.Typed.Category (Underlying 𝒞) as OC
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Data.Vector.Core as VC
import Data.Vector.Monoid as VM renaming (⟨ε⟩ to ⟨0⟩; ⟨ε⟩-++ to ⟨0⟩-++)
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open import Algebra using (CommutativeMonoid)
open import Data.Matrix.Raw
  using
    ( Matrix; _ᵀ; _∷ₕ_; []ᵥ; []ₕ; []ᵥ-ᵀ; mapₕ; mapᵥ; ∷ₕⁿ; ∷ᵥⁿ; columns
    ; _ᵀᵀ; []ᵥ-!; ∷ₕ-ᵀ; _∥_; []ᵥ-∥; headₕ; tailₕ; head-∷-tailₕ; ∷ₕ-∥
    ; _≑_; []ᵥ-≑; ∷ₕ-≑; []ₕ-≑; []ₕ-!; ∷ᵥ-∥; columns-≑; _∷ᵥ_; ≑-∥
    )
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; map; replicate; zipWith; _++_)
open import Data.Vec.Properties using (map-id; map-const; map-∘; zipWith-replicate; zipWith-replicate₁; map-replicate; map-++; map-cong)
open import Data.Vector.Endofunctor.Setoid using (zipWith-cong)
open import Data.Vector.Typed.CMonCategory 𝒞 using (_∙_; ∙-cong; ∙-zeroˡ; ∙-zeroʳ; _⟨_⟩; ∘-∙ˡ; ∙-distribˡ; ∙-distribʳ)
open import Data.Vector.Typed.Category using (⟨id⟩; _⊚_)
open import Data.Vector.Raw using (⟨⟩; ⟨⟩-++; ⟨⟩-!)
open import Data.Vector.Properties using (zipWith-map; map-zipWith; zipWith-map-map)
open import Relation.Binary.PropositionalEquality as ≡ using (_≗_; _≡_; module ≡-Reasoning)

open Vec
open ℕ
open 𝒞

private
  variable
    n m p : ℕ
    A B C D : ℕ
    W X Y Z : Obj

open CommutativeMonoid using (setoid; monoid)

module _ {X Y : Obj} where

  open VC (setoid (Hom X Y)) using (_≊_; module ≊; Vectorₛ) public
  open MC (setoid (Hom X Y)) public
    using
      ( Matrixₛ; _≋_; ≋-isEquiv
      ; ∷ₕ-cong; module ≋; ᵀ-cong
      )
  open MM (monoid (Hom X Y)) using (𝟎; 𝟎ᵀ; _[+]_; ⟨0⟩∷ₕ𝟎; ⟨0⟩∷ᵥ𝟎) public
  open VM (monoid (Hom X Y)) using (⟨0⟩; ⟨0⟩-++; _⊕_) public

opaque

  _[_] : Matrix (Y ⇒ Z) n m → Vec (X ⇒ Y) n → Vec (X ⇒ Z) m
  _[_] M V = mapₕ (_∙ V) M

  [_]_ : Vec (Y ⇒ Z) m → Matrix (X ⇒ Y) n m → Vec (X ⇒ Z) n
  [_]_ V = mapᵥ (V ∙_)

  opaque

    unfolding _≋_

    -[-]-cong : {x y : Vec (X ⇒ Y) n} (A : Matrix (Y ⇒ Z) n m) → x ≊ y → A [ x ] ≊ A [ y ]
    -[-]-cong {x = x} {y} A ≋V = PW.map⁺ (λ ≋w → ∙-cong ≋w ≋V) {xs = A} ≋.refl

    -[-]-cong₁ : {M M′ : Matrix (Y ⇒ Z) n m} → M ≋ M′ → (V : Vec (X ⇒ Y) n) → M [ V ] ≊ M′ [ V ]
    -[-]-cong₁ {n} {m} {M} {M′} ≋M V = PW.map⁺ (λ ≊V → ∙-cong ≊V ≊.refl) ≋M

    [-]--cong : {x y : Vec (Y ⇒ Z)  m} {A B : Matrix (X ⇒ Y) n m} → x ≊ y → A ≋ B → [ x ] A ≊ [ y ] B
    [-]--cong ≋V A≋B = PW.map⁺ (∙-cong ≋V) (ᵀ-cong A≋B)

  [-]-[]ᵥ : (V : Vec (Y ⇒ Z) A) → [ V ] ([]ᵥ {A = X ⇒ Y}) ≡ ⟨⟩
  [-]-[]ᵥ V = ⟨⟩-! ([ V ] []ᵥ)

  opaque

    unfolding []ᵥ

    [-]-[]ₕ : (V : Vec (Y ⇒ Z) 0) → [ V ] ([]ₕ {A = X ⇒ Y}) ≡ ⟨0⟩ {n = n}
    [-]-[]ₕ {n = zero} [] = ≡.refl
    [-]-[]ₕ {n = suc A} [] = ≡.cong (0M ∷_) ([-]-[]ₕ [])

    -[⊕] : (M : Matrix (Y ⇒ Z) A B) (V W : Vec (X ⇒ Y) A) → M [ V ⊕ W ] ≊ (M [ V ]) ⊕ (M [ W ])
    -[⊕] [] V W = PW.[]
    -[⊕] (x ∷ M) V W = ∙-distribˡ x V W PW.∷ -[⊕] M V W

opaque

  -- The identity matrix
  I : Matrix (X ⇒ X) n n
  I {n = zero} = []ᵥ
  I {n = suc n} = (id ∷ ⟨0⟩) ∷ᵥ ⟨0⟩ ∷ₕ I

  opaque

    unfolding _∷ₕ_

    Iᵀ : I ᵀ ≡ I {X} {n}
    Iᵀ {n = zero} = ≡.sym ([]ᵥ-! [])
    Iᵀ {n = suc n} = begin
        (id ∷ ⟨0⟩) ∷ₕ ((⟨0⟩ ∷ₕ I) ᵀ)  ≡⟨ ≡.cong ((id ∷ ⟨0⟩) ∷ₕ_) (∷ₕ-ᵀ ⟨0⟩ I) ⟩
        (id ∷ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ (I ᵀ))   ≡⟨ ≡.cong (λ h → (id ∷ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ h)) Iᵀ ⟩
        (id ∷ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ I)       ∎
      where
        open ≡-Reasoning

opaque
  unfolding I Matrix
  I-∥-≑ : I {X} {A} ∥ 𝟎 ≑ 𝟎 ∥ I {X} {B} ≡ I
  I-∥-≑ {A = zero} {B} = begin
      I {n = zero} ∥ 𝟎 ≑ 𝟎 ∥ I  ≡⟨ ≡.cong (_≑ 𝟎 ∥ I) ([]ₕ-! (I ∥ 𝟎)) ⟩
      []ₕ ≑ 𝟎 ∥ I             ≡⟨ []ₕ-≑ (𝟎 ∥ I) ⟩
      𝟎 ∥ I                   ≡⟨ ≡.cong (_∥ I) ([]ᵥ-! 𝟎) ⟩
      []ᵥ ∥ I                 ≡⟨ []ᵥ-∥ I ⟩
      I                       ∎
    where
      open ≡-Reasoning
  I-∥-≑ {X} {suc A} {B} = begin
      ((id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ I) ∥ 𝟎 ≑ 𝟎 ∥ I                 ≡⟨ ≡.cong (λ h → ((id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ IA) ∥ h ≑ 𝟎 ∥ I) ⟨0⟩∷ᵥ𝟎 ⟨
      ((id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ I {n = A}) ∥ (⟨0⟩ ∷ 𝟎) ≑ 𝟎 ∥ I ≡⟨ ≡.cong (λ h → h ≑ 𝟎 ∥ IB) (∷ᵥ-∥ (id ∷ ⟨0⟩) ⟨0⟩ (⟨0⟩ ∷ₕ I) 𝟎) ⟨
      ((id ∷ ⟨0⟩A) ++ ⟨0⟩) ∷ ((⟨0⟩ ∷ₕ IA) ∥ 𝟎) ≑ 𝟎 ∥ I    ≡⟨ ≡.cong (λ h → ((id ∷ ⟨0⟩A) ++ ⟨0⟩) ∷ h ≑ 𝟎 ∥ (IB)) (∷ₕ-∥ ⟨0⟩ I 𝟎) ⟨
      (id ∷ ⟨0⟩A ++ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ (IA ∥ 𝟎)) ≑ 𝟎 ∥ I      ≡⟨ ≡.cong (λ h → (id ∷ h) ∷ (⟨0⟩ ∷ₕ (IA ∥ 𝟎)) ≑ 𝟎 ∥ I) (⟨0⟩-++ {X} {X} {A}) ⟩
      (id ∷ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ (IA ∥ 𝟎)) ≑ 𝟎 ∥ IB             ≡⟨ ≡.cong (λ h → (id ∷ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ (IA ∥ 𝟎)) ≑ h ∥ IB) ⟨0⟩∷ₕ𝟎 ⟨
      (id ∷ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ (IA ∥ 𝟎)) ≑ (⟨0⟩ ∷ₕ 𝟎) ∥ IB    ≡⟨ ≡.cong (λ h → (id ∷ ⟨0⟩) ∷ h ≑ (⟨0⟩ ∷ₕ 𝟎) ∥ IB) (∷ₕ-∥ ⟨0⟩ I 𝟎) ⟩
      (id ∷ ⟨0⟩) ∷ ((⟨0⟩ ∷ₕ IA) ∥ 𝟎) ≑ (⟨0⟩ ∷ₕ 𝟎) ∥ IB    ≡⟨ ≡.cong ((id ∷ ⟨0⟩) ∷_) (≑-∥ (⟨0⟩ ∷ₕ I) 𝟎 (⟨0⟩ ∷ₕ 𝟎) I) ⟩
      (id ∷ ⟨0⟩) ∷ ((⟨0⟩ ∷ₕ IA) ≑ (⟨0⟩ ∷ₕ 𝟎)) ∥ (𝟎 ≑ IB)  ≡⟨ ≡.cong (λ h → (id ∷ ⟨0⟩) ∷ (h ∥ (𝟎 ≑ IB))) (∷ₕ-≑ ⟨0⟩ ⟨0⟩ I 𝟎) ⟨
      (id ∷ ⟨0⟩) ∷ ((⟨0⟩A ++ ⟨0⟩) ∷ₕ (IA ≑ 𝟎)) ∥ (𝟎 ≑ IB) ≡⟨ ≡.cong (λ h → (id ∷ ⟨0⟩) ∷ (h ∷ₕ (IA ≑ 𝟎)) ∥ (𝟎 ≑ I)) (⟨0⟩-++ {X} {X} {A}) ⟩
      (id ∷ ⟨0⟩) ∷ (⟨0⟩ ∷ₕ (IA ≑ 𝟎)) ∥ (𝟎 ≑ IB)           ≡⟨ ≡.cong ((id ∷ ⟨0⟩) ∷_) (∷ₕ-∥ ⟨0⟩ (I ≑ 𝟎) (𝟎 ≑ I)) ⟨
      (id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ ((IA ≑ 𝟎) ∥ (𝟎 ≑ IB))           ≡⟨ ≡.cong (λ h → (id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ h) (≑-∥ I 𝟎 𝟎 I) ⟨
      (id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ (IA ∥ 𝟎 ≑ 𝟎 ∥ IB)               ≡⟨ ≡.cong (λ h → (id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ h) I-∥-≑ ⟩
      (id ∷ ⟨0⟩) ∷ ⟨0⟩ ∷ₕ I                               ∎
    where
      IA : Matrix (X ⇒ X) A A
      IA = I {X} {A}
      IB : Matrix (X ⇒ X) B B
      IB = I {X} {B}
      ⟨0⟩A : Vec (X ⇒ X) A
      ⟨0⟩A = ⟨0⟩ {X} {X} {A}
      open ≡-Reasoning

opaque
  unfolding _[_] [_]_ []ᵥ
  -[-]ᵀ : (A : Matrix (Y ⇒ Z) m p) (B : Matrix (X ⇒ Y) n m) → ∷ᵥⁿ (mapᵥ (A [_]) B) ≡ ∷ₕⁿ (mapₕ ([_] B) A)
  -[-]ᵀ [] B = map-const (columns B) []
  -[-]ᵀ (A₀ ∷ A) B = begin
      map (λ V → A₀ ∙ V ∷ map (_∙ V) A) (columns B) ≡⟨ zipWith-map (A₀ ∙_) (A [_]) _∷_ (columns B) ⟨
      [ A₀ ] B ∷ₕ (map (A [_]) (columns B))         ≡⟨ ≡.cong ([ A₀ ] B ∷ₕ_) (-[-]ᵀ A B) ⟩
      [ A₀ ] B ∷ₕ ∷ₕⁿ ((map ([_] B) A))             ∎
    where
      open ≡-Reasoning

opaque
  unfolding [_]_ _[_] []ₕ _∷ₕ_

  []-∙ : (V₁ : Vec (Y ⇒ Z) m) (M : Matrix (X ⇒ Y) n m) (V₂ : Vec (W ⇒ X) n) → [ V₁ ] M ∙ V₂ ≈ V₁ ∙ M [ V₂ ]
  []-∙ {Z = Z} {n = n} {W = W} [] M@[] V₂ = begin
      [ [] ] []ₕ ∙ V₂ ≡⟨ ≡.cong (_∙ V₂) ([-]-[]ₕ []) ⟩
      ⟨0⟩ ∙ V₂        ≈⟨ ∙-zeroˡ V₂ ⟩
      0M              ∎
    where
      open ≈-Reasoning (setoid (Hom W Z))
  []-∙ {Z = Z} {W = W} (V₀ ∷ V₁) (M₀ ∷ M) V₂ = begin
      [ V₀ ∷ V₁ ] (M₀ ∷ M) ∙ V₂                         ≡⟨ ≡.cong (_∙ V₂) (map-zipWith ((V₀ ∷ V₁) ∙_) _∷_ M₀ (M ᵀ)) ⟩
      (zipWith (λ x y → V₀ ∘ x + V₁ ∙ y) M₀ (M ᵀ)) ∙ V₂ ≡⟨ ≡.cong (_∙ V₂) (zipWith-map-map (V₀ ∘_) (V₁ ∙_) _+_ M₀ (M ᵀ)) ⟩
      (V₀ ⟨ M₀ ⟩ ⊕ [ V₁ ] M) ∙ V₂                       ≈⟨ ∙-distribʳ (V₀ ⟨ M₀ ⟩) ([ V₁ ] M) V₂ ⟩
      V₀ ⟨ M₀ ⟩ ∙ V₂ + [ V₁ ] M ∙ V₂                    ≈⟨ +-congʳ (∘-∙ˡ V₀ M₀ V₂) ⟨
      V₀ ∘ (M₀ ∙ V₂) + ([ V₁ ] M) ∙ V₂                  ≈⟨ +-congˡ ([]-∙ V₁ M V₂) ⟩
      (V₀ ∷ V₁) ∙ (M₀ ∷ M) [ V₂ ]                       ∎
    where
      open ≈-Reasoning (setoid (Hom W Z))

opaque
  unfolding [_]_ I []ᵥ _≋_
  [-]I : {n : ℕ} (V : Vec (X ⇒ Y) n) → [ V ] I ≊ V
  [-]I {n = zero} [] = ≊.refl
  [-]I {n = suc n} (x ∷ V) = begin
      map ((x ∷ V) ∙_) ((id ∷ ⟨0⟩) ∷ₕ (⟨0⟩ ∷ₕ I) ᵀ)     ≡⟨ ≡.cong (λ h → map ((x ∷ V) ∙_) ((id ∷ ⟨0⟩) ∷ₕ h)) (∷ₕ-ᵀ ⟨0⟩ I) ⟩
      x ∘ id + V ∙ ⟨0⟩ ∷ map ((x ∷ V) ∙_) (⟨0⟩ ∷ₕ I ᵀ)  ≈⟨ +-congʳ identityʳ PW.∷ ≊.refl ⟩
      x + V ∙ ⟨0⟩ ∷ map ((x ∷ V) ∙_) (⟨0⟩ ∷ₕ I ᵀ)       ≈⟨ +-congˡ (∙-zeroʳ V) PW.∷ ≊.refl ⟩
      x + 0M ∷ map ((x ∷ V) ∙_) (⟨0⟩ ∷ₕ I ᵀ)            ≈⟨ +-identityʳ x PW.∷ ≊.refl ⟩
      x ∷ map ((x ∷ V) ∙_) (⟨0⟩ ∷ₕ I ᵀ)                 ≡⟨ ≡.cong (λ h → x ∷ map ((x ∷ V) ∙_) h) (zipWith-replicate₁ _∷_ 0M (I ᵀ)) ⟩
      x ∷ map ((x ∷ V) ∙_) (map (0M ∷_) (I ᵀ))          ≡⟨ ≡.cong (x ∷_) (map-∘ ((x ∷ V) ∙_) (0M ∷_) (I ᵀ)) ⟨
      x ∷ map (λ y → x ∘ 0M + V ∙ y) (I ᵀ)              ≈⟨ Equiv.refl PW.∷ PW.map⁺ (λ ≊V → Equiv.trans (+-congʳ 0-resp-∘ʳ) (+-congˡ (∙-cong {v₁ = V} ≊.refl ≊V))) ≋.refl ⟩
      x ∷ map (λ y → 0M + V ∙ y) (I ᵀ)                  ≈⟨ Equiv.refl PW.∷ PW.map⁺ (λ ≊V → Equiv.trans (+-identityˡ (V ∙ _)) (∙-cong {v₁ = V} ≊.refl ≊V)) ≋.refl ⟩
      x ∷ map (V ∙_) (I ᵀ)                              ≈⟨ Equiv.refl PW.∷ ([-]I V) ⟩
      x ∷ V                                             ∎
    where
      open ≈-Reasoning (Vectorₛ (suc n))

opaque
  unfolding I _[_] _≋_ _∷ₕ_
  I[-] : (V : Vec (X ⇒ Y) n) → I [ V ] ≊ V
  I[-] {n = zero} [] = PW.[]
  I[-] {X} {Y} {n = suc n} (x ∷ V) = hd PW.∷ tl
    where
      hd : (id ∷ ⟨0⟩) ∙ (x ∷ V) ≈ x
      hd = begin
          id ∘ x + ⟨0⟩ ∙ V  ≈⟨ +-congʳ identityˡ ⟩
          x + ⟨0⟩ ∙ V       ≈⟨ +-congˡ (∙-zeroˡ V) ⟩
          x + 0M            ≈⟨ +-identityʳ x ⟩
          x                 ∎
        where
          open ≈-Reasoning (setoid (Hom X Y))
      tl : map (_∙ (x ∷ V)) (⟨0⟩ ∷ₕ I) ≊ V
      tl = begin
          map (_∙ (x ∷ V)) (⟨0⟩ ∷ₕ I)       ≡⟨ ≡.cong (map (_∙ (x ∷ V))) (zipWith-replicate₁ _∷_ 0M I) ⟩
          map (_∙ (x ∷ V)) (map (0M ∷_) I)  ≡⟨ map-∘ (_∙ (x ∷ V)) (0M ∷_) I ⟨
          map (λ t → 0M ∘ x + t ∙ V) I      ≈⟨ PW.map⁺ (λ ≋X → Equiv.trans (+-congʳ 0-resp-∘ˡ) (+-congˡ (∙-cong ≋X ≊.refl))) {xs = I} ≋.refl ⟩
          map (λ t → 0M + t ∙ V) I          ≈⟨ PW.map⁺ (λ {t} ≋X → Equiv.trans (+-identityˡ (t ∙ V)) (∙-cong ≋X ≊.refl)) {xs = I} ≋.refl ⟩
          map (_∙ V) I                      ≈⟨ I[-] V ⟩
          V                                 ∎
        where
          open ≈-Reasoning (Vectorₛ n)

opaque
  unfolding _[_] _∷ₕ_ I
  map--[-]-I : (M : Matrix (Y ⇒ Z) n m) → ∷ᵥⁿ (mapₕ (M [_]) I) ≋ M ᵀ
  map--[-]-I {n = n} {m} [] = ≋.reflexive (map-const I [])
  map--[-]-I {n = n} {suc m} (M₀ ∷ M) = begin
      map ((M₀ ∷ M) [_]) I              ≡⟨⟩
      map (λ V → M₀ ∙ V ∷ M [ V ]) I    ≡⟨ zipWith-map (M₀ ∙_) (M [_]) _∷_ I ⟨
      map (M₀ ∙_) I ∷ₕ (map (M [_]) I)  ≈⟨ ∷ₕ-cong (≊.reflexive (≡.sym (≡.cong (map (M₀ ∙_)) Iᵀ))) (map--[-]-I M) ⟩
      [ M₀ ] I ∷ₕ (M ᵀ)                 ≈⟨ ∷ₕ-cong ([-]I M₀) ≋.refl ⟩
      M₀ ∷ₕ (M ᵀ)                       ∎
    where
      open ≈-Reasoning (Matrixₛ (suc m) n)

opaque

  unfolding [_]_ Matrix

  [-]--∥
      : (V : Vec (Y ⇒ Z) C)
        (M : Matrix (X ⇒ Y) A C)
        (N : Matrix (X ⇒ Y) B C)
      → [ V ] (M ∥ N) ≡ ([ V ] M) ++ ([ V ] N)
  [-]--∥ {A = zero} V M N rewrite []ᵥ-! M = begin
      [ V ] ([]ᵥ ∥ N)           ≡⟨ ≡.cong ([ V ]_) ([]ᵥ-∥ N) ⟩
      [ V ] N                   ≡⟨ ⟨⟩-++ ([ V ] N) ⟨
      ⟨⟩ ++ ([ V ] N)           ≡⟨ ≡.cong (_++ ([ V ] N)) ([-]-[]ᵥ V) ⟨
      ([ V ] []ᵥ) ++ ([ V ] N)  ∎
    where
      open ≡-Reasoning
  [-]--∥ {A = suc A} V M N
    rewrite ≡.sym (head-∷-tailₕ M)
    using M₀ ← headₕ M
    using M ← tailₕ M = begin
      [ V ] ((M₀ ∷ₕ M) ∥ N)                     ≡⟨ ≡.cong ([ V ]_) (∷ₕ-∥ M₀ M N) ⟨
      [ V ] (M₀ ∷ₕ (M ∥ N))                     ≡⟨ ≡.cong (map (V ∙_)) (∷ₕ-ᵀ M₀ (M ∥ N)) ⟩
      V ∙ M₀ ∷ ([ V ] (M ∥ N))                  ≡⟨ ≡.cong (V ∙ M₀ ∷_) ([-]--∥ V M N) ⟩
      V ∙ M₀ ∷ (([ V ] M) ++ ([ V ] N))         ≡⟨⟩
      (V ∙ M₀ ∷ map (V ∙_ ) (M ᵀ)) ++ ([ V ] N) ≡⟨ ≡.cong (λ h → map (V ∙_) h ++ ([ V ] N)) (∷ₕ-ᵀ M₀ M) ⟨
      ([ V ] (M₀ ∷ₕ M)) ++ ([ V ] N)            ∎
    where
      open ≡-Reasoning

opaque
  unfolding _[_] Matrix
  ≑--[-]
      : (V : Vec (X ⇒ Y) A)
        (M : Matrix (Y ⇒ Z) A B)
        (N : Matrix (Y ⇒ Z) A C)
      → (M ≑ N) [ V ] ≡ M [ V ] ++ N [ V ]
  ≑--[-] V M N = map-++ (_∙ V) M N

∙-++
    : (A : Vec (Y ⇒ Z) n)
      (B : Vec (X ⇒ Y) n)
      (C : Vec (Y ⇒ Z) m)
      (D : Vec (X ⇒ Y) m)
    → (A ++ C) ∙ (B ++ D) ≈ A ∙ B + C ∙ D
∙-++ [] [] C D = Equiv.sym (+-identityˡ (C ∙ D))
∙-++ {Z = Z} {X = X} (a ∷ A) (b ∷ B) C D = begin
    a ∘ b + (A ++ C) ∙ (B ++ D) ≈⟨ +-congˡ (∙-++ A B C D) ⟩
    a ∘ b + (A ∙ B + C ∙ D)     ≈⟨ +-assoc _ _ _ ⟨
    (a ∘ b + A ∙ B) + C ∙ D     ∎
  where
    open ≈-Reasoning (setoid (Hom X Z))

opaque
  unfolding [_]_ Matrix
  [++]-≑
      : (V : Vec (Y ⇒ Z) B)
        (W : Vec (Y ⇒ Z) C)
        (M : Matrix (X ⇒ Y) A B)
        (N : Matrix (X ⇒ Y) A C)
      → [ V ++ W ] (M ≑ N)
      ≊ [ V ] M ⊕ [ W ] N
  [++]-≑ {A = A} V W M N = begin
      map ((V ++ W) ∙_) (columns (M ++ N))                          ≡⟨ ≡.cong (map ((V ++ W) ∙_)) (columns-≑ M N) ⟩
      map ((V ++ W) ∙_) (zipWith _++_ (columns M) (columns N))      ≡⟨ map-zipWith ((V ++ W) ∙_) _++_ (columns M) (columns N) ⟩
      zipWith (λ x y → (V ++ W) ∙ (x ++ y)) (columns M) (columns N) ≈⟨ zipWith-cong A (setoid (Hom _ _)) (λ x y → ∙-++ V x W y) (columns M) (columns N) ⟩
      zipWith (λ x y → V ∙ x + W ∙ y) (columns M) (columns N)       ≡⟨ zipWith-map-map (V ∙_) (W ∙_) _+_ (columns M) (columns N) ⟩
      zipWith _+_ (map (V ∙_) (columns M)) (map (W ∙_) (columns N)) ∎
    where
      open ≈-Reasoning (Vectorₛ A)

opaque
  unfolding _[_] Matrix
  ∥-[++]
      : (V : Vec (X ⇒ Y) A)
        (W : Vec (X ⇒ Y) B)
        (M : Matrix (Y ⇒ Z) A C)
        (N : Matrix (Y ⇒ Z) B C)
      → (M ∥ N) [ V ++ W ]
      ≊ M [ V ] ⊕ N [ W ]
  ∥-[++] {C = zero} V W [] [] = PW.[]
  ∥-[++] {C = suc C} V W (M₀ ∷ M) (N₀ ∷ N) = ∙-++ M₀ V N₀ W PW.∷ ∥-[++] V W M N

opaque

  unfolding []ₕ []ᵥ [_]_

  [⟨⟩]-[]ₕ : [ ⟨⟩ ] ([]ₕ {A = X ⇒ Y} {A}) ≡ ⟨0⟩ {X} {Z} {A}
  [⟨⟩]-[]ₕ {A = zero} = ≡.refl
  [⟨⟩]-[]ₕ {A = suc A} = ≡.cong (0M ∷_) [⟨⟩]-[]ₕ

opaque

  unfolding []ᵥ [_]_ _∷ₕ_ OC.𝟎 Matrix

  [-]-𝟎 : (V : Vec (Y ⇒ Z) B) →  [ V ] (𝟎 {X} {Y} {A} {B}) ≊ ⟨0⟩
  [-]-𝟎 {A = zero} V = ≊.reflexive (≡.cong (map (V ∙_)) 𝟎ᵀ)
  [-]-𝟎 {A = suc A} V = begin
      map (V ∙_) (𝟎 ᵀ)        ≡⟨ ≡.cong (map (V ∙_)) 𝟎ᵀ ⟩
      V ∙ ⟨0⟩ ∷ map (V ∙_) 𝟎  ≡⟨ ≡.cong ((V ∙ ⟨0⟩ ∷_)) (≡.cong (map (V ∙_)) 𝟎ᵀ) ⟨
      V ∙ ⟨0⟩ ∷ [ V ] 𝟎       ≈⟨ ∙-zeroʳ V PW.∷ ([-]-𝟎 V) ⟩
      0M ∷ ⟨0⟩                ∎
    where
      open ≈-Reasoning (Vectorₛ (suc A))

opaque
  unfolding _[_] OC.𝟎 Matrix
  𝟎-[-] : (V : Vec (X ⇒ Y) A) → (𝟎 {Y} {Z} {A} {B}) [ V ] ≊ ⟨0⟩
  𝟎-[-] {A} {B = zero} V = PW.[]
  𝟎-[-] {A} {B = suc B} V = ∙-zeroˡ V PW.∷ 𝟎-[-] V

opaque

  unfolding Matrix

  opaque
    unfolding [_]_
    [⟨0⟩]- : (M : Matrix (X ⇒ Y) A B) → [ ⟨0⟩ {Y} {Z} ] M ≊ ⟨0⟩
    [⟨0⟩]- {A = zero} M rewrite []ᵥ-! M = ≊.reflexive ([-]-[]ᵥ ⟨0⟩)
    [⟨0⟩]- {A = suc A} M
      rewrite ≡.sym (head-∷-tailₕ M)
      using M₀ ← headₕ M
      using M ← tailₕ M = begin
        [ ⟨0⟩ ] (M₀ ∷ₕ M)     ≡⟨ ≡.cong (map (⟨0⟩ ∙_)) (∷ₕ-ᵀ M₀ M) ⟩
        ⟨0⟩ ∙ M₀ ∷ [ ⟨0⟩ ] M  ≈⟨ ∙-zeroˡ M₀ PW.∷ [⟨0⟩]- M ⟩
        0M ∷ ⟨0⟩              ∎
      where
        open ≈-Reasoning (Vectorₛ _)

  opaque
    unfolding _[_]
    -[⟨0⟩] : (M : Matrix (Y ⇒ Z) A B) → M [ ⟨0⟩ {X} {Y} ] ≊ ⟨0⟩
    -[⟨0⟩] [] = PW.[]
    -[⟨0⟩] (M₀ ∷ M) = ∙-zeroʳ M₀ PW.∷ -[⟨0⟩] M
