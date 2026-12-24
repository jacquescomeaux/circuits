{-# OPTIONS --without-K --safe #-}

open import Level using (Level; 0ℓ; _⊔_)

open import Category.CMonoidEnriched using (CM-Category)

module Data.Matrix.Typed.CMonCategory {o ℓ e : Level} (𝒞 : CM-Category o ℓ e) where

module 𝒞 = CM-Category 𝒞

import Data.Matrix.Core as MC
import Data.Matrix.Monoid as MM
import Data.Matrix.Typed.Category as OC
import Data.Matrix.Typed.CMonCategory.Transform as OT
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
import Data.Vector.Core as VC
import Data.Vector.Monoid as VM
import Relation.Binary.Reasoning.Setoid as ≈-Reasoning

open import Algebra using (CommutativeMonoid)
open import Data.Matrix.Typed.CMonCategory.Transform 𝒞 using ([_]_; _[_]; -[-]-cong; [-]--cong; -[-]ᵀ; []-∙; [-]--∥; [++]-≑; I; Iᵀ; I[-]; map--[-]-I; [-]-𝟎; [⟨0⟩]-)
open import Data.Matrix.Raw using (Matrix; _ᵀ; _∷ₕ_; _ᵀᵀ; _∥_; _≑_; mapₕ; mapᵥ; ∷ᵥⁿ; ∷ₕⁿ; columns-∷ₕⁿ; ∷ᵥⁿ-ᵀ)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; map)
open import Data.Vec.Properties using (map-id; map-∘)
open import Data.Vector.Typed.CMonCategory 𝒞 using (_∙_; ∙-cong)
open import Function using () renaming (id to idf)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; module ≡-Reasoning)

open 𝒞
open Vec
open ℕ

private
  variable
    n m p q r : ℕ
    A B C D E : Obj

open CommutativeMonoid using (setoid; monoid)

module _ {X Y : Obj} where

  open MC (setoid (Hom X Y)) using (Matrixₛ; _≋_; module ≋; ᵀ-cong; ∥-cong; ≑-cong) public
  open MM (monoid (Hom X Y)) using (𝟎; _[+]_; [+]-cong) public
  open VC (setoid (Hom X Y)) using (_≊_; module ≊; Vectorₛ) public
  open VM (monoid (Hom X Y)) using () renaming (⟨ε⟩ to ⟨0⟩) public

-- matrix multiplication
_·_ : Matrix (B ⇒ C) m p → Matrix (A ⇒ B) n m → Matrix (A ⇒ C) n p
_·_ A B = ∷ᵥⁿ (mapₕ ([_] B) A)

-- alternative form
_·′_ : Matrix (B ⇒ C) m p → Matrix (A ⇒ B) n m → Matrix (A ⇒ C) n p
_·′_ A B = ∷ₕⁿ (mapᵥ (A [_]) B)

infixr 9 _·_ _·′_

·-·′ : (M : Matrix (B ⇒ C) m p) (N : Matrix (A ⇒ B) n m) → M · N ≡ M ·′ N
·-·′ M N = begin
    ∷ᵥⁿ (mapₕ ([_] N) M)    ≡⟨ ≡.cong ∷ᵥⁿ (columns-∷ₕⁿ (mapₕ ([_] N) M)) ⟨
    ∷ₕⁿ (mapₕ ([_] N) M) ᵀ  ≡⟨ ≡.cong _ᵀ (-[-]ᵀ M N) ⟨
    ∷ᵥⁿ (mapᵥ (M [_]) N) ᵀ  ≡⟨ ∷ᵥⁿ-ᵀ (mapᵥ (M [_]) N) ⟩
    ∷ₕⁿ (mapᵥ (M [_]) N)    ∎
  where
    open ≡-Reasoning

opaque

  unfolding OT._[_] Matrix

  ·-[] : (M : Matrix (B ⇒ C) n m) (N : Matrix (C ⇒ D) m p) (V : Vec (A ⇒ B) n) → (N · M) [ V ] ≊ N [ M [ V ] ]
  ·-[] {p = zero} M [] V = PW.[]
  ·-[] {p = suc p} M (N₀ ∷ N) V = []-∙ N₀ M V PW.∷ ·-[] M N V

opaque

  unfolding OT.[_]_ Matrix _≋_

  []-· : (V : Vec (C ⇒ D) p) (M : Matrix (A ⇒ B) n m) (N : Matrix (B ⇒ C) m p) → [ V ] (N · M) ≊ [ [ V ] N ] M
  []-· V M N = begin
      [ V ] (map ([_] M) N)           ≡⟨ ≡.cong (map (V ∙_)) (-[-]ᵀ N M) ⟨
      map (V ∙_) (map (N [_]) (M ᵀ))  ≡⟨ map-∘ (V ∙_) (N [_]) (M ᵀ) ⟨
      map (λ h → V ∙ N [ h ]) (M ᵀ)   ≈⟨ PW.map⁺ (λ {W} ≋W → Equiv.trans ([]-∙ V N W) (∙-cong {v₁ = V} ≊.refl (-[-]-cong N ≋W))) {xs = M ᵀ} ≋.refl ⟨
      map ([ V ] N ∙_) (M ᵀ)          ∎
    where
      open ≈-Reasoning (Vectorₛ _)

opaque

  unfolding _∥_

  ·-∥
      : (M : Matrix (B ⇒ C) p q)
        (N : Matrix (A ⇒ B) m p)
        (P : Matrix (A ⇒ B) n p)
      → M · (N ∥ P) ≡ M · N ∥ M · P
  ·-∥ {C} {D} {A} {B} [] N P = ≡.refl
  ·-∥ {C} {D} {A} {B} (M₀ ∷ M) N P = ≡.cong₂ _∷_ ([-]--∥ M₀ N P) (·-∥ M N P)

opaque

  unfolding _≑_

  ≑-· : (M : Matrix (B ⇒ C) n p)
        (N : Matrix (B ⇒ C) n q)
        (P : Matrix (A ⇒ B) m n)
      → (M ≑ N) · P ≡ (M · P) ≑ (N · P)
  ≑-· [] N P = ≡.refl
  ≑-· (M₀ ∷ M) N P = ≡.cong ([ M₀ ] P ∷_) (≑-· M N P)

opaque

  unfolding OC._[+]_ Matrix

  ∥-·-≑
      : (W : Matrix (B ⇒ C) n p)
        (X : Matrix (B ⇒ C) m p)
        (Y : Matrix (A ⇒ B) q n)
        (Z : Matrix (A ⇒ B) q m)
      → (W ∥ X) · (Y ≑ Z) ≋ (W · Y) [+] (X · Z)
  ∥-·-≑ [] [] Y Z = PW.[]
  ∥-·-≑ {C = C} {n = n} {m = m} {A = A} (W₀ ∷ W) (X₀ ∷ X) Y Z = [++]-≑ W₀ X₀ Y Z PW.∷ ∥-·-≑ W X Y Z
    where
      open ≈-Reasoning (Matrixₛ {A} {C} n m)

≑-·-∥
    : (W : Matrix (B ⇒ C) n m)
      (X : Matrix (B ⇒ C) n p)
      (Y : Matrix (A ⇒ B) q n)
      (Z : Matrix (A ⇒ B) r n)
    → (W ≑ X) · (Y ∥ Z) ≡ (W · Y) ∥ (W · Z) ≑ (X · Y) ∥ (X · Z)
≑-·-∥ W X Y Z = begin
    (W ≑ X) · (Y ∥ Z)             ≡⟨ ≑-· W X (Y ∥ Z) ⟩
    W · (Y ∥ Z) ≑ X · (Y ∥ Z)     ≡⟨ ≡.cong₂ _≑_ (·-∥ W Y Z) (·-∥ X Y Z) ⟩
    W · Y ∥ W · Z ≑ X · Y ∥ X · Z ∎
  where
    open ≡-Reasoning

opaque

  unfolding _≋_

  ·-resp-≋ : {X X′ : Matrix (B ⇒ C) n p} {Y Y′ : Matrix (A ⇒ B) m n} → X ≋ X′ → Y ≋ Y′ → X · Y ≋ X′ · Y′
  ·-resp-≋ ≋X ≋Y = PW.map⁺ (λ {_} {y} ≋V → [-]--cong ≋V ≋Y) ≋X

  ·-assoc : {f : Matrix (A ⇒ B) n m} {g : Matrix (B ⇒ C) m p} {h : Matrix (C ⇒ D) p q} → (h · g) · f ≋ h · g · f
  ·-assoc {f = f} {g} {h} = begin
      map ([_] f) (map ([_] g) h) ≡⟨ map-∘ ([_] f) ([_] g) h ⟨
      map (λ v → [ [ v ] g ] f) h ≈⟨ PW.map⁺ (λ {x} x≊y → ≊.trans ([]-· x f g) ([-]--cong ([-]--cong x≊y ≋.refl) ≋.refl)) {xs = h} ≋.refl ⟨
      map (λ v → [ v ] (g · f)) h ∎
    where
      open ≈-Reasoning (Matrixₛ _ _)

  ·-Iˡ : {f : Matrix (A ⇒ B) n m} → I · f ≋ f
  ·-Iˡ {f = f} = begin
      I · f               ≡⟨ ·-·′ I f ⟩
      map (I [_]) (f ᵀ) ᵀ ≈⟨ ᵀ-cong (PW.map⁺ (λ {x} ≊V → ≊.trans (I[-] x) ≊V) {xs = f ᵀ} ≋.refl) ⟩
      map idf (f ᵀ) ᵀ     ≡⟨ ≡.cong (_ᵀ) (map-id (f ᵀ)) ⟩
      f ᵀ ᵀ               ≡⟨ f ᵀᵀ ⟩
      f                   ∎
    where
      open ≈-Reasoning (Matrixₛ _ _)

  ·-Iʳ : {f : Matrix (A ⇒ B) n m} → f · I ≋ f
  ·-Iʳ {f = f} = begin
      f · I               ≡⟨ ·-·′ f I ⟩
      map (f [_]) (I ᵀ) ᵀ ≈⟨ ᵀ-cong (≋.reflexive (≡.cong (map (f [_])) Iᵀ)) ⟩
      map (f [_]) I ᵀ     ≈⟨ ᵀ-cong (map--[-]-I f) ⟩
      f ᵀ ᵀ               ≡⟨ f ᵀᵀ ⟩
      f ∎
    where
      open ≈-Reasoning (Matrixₛ _ _)

opaque

  unfolding OC.𝟎 _≋_

  ·-𝟎ʳ : (M : Matrix (B ⇒ C) n m) → M · 𝟎 {A} {B} {p} ≋ 𝟎
  ·-𝟎ʳ [] = ≋.refl
  ·-𝟎ʳ (M₀ ∷ M) = begin
      [ M₀ ] 𝟎 ∷ M · 𝟎  ≈⟨ [-]-𝟎 M₀ PW.∷ ·-𝟎ʳ M ⟩
      ⟨0⟩ ∷ 𝟎           ∎
    where
      open ≈-Reasoning (Matrixₛ _ _)

  ·-𝟎ˡ : (M : Matrix (A ⇒ B) n m) → 𝟎 {B} {C} {m} {p} · M ≋ 𝟎
  ·-𝟎ˡ {p = zero} M = PW.[]
  ·-𝟎ˡ {p = suc p} M = [⟨0⟩]- M PW.∷ ·-𝟎ˡ M

·-[+]ˡ
    : (W : Matrix (B ⇒ C) m p)
      (Y Z : Matrix (A ⇒ B) n m)
    → W · (Y [+] Z) ≋ (W · Y) [+] (W · Z)
·-[+]ˡ {p = p} {n = n} W Y Z = begin
    W · (Y [+] Z)               ≈⟨ ·-resp-≋ ≋.refl ([+]-cong ·-Iˡ ·-Iˡ) ⟨
    W · ((I · Y) [+] (I · Z))   ≈⟨ ·-resp-≋ ≋.refl (∥-·-≑ I I Y Z) ⟨
    W · (I ∥ I) · (Y ≑ Z)       ≈⟨ ·-assoc ⟨
    (W · (I ∥ I)) · (Y ≑ Z)     ≡⟨ ≡.cong (_· (Y ≑ Z)) (·-∥ W I I) ⟩
    (W · I ∥ W · I) · (Y ≑ Z)   ≈⟨ ·-resp-≋ (∥-cong ·-Iʳ ·-Iʳ) ≋.refl ⟩
    (W ∥ W) · (Y ≑ Z)           ≈⟨ ∥-·-≑ W W Y Z ⟩
    (W · Y) [+] (W · Z)         ∎
  where
    open ≈-Reasoning (Matrixₛ n p)

·-[+]ʳ
    : (W : Matrix (A ⇒ B) n m)
      (Y Z : Matrix (B ⇒ C) m p)
    → (Y [+] Z) · W ≋ (Y · W) [+] (Z · W)
·-[+]ʳ {n = n} {p = p} W Y Z = begin
    (Y [+] Z) · W                 ≈⟨ ·-resp-≋ ([+]-cong ·-Iʳ ·-Iʳ) ≋.refl ⟨
    ((Y · I) [+] (Z · I)) · W     ≈⟨ ·-resp-≋ (∥-·-≑ Y Z I I) ≋.refl ⟨
    ((Y ∥ Z) · (I ≑ I)) · W       ≈⟨ ·-assoc ⟩
    (Y ∥ Z) · ((I ≑ I) · W)       ≡⟨ ≡.cong ((Y ∥ Z) ·_) (≑-· I I W) ⟩
    (Y ∥ Z) · ((I · W) ≑ (I · W)) ≈⟨ ·-resp-≋ ≋.refl (≑-cong ·-Iˡ ·-Iˡ) ⟩
    (Y ∥ Z) · (W ≑ W)             ≈⟨ ∥-·-≑ Y Z W W ⟩
    (Y · W) [+] (Z · W)           ∎
  where
    open ≈-Reasoning (Matrixₛ n p)
