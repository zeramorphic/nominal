module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Nominal.Category.Monoidal
public import Nominal.Category.Synonyms
public import Nominal.Structure.TensorCotensor

@[expose] public section

/-!
# Linearly distributive categories
-/

open CategoryTheory MonoidalCategory

namespace AltMonoidalCategory

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategoryStruct (Cot 𝒞)]

abbrev tensorObj (X Y : 𝒞) : 𝒞 :=
  Cot.ofCot (MonoidalCategoryStruct.tensorObj (Cot.cot X) (Cot.cot Y))

abbrev whiskerLeft (X : 𝒞) {Y₁ Y₂ : 𝒞} (f : Y₁ ⟶ Y₂) : tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  Cot.ofCot (MonoidalCategoryStruct.whiskerLeft (Cot.cot X) (Cot.cot f))

abbrev whiskerRight {X₁ X₂ : 𝒞} (f : X₁ ⟶ X₂) (Y : 𝒞) : tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  Cot.ofCot (MonoidalCategoryStruct.whiskerRight (Cot.cot f) (Cot.cot Y))

abbrev tensorHom {X₁ Y₁ X₂ Y₂ : 𝒞} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  Cot.ofCot (MonoidalCategoryStruct.tensorHom (X₁ := Cot.cot X₁) (Cot.cot f) (Cot.cot g))

variable (𝒞) in
abbrev tensorUnit : 𝒞 :=
  Cot.ofCot (MonoidalCategoryStruct.tensorUnit (Cot 𝒞))

abbrev associator : ∀ X Y Z : 𝒞, tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  λ X Y Z ↦ Cot.ofIso (MonoidalCategoryStruct.associator (Cot.cot X) (Cot.cot Y) (Cot.cot Z))

abbrev leftUnitor : ∀ X : 𝒞, tensorObj (tensorUnit 𝒞) X ≅ X :=
  λ X ↦ Cot.ofIso (MonoidalCategoryStruct.leftUnitor (Cot.cot X))

abbrev rightUnitor : ∀ X : 𝒞, tensorObj X (tensorUnit 𝒞) ≅ X :=
  λ X ↦ Cot.ofIso (MonoidalCategoryStruct.rightUnitor (Cot.cot X))

scoped infixr:70 " ⅋ " => tensorObj
scoped infixr:81 " ◁' " => whiskerLeft
scoped infixl:81 " ▷' " => whiskerRight
scoped infixr:70 " ⊗ₘ' " => tensorHom
scoped notation "𝟙' " C:arg => tensorUnit C
scoped notation "α'" => associator
scoped notation "λ'" => leftUnitor
scoped notation "ρ'" => rightUnitor

end AltMonoidalCategory

open AltMonoidalCategory

/--
A *linearly distributive* category is one that admits two monoidal structures with a
distribution between them. They are used to model full intuitionistic linear logic.

We use a symmetric version of the definition from Cockett and Seely's 1997 paper
"Weakly distributive categories". Concretely, we only write the equations for `δ_L^L`,
and derive the others.
-/
class LinearlyDistributive (𝒞 : Type*)
    [Category 𝒞] [MonoidalCategory 𝒞] [MonoidalCategory (Cot 𝒞)]
    [SymmetricCategory 𝒞] [SymmetricCategory (Cot 𝒞)] where
  distributor (A B C : 𝒞) : A ⊗ (B ⅋ C) ⟶ (A ⊗ B) ⅋ C
  -- TODO: naturality
  /-- Cockett-Seely axiom 5. -/
  distributor_leftUnitor {A B : 𝒞} :
    distributor (𝟙_ 𝒞) A B ≫ ((λ_ A).hom ▷' B) = (λ_ (A ⅋ B)).hom
  /-- Cockett-Seely axiom 8. -/
  distributor_rightUnitor {A B : 𝒞} :
    distributor A B (𝟙' 𝒞) ≫ (ρ' (A ⊗ B)).hom = A ◁ (ρ' B).hom
  /-- Cockett-Seely axiom 9. -/
  distributor_assocTensor {A B C D : 𝒞} :
    distributor (A ⊗ B) C D ≫ ((α_ A B C).hom ▷' D) =
    (α_ A B (C ⅋ D)).hom ≫ (A ◁ distributor B C D) ≫ distributor A (B ⊗ C) D
  /-- Cockett-Seely axiom 12. -/
  distributor_assocCotensor {A B C D : 𝒞} :
    distributor A (B ⅋ C) D ≫ (distributor A B C ▷' D) ≫ (α' (A ⊗ B) C D).hom =
    (A ◁ (α' B C D).hom) ≫ distributor A B (C ⅋ D)

universe u u₀
open CategoryTheory ConcreteCategory

variable {𝔸 : Type u₀} [CInfinite 𝔸] [LinearOrder 𝔸]

instance : MonoidalCategory (Cot (LinearCat.{u} 𝔸)) where
  tensorObj A B := Cot.cot ⟨A.ofCot ⅋[𝔸] B.ofCot⟩
  tensorUnit := Cot.cot ⟨PUnit⟩
  whiskerLeft A B₁ B₂ f := Cot.cot ⟨Cotensor.second f.ofCot.hom⟩
  whiskerRight {A₁ A₂} f B := Cot.cot ⟨Cotensor.first f.ofCot.hom⟩
  associator A B C := Cot.mkIso (LinearCat.mkIso Cotensor.assoc)
  leftUnitor A := Cot.mkIso (LinearCat.mkIso Cotensor.leftUnit)
  rightUnitor A := Cot.mkIso (LinearCat.mkIso Cotensor.rightUnit)
  tensorHom_comp_tensorHom := sorry
  associator_naturality := sorry
  pentagon := sorry
  leftUnitor_naturality := sorry
  rightUnitor_naturality := sorry
  triangle := sorry

instance : SymmetricCategory (Cot (LinearCat.{u} 𝔸)) where
  braiding A B := Cot.mkIso (LinearCat.mkIso Cotensor.symm)
  braiding_naturality_left := sorry
  braiding_naturality_right := sorry
  hexagon_forward := sorry
  hexagon_reverse := sorry
  symmetry := sorry

instance : LinearlyDistributive (LinearCat 𝔸) where
  distributor A B C := ⟨linearDistrib⟩
  distributor_leftUnitor := sorry
  distributor_rightUnitor := sorry
  distributor_assocTensor := sorry
  distributor_assocCotensor := sorry
