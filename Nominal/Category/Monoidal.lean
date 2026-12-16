module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Nominal.Constructors.InternalLinearMap
public import Nominal.Category.Nominal
public import Nominal.Constructors.AddProd

@[expose] public section

/-!
# Monoidal category structure

In this file, we prove the symmetric monoidal structure on {lean}`NominalCat` and
{lean}`LinearCat`. We additionally prove the closed structure on {lean}`LinearCat`.
-/

open CategoryTheory MonoidalCategory

universe u u₀

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

instance NominalCat.instMonoidalCategory : MonoidalCategory (NominalCat.{max u u₀} 𝔸) where
  tensorObj α β := .of (α ⊗[𝔸] β)
  whiskerLeft α β γ f := ofHom (Tensor.secondₑ (𝔸 := 𝔸) f.hom)
  whiskerRight f α := ofHom (Tensor.firstₑ (𝔸 := 𝔸) f.hom)
  tensorHom f g := ofHom (Tensor.mapₑ f.hom g.hom)
  tensorUnit := .of PUnit
  associator _ _ _ := NominalCat.mkIso Tensor.assoc
  leftUnitor _ := NominalCat.mkIso Tensor.leftUnit
  rightUnitor _ := NominalCat.mkIso Tensor.rightUnit

instance : SymmetricCategory (NominalCat 𝔸) where
  braiding _ _ := NominalCat.mkIso Tensor.symm

@[simp]
theorem NominalCat.tensorObj {α β : NominalCat 𝔸} :
    (α ⊗ β) = .of (α ⊗[𝔸] β) :=
  rfl

@[simp]
theorem NominalCat.tensorUnit :
    𝟙_ (NominalCat.{max u u₀} 𝔸) = .of PUnit :=
  rfl

@[simp]
theorem NominalCat.whiskerLeft {α β γ : NominalCat 𝔸} (f : β ⟶ γ) :
    (α ◁ f).hom = Tensor.secondₑ f.hom :=
  rfl

@[simp]
theorem NominalCat.whiskerRight {α β γ : NominalCat 𝔸} (f : β ⟶ γ) :
    (f ▷ α).hom = Tensor.firstₑ f.hom :=
  rfl

instance LinearCat.instMonoidalCategory : MonoidalCategory (LinearCat.{max u u₀} 𝔸) where
  tensorObj α β := .of (α ⊗[𝔸] β)
  whiskerLeft α β γ f := ofHom (Tensor.secondₗ (𝔸 := 𝔸) f.hom)
  whiskerRight f α := ofHom (Tensor.firstₗ (𝔸 := 𝔸) f.hom)
  tensorHom f g := ofHom (Tensor.mapₗ f.hom g.hom)
  tensorUnit := .of PUnit
  associator _ _ _ := LinearCat.mkIso Tensor.assoc
  leftUnitor _ := LinearCat.mkIso Tensor.leftUnit
  rightUnitor _ := LinearCat.mkIso Tensor.rightUnit

instance : SymmetricCategory (LinearCat 𝔸) where
  braiding _ _ := LinearCat.mkIso Tensor.symm

@[simp]
theorem LinearCat.tensorObj {α β : LinearCat 𝔸} :
    (α ⊗ β) = .of (α ⊗[𝔸] β) :=
  rfl

@[simp]
theorem LinearCat.tensorUnit :
    𝟙_ (LinearCat.{max u u₀} 𝔸) = .of PUnit :=
  rfl

@[simp]
theorem LinearCat.whiskerLeft {α β γ : LinearCat 𝔸} (f : β ⟶ γ) :
    (α ◁ f).hom = Tensor.secondₗ f.hom :=
  rfl

@[simp]
theorem LinearCat.whiskerRight {α β γ : LinearCat 𝔸} (f : β ⟶ γ) :
    (f ▷ α).hom = Tensor.firstₗ f.hom :=
  rfl

instance LinearCat.instClosed (α : LinearCat.{max u u₀} 𝔸) : Closed α where
  rightAdj := {
    obj β := .of (α →ᵢₗ[𝔸] β)
    map {β γ} f := ofHom (InternalLinearMap.postcomp f.hom)
  }
  adj := Adjunction.mkOfHomEquiv {
    homEquiv β γ := Equiv.trans ConcreteCategory.homEquiv
      ((InternalLinearMap.curryEquiv).trans
          (ConcreteCategory.homEquiv (Y := LinearCat.of (α →ᵢₗ[𝔸] γ))).symm)
  }

instance : MonoidalClosed (LinearCat 𝔸) where

@[simps]
def addProd : LinearCat.{u} 𝔸 ⥤ LinearCat.{u} 𝔸 ⥤ LinearCat.{u} 𝔸 where
  obj A := {
    obj B := ⟨A &[𝔸] B⟩
    map f := ⟨AddProd.second f.hom⟩
  }
  map f := { app B := ⟨AddProd.first f.hom⟩ }
