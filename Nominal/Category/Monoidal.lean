import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Nominal.Constructors.InternalLinearMap
import Nominal.Category.Nominal

/-!
# Monoidal category structure

In this file, we prove the symmetric monoidal structure on `NominalCat` and `LinearCat`.
We additionally prove the closed structure on `LinearCat`.
-/

open CategoryTheory

universe u u₀

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

instance : MonoidalCategory (NominalCat 𝔸) where
  tensorObj α β := .of (α ⊗[𝔸] β)
  whiskerLeft α β γ f := Tensor.secondₑ (𝔸 := 𝔸) f
  whiskerRight f α := Tensor.firstₑ (𝔸 := 𝔸) f
  tensorHom f g := Tensor.mapₑ f g
  tensorUnit := .of PUnit
  associator _ _ _ := NominalCat.mkIso Tensor.assoc
  leftUnitor _ := NominalCat.mkIso Tensor.leftUnit
  rightUnitor _ := NominalCat.mkIso Tensor.rightUnit

instance : SymmetricCategory (NominalCat 𝔸) where
  braiding _ _ := NominalCat.mkIso Tensor.symm

instance : MonoidalCategory (LinearCat 𝔸) where
  tensorObj α β := .of (α ⊗[𝔸] β)
  whiskerLeft α β γ f := Tensor.secondₗ (𝔸 := 𝔸) f
  whiskerRight f α := Tensor.firstₗ (𝔸 := 𝔸) f
  tensorHom f g := Tensor.mapₗ f g
  tensorUnit := .of PUnit
  associator _ _ _ := LinearCat.mkIso Tensor.assoc
  leftUnitor _ := LinearCat.mkIso Tensor.leftUnit
  rightUnitor _ := LinearCat.mkIso Tensor.rightUnit

instance : SymmetricCategory (LinearCat 𝔸) where
  braiding _ _ := LinearCat.mkIso Tensor.symm

instance (α : LinearCat.{max u u₀} 𝔸) : Closed α where
  rightAdj := {
    obj β := .of (α →ᵢₗ[𝔸] β)
    map {β γ} := InternalLinearMap.postcomp
  }
  adj := {
    unit := {
      app β := InternalLinearMap.curryEquiv (.refl _)
      naturality {β γ} f := by
        apply LinearMap.ext
        intro x
        apply InternalLinearMap.ext _ _
        · erw [InternalLinearMap.curry_supp]
          conv_rhs => erw [InternalLinearMap.curry_supp, InternalLinearMap.curry_supp]
          exact supp_apply_eq f x
        · intros
          rfl
    }
    counit := {
      app β := InternalLinearMap.curryEquiv.symm (.refl _)
    }
  }

instance : MonoidalClosed (LinearCat 𝔸) where
