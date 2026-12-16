module

public import Nominal.Basic.Nominal
public import Nominal.Basic.Map
import Mathlib.Tactic.TypeStar

public section

/-!
# Function types

In this file, we define the nominal set structure on function types,
and then on equivariant and linear maps.
The structure on equivariant and linear maps is discrete, precisely
because the elements are already equivariant.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Type*}

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α → β) where
  perm π f x := π ⬝ f (π⁻¹ ⬝ x)
  one_perm _ := by ext; simp
  mul_perm _ _ _ := by ext; simp

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α →ₑ[𝔸] β) where
  perm _ f := {
    toFun := f
    map_perm' := by simp
  }
  one_perm _ := by ext; simp
  mul_perm _ _ _ := by ext; simp

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α →ₗ[𝔸] β) where
  perm _ f := {
    toFun := f
    map_perm' := by simp
    supports_of_map_supports' x s hs := supports_of_map_supports f x s hs
  }
  one_perm _ := by ext; simp
  mul_perm _ _ _ := by ext; simp

@[simp]
theorem Function.perm_apply [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α → β) (π : Finperm 𝔸) (x : α) :
    (π ⬝ f) x = π ⬝ f (π⁻¹ ⬝ x) :=
  rfl

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : Nominal 𝔸 (α →ₑ[𝔸] β) where
  finsupp f := {
    supp := ∅
    supports := by intro _ _; ext; rfl
    isBot := by intro _ _ _; contradiction
  }

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : Nominal 𝔸 (α →ₗ[𝔸] β) where
  finsupp f := {
    supp := ∅
    supports := by intro _ _; ext; rfl
    isBot := by intro _ _ _; contradiction
  }
