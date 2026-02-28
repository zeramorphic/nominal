import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Nominal.Basic.Nominal

open CategoryTheory

variable {𝔸 : Type*} [DecidableEq 𝔸]

structure NominalCat (𝔸 : Type*) [DecidableEq 𝔸] where
  α : Sort*
  [str : Nominal 𝔸 α]

structure LinearCat (𝔸 : Type*) [DecidableEq 𝔸] where
  α : Sort*
  [str : Nominal 𝔸 α]

@[simps]
def NominalCat.of (α : Sort*) [Nominal 𝔸 α] : NominalCat 𝔸 where
  α := α

instance : CoeSort (NominalCat 𝔸) Sort* where
  coe α := α.α

@[simp]
theorem NominalCat.coe_mk (α : Sort*) [Nominal 𝔸 α] :
    (⟨α⟩ : NominalCat 𝔸) = α :=
  rfl

instance (α : NominalCat 𝔸) : Nominal 𝔸 α :=
  α.str

@[simps]
def LinearCat.of (α : Sort*) [Nominal 𝔸 α] : LinearCat 𝔸 where
  α := α

instance : CoeSort (LinearCat 𝔸) Sort* where
  coe α := α.α

instance (α : LinearCat 𝔸) : Nominal 𝔸 α :=
  α.str

@[simp]
theorem LinearCat.coe_mk (α : Sort*) [Nominal 𝔸 α] :
    (⟨α⟩ : LinearCat 𝔸) = α :=
  rfl

instance : Category (NominalCat 𝔸) where
  Hom α β := α →ₑ[𝔸] β
  id α := .refl α
  comp f g := f.trans g

instance : Category (LinearCat 𝔸) where
  Hom α β := α →ₗ[𝔸] β
  id α := .refl α
  comp f g := f.trans g
