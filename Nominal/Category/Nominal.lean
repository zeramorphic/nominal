import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Nominal.Basic.Nominal

open CategoryTheory

variable {𝔸 : Type*} [DecidableEq 𝔸]

structure NominalCat.{u} (𝔸 : Type*) [DecidableEq 𝔸] where
  α : Type u
  [str : Nominal 𝔸 α]

structure LinearCat.{u} (𝔸 : Type*) [DecidableEq 𝔸] where
  α : Type u
  [str : Nominal 𝔸 α]

@[simps]
def NominalCat.of (α : Type*) [Nominal 𝔸 α] : NominalCat 𝔸 where
  α := α

instance : CoeSort (NominalCat 𝔸) Type* where
  coe α := α.α

@[simp]
theorem NominalCat.coe_mk (α : Type*) [Nominal 𝔸 α] :
    (⟨α⟩ : NominalCat 𝔸) = α :=
  rfl

instance (α : NominalCat 𝔸) : Nominal 𝔸 α :=
  α.str

@[simps]
def LinearCat.of (α : Type*) [Nominal 𝔸 α] : LinearCat 𝔸 where
  α := α

instance : CoeSort (LinearCat 𝔸) Type* where
  coe α := α.α

instance (α : LinearCat 𝔸) : Nominal 𝔸 α :=
  α.str

@[simp]
theorem LinearCat.coe_mk (α : Type*) [Nominal 𝔸 α] :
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

@[simp]
theorem NominalCat.id_apply (α : NominalCat 𝔸) (x : α) :
    (show α →ₑ[𝔸] α from 𝟙 α) x = x :=
  rfl

@[simp]
theorem NominalCat.comp_apply {α β γ : NominalCat 𝔸} (f : α ⟶ β) (g : β ⟶ γ) (x : α) :
    (show α →ₑ[𝔸] γ from f ≫ g) x = (show β →ₑ[𝔸] γ from g) ((show α →ₑ[𝔸] β from f) x) :=
  rfl

@[simp]
theorem LinearCat.id_apply (α : LinearCat 𝔸) (x : α) :
    (show α →ₗ[𝔸] α from 𝟙 α) x = x :=
  rfl

@[simp]
theorem LinearCat.comp_apply {α β γ : LinearCat 𝔸} (f : α ⟶ β) (g : β ⟶ γ) (x : α) :
    (show α →ₗ[𝔸] γ from f ≫ g) x = (show β →ₗ[𝔸] γ from g) ((show α →ₗ[𝔸] β from f) x) :=
  rfl

@[simps]
instance NominalCat.instConcreteCategory : ConcreteCategory (NominalCat 𝔸) (· →ₑ[𝔸] ·) where
  hom := id
  ofHom := id

@[simps]
instance LinearCat.instConcreteCategory : ConcreteCategory (LinearCat 𝔸) (· →ₗ[𝔸] ·) where
  hom := id
  ofHom := id

@[simps]
def NominalCat.mkIso {α β : NominalCat 𝔸} (f : α ≃[𝔸] β) : α ≅ β where
  hom := f.toEquivariantMap
  inv := f.symm.toEquivariantMap

@[simps]
def LinearCat.mkIso {α β : LinearCat 𝔸} (f : α ≃[𝔸] β) : α ≅ β where
  hom := f.toLinearMap
  inv := f.symm.toLinearMap

instance {α β : NominalCat 𝔸} : EquivariantClass (α ⟶ β) 𝔸 α β :=
  inferInstanceAs (EquivariantClass (α →ₑ[𝔸] β) 𝔸 α β)

instance {α β : LinearCat 𝔸} : LinearClass (α ⟶ β) 𝔸 α β :=
  inferInstanceAs (LinearClass (α →ₗ[𝔸] β) 𝔸 α β)
