module

public import Nominal.Basic.Equivariant
public import Nominal.Constructors.Tensor

public section

/-!
# Separated monoids

A monoid object in the category of nominal sets and linear maps is called a *separated monoid*.
The key fact is that generalised abstraction `[α](-)` over a separated monoid is a monad.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α : Type*}

class SepMul (𝔸 : Type*) [DecidableEq 𝔸] (α : Type*) [MulPerm 𝔸 α] where
  sepMul : α ⊗[𝔸] α →ₗ[𝔸] α

export SepMul (sepMul)

class SepUnit (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) [HasPerm 𝔸 α] where
  sepUnit' : α
  sepUnit'_equivariant : Equivariant 𝔸 sepUnit'

@[expose]
def sepUnit [MulPerm 𝔸 α] [SepUnit 𝔸 α] : PUnit →ₗ[𝔸] α where
  toFun _ := SepUnit.sepUnit' 𝔸
  map_perm' π x := (SepUnit.sepUnit'_equivariant π).symm
  supports_of_map_supports' := by simp

/-- A typeclass for *separated monoids*, which are the internal monoids to the monoidal category
`(Nom, ⊗[𝔸])`. -/
class SepMonoid (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (α : Type*) [Nominal 𝔸 α]
    extends SepMul 𝔸 α, SepUnit 𝔸 α where
  sepUnit_sepMul (x : α) : sepMul ((Tensor.leftUnit.{0}.symm x).firstₗ sepUnit) = x
  sepMul_sepUnit (x : α) : sepMul ((Tensor.rightUnit.{0}.symm x).secondₗ sepUnit) = x
  sepMul_assoc (x : (α ⊗[𝔸] α) ⊗[𝔸] α) :
    sepMul (x.firstₗ sepMul) = sepMul ((Tensor.assoc x).secondₗ sepMul)

instance [Infinite 𝔸] {α : Type*} [DecidableEq α] [Nominal 𝔸 α] :
    SepMul 𝔸 (Finset α) where
  sepMul := {
    toFun x := Tensor.fst x ∪ Tensor.snd x
    map_perm' π x := by ext; simp
    supports_of_map_supports' x s := by
      simp only [supports_iff, supports_iff, Tensor.supp_eq,
        Finset.supp_eq, Finset.subset_iff, Finset.mem_biUnion, Finset.mem_union]
      grind
  }

@[simp]
theorem Finset.sepMul [Infinite 𝔸] {α : Type*} [DecidableEq α] [Nominal 𝔸 α]
    (x : Finset α ⊗[𝔸] Finset α) : sepMul x = x.fst ∪ x.snd :=
  rfl

instance [Infinite 𝔸] {α : Type*} [DecidableEq α] [Nominal 𝔸 α] :
    SepUnit 𝔸 (Finset α) where
  sepUnit' := ∅
  sepUnit'_equivariant _ := rfl

@[simp]
theorem Finset.sepUnit [Infinite 𝔸] {α : Type*} [DecidableEq α] [Nominal 𝔸 α] (u : PUnit) :
    sepUnit (𝔸 := 𝔸) u = (∅ : Finset α) :=
  rfl

open Tensor in
instance [Infinite 𝔸] {α : Type*} [DecidableEq α] [Nominal 𝔸 α] :
    SepMonoid 𝔸 (Finset α) where
  sepUnit_sepMul := by simp
  sepMul_sepUnit := by simp
  sepMul_assoc := by simp
