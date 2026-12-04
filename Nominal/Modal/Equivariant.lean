module

public import Nominal.Basic.Equivariant
public import Nominal.Constructors.Discrete

public section

/-!
# Equivariant modality

The equivariant modality `!` focuses on the elements that have empty support.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Type*}

structure Eqv (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) [HasPerm 𝔸 α] where
  val' : α
  prop' : Equivariant 𝔸 val'

instance [HasPerm 𝔸 α] : Nominal 𝔸 (Eqv 𝔸 α) := discreteNominal 𝔸 (Eqv 𝔸 α)
instance [HasPerm 𝔸 α] : IsDiscrete 𝔸 (Eqv 𝔸 α) := discreteNominal_isDiscrete

@[expose]
def Eqv.val [HasPerm 𝔸 α] : Eqv 𝔸 α →ₗ[𝔸] α where
  toFun x := x.val'
  map_perm' π x := (x.prop' π).symm
  supports_of_map_supports' := by simp

theorem Eqv.prop [HasPerm 𝔸 α] (x : Eqv 𝔸 α) :
    Equivariant 𝔸 x.val :=
  x.prop'

@[simp]
theorem Eqv.val_mk [HasPerm 𝔸 α] (x : α) (h : Equivariant 𝔸 x) :
    val ⟨x, h⟩ = x :=
  rfl

@[simp]
theorem Eqv.supp_val [Infinite 𝔸] [Nominal 𝔸 α] (x : Eqv 𝔸 α) :
    supp (𝔸 := 𝔸) (val x) = ∅ :=
  x.prop.supp_eq_empty

@[ext]
theorem Eqv.ext [HasPerm 𝔸 α] {x y : Eqv 𝔸 α} (h : val x = val y) : x = y := by
  cases x; cases h; rfl

@[expose]
def Eqv.map [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    Eqv 𝔸 α →ₗ[𝔸] Eqv 𝔸 β where
  toFun x := ⟨f x.val, x.prop.apply f⟩
  map_perm' := by simp
  supports_of_map_supports' := by simp

@[simp]
theorem Eqv.map_val [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) (x : Eqv 𝔸 α) :
    val (Eqv.map f x) = f (val x) :=
  rfl

@[expose]
def Eqv.dup [HasPerm 𝔸 α] :
    Eqv 𝔸 α →ₗ[𝔸] Eqv 𝔸 (Eqv 𝔸 α) where
  toFun x := ⟨x, by simp⟩
  map_perm' := by simp
  supports_of_map_supports' := by simp

@[expose]
def Eqv.equiv [HasPerm 𝔸 α] [IsDiscrete 𝔸 α] :
    Eqv 𝔸 α ≃[𝔸] α where
  toFun x := x.val
  invFun x := ⟨x, by simp⟩
  map_perm' := by simp
