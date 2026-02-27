import Nominal.Basic.Supports

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Type*}

open Finperm

/-- An object is called *equivariant* if it is fixed under all permutations of names. -/
def Equivariant (𝔸 : Type*) [DecidableEq 𝔸] {α : Sort*} [HasPerm 𝔸 α] (x : α) :=
  ∀ π : Finperm 𝔸, π ⬝ x = x

structure EquivariantMap (𝔸 α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β] where
  /-- The underlying function. -/
  protected toFun : α → β
  /-- The proposition that the function commutes with permutation. -/
  protected map_perm' : ∀ (π : Finperm 𝔸), ∀ x, toFun (π ⬝ x) = π ⬝ toFun x

notation:25 (name := «EquivariantMapNotation») α " →ₑ[" 𝔸:25 "] " β:0 => EquivariantMap 𝔸 α β

structure LinearMap (𝔸 α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends EquivariantMap 𝔸 α β where
  /-- The proposition that this function reflects supports. -/
  protected supports_of_toFun_supports' : ∀ (x : α), ∀ (s : Finset 𝔸),
    Supports s (toFun x) → Supports s x

notation:25 (name := «LinearMapNotation») α " →ₗ[" 𝔸:25 "] " β:0 => LinearMap 𝔸 α β

structure LinearEquiv (𝔸 α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β] extends α →ₑ[𝔸] β, α ≃ β

notation:25 (name := «LinearEquivNotation») α " ≃[" 𝔸:25 "] " β:0 => LinearEquiv 𝔸 α β

class EquivariantClass (F 𝔸 : Type*) (α β : outParam Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends FunLike F α β where
  map_perm : ∀ (f : F), ∀ (π : Finperm 𝔸), ∀ (x : α), f (π ⬝ x) = π ⬝ f x

export EquivariantClass (map_perm)

attribute [simp] map_perm

class LinearClass (F 𝔸 : Type*) (α β : outParam Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends EquivariantClass F 𝔸 α β where
  supports_of_toFun_supports : ∀ (f : F), ∀ (x : α), ∀ (s : Finset 𝔸),
    Supports s (f x) → Supports s x

export LinearClass (supports_of_toFun_supports)

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : EquivariantClass (α →ₑ[𝔸] β) 𝔸 α β where
  coe := EquivariantMap.toFun
  coe_injective' := by rintro ⟨⟩ ⟨⟩ rfl; rfl
  map_perm := EquivariantMap.map_perm'

omit [DecidableEq 𝔸] in
@[ext]
theorem EquivariantMap.ext [HasPerm 𝔸 α] [HasPerm 𝔸 β] {e₁ e₂ : α →ₑ[𝔸] β} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.coe_injective (funext h)

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : LinearClass (α →ₗ[𝔸] β) 𝔸 α β where
  coe f := f.toFun
  coe_injective' := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    cases EquivariantMap.ext (congr_fun h)
    rfl
  map_perm f := EquivariantMap.map_perm' f.toEquivariantMap
  supports_of_toFun_supports f := f.supports_of_toFun_supports'

omit [DecidableEq 𝔸] in
@[ext]
theorem LinearMap.ext [HasPerm 𝔸 α] [HasPerm 𝔸 β] {e₁ e₂ : α →ₗ[𝔸] β} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.coe_injective (funext h)

omit [DecidableEq 𝔸] in
theorem Supports.apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    {x : α} {s : Finset 𝔸} (h : Supports s x) :
    Supports s (f x) := by
  intro π hπ
  rw [← map_perm, h π hπ]

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : EquivLike (α ≃[𝔸] β) α β where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv'
  right_inv f := f.right_inv'
  coe_injective' := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h rfl
    cases EquivariantMap.ext (congr_fun h)
    rfl

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : EquivariantClass (α ≃[𝔸] β) 𝔸 α β where
  map_perm f := EquivariantMap.map_perm' f.toEquivariantMap

def LinearEquiv.symm [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) : β ≃[𝔸] α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_perm' π x := by
    rw [← EquivLike.apply_eq_iff_eq e, map_perm]
    erw [EquivLike.apply_inv_apply, EquivLike.apply_inv_apply]

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.toFun_eq_coe [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) :
    e.toFun = e :=
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.invFun_eq_symm_coe [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) :
    e.invFun = e.symm :=
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.symm_apply_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) (x : α) :
    e.symm (e x) = x :=
  e.left_inv x

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.apply_symm_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) (y : β) :
    e (e.symm y) = y :=
  e.right_inv y

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : LinearClass (α ≃[𝔸] β) 𝔸 α β where
  supports_of_toFun_supports e x s hs := by
    have := hs.apply e.symm
    rwa [LinearEquiv.symm_apply_apply] at this
