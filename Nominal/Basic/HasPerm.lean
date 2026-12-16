module

public import Nominal.Basic.Finperm
import Mathlib.Tactic.TypeStar

public section

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Type*}

open Finperm

/-- A typeclass for types that have a {lean}`Finperm 𝔸`-action.
We use a different notation `⬝` in order to avoid conflicts with `Pi.perm`. -/
@[ext]
class HasPerm.{u} (𝔸 : Type*) (α : Sort u) where
  /-- Permute this type according to the given finite permutation of names. -/
  perm : Finperm 𝔸 → α → α

@[inherit_doc]
infixr:73 " ⬝ " => HasPerm.perm

/-! We do the same as Mathlib does for {lit}`•`: a trick to help some elaboration problems. -/

@[inherit_doc HasPerm.perm]
macro_rules | `($x ⬝ $y) => `(leftact% HasPerm.perm $x $y)

/-- A typeclass for types that have a lawful {lean}`Finperm 𝔸`-action. -/
@[ext]
class MulPerm.{u} (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort u) extends HasPerm 𝔸 α where
  one_perm : ∀ x : α, (1 : Finperm 𝔸) ⬝ x = x
  mul_perm : ∀ π₁ π₂ : Finperm 𝔸, ∀ x : α, (π₁ * π₂) ⬝ x = π₁ ⬝ π₂ ⬝ x

export MulPerm (one_perm mul_perm)

attribute [simp] one_perm mul_perm

theorem MulPerm.injective {α : Sort*} [MulPerm 𝔸 α] (π : Finperm 𝔸) :
    Function.Injective λ x : α ↦ π ⬝ x := by
  intro x y h
  have := congr_arg (π⁻¹ ⬝ ·) h
  simp only [← mul_perm, inv_mul_cancel, one_perm] at this
  exact this

@[simp]
theorem perm_left_cancel_iff {α : Sort*} [MulPerm 𝔸 α] (π : Finperm 𝔸) (x y : α) :
    π ⬝ x = π ⬝ y ↔ x = y :=
  (MulPerm.injective π).eq_iff

@[simp]
theorem inv_perm_perm {α : Sort*} [MulPerm 𝔸 α] (π : Finperm 𝔸) (x : α) :
    π⁻¹ ⬝ π ⬝ x = x := by
  have := mul_perm π⁻¹ π x
  rw [inv_mul_cancel, one_perm] at this
  rw [← this]

@[simp]
theorem perm_inv_perm {α : Sort*} [MulPerm 𝔸 α] (π : Finperm 𝔸) (x : α) :
    π ⬝ π⁻¹ ⬝ x = x := by
  have := mul_perm π π⁻¹ x
  rw [mul_inv_cancel, one_perm] at this
  rw [← this]

theorem perm_eq_iff_eq_inv_perm {α : Sort*} [MulPerm 𝔸 α] (π : Finperm 𝔸) (x y : α) :
    π ⬝ x = y ↔ x = π⁻¹ ⬝ y := by
  rw [← perm_left_cancel_iff π x (π⁻¹ ⬝ y), perm_inv_perm]

theorem inv_perm_eq_iff {α : Sort*} [MulPerm 𝔸 α] (π : Finperm 𝔸) (x y : α) :
    π⁻¹ ⬝ x = y ↔ x = π ⬝ y := by
  rw [← perm_left_cancel_iff π⁻¹ x (π ⬝ y), inv_perm_perm]
