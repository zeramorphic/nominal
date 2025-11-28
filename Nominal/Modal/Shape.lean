import Nominal.Modal.Flat

open Finperm

variable {𝔸 : Type*} [DecidableEq 𝔸]

def permSetoid (α : Type*) [MulPerm 𝔸 α] : Setoid α where
  r x y := ∃ π : Finperm 𝔸, π ⬝ x = y
  iseqv.refl x := ⟨1, by simp⟩
  iseqv.symm := by rintro x y ⟨π, hπ⟩; use π⁻¹; rw [← hπ, inv_perm_perm]
  iseqv.trans := by rintro x y z ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩; use π₂ * π₁; rw [mul_perm, ← hπ₂, ← hπ₁]

def Shape (𝔸 : Type*) [DecidableEq 𝔸] (α : Type*) [MulPerm 𝔸 α] := Quotient (permSetoid (𝔸 := 𝔸) α)

instance {α : Type*} [MulPerm 𝔸 α] : MulPerm 𝔸 (Shape 𝔸 α) where
  perm _ := id
  one_perm _ := rfl
  mul_perm _ _ _ := rfl

@[simp]
theorem perm_shape {α : Type*} [MulPerm 𝔸 α] (x : Shape 𝔸 α) (π : Finperm 𝔸) : π ⬝ x = x :=
  rfl

@[simp]
theorem perm_shape' {α : Type*} [MulPerm 𝔸 α] (x : α) (π : Finperm 𝔸) :
    (⟦π ⬝ x⟧ : Shape 𝔸 α) = ⟦x⟧ := by
  apply Quotient.sound
  use π⁻¹
  exact inv_perm_perm π x

theorem shape_equivariant {α : Type*} [MulPerm 𝔸 α] (x : Shape 𝔸 α) : Equivariant 𝔸 x :=
  perm_shape x

instance shape_isDiscrete {α : Type*} [MulPerm 𝔸 α] : IsDiscrete 𝔸 (Shape 𝔸 α) :=
  ⟨fun π x => perm_shape x π⟩

instance {α : Type*} [MulPerm 𝔸 α] : Nominal 𝔸 (Shape 𝔸 α) where
  supported x := ⟨∅, fun π _ => perm_shape x π⟩

@[simp]
theorem supp_shape {α : Type*} [MulPerm 𝔸 α] (x : Shape 𝔸 α) :
    supp 𝔸 x = ∅ :=
  Equivariant.supp_eq_empty (shape_equivariant x)

/-! We now describe the adjunction between shape and flat. -/

def toFlat {α β : Type*} [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (f : Shape 𝔸 α → β) (hf : Equivariant 𝔸 f) (x : α) :
    Flat 𝔸 β where
  val := f ⟦x⟧
  equivariant := Equivariant.apply_equivariant_of_isDiscrete hf _

theorem toFlat_equivariant {α β : Type*} [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (f : Shape 𝔸 α → β) (hf : Equivariant 𝔸 f) :
    Equivariant 𝔸 (toFlat f hf) := by
  rw [Function.equivariant_iff]
  simp [toFlat]

def ofShape {α β : Type*} [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (f : α → Flat 𝔸 β) (hf : Equivariant 𝔸 f) : Shape 𝔸 α → β :=
  Quotient.lift (fun x => (f x).val)
    (by rintro x _ ⟨π, rfl⟩; dsimp only; rw [← apply_perm_eq hf]; rfl)

theorem ofShape_equivariant {α β : Type*} [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (f : Shape 𝔸 α → β) (hf : Equivariant 𝔸 f) :
    Equivariant 𝔸 (toFlat f hf) := by
  rw [Function.equivariant_iff]
  simp [toFlat]
