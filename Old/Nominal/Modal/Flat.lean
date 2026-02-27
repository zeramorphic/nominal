import Nominal.Instances

open Finperm

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-- An equivariant element of `α`. -/
structure Flat (𝔸 : Type*) [DecidableEq 𝔸] (α : Type*) [HasPerm 𝔸 α] where
  val : α
  equivariant : Equivariant 𝔸 val

attribute [coe] Flat.val

instance {α : Type*} [HasPerm 𝔸 α] : CoeOut (Flat 𝔸 α) α where
  coe := Flat.val

@[ext]
theorem Flat.ext {α : Type*} [HasPerm 𝔸 α] {x y : Flat 𝔸 α}
    (h : (x : α) = y) : x = y := by
  cases x; cases h; rfl

theorem Flat.val_injective {α : Type*} [HasPerm 𝔸 α] :
    Function.Injective (Flat.val : Flat 𝔸 α → α) := by
  intro x y h
  cases x
  cases h
  rfl

@[simp]
theorem Flat.val_mk {α : Type*} [HasPerm 𝔸 α] {x : α} {h : Equivariant 𝔸 x} :
    ((⟨x, h⟩ : Flat 𝔸 α) : α) = x :=
  rfl

instance {α : Type*} [HasPerm 𝔸 α] : Nominal 𝔸 (Flat 𝔸 α) where
  perm _ := id
  one_perm _ := rfl
  mul_perm _ _ _ := rfl
  supported _ := ⟨∅, fun _ _ => rfl⟩

@[simp]
theorem perm_flat {α : Type*} [MulPerm 𝔸 α] (x : Flat 𝔸 α) (π : Finperm 𝔸) : π ⬝ x = x :=
  rfl

theorem flat_equivariant {α : Type*} [MulPerm 𝔸 α] (x : Flat 𝔸 α) : Equivariant 𝔸 x :=
  perm_flat x

instance flat_isDiscrete {α : Type*} [MulPerm 𝔸 α] : IsDiscrete 𝔸 (Flat 𝔸 α) :=
  ⟨fun π x => perm_flat x π⟩

@[simp]
theorem supp_flat {α : Type*} [MulPerm 𝔸 α] (x : Flat 𝔸 α) :
    supp 𝔸 x = ∅ :=
  Equivariant.supp_eq_empty (flat_equivariant x)

/-! ## Flat instances for sets -/

theorem Set.range_equivariant {α β : Type*} [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    Equivariant 𝔸 (Set.range : (α → β) → Set β) := by
  intro π
  ext f x
  simp only [Function.perm_def, perm_def, mem_range, inv_inv, perm_left_cancel_iff, mem_setOf_eq]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨π ⬝ y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨π⁻¹ ⬝ y, congr_arg f (perm_inv_perm π y)⟩

instance {α : Type*} [HasPerm 𝔸 α] (s : Flat 𝔸 (Set α)) :
    HasPerm 𝔸 s where
  perm π x := ⟨π ⬝ x, by
    have := congr_arg (x.val ∈ ·) (s.equivariant π⁻¹)
    simp only [Subtype.coe_prop, eq_iff_iff, iff_true] at this
    exact this⟩

@[simp]
theorem Flat.coe_perm {α : Type*} [HasPerm 𝔸 α] (s : Flat 𝔸 (Set α)) (x : s.val) (π : Finperm 𝔸) :
    ((π ⬝ x : s.val) : α) = π ⬝ x :=
  rfl

instance (𝔸 : Type*) [DecidableEq 𝔸] {α : Type*} [MulPerm 𝔸 α] (s : Flat 𝔸 (Set α)) :
    MulPerm 𝔸 s where
  one_perm x := by ext; rw [Flat.coe_perm, one_perm]
  mul_perm π₁ π₂ x := by ext; rw [Flat.coe_perm, mul_perm]; rfl

instance (𝔸 : Type*) [DecidableEq 𝔸] {α : Type*} [Nominal 𝔸 α] (s : Flat 𝔸 (Set α)) :
    Nominal 𝔸 s where
  supported x := by
    obtain ⟨s, hs⟩ := Nominal.supported (𝔸 := 𝔸) x.val
    use s
    intro π h
    ext
    exact hs π h

theorem Flat.val_equivariant {α : Type*} [MulPerm 𝔸 α] (s : Flat 𝔸 (Set α)) :
    Equivariant 𝔸 (Subtype.val : s.val → α) := by
  intro π
  ext x
  simp only [Function.perm_def, coe_perm, perm_inv_perm]
