module

public import Nominal.Basic.Support
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Sum
-/

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ δ : Type*}

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α ⊕ β) where
  perm π := Sum.map (π ⬝ ·) (π ⬝ ·)
  one_perm := by simp
  mul_perm := by simp

@[expose]
def Sum.inl' [MulPerm 𝔸 α] [MulPerm 𝔸 β] : α →ₗ[𝔸] α ⊕ β where
  toFun := Sum.inl
  map_perm' _ _ := by rfl
  supports_of_map_supports' x s h π hπ := Sum.inl_injective (h π hπ)

@[expose]
def Sum.inr' [MulPerm 𝔸 α] [MulPerm 𝔸 β] : β →ₗ[𝔸] α ⊕ β where
  toFun := Sum.inr
  map_perm' _ _ := by rfl
  supports_of_map_supports' x s h π hπ := Sum.inr_injective (h π hπ)

@[simp]
theorem Sum.perm_inl [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α) (π : Finperm 𝔸) :
    π ⬝ inl (β := β) x = inl (π ⬝ x) :=
  rfl

@[simp]
theorem Sum.perm_inr [MulPerm 𝔸 α] [MulPerm 𝔸 β] (y : β) (π : Finperm 𝔸) :
    π ⬝ inr (α := α) y = inr (π ⬝ y) :=
  rfl

instance [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] : Nominal 𝔸 (α ⊕ β) where
  finsupp x := {
    supp := Sum.elim supp supp x
    supports π hπ := by
      cases x with
      | inl x =>
        simp only [Sum.perm_inl, Sum.inl.injEq]
        apply supp_supports _ π hπ
      | inr y =>
        simp only [Sum.perm_inr, Sum.inr.injEq]
        apply supp_supports _ π hπ
    isBot s a ha := by
      cases x with
      | inl x =>
        apply supp_subset x _ ha
        simp at ha
        intro π hπ
        exact Sum.inl_injective (s.supports π hπ)
      | inr y =>
        apply supp_subset y _ ha
        simp at ha
        intro π hπ
        exact Sum.inr_injective (s.supports π hπ)
  }

def Sum.mapEquiv {α' β' : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 α'] [Nominal 𝔸 β] [Nominal 𝔸 β']
    (e : α ≃[𝔸] α') (f : β ≃[𝔸] β') :
    α ⊕ β ≃[𝔸] α' ⊕ β' where
  toFun := Sum.map e f
  invFun := Sum.map e.symm f.symm
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_perm' := by simp

@[simp]
theorem Sum.supp_inl [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α) :
    supp (𝔸 := 𝔸) (Sum.inl (β := β) x) = supp x :=
  rfl

@[simp]
theorem Sum.supp_inr [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (x : β) :
    supp (𝔸 := 𝔸) (Sum.inr (α := α) x) = supp x :=
  rfl

@[expose]
def Sum.mapₗ [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] [Nominal 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G) :
    α ⊕ γ →ₗ[𝔸] β ⊕ δ where
  toFun := Sum.map f g
  map_perm' := by aesop
  supports_of_map_supports' := by rintro (x | x) <;> simp [supports_iff, supp_apply_eq]

@[simp]
theorem Sum.mapₗ_inl [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] [Nominal 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G) (x : α) :
    mapₗ f g (.inl x) = .inl (f x) :=
  rfl

@[simp]
theorem Sum.mapₗ_inr [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] [Nominal 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G) (x : γ) :
    mapₗ f g (.inr x) = .inr (g x) :=
  rfl
