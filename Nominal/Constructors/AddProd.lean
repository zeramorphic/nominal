module

public import Nominal.Basic.Support
import Aesop.Frontend.Attribute
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Additive product of nominal sets

In this file, we define an additive product operator on nominal sets.
This type has elements {lit}`(x, y) ∈ α × β` where {lit}`supp x = supp y`.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ δ : Type*}

/-- The additive product of nominal sets {lean}`α` and {lean}`β` consists of the
pairs {lit}`x : α` and {lit}`y : β` where {lit}`supp x = supp y`. -/
structure AddProd (𝔸 : Type*) [DecidableEq 𝔸] (α β : Sort*) [HasPerm 𝔸 α] [HasPerm 𝔸 β] where
  fst' : α
  snd' : β
  supports_iff_supports' : ∀ s : Finset 𝔸, Supports s fst' ↔ Supports s snd'

@[inherit_doc] notation:100 α:100 " &[" 𝔸 "] " β:101 => AddProd 𝔸 α β

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α &[𝔸] β) where
  perm π x := ⟨π ⬝ x.fst', π ⬝ x.snd', by
    intro s
    rw [Supports.unperm_iff, Supports.unperm_iff]
    exact x.supports_iff_supports' _⟩
  one_perm := by rintro ⟨x, y⟩; simp
  mul_perm π₁ π₂ := by rintro ⟨x, y⟩; simp

@[expose]
def AddProd.fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] : α &[𝔸] β →ₗ[𝔸] α where
  toFun x := x.fst'
  map_perm' _ _ := rfl
  supports_of_map_supports' := by
    rintro ⟨x, y, h⟩ s hs π hπ
    erw [AddProd.mk.injEq]
    exact ⟨hs π hπ, (h s).mp hs π hπ⟩

@[expose]
def AddProd.snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] : α &[𝔸] β →ₗ[𝔸] β where
  toFun x := x.snd'
  map_perm' _ _ := rfl
  supports_of_map_supports' := by
    rintro ⟨x, y, h⟩ s hs π hπ
    erw [AddProd.mk.injEq]
    exact ⟨(h s).mpr hs π hπ, hs π hπ⟩

theorem AddProd.supports_iff_supports [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α &[𝔸] β) :
    ∀ s : Finset 𝔸, Supports s (fst x) ↔ Supports s (snd x) :=
  x.supports_iff_supports'

@[simp]
theorem AddProd.fst_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α) (y : β)
    (h : ∀ s : Finset 𝔸, Supports s x ↔ Supports s y) :
    fst ⟨x, y, h⟩ = x :=
  rfl

@[simp]
theorem AddProd.snd_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α) (y : β)
    (h : ∀ s : Finset 𝔸, Supports s x ↔ Supports s y) :
    snd ⟨x, y, h⟩ = y :=
  rfl

@[ext, aesop apply safe]
theorem AddProd.ext [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x y : α &[𝔸] β) :
    fst x = fst y → snd x = snd y → x = y := by
  cases x
  cases y
  rintro rfl rfl
  rfl

instance [Infinite 𝔸] [Nominal 𝔸 α] [MulPerm 𝔸 β] : Nominal 𝔸 (α &[𝔸] β) where
  finsupp x := Finsupp.liftNominal (AddProd.fst (𝔸 := 𝔸)) (supp (AddProd.fst x)) rfl

theorem AddProd.supp_fst_eq_supp_snd [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α &[𝔸] β) :
    supp (𝔸 := 𝔸) (fst x) = supp (snd x) := by
  apply subset_antisymm
  · apply supp_subset
    rw [x.supports_iff_supports]
    exact supp_supports (snd x)
  · apply supp_subset
    rw [← x.supports_iff_supports]
    exact supp_supports (fst x)

theorem AddProd.supp_eq_fst [Infinite 𝔸] [Nominal 𝔸 α] [MulPerm 𝔸 β] (x : α &[𝔸] β) :
    supp (𝔸 := 𝔸) x = supp (fst x) :=
  rfl

theorem AddProd.supp_eq_snd [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α &[𝔸] β) :
    supp (𝔸 := 𝔸) x = supp (snd x) := by
  rw [supp_eq_fst, supp_fst_eq_supp_snd]

def AddProd.supportOfSupportsFst [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    {x : α &[𝔸] β} (s : Support 𝔸 (fst x)) :
    Support 𝔸 x where
  supp := s.supp
  supports := supports_of_map_supports _ _ _ s.supports


def AddProd.supportOfSupportsSnd [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    {x : α &[𝔸] β} (s : Support 𝔸 (snd x)) :
    Support 𝔸 x where
  supp := s.supp
  supports := supports_of_map_supports _ _ _ s.supports

@[expose]
def AddProd.mk' [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    (x : α) (y : β) (h : supp (𝔸 := 𝔸) x = supp y) :
    α &[𝔸] β where
  fst' := x
  snd' := y
  supports_iff_supports' := by simp [supports_iff, h]

@[simp]
theorem AddProd.mk'_fst [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    (x : α) (y : β) (h : supp (𝔸 := 𝔸) x = supp y) :
    fst (mk' x y h) = x :=
  rfl

@[simp]
theorem AddProd.mk'_snd [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    (x : α) (y : β) (h : supp (𝔸 := 𝔸) x = supp y) :
    snd (mk' x y h) = y :=
  rfl

theorem AddProd.mk'_perm [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {x : α} {y : β} (h : supp (𝔸 := 𝔸) x = supp y) (π : Finperm 𝔸) :
    π ⬝ mk' x y h = mk' (π ⬝ x) (π ⬝ y) (by simp [h]) :=
  rfl

theorem AddProd.mk'_perm_rev [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {x : α} {y : β} {π : Finperm 𝔸} (h : supp (𝔸 := 𝔸) (π ⬝ x) = supp (π ⬝ y)) :
    mk' (π ⬝ x) (π ⬝ y) h = π ⬝ mk' x y (by simp_all) :=
  rfl

/-!
## Functoriality
-/

/-- Functoriality of additive product in the category of nominal sets and linear maps. -/
@[expose]
def AddProd.map [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G) :
    α &[𝔸] γ →ₗ[𝔸] β &[𝔸] δ where
  toFun x := ⟨f (fst x), g (snd x), by simp [Supports.apply_iff]⟩
  map_perm' := by aesop
  supports_of_map_supports' x s hs := by
    apply supports_of_map_supports (fst (𝔸 := 𝔸))
    simpa [Supports.apply_iff] using hs.apply (fst (𝔸 := 𝔸))

@[simp]
theorem AddProd.map_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α &[𝔸] γ) :
    fst (map f g x) = f (fst x) :=
  rfl

@[simp]
theorem AddProd.map_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α &[𝔸] γ) :
    snd (map f g x) = g (snd x) :=
  rfl

@[expose]
def AddProd.first [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) :
    α &[𝔸] γ →ₗ[𝔸] β &[𝔸] γ where
  toFun x := ⟨f (fst x), snd x, by simp [Supports.apply_iff]⟩
  map_perm' := by aesop
  supports_of_map_supports' x s hs := by
    apply supports_of_map_supports (fst (𝔸 := 𝔸))
    simpa [Supports.apply_iff] using hs.apply (fst (𝔸 := 𝔸))

@[expose]
def AddProd.second [MulPerm 𝔸 α] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [LinearClass G 𝔸 γ δ] (g : G) :
    α &[𝔸] γ →ₗ[𝔸] α &[𝔸] δ where
  toFun x := ⟨fst x, g (snd x), by simp [Supports.apply_iff]⟩
  map_perm' := by aesop
  supports_of_map_supports' x s hs := by
    apply supports_of_map_supports (fst (𝔸 := 𝔸))
    simpa using hs.apply (fst (𝔸 := 𝔸))

/-!
## Monoidal structure
-/

@[expose]
def AddProd.leftUnit [Infinite 𝔸] [Nominal 𝔸 α] :
    Finset 𝔸 &[𝔸] α ≃[𝔸] α where
  toFun := snd
  invFun x := ⟨supp x, x, by simp [Supports.apply_iff]⟩
  map_perm' := by simp
  left_inv := by
    intro x
    ext : 1
    · have := x.supp_fst_eq_supp_snd
      simp only [Finset.supp_eq, Finset.biUnion_supp_name] at this
      exact this.symm
    · rfl

@[expose]
def AddProd.rightUnit [Infinite 𝔸] [Nominal 𝔸 α] :
    α &[𝔸] Finset 𝔸 ≃[𝔸] α where
  toFun := fst
  invFun x := ⟨x, supp x, by simp [Supports.apply_iff]⟩
  map_perm' := by simp
  left_inv := by
    intro x
    ext : 1
    · rfl
    · have := x.supp_fst_eq_supp_snd
      simp only [Finset.supp_eq, Finset.biUnion_supp_name] at this
      exact this

@[expose]
def AddProd.assoc [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] :
    (α &[𝔸] β) &[𝔸] γ ≃[𝔸] α &[𝔸] (β &[𝔸] γ) where
  toFun x := {
    fst' := fst (fst x),
    snd' := ⟨snd (fst x), snd x, by simp [Supports.apply_iff]⟩
    supports_iff_supports' := by
      intro s
      simp only [Supports.apply_iff]
      conv_rhs => rw [← Supports.apply_iff (f := fst (𝔸 := 𝔸))]
      simp only [fst_mk, Supports.apply_iff]
  }
  invFun x := {
    fst' := ⟨fst x, fst (snd x), by simp [Supports.apply_iff]⟩
    snd' := snd (snd x),
    supports_iff_supports' := by
      intro s
      simp only [Supports.apply_iff]
      conv_lhs => rw [← Supports.apply_iff (f := fst (𝔸 := 𝔸))]
      simp only [fst_mk, Supports.apply_iff]
  }
  map_perm' := by aesop

@[expose]
def AddProd.symm [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    α &[𝔸] β ≃[𝔸] β &[𝔸] α where
  toFun x := ⟨snd x, fst x, λ s ↦ (x.supports_iff_supports s).symm⟩
  invFun x := ⟨snd x, fst x, λ s ↦ (x.supports_iff_supports s).symm⟩
  map_perm' := by aesop
