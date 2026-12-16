module

public import Nominal.Constructors.Discrete
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Tensor product of nominal sets

In this file, we define the tensor product of nominal sets, consisting of pairs
{lit}`(x, y) : α × β` for which {lit}`supp x` is disjoint from {lit}`supp y`.
-/

universe u
variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ δ : Type*}

/-- The tensor product of nominal sets {lean}`α` and {lean}`β` consists of the
pairs {given}`x : α` and {given}`y : β` where {lean}`x #[𝔸] y`. -/
structure Tensor (𝔸 : Type*) [DecidableEq 𝔸] (α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β] where
  fst' : α
  snd' : β
  fresh' : fst' #[𝔸] snd'

@[inherit_doc] notation:100 α:100 " ⊗[" 𝔸 "] " β:101 => Tensor 𝔸 α β

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α ⊗[𝔸] β) where
  perm π x := ⟨π ⬝ x.1, π ⬝ x.2, x.fresh'.perm π⟩
  one_perm := by rintro ⟨x, y⟩; simp
  mul_perm π₁ π₂ := by rintro ⟨x, y⟩; simp

@[simp]
theorem Tensor.perm_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α) (y : β) (h : x #[𝔸] y) (π : Finperm 𝔸) :
    π ⬝ (⟨x, y, h⟩ : α ⊗[𝔸] β) = ⟨π ⬝ x, π ⬝ y, h.perm π⟩ :=
  rfl

@[expose]
def Tensor.fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] : α ⊗[𝔸] β →ₑ[𝔸] α where
  toFun x := x.1
  map_perm' _ _ := rfl

@[expose]
def Tensor.snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] : α ⊗[𝔸] β →ₑ[𝔸] β where
  toFun x := x.2
  map_perm' _ _ := rfl

theorem Tensor.fresh [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α ⊗[𝔸] β) :
    (fst x) #[𝔸] (snd x) :=
  x.fresh'

@[simp]
theorem Tensor.fst_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α) (y : β) (h : x #[𝔸] y) :
    fst ⟨x, y, h⟩ = x :=
  rfl

@[simp]
theorem Tensor.snd_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α) (y : β) (h : x #[𝔸] y) :
    snd ⟨x, y, h⟩ = y :=
  rfl

@[ext, aesop apply safe]
theorem Tensor.ext [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x y : α ⊗[𝔸] β) :
    fst x = fst y → snd x = snd y → x = y := by
  cases x
  cases y
  rintro rfl rfl
  rfl

theorem Tensor.supports_of_supports [MulPerm 𝔸 α] [MulPerm 𝔸 β] {s : Finset 𝔸} {x : α ⊗[𝔸] β}
    (h₁ : Supports s (fst x)) (h₂ : Supports s (snd x)) :
    Supports s x := by
  intro π hπ
  ext <;> simp [h₁ π hπ, h₂ π hπ]

@[expose]
def Tensor.support_of_supports [MulPerm 𝔸 α] [MulPerm 𝔸 β] {x : α ⊗[𝔸] β}
    (s₁ : Support 𝔸 (fst x)) (s₂ : Support 𝔸 (snd x)) :
    Support 𝔸 x where
  supp := s₁.supp ∪ s₂.supp
  supports := supports_of_supports
    (s₁.supports.mono Finset.subset_union_left) (s₂.supports.mono Finset.subset_union_right)

instance Tensor.instNominal [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Nominal 𝔸 (α ⊗[𝔸] β) where
  finsupp x := {
    supp := supp (fst x) ∪ supp (snd x)
    supports := supports_of_supports
      ((supp_supports (fst x)).mono Finset.subset_union_left)
      ((supp_supports (snd x)).mono Finset.subset_union_right)
    isBot := by
      intro s a ha
      rw [Finset.mem_union] at ha
      cases ha with
      | inl ha => exact (supp_subset (fst x)) (s.apply fst).supports ha
      | inr ha => exact (supp_subset (snd x)) (s.apply snd).supports ha
  }

theorem Tensor.supp_eq [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α ⊗[𝔸] β) :
    supp (𝔸 := 𝔸) x = supp (fst x) ∪ supp (snd x) :=
  rfl

@[simp]
theorem Tensor.fresh_right_iff [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α) (y : β ⊗[𝔸] γ) :
    x #[𝔸] y ↔ x #[𝔸] fst y ∧ x #[𝔸] snd y := by
  constructor
  · intro h
    refine ⟨h.apply_right fst, h.apply_right snd⟩
  · rintro ⟨⟨s₁, t, h₁⟩, ⟨s₂, u, h₂⟩⟩
    refine ⟨s₁ ⊓ s₂, support_of_supports t u, ?_⟩
    simp [Finset.eq_empty_iff_forall_notMem, support_of_supports] at h₁ h₂ ⊢
    grind

@[simp]
theorem Tensor.fresh_left_iff [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α) (y : β ⊗[𝔸] γ) :
    y #[𝔸] x ↔ (fst y) #[𝔸] x ∧ (snd y) #[𝔸] x := by
  rw [Fresh.symm_iff, fresh_right_iff, Fresh.symm_iff (fst y), Fresh.symm_iff (snd y)]

/-!
## Functoriality
-/

/-- Functoriality of tensor product in the category of nominal sets and equivariant maps. -/
@[expose]
def Tensor.mapₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ] (f : F) (g : G) :
    α ⊗[𝔸] γ →ₑ[𝔸] β ⊗[𝔸] δ where
  toFun x := ⟨f (fst x), g (snd x), (x.fresh.apply_left f).apply_right g⟩
  map_perm' _ _ := by ext <;> simp

@[simp]
theorem Tensor.mapₑ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α ⊗[𝔸] γ) :
    fst (mapₑ f g x) = f (fst x) :=
  rfl

@[simp]
theorem Tensor.mapₑ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α ⊗[𝔸] γ) :
    snd (mapₑ f g x) = g (snd x) :=
  rfl

@[expose]
def Tensor.firstₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    α ⊗[𝔸] γ →ₑ[𝔸] β ⊗[𝔸] γ where
  toFun x := ⟨f (fst x), snd x, x.fresh.apply_left f⟩
  map_perm' _ _ := by ext <;> simp

@[simp]
theorem Tensor.firstₑ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    (x : α ⊗[𝔸] γ) :
    fst (firstₑ f x) = f (fst x) :=
  rfl

@[simp]
theorem Tensor.firstₑ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    (x : α ⊗[𝔸] γ) :
    snd (firstₑ f x) = snd x :=
  rfl

@[expose]
def Tensor.secondₑ [MulPerm 𝔸 α] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [EquivariantClass G 𝔸 γ δ] (g : G) :
    α ⊗[𝔸] γ →ₑ[𝔸] α ⊗[𝔸] δ where
  toFun x := ⟨fst x, g (snd x), x.fresh.apply_right g⟩
  map_perm' _ _ := by ext <;> simp

@[simp]
theorem Tensor.secondₑ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [EquivariantClass G 𝔸 γ δ] (g : G)
    (x : α ⊗[𝔸] γ) :
    fst (secondₑ g x) = fst x :=
  rfl

@[simp]
theorem Tensor.secondₑ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [EquivariantClass G 𝔸 γ δ] (g : G)
    (x : α ⊗[𝔸] γ) :
    snd (secondₑ g x) = g (snd x) :=
  rfl

/-- Functoriality of tensor product in the category of nominal sets and linear maps. -/
@[expose]
def Tensor.mapₗ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G) :
    α ⊗[𝔸] γ →ₗ[𝔸] β ⊗[𝔸] δ where
  supports_of_map_supports' x s hs := supports_of_supports
    (supports_of_map_supports f (fst x) s (hs.apply (fst (𝔸 := 𝔸))))
    (supports_of_map_supports g (snd x) s (hs.apply (snd (𝔸 := 𝔸))))
  __ := mapₑ f g

@[simp]
theorem Tensor.mapₗ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α ⊗[𝔸] γ) :
    fst (mapₗ f g x) = f (fst x) :=
  rfl

@[simp]
theorem Tensor.mapₗ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α ⊗[𝔸] γ) :
    snd (mapₗ f g x) = g (snd x) :=
  rfl

@[simp]
theorem Tensor.mapₗ_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α) (y : γ) (h : x #[𝔸] y) :
    mapₗ f g ⟨x, y, h⟩ = ⟨f x, g y, (h.apply_left f).apply_right g⟩ :=
  rfl

@[expose]
def Tensor.firstₗ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) :
    α ⊗[𝔸] γ →ₗ[𝔸] β ⊗[𝔸] γ where
  supports_of_map_supports' x s hs := supports_of_supports
    (supports_of_map_supports f (fst x) s (hs.apply (fst (𝔸 := 𝔸)))) (hs.apply (snd (𝔸 := 𝔸)))
  __ := firstₑ f

@[simp]
theorem Tensor.firstₗ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F)
    (x : α ⊗[𝔸] γ) :
    fst (firstₗ f x) = f (fst x) :=
  rfl

@[simp]
theorem Tensor.firstₗ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F)
    (x : α ⊗[𝔸] γ) :
    snd (firstₗ f x) = snd x :=
  rfl

@[simp]
theorem Tensor.firstₗ_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F)
    (x : α) (y : γ) (h : x #[𝔸] y) :
    firstₗ f ⟨x, y, h⟩ = ⟨f x, y, h.apply_left f⟩ :=
  rfl

@[simp]
theorem Tensor.firstₗ_refl [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    firstₗ (LinearMap.refl α) = LinearMap.refl (α ⊗[𝔸] β) :=
  rfl

@[simp]
theorem Tensor.firstₗ_trans {F G : Type*}
    [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 γ δ]
    (f : F) (g : G) (x : α ⊗[𝔸] β) :
    firstₗ g (firstₗ f x) = firstₗ (LinearClass.trans f g) x :=
  rfl

@[expose]
def Tensor.secondₗ [MulPerm 𝔸 α] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [LinearClass G 𝔸 γ δ] (g : G) :
    α ⊗[𝔸] γ →ₗ[𝔸] α ⊗[𝔸] δ where
  supports_of_map_supports' x s hs := supports_of_supports
    (hs.apply (fst (𝔸 := 𝔸))) (supports_of_map_supports g (snd x) s (hs.apply (snd (𝔸 := 𝔸))))
  __ := secondₑ g

@[simp]
theorem Tensor.secondₗ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [LinearClass G 𝔸 γ δ] (g : G)
    (x : α ⊗[𝔸] γ) :
    fst (secondₗ g x) = fst x :=
  rfl

@[simp]
theorem Tensor.secondₗ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [LinearClass G 𝔸 γ δ] (g : G)
    (x : α ⊗[𝔸] γ) :
    snd (secondₗ g x) = g (snd x) :=
  rfl

@[simp]
theorem Tensor.secondₗ_mk [MulPerm 𝔸 α] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [LinearClass G 𝔸 γ δ] (g : G)
    (x : α) (y : γ) (h : x #[𝔸] y) :
    secondₗ g ⟨x, y, h⟩ = ⟨x, g y, h.apply_right g⟩ :=
  rfl

@[simp]
theorem Tensor.secondₗ_refl [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    secondₗ (LinearMap.refl β) = LinearMap.refl (α ⊗[𝔸] β) :=
  rfl

@[simp]
theorem Tensor.secondₗ_trans {F G : Type*}
    [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    [LinearClass F 𝔸 β γ] [LinearClass G 𝔸 γ δ]
    (f : F) (g : G) (x : α ⊗[𝔸] β) :
    secondₗ g (secondₗ f x) = secondₗ (LinearClass.trans f g) x :=
  rfl

def Tensor.mapEquiv  [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    (e : α ≃[𝔸] γ) (f : β ≃[𝔸] δ) :
    α ⊗[𝔸] β ≃[𝔸] γ ⊗[𝔸] δ where
  toFun := mapₗ e f
  invFun := mapₗ e.symm f.symm
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_perm' := by simp

/-!
## Monoidal structure
-/

@[expose]
def Tensor.leftUnit [Nominal 𝔸 α] :
    PUnit.{u + 1} ⊗[𝔸] α ≃[𝔸] α where
  toFun := snd
  invFun x := ⟨.unit, x, by simp⟩
  map_perm' := by simp

@[simp]
theorem Tensor.leftUnit_symm_fst [Nominal 𝔸 α] (x : α) :
    fst ((leftUnit (𝔸 := 𝔸)).symm x) = .unit :=
  rfl

@[simp]
theorem Tensor.leftUnit_symm_snd [Nominal 𝔸 α] (x : α) :
    snd ((leftUnit (𝔸 := 𝔸)).symm x) = x :=
  rfl

@[expose]
def Tensor.rightUnit [Nominal 𝔸 α] :
    α ⊗[𝔸] PUnit.{u + 1} ≃[𝔸] α where
  toFun := fst
  invFun x := ⟨x, .unit, by simp⟩
  map_perm' := by simp

@[simp]
theorem Tensor.rightUnit_symm_fst [Nominal 𝔸 α] (x : α) :
    fst ((rightUnit (𝔸 := 𝔸)).symm x) = x :=
  rfl

@[simp]
theorem Tensor.rightUnit_symm_snd [Nominal 𝔸 α] (x : α) :
    snd ((rightUnit (𝔸 := 𝔸)).symm x) = .unit :=
  rfl

@[expose]
def Tensor.assoc [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] :
    (α ⊗[𝔸] β) ⊗[𝔸] γ ≃[𝔸] α ⊗[𝔸] (β ⊗[𝔸] γ) where
  toFun x := {
    fst' := fst (fst x),
    snd' := ⟨snd (fst x), snd x, x.fresh.apply_left _⟩
    fresh' := by have := x.fresh; have := (fst x).fresh; simp_all
  }
  invFun x := {
    fst' := ⟨fst x, fst (snd x), x.fresh.apply_right _⟩
    snd' := snd (snd x),
    fresh' := by have := x.fresh; have := (snd x).fresh; simp_all
  }
  map_perm' := by aesop

theorem Tensor.assoc_mk [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α) (y : β) (z : γ) (hxy : x #[𝔸] y) (hz : (Tensor.mk x y hxy) #[𝔸] z) :
    assoc ⟨⟨x, y, hxy⟩, z, hz⟩ =
      ⟨x, ⟨y, z, hz.apply_left Tensor.snd⟩, by have := hz.apply_left Tensor.fst; aesop⟩ :=
  rfl

@[simp]
theorem Tensor.assoc_fst [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : (α ⊗[𝔸] β) ⊗[𝔸] γ) :
    fst (assoc x) = fst (fst x) :=
  rfl

@[simp]
theorem Tensor.assoc_fst_snd [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : (α ⊗[𝔸] β) ⊗[𝔸] γ) :
    fst (snd (assoc x)) = snd (fst x) :=
  rfl

@[simp]
theorem Tensor.assoc_snd_snd [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : (α ⊗[𝔸] β) ⊗[𝔸] γ) :
    snd (snd (assoc x)) = snd x :=
  rfl

@[simp]
theorem Tensor.assoc_symm_fst_fst [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α ⊗[𝔸] (β ⊗[𝔸] γ)) :
    fst (fst (assoc.symm x)) = fst x :=
  rfl

@[simp]
theorem Tensor.assoc_symm_snd_fst [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α ⊗[𝔸] (β ⊗[𝔸] γ)) :
    snd (fst (assoc.symm x)) = fst (snd x) :=
  rfl

@[simp]
theorem Tensor.assoc_symm_snd [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α ⊗[𝔸] (β ⊗[𝔸] γ)) :
    snd (assoc.symm x) = snd (snd x) :=
  rfl

@[expose]
def Tensor.symm [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    α ⊗[𝔸] β ≃[𝔸] β ⊗[𝔸] α where
  toFun x := ⟨snd x, fst x, x.fresh.symm⟩
  invFun x := ⟨snd x, fst x, x.fresh.symm⟩
  map_perm' := by aesop

@[simp]
theorem Tensor.symm_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (x : α ⊗[𝔸] β) :
    snd (symm x) = fst x :=
  rfl

@[simp]
theorem Tensor.symm_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (x : α ⊗[𝔸] β) :
    fst (symm x) = snd x :=
  rfl

@[simp]
theorem Tensor.symm_symm [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    (symm (α := α) (β := β)).symm = symm (𝔸 := 𝔸) (β := α) (α := β) :=
  rfl

theorem Tensor.symm_mk [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (x : α) (y : β) (hxy : x #[𝔸] y) :
    symm ⟨x, y, hxy⟩ = ⟨y, x, hxy.symm⟩ :=
  rfl
