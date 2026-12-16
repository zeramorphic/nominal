module

public import Nominal.Constructors.Discrete
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Arbitrary product

The categorical product in the category of nominal sets and equivariant maps is
just given by the natural permutation structure on the cartesian product {lit}`α × β`.
-/

universe u

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ δ : Type*}

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α × β) where
  perm π x := (π ⬝ x.fst, π ⬝ x.snd)
  one_perm := by simp
  mul_perm := by simp

@[expose]
def Prod.fstₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] : α × β →ₑ[𝔸] α where
  toFun := fst
  map_perm' _ _ := by rfl

@[expose]
def Prod.sndₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] : α × β →ₑ[𝔸] β where
  toFun := snd
  map_perm' _ _ := by rfl

@[simp]
theorem Prod.perm_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α) (y : β) (π : Finperm 𝔸) :
    π ⬝ (x, y) = (π ⬝ x, π ⬝ y) :=
  rfl

@[simp]
theorem Prod.perm_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α × β) (π : Finperm 𝔸) :
    (π ⬝ x).fst = π ⬝ x.fst :=
  rfl

@[simp]
theorem Prod.perm_fstₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α × β) (π : Finperm 𝔸) :
    (π ⬝ x).fstₑ (𝔸 := 𝔸) = π ⬝ x.fstₑ (𝔸 := 𝔸) :=
  rfl

@[simp]
theorem Prod.perm_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α × β) (π : Finperm 𝔸) :
    (π ⬝ x).snd = π ⬝ x.snd :=
  rfl

@[simp]
theorem Prod.perm_sndₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] (x : α × β) (π : Finperm 𝔸) :
    (π ⬝ x).sndₑ (𝔸 := 𝔸) = π ⬝ x.sndₑ (𝔸 := 𝔸) :=
  rfl

theorem Prod.supports [MulPerm 𝔸 α] [MulPerm 𝔸 β] {s : Finset 𝔸} {x : α × β}
    (h₁ : Supports s (fstₑ (𝔸 := 𝔸) x)) (h₂ : Supports s (sndₑ (𝔸 := 𝔸) x)) :
    Supports s x := by
  intro π hπ
  ext <;> aesop

instance [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] : Nominal 𝔸 (α × β) where
  finsupp x := {
    supp := supp (Prod.fstₑ (𝔸 := 𝔸) x) ∪ supp (Prod.sndₑ (𝔸 := 𝔸) x)
    supports := Prod.supports
      ((supp_supports _).mono (Finset.subset_union_left))
      ((supp_supports _).mono (Finset.subset_union_right))
    isBot s a ha := by
      simp only [Finset.mem_union] at ha
      cases ha with
      | inl ha => exact supp_subset _ (s.supports.apply (Prod.fstₑ (𝔸 := 𝔸))) ha
      | inr ha => exact supp_subset _ (s.supports.apply (Prod.sndₑ (𝔸 := 𝔸))) ha
  }

theorem Prod.supp_eq [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α × β) :
    supp (𝔸 := 𝔸) x = supp x.fst ∪ supp x.snd :=
  rfl

/-!
## Functoriality
-/

/-- Functoriality of cartesian product. -/
@[expose]
def Prod.mapₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ] (f : F) (g : G) :
    α × γ →ₑ[𝔸] β × δ where
  toFun x := (f (fstₑ (𝔸 := 𝔸) x), g (sndₑ (𝔸 := 𝔸) x))
  map_perm' π x := by ext <;> simp

@[simp]
theorem Prod.mapₑ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α × γ) :
    fst (mapₑ f g x) = f (fst x) :=
  rfl

@[simp]
theorem Prod.mapₑ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ] (f : F) (g : G)
    (x : α × γ) :
    snd (mapₑ f g x) = g (snd x) :=
  rfl

@[expose]
def Prod.firstₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    α × γ →ₑ[𝔸] β × γ where
  toFun x := (f (fstₑ (𝔸 := 𝔸) x), sndₑ (𝔸 := 𝔸) x)
  map_perm' _ _ := by ext <;> simp

@[simp]
theorem Prod.firstₑ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    (x : α × γ) :
    fst (firstₑ f x) = f (fst x) :=
  rfl

@[simp]
theorem Prod.firstₑ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    (x : α × γ) :
    snd (firstₑ f x) = snd x :=
  rfl

@[expose]
def Prod.secondₑ [MulPerm 𝔸 α] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [EquivariantClass G 𝔸 γ δ] (g : G) :
    α × γ →ₑ[𝔸] α × δ where
  toFun x := (fstₑ (𝔸 := 𝔸) x, g (sndₑ (𝔸 := 𝔸) x))
  map_perm' _ _ := by ext <;> simp

@[simp]
theorem Prod.secondₑ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [EquivariantClass G 𝔸 γ δ] (g : G)
    (x : α × γ) :
    fst (secondₑ g x) = fst x :=
  rfl

@[simp]
theorem Prod.secondₑ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] [MulPerm 𝔸 δ]
    {G : Type*} [EquivariantClass G 𝔸 γ δ] (g : G)
    (x : α × γ) :
    snd (secondₑ g x) = g (snd x) :=
  rfl

/-!
## Universal property
-/

@[expose]
def Prod.liftₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 α γ]
    (f : F) (g : G) :
    α →ₑ[𝔸] β × γ where
  toFun x := (f x, g x)
  map_perm' := by simp

@[simp]
theorem Prod.liftₑ_fst [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 α γ]
    (f : F) (g : G) (x : α) :
    (liftₑ (𝔸 := 𝔸) f g x).1 = f x :=
  rfl

@[simp]
theorem Prod.liftₑ_snd [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 α γ]
    (f : F) (g : G) (x : α) :
    (liftₑ (𝔸 := 𝔸) f g x).2 = g x :=
  rfl

/-!
## Monoidal structure
-/

@[expose]
def Prod.leftUnitₑ [Nominal 𝔸 α] :
    PUnit.{u + 1} × α ≃[𝔸] α where
  toFun := snd
  invFun x := (.unit, x)
  map_perm' := by simp

@[simp]
theorem Prod.leftUnitₑ_symm_fst [Nominal 𝔸 α] (x : α) :
    fst ((leftUnitₑ (𝔸 := 𝔸)).symm x) = .unit :=
  rfl

@[simp]
theorem Prod.leftUnitₑ_symm_snd [Nominal 𝔸 α] (x : α) :
    snd ((leftUnitₑ (𝔸 := 𝔸)).symm x) = x :=
  rfl

@[expose]
def Prod.rightUnitₑ [Nominal 𝔸 α] :
    α × PUnit.{u + 1} ≃[𝔸] α where
  toFun := fst
  invFun x := (x, .unit)
  map_perm' := by simp

@[simp]
theorem Prod.rightUnitₑ_symm_fst [Nominal 𝔸 α] (x : α) :
    fst ((rightUnitₑ (𝔸 := 𝔸)).symm x) = x :=
  rfl

@[simp]
theorem Prod.rightUnitₑ_symm_snd [Nominal 𝔸 α] (x : α) :
    snd ((rightUnitₑ (𝔸 := 𝔸)).symm x) = .unit :=
  rfl

@[expose]
def Prod.assocₑ [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ] :
    (α × β) × γ ≃[𝔸] α × (β × γ) where
  toFun x := (fst (fst x), (snd (fst x), snd x))
  invFun x := ((fst x, fst (snd x)), snd (snd x))
  map_perm' := by aesop

@[simp]
theorem Prod.assocₑ_fst [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : (α × β) × γ) :
    fst (assocₑ (𝔸 := 𝔸) x) = fst (fst x) :=
  rfl

@[simp]
theorem Prod.assocₑ_fst_snd [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : (α × β) × γ) :
    fst (snd (assocₑ (𝔸 := 𝔸) x)) = snd (fst x) :=
  rfl

@[simp]
theorem Prod.assocₑ_snd_snd [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : (α × β) × γ) :
    snd (snd (assocₑ (𝔸 := 𝔸) x)) = snd x :=
  rfl

@[simp]
theorem Prod.assocₑ_symm_fst_fst [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α × (β × γ)) :
    fst (fst ((assocₑ (𝔸 := 𝔸)).symm x)) = fst x :=
  rfl

@[simp]
theorem Prod.assocₑ_symm_snd_fst [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α × (β × γ)) :
    snd (fst ((assocₑ (𝔸 := 𝔸)).symm x)) = fst (snd x) :=
  rfl

@[simp]
theorem Prod.assocₑ_symm_snd [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (x : α × (β × γ)) :
    snd ((assocₑ (𝔸 := 𝔸)).symm x) = snd (snd x) :=
  rfl

@[expose]
def Prod.symmₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    α × β ≃[𝔸] β × α where
  toFun x := (snd x, fst x)
  invFun x := (snd x, fst x)
  map_perm' := by aesop
