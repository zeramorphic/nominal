module

public import Nominal.Constructors.Tensor
public import Nominal.Modal.Equivariant
public import Nominal.Modal.Discrete
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose]
public section

/-!
# Internal linear maps

In this file, we define the nominal set that internalises {lit}`α →ₗ[𝔸] β` in the category
of nominal sets and linear maps.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Type*}

/-- The type of internal linear maps from {lean}`α` to {lean}`β`.
This is always a nominal set, even when {lean}`α` and {lean}`β` are not.
Therefore, we use a somewhat convoluted definition to ensure that this is always well-defined. -/
structure InternalLinearMap (𝔸 : Type*) [DecidableEq 𝔸]
    (α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β] where
  supp' : Finset 𝔸
  toFun (x : α) : x #[𝔸] supp' → β
  map_perm' (x : α) (π : Finperm 𝔸) (hπ : ∀ a ∈ supp', π a = a)
    (hx₁ : x #[𝔸] supp') (hx₂ : (π ⬝ x) #[𝔸] supp') :
    toFun (π ⬝ x) hx₂ = π ⬝ toFun x hx₁
  supports_of_map_supports' (x : α) (hx : x #[𝔸] supp') (s : Finset 𝔸) :
    Supports s (toFun x hx) → Supports s x
  supp'_subset_of_map_supports' (x : α) (hx : x #[𝔸] supp') (s : Finset 𝔸) :
    Supports s (toFun x hx) → supp' ⊆ s

notation:25 (name := InternalLinearMapNotation) α " →ᵢₗ[" 𝔸:25 "] " β:0 => InternalLinearMap 𝔸 α β

protected theorem InternalLinearMap.ext' [MulPerm 𝔸 α] [MulPerm 𝔸 β] {f g : α →ᵢₗ[𝔸] β}
    (h₁ : f.supp' = g.supp') (h₂ : ∀ x hf hg, f.toFun x hf = g.toFun x hg) : f = g := by
  cases f
  cases g
  cases h₁
  cases funext₂ (λ x hx ↦ h₂ x hx hx)
  rfl

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : MulPerm 𝔸 (α →ᵢₗ[𝔸] β) where
  perm π f := {
    supp' := π ⬝ f.supp'
    toFun x hx := π ⬝ f.toFun (π⁻¹ ⬝ x) (Fresh.perm_right_iff.mp hx)
    map_perm' := by
      intro x π' h hx₁ hx₂
      rw [Fresh.perm_right_iff] at hx₁ hx₂
      have := f.map_perm' (π⁻¹ ⬝ x) (π⁻¹ * π' * π) ?_ (by simp_all) (by simp_all)
      · simp only [mul_perm, perm_inv_perm] at this
        rw [this]
        simp
      · intro a ha
        have := h (π a) (by aesop)
        aesop
    supports_of_map_supports' := by
      intro x hx s hs
      have := f.supports_of_map_supports' (π⁻¹ ⬝ x) (Fresh.perm_right_iff.mp hx) (π⁻¹ ⬝ s) ?_
      · simpa using this.perm π
      · simpa using hs.perm π⁻¹
    supp'_subset_of_map_supports' := by
      intro x hx s hs a ha
      rw [Finset.mem_perm, Finperm.perm_name_eq] at ha
      have := f.supp'_subset_of_map_supports' (π⁻¹ ⬝ x) (Fresh.perm_right_iff.mp hx) (π⁻¹ ⬝ s) ?_
      · simpa using this ha
      · simpa using hs.perm π⁻¹
  }
  one_perm := by intro; exact InternalLinearMap.ext' (by simp) (by simp)
  mul_perm := by intros; exact InternalLinearMap.ext' (by simp) (by simp)

def InternalLinearMap.supp'' [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    (α →ᵢₗ[𝔸] β) →ₗ[𝔸] Finset 𝔸 where
  toFun f := f.supp'
  map_perm' _ _ := rfl
  supports_of_map_supports' f s hs := by
    simp only [Finset.supports_iff, supp_name_eq, Finset.singleton_subset_iff] at hs
    intro π hπ
    apply InternalLinearMap.ext'
    · ext a
      change a ∈ π ⬝ f.supp' ↔ _
      simp only [Finset.mem_perm, Finperm.perm_name_eq]
      constructor
      · intro ha
        have := hπ (π⁻¹ a) (hs (π⁻¹ a) ha)
        simp only [Finperm.apply_inv_self] at this
        rwa [this]
      · intro ha
        rw [← hπ a (hs a ha)]
        simpa
    · intro x hf hg
      have := f.map_perm' (π⁻¹ ⬝ x) π (by aesop) ?_ (by simpa)
      · simp only [perm_inv_perm] at this
        rw [this]
        rfl

instance [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] : Nominal 𝔸 (α →ᵢₗ[𝔸] β) where
  finsupp f := Finsupp.liftNominal (InternalLinearMap.supp'' (𝔸 := 𝔸)) f.supp' (by simp; rfl)

@[simp]
theorem InternalLinearMap.supp_mk_eq [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (s f h₁ h₂ h₃) :
    supp (⟨s, f, h₁, h₂, h₃⟩ : α →ᵢₗ[𝔸] β) = s :=
  rfl

/-!
## Basic results
-/

variable [Infinite 𝔸]

def InternalLinearMap.coe [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (f : α →ᵢₗ[𝔸] β) (x : α) (hx : x #[𝔸] f) : β :=
  f.toFun x (hx.apply_right (supp (𝔸 := 𝔸)))

/-- External application of an internal linear function. -/
instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : CoeFun (α →ᵢₗ[𝔸] β) (λ f ↦ (x : α) → x #[𝔸] f → β) where
  coe f := f.coe

run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.Meta.registerCoercion ``InternalLinearMap.coe
    (some { numArgs := 8, coercee := 7, type := .coeFun })

omit [Infinite 𝔸] in
@[simp]
theorem InternalLinearMap.apply_mk_eq [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β]
    (s f h₁ h₂ h₃) (x : α) (hx) :
    (⟨s, f, h₁, h₂, h₃⟩ : α →ᵢₗ[𝔸] β) x hx = f x (hx.apply_right (supp (𝔸 := 𝔸))) :=
  rfl

@[ext]
protected theorem InternalLinearMap.ext [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f g : α →ᵢₗ[𝔸] β)
    (h₁ : supp (𝔸 := 𝔸) f = supp g) (h₂ : ∀ x hf hg, f x hf = g x hg) : f = g :=
  InternalLinearMap.ext' h₁
    (λ x hf hg ↦ h₂ x (hf.lift_right (f := supp (𝔸 := 𝔸))) (hg.lift_right (f := supp (𝔸 := 𝔸))))

theorem InternalLinearMap.map_perm_aux [MulPerm 𝔸 α] [MulPerm 𝔸 β] {f : α →ᵢₗ[𝔸] β} {x : α}
    {π : Finperm 𝔸} (hπ : ∀ a ∈ supp f, π a = a) (hx : (π ⬝ x) #[𝔸] f) :
    x #[𝔸] f := by
  rwa [Fresh.perm_left_iff, supp_supports f π⁻¹] at hx
  intro a ha
  conv_lhs => rw [← hπ a ha, Finperm.inv_apply_self]

theorem InternalLinearMap.map_perm [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α →ᵢₗ[𝔸] β) (x : α)
    (π : Finperm 𝔸) (hπ : ∀ a ∈ supp f, π a = a)
    (hx : (π ⬝ x) #[𝔸] f) :
    f (π ⬝ x) hx = π ⬝ f x (map_perm_aux hπ hx) :=
  f.map_perm' x π hπ _ _

theorem InternalLinearMap.map_perm_aux' [MulPerm 𝔸 α] [MulPerm 𝔸 β] {f : α →ᵢₗ[𝔸] β} {x : α}
    {π : Finperm 𝔸} (hπ : ∀ a ∈ supp f, π a = a) (hx : x #[𝔸] f) :
    (π ⬝ x) #[𝔸] f := by
  rwa [Fresh.perm_left_iff, supp_supports f π⁻¹]
  intro a ha
  conv_lhs => rw [← hπ a ha, Finperm.inv_apply_self]

/-- The same as {name}`map_perm`, but with a different hypothesis to prove. -/
theorem InternalLinearMap.map_perm_rev [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α →ᵢₗ[𝔸] β) (x : α)
    (π : Finperm 𝔸) (hπ : ∀ a ∈ supp f, π a = a)
    (hx : x #[𝔸] f) :
    π ⬝ f x hx = f (π ⬝ x) (map_perm_aux' hπ hx) :=
  (f.map_perm' x π hπ _ _).symm

@[simp]
theorem InternalLinearMap.perm_map [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α →ᵢₗ[𝔸] β) (π : Finperm 𝔸)
    (x : α) (hx : x #[𝔸] (π ⬝ f)) :
    (π ⬝ f) x hx = π ⬝ f (π⁻¹ ⬝ x) (Fresh.perm_right_iff.mp hx) :=
  rfl

/-- {lean}`f` is effectively a linear map, but we can't say this externally.
This is the next best statement. -/
theorem InternalLinearMap.supports_of_map_supports [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α →ᵢₗ[𝔸] β)
    (x : α) (hx : x #[𝔸] f) (s : Finset 𝔸) :
    Supports s (f x hx) → Supports s x :=
  f.supports_of_map_supports' _ _ _

theorem InternalLinearMap.supp_subset_of_map_supports [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α →ᵢₗ[𝔸] β)
    (x : α) (hx : x #[𝔸] f) (s : Finset 𝔸) :
    Supports s (f x hx) → supp f ⊆ s :=
  f.supp'_subset_of_map_supports' _ _ _

theorem InternalLinearMap.supports_apply [MulPerm 𝔸 α] [MulPerm 𝔸 β] {f : α →ᵢₗ[𝔸] β}
    {x : α} {hx : x #[𝔸] f} (s : Finset 𝔸) (hsf : Supports s f) (hsx : Supports s x) :
    Supports s (f x hx) := by
  intro π hπ
  rw [InternalLinearMap.map_perm_rev]
  · congr; rw [hsx π hπ]
  · intro a ha
    exact hπ a (supp_subset f hsf ha)

/-- The main way to use the support conditions in this definition:
the support of {lean}`f x` is equal to the (disjoint) sum of the supports of
{lean}`f` and {lean}`x`. -/
@[simp]
theorem InternalLinearMap.supp_apply_eq [Nominal 𝔸 α] [Nominal 𝔸 β]
    (f : α →ᵢₗ[𝔸] β) (x : α) (hx : x #[𝔸] f) :
    supp (𝔸 := 𝔸) (f x hx) = supp f ∪ supp x := by
  apply subset_antisymm
  · apply supp_subset
    apply supports_apply
    · exact (supp_supports f).mono Finset.subset_union_left
    · exact (supp_supports x).mono Finset.subset_union_right
  · apply Finset.union_subset
    · exact supp_subset_of_map_supports f x hx _ (supp_supports (f x hx))
    · exact supp_subset x (supports_of_map_supports f x hx _ (supp_supports (f x hx)))

/-!
## Evaluation
-/

open Tensor (fst snd)

def InternalLinearMap.eval [MulPerm 𝔸 α] [MulPerm 𝔸 β] :
    α ⊗[𝔸] (α →ᵢₗ[𝔸] β) →ₗ[𝔸] β where
  toFun x := (snd x) (fst x) x.fresh
  map_perm' _ _ := by simp
  supports_of_map_supports' x s hs := by
    apply Tensor.supports_of_supports
    · exact supports_of_map_supports (snd x) _ _ _ hs
    · exact (supp_supports _).mono (supp_subset_of_map_supports (snd x) _ _ _ hs)

def InternalLinearMap.curry [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 (α ⊗[𝔸] γ) β] (f : F) :
    γ →ₗ[𝔸] α →ᵢₗ[𝔸] β where
  toFun z := {
    supp' := supp z
    toFun x hx := f ⟨x, z, hx.lift_right⟩
    map_perm' x π hπ hx₁ hx₂ := by
      rw [← EquivariantClass.map_perm f]
      congr 2
      exact (supp_supports z π hπ).symm
    supports_of_map_supports' x hx s hs := hs.lift.apply (fst (𝔸 := 𝔸))
    supp'_subset_of_map_supports' x hx s hs := supp_subset z (hs.lift.apply (snd (𝔸 := 𝔸)))
  }
  map_perm' π z := by
    apply InternalLinearMap.ext _ _ (by change supp (π ⬝ z) = π ⬝ supp z; simp)
    intro x hf hg
    change f _ = π ⬝ (f _)
    rw [← EquivariantClass.map_perm]
    congr 1
    ext <;> simp
  supports_of_map_supports' z s hs := by
    have := hs.apply (supp (𝔸 := 𝔸))
    erw [supp_mk_eq] at this
    rwa [Supports.apply_iff] at this

@[simp]
theorem InternalLinearMap.curry_supp [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 (α ⊗[𝔸] γ) β] (f : F) (z : γ) :
    supp (𝔸 := 𝔸) (curry (𝔸 := 𝔸) f z) = supp z :=
  rfl

@[simp]
theorem InternalLinearMap.curry_apply [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 (α ⊗[𝔸] γ) β] (f : F) (z : γ) (x : α) (hx : x #[𝔸] curry f z) :
    curry (𝔸 := 𝔸) f z x hx = f ⟨x, z, hx.lift_right⟩ :=
  rfl

def InternalLinearMap.uncurry [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 γ (α →ᵢₗ[𝔸] β)] (f : F) :
    (α ⊗[𝔸] γ) →ₗ[𝔸] β :=
  (Tensor.secondₗ f).trans eval

@[simp]
theorem InternalLinearMap.uncurry_apply [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 γ (α →ᵢₗ[𝔸] β)] (f : F) (x : α ⊗[𝔸] γ) :
    uncurry (𝔸 := 𝔸) f x = f (snd x) (fst x) (x.fresh.apply_right f) :=
  rfl

theorem InternalLinearMap.uncurry_curry [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 (α ⊗[𝔸] γ) β] (f : F) (x : α ⊗[𝔸] γ) :
    uncurry (curry (𝔸 := 𝔸) f) x = f x :=
  rfl

@[simp]
theorem InternalLinearMap.curry_uncurry [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ]
    {F : Type*} [LinearClass F 𝔸 γ (α →ᵢₗ[𝔸] β)] (f : F) (z : γ) :
    curry (uncurry (𝔸 := 𝔸) f) z = f z := by
  apply InternalLinearMap.ext _ _ <;> simp [_root_.supp_apply_eq]

def InternalLinearMap.curryEquiv [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ] :
    (α ⊗[𝔸] γ →ₗ[𝔸] β) ≃ (γ →ₗ[𝔸] α →ᵢₗ[𝔸] β) where
  toFun := curry
  invFun := uncurry
  left_inv _ := rfl
  right_inv _ := by ext : 1; simp

@[simp]
theorem InternalLinearMap.curryEquiv_apply [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ]
    (f : α ⊗[𝔸] γ →ₗ[𝔸] β) :
    curryEquiv f = curry f :=
  rfl

@[simp]
theorem InternalLinearMap.curryEquiv_symm_apply [MulPerm 𝔸 α] [MulPerm 𝔸 β] [Nominal 𝔸 γ]
    (f : γ →ₗ[𝔸] α →ᵢₗ[𝔸] β) :
    curryEquiv.symm f = uncurry f :=
  rfl

/-!
## Composition
-/

def InternalLinearMap.precomp [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (f : α →ₗ[𝔸] β) : (β →ᵢₗ[𝔸] γ) →ₗ[𝔸] α →ᵢₗ[𝔸] γ :=
  curryEquiv ((Tensor.firstₗ f).trans eval)

def InternalLinearMap.postcomp [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    (f : β →ₗ[𝔸] γ) : (α →ᵢₗ[𝔸] β) →ₗ[𝔸] α →ᵢₗ[𝔸] γ :=
  curryEquiv (eval.trans f)

/-!
## Equivariant elements
-/

def InternalLinearMap.eqvEquiv [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Eqv 𝔸 (α →ᵢₗ[𝔸] β) ≃[𝔸] Discrete (α →ₗ[𝔸] β) where
  toFun f := ⟨{
    toFun x := f.val x (by simp [Nominal.fresh_iff, f.supp_val])
    map_perm' π x := f.val.map_perm x π (by simp) _
    supports_of_map_supports' x s hs := by
      rw [supports_iff] at hs ⊢
      simp only [supp_apply_eq, Eqv.supp_val, Finset.empty_subset, sup_of_le_right] at hs
      exact hs
  }⟩
  invFun f := ⟨{
      supp' := ∅
      toFun x _ := f.ofDisc x
      map_perm' _ _ _ _ _ := EquivariantClass.map_perm _ _ _
      supports_of_map_supports' x _ s hs := by
        rw [supports_iff] at hs ⊢
        rwa [_root_.supp_apply_eq] at hs
      supp'_subset_of_map_supports' _ _ s _ := Finset.empty_subset s
    },
    by rw [equivariant_iff]; rfl⟩
  left_inv := by
    rintro ⟨⟨s, h₁, h₂, h₃, h₄⟩, h₅⟩
    simp only [equivariant_iff, supp_mk_eq] at h₅
    cases h₅
    simp
  right_inv := by
    rintro ⟨f⟩
    ext
    simp
  map_perm' := by aesop

instance [Nonempty α] [Nominal 𝔸 α] [Nominal 𝔸 β] [IsDiscrete 𝔸 α] [IsDiscrete 𝔸 β] :
    IsDiscrete 𝔸 (α →ᵢₗ[𝔸] β) where
  perm_eq π f := by
    have x : α := Nonempty.some (inferInstanceAs (Nonempty α))
    have := f.supp_apply_eq x (by simp)
    simp only [IsDiscrete.supp_eq, Finset.empty_subset, sup_of_le_left] at this
    apply supp_supports
    simp [← this]

def InternalLinearMap.eqvEquiv' [Nonempty α] [Nominal 𝔸 α] [Nominal 𝔸 β]
    [IsDiscrete 𝔸 α] [IsDiscrete 𝔸 β] :
    Eqv 𝔸 (α →ᵢₗ[𝔸] β) ≃[𝔸] (α →ᵢₗ[𝔸] β) :=
  Eqv.equiv
