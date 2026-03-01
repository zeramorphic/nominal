import Nominal.Constructors.Tensor

/-!
# Internal linear maps

In this file, we define the nominal set that internalises `α →ₗ[𝔸] β` in the category
of nominal sets and linear maps.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Sort*}

/-- The type of internal linear maps from `α` to `β`.
This is always a nominal set, even when `α` and `β` are not. Therefore, we use a somewhat
convoluted definition to ensure that this is always well-defined. -/
structure InternalLinearMap (𝔸 : Type*) [DecidableEq 𝔸]
    (α β : Sort*) [HasPerm 𝔸 α] [HasPerm 𝔸 β] where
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
        simp at this
        rwa [this]
      · intro ha
        rw [← hπ a (hs a ha)]
        simpa
    · intro x hf hg
      have := f.map_perm' (π⁻¹ ⬝ x) π (by aesop) ?_ (by simpa)
      simp only [perm_inv_perm] at this
      rw [this]
      rfl

instance [Infinite 𝔸] [MulPerm 𝔸 α] [MulPerm 𝔸 β] : Nominal 𝔸 (α →ᵢₗ[𝔸] β) where
  finsupp f := Finsupp.liftNominal (InternalLinearMap.supp'' (𝔸 := 𝔸)) f.supp' (by simp; rfl)

/-!
## Basic results
-/

variable [Infinite 𝔸]

def InternalLinearMap.coe [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α →ᵢₗ[𝔸] β) (x : α) (hx : x #[𝔸] f) : β :=
  f.toFun x (hx.apply_right (supp (𝔸 := 𝔸)))

/-- External application of an internal linear function. -/
instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : CoeFun (α →ᵢₗ[𝔸] β) (λ f ↦ (x : α) → x #[𝔸] f → β) where
  coe f := f.coe

run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.Meta.registerCoercion ``InternalLinearMap.coe
    (some { numArgs := 8, coercee := 7, type := .coeFun })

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

/-- This isn't an externally equivariant function (it's finitely supported)
so we have to register this as a separate `@[simp]` lemma. -/
@[simp]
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

/-- The same as `map_perm`, but with a different hypothesis to prove. -/
theorem InternalLinearMap.map_perm_rev [MulPerm 𝔸 α] [MulPerm 𝔸 β] (f : α →ᵢₗ[𝔸] β) (x : α)
    (π : Finperm 𝔸) (hπ : ∀ a ∈ supp f, π a = a)
    (hx : x #[𝔸] f) :
    π ⬝ f x hx = f (π ⬝ x) (map_perm_aux' hπ hx) :=
  (f.map_perm' x π hπ _ _).symm

/-- `f` is effectively a linear map, but we can't say this externally.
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

/-- The main point of this definition: the support of `f x` is equal
to the (disjoint) sum of the supports of `f` and `x`. -/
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
