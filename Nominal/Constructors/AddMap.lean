import Nominal.Constructors.AddProd

/-!
# Right adjoint to additive product

In this file we construct the right adjoint to the additive product `α &[𝔸] (-)`.
Its elements are called *additive maps*.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β γ : Sort*}
  [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]

/-- The type of additive maps from `α` to `β`.
Such a map consists of a support `s`, together with an `s`-supported map from
the `s`-supported elements of `α` to the `s`-supported elements of `β`.
We could write this in such a way that `α` and `β` need not be nominal,
but it's more of a hassle to do so. -/
structure AddMap (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Sort*) [Nominal 𝔸 α] [Nominal 𝔸 β] where
  supp' : Finset 𝔸
  toFun (x : α) : supp x = supp' → β
  map_perm' (x : α) (π : Finperm 𝔸) (hπ : ∀ a ∈ supp', π a = a)
    (hx₁ : supp x = supp') (hx₂ : supp (π ⬝ x) = supp') :
    toFun (π ⬝ x) hx₂ = π ⬝ toFun x hx₁
  map_supp' (x : α) (hx : supp x = supp') :
    supp (toFun x hx) = supp'

notation:25 (name := AddMapNotation) α " →&[" 𝔸:25 "] " β:0 => AddMap 𝔸 α β

protected theorem AddMap.ext' {f g : α →&[𝔸] β}
    (h₁ : f.supp' = g.supp') (h₂ : ∀ x hf hg, f.toFun x hf = g.toFun x hg) : f = g := by
  cases f
  cases g
  cases h₁
  cases funext₂ (λ x hx ↦ h₂ x hx hx)
  rfl

instance : MulPerm 𝔸 (α →&[𝔸] β) where
  perm π f := {
    supp' := π ⬝ f.supp'
    toFun x hx := π ⬝ f.toFun (π⁻¹ ⬝ x) (by rw [map_perm, hx, inv_perm_eq_iff])
    map_perm' x π' hπ hx₁ hx₂ := by
      have := f.map_perm' (π⁻¹ ⬝ x) (π⁻¹ * π' * π) (by aesop) (by simp_all) (by simp_all)
      simp only [mul_perm, perm_inv_perm] at this
      rw [this]
      simp
    map_supp' x hx := by simpa using f.map_supp' (π⁻¹ ⬝ x) (by simp [hx])
  }
  one_perm _ := by apply AddMap.ext' <;> simp
  mul_perm _ _ _ := by apply AddMap.ext' <;> simp

def AddMap.supp'' : (α →&[𝔸] β) →ₗ[𝔸] Finset 𝔸 where
  toFun f := f.supp'
  map_perm' _ _ := rfl
  supports_of_map_supports' f s hs := by
    simp only [Finset.supports_iff, supp_name_eq, Finset.singleton_subset_iff] at hs
    intro π hπ
    apply AddMap.ext'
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

instance : Nominal 𝔸 (α →&[𝔸] β) where
  finsupp f := Finsupp.liftNominal (AddMap.supp'' (𝔸 := 𝔸)) f.supp' (by simp; rfl)

@[simp]
theorem AddMap.supp_mk_eq (s f h₁ h₂) :
    supp (⟨s, f, h₁, h₂⟩ : α →&[𝔸] β) = s :=
  rfl

/-!
## Basic results
-/

def AddMap.coe (f : α →&[𝔸] β) (x : α) (hx : supp (𝔸 := 𝔸) x = supp f) : β :=
  f.toFun x hx

/-- External application of an internal linear function. -/
instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] : CoeFun (α →&[𝔸] β)
    (λ f ↦ (x : α) → supp (𝔸 := 𝔸) x = supp f → β) where
  coe := AddMap.coe

run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.Meta.registerCoercion ``AddMap.coe
    (some { numArgs := 8, coercee := 7, type := .coeFun })

@[simp]
theorem AddMap.apply_mk_eq (s f h₁ h₂) (x : α) (hx) :
    (⟨s, f, h₁, h₂⟩ : α →&[𝔸] β) x hx = f x hx :=
  rfl

@[ext]
protected theorem AddMap.ext (f g : α →&[𝔸] β)
    (h₁ : supp (𝔸 := 𝔸) f = supp g) (h₂ : ∀ x hf hg, f x hf = g x hg) : f = g :=
  AddMap.ext' h₁ h₂

theorem AddMap.map_perm_aux {f : α →&[𝔸] β} {x : α}
    {π : Finperm 𝔸} (hπ : ∀ a ∈ supp f, π a = a) (hx : supp (𝔸 := 𝔸) (π ⬝ x) = supp f) :
    supp (𝔸 := 𝔸) x = supp f := by
  rw [map_perm, perm_eq_iff_eq_inv_perm] at hx
  rw [hx]
  ext a
  constructor
  · intro ha
    simp only [Finset.mem_perm, inv_inv, Finperm.perm_name_eq] at ha
    have := hπ (π a) ha
    rw [EmbeddingLike.apply_eq_iff_eq] at this
    rwa [← this]
  · aesop

@[simp]
theorem AddMap.map_perm (f : α →&[𝔸] β) (x : α) (π : Finperm 𝔸) (hπ : ∀ a ∈ supp f, π a = a)
    (hx : supp (𝔸 := 𝔸) (π ⬝ x) = supp f) :
    f (π ⬝ x) hx = π ⬝ f x (map_perm_aux hπ hx) :=
  f.map_perm' x π hπ _ _

@[simp]
theorem AddMap.perm_map (f : α →&[𝔸] β) (π : Finperm 𝔸)
    (x : α) (hx : supp (𝔸 := 𝔸) x = supp (π ⬝ f)) :
    (π ⬝ f) x hx = π ⬝ f (π⁻¹ ⬝ x) (by aesop) :=
  rfl

theorem AddMap.map_supp_f (f : α →&[𝔸] β) (x : α) (hx : supp (𝔸 := 𝔸) x = supp f) :
    supp (𝔸 := 𝔸) (f x hx) = supp f :=
  f.map_supp' x hx

theorem AddMap.map_supp_x (f : α →&[𝔸] β) (x : α) (hx : supp (𝔸 := 𝔸) x = supp f) :
    supp (𝔸 := 𝔸) (f x hx) = supp x :=
  (f.map_supp' x hx).trans hx.symm

/-!
## Evaluation
-/

open AddProd (fst snd)

def AddMap.eval : α &[𝔸] (α →&[𝔸] β) →ₗ[𝔸] β where
  toFun x := (snd x) (fst x) x.supp_fst_eq_supp_snd
  map_perm' _ _ := by simp
  supports_of_map_supports' x s hs := by
    rw [supports_iff] at hs ⊢
    rwa [map_supp_f, supp_apply_eq] at hs

def AddMap.curry {F : Type*} [LinearClass F 𝔸 (α &[𝔸] γ) β] (f : F) :
    γ →ₗ[𝔸] α →&[𝔸] β where
  toFun z := {
    supp' := supp z
    toFun x h := f ⟨x, z, λ _ ↦ by rw [supports_iff, supports_iff, h]⟩
    map_perm' x π hπ hx₁ hx₂ := by
      rw [← EquivariantClass.map_perm]
      congr
      exact (supp_supports z π hπ).symm
    map_supp' x hx := by
      rw [supp_apply_eq, AddProd.supp_eq_snd]
      rfl
  }
  map_perm' π z := by
    apply AddMap.ext _ _ (by simp)
    intro x hf hg
    simp
    rw [← EquivariantClass.map_perm]
    congr
    simp
  supports_of_map_supports' z s hs := by
    rw [supports_iff] at hs ⊢
    simpa

@[simp]
theorem AddMap.curry_supp {F : Type*} [LinearClass F 𝔸 (α &[𝔸] γ) β] (f : F) (z : γ) :
    supp (𝔸 := 𝔸) (curry (𝔸 := 𝔸) f z) = supp z :=
  rfl

@[simp]
theorem AddMap.curry_apply {F : Type*} [LinearClass F 𝔸 (α &[𝔸] γ) β] (f : F) (z : γ)
    (x : α) (hx : supp (𝔸 := 𝔸) x = supp (curry f z)) :
    curry (𝔸 := 𝔸) f z x hx = f ⟨x, z, λ _ ↦ by rw [supports_iff, supports_iff, hx]; rfl⟩ :=
  rfl

def AddMap.uncurry {F : Type*} [LinearClass F 𝔸 γ (α →&[𝔸] β)] (f : F) :
    (α &[𝔸] γ) →ₗ[𝔸] β :=
  (AddProd.second f).trans eval

@[simp]
theorem AddMap.uncurry_curry {F : Type*} [LinearClass F 𝔸 (α &[𝔸] γ) β] (f : F) (x : α &[𝔸] γ) :
    uncurry (curry (𝔸 := 𝔸) f) x = f x :=
  rfl

@[simp]
theorem AddMap.curry_uncurry {F : Type*} [LinearClass F 𝔸 γ (α →&[𝔸] β)] (f : F) (z : γ) :
    curry (uncurry (𝔸 := 𝔸) f) z = f z := by
  apply AddMap.ext _ _ <;> aesop

def AddMap.curryEquiv : (α &[𝔸] γ →ₗ[𝔸] β) ≃ (γ →ₗ[𝔸] α →&[𝔸] β) where
  toFun := curry
  invFun := uncurry
  left_inv _ := rfl
  right_inv _ := by ext : 1; simp

@[simp]
theorem AddMap.curryEquiv_apply (f : α &[𝔸] γ →ₗ[𝔸] β) :
    curryEquiv f = curry f :=
  rfl

@[simp]
theorem AddMap.curryEquiv_symm_apply (f : γ →ₗ[𝔸] α →&[𝔸] β) :
    curryEquiv.symm f = uncurry f :=
  rfl

/-!
## Composition
-/

def AddMap.precomp (f : α →ₗ[𝔸] β) :
    (β →&[𝔸] γ) →ₗ[𝔸] α →&[𝔸] γ :=
  curryEquiv ((AddProd.first f).trans eval)

def AddMap.postcomp (f : β →ₗ[𝔸] γ) :
    (α →&[𝔸] β) →ₗ[𝔸] α →&[𝔸] γ :=
  curryEquiv (eval.trans f)
