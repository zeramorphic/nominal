module

public import Nominal.Category.FinBij
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Restrictions of nominal sets

In this file, we define the restriction of a nominal set to a particular finite set of atomic
resources. This is functorial, and has both adjoints.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {s t : Finset 𝔸} {α β γ δ : Type*}

/-- The restriction of a nominal set to a particular finite set of "resources".
Mathematically, the restriction of a nominal set $`X` to a finite set $`s` is written $`X|_s`. -/
@[ext]
structure Restrict (s : Finset 𝔸) (α : Type*) [Nominal 𝔸 α] where
  /-- The underlying value whose support is exactly {lean}`s`. -/
  val : α
  prop : supp val = s

/-- Linear maps $`f : X → Y` preserve supports, so give rise to maps $`f|_s : X|_s → Y|_s`. -/
def Restrict.map [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} (f : F) [LinearClass F 𝔸 α β] (x : Restrict s α) : Restrict s β where
  val := f x.val
  prop := by rw [supp_apply_eq]; exact x.prop

/-- Linear embeddings $`f : X ↪ Y` preserve supports, so give rise to embeddings
$`f|_s : X|_s ↪ Y|_s`. -/
def Restrict.embedding [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} (f : F) [LinearClass F 𝔸 α β] [EmbeddingLike F α β] (s : Finset 𝔸) :
    Restrict s α ↪ Restrict s β where
  toFun := Restrict.map f
  inj' _ _ h := Restrict.ext (EmbeddingLike.injective f (congr_arg Restrict.val h))

/-- The right adjoint of the restriction functor $`(-)|_s`. -/
structure CorestrictR (s : Finset 𝔸) (α : Type*) where
  /-- A finite set of atoms. -/
  supp' : Finset 𝔸
  /-- Given an equivalence {lit}`supp' ≃ s`, produce some element of {lean}`α`.
  Note in particular that if {lit}`supp'` and {lean}`s` have different cardinalities,
  {lit}`FinpermBij supp' s` is the empty type and this function is uniquely defined. -/
  get' : FinpermBij supp' s → α

omit [Infinite 𝔸] in
theorem CorestrictR.ext' {x y : CorestrictR s α}
    (h₁ : x.supp' = y.supp')
    (h₂ : ∀ e, x.get' ((FinpermBij.mk ⟨1, by rw [h₁, one_perm]⟩).trans e) = y.get' e) :
    x = y := by
  obtain ⟨t, f⟩ := x
  obtain ⟨u, g⟩ := y
  cases h₁
  simp only [mk.injEq, heq_eq_eq, true_and]
  ext e
  convert h₂ e
  aesop

instance : MulPerm 𝔸 (CorestrictR s α) where
  perm π x := {
    supp' := π ⬝ x.supp'
    get' e := x.get' ((FinpermBij.mk ⟨π, rfl⟩).trans e)
  }
  one_perm x := by
    apply CorestrictR.ext' (by simp)
    intro e
    dsimp only
    congr 1
    aesop
  mul_perm π₁ π₂ x := by
    apply CorestrictR.ext' (by simp)
    intro e
    dsimp only
    congr 1
    aesop

/-- Utility definition for the nominal instance on {name}`CorestrictR`. -/
def CorestrictR.supp'' :
    CorestrictR s α →ₗ[𝔸] Finset 𝔸 where
  toFun := CorestrictR.supp'
  map_perm' _ _ := rfl
  supports_of_map_supports' x t ht π hπ := by
    apply ext' (ht π hπ)
    intro e
    change x.get' _ = x.get' _
    congr 1
    apply FinpermBij.ext
    intro a ha
    simp only [FinpermBij.trans_apply, FinpermBij.apply_mk, Finperm.perm_name_eq,
      Finperm.coe_one, id_eq]
    rw [supports_iff, Finset.supp_name_eq, LinearMap.refl_apply] at ht
    simp [hπ a (ht ha)]

instance : Nominal 𝔸 (CorestrictR s α) where
  finsupp x := Finsupp.liftNominal CorestrictR.supp'' x.supp' (by simp; rfl)

/-- Given an equivalence {lit}`supp' ≃ s`, produce some element of {lean}`α`.
Note in particular that if {lit}`supp'` and {lean}`s` have different cardinalities,
{lit}`FinpermBij supp' s` is the empty type and this function is uniquely defined. -/
def CorestrictR.get (x : CorestrictR s α) :
    FinpermBij (supp x) s → α :=
  x.get'

@[simp]
theorem CorestrictR.supp_mk
    (t : Finset 𝔸) (f : FinpermBij t s → α) :
    supp (CorestrictR.mk t f) = t :=
  rfl

@[simp]
theorem CorestrictR.get_mk
    (t : Finset 𝔸) (f : FinpermBij t s → α) :
    get (CorestrictR.mk t f) = f :=
  rfl

@[ext (iff := false)]
theorem CorestrictR.ext {x y : CorestrictR s α}
    (h₁ : supp (𝔸 := 𝔸) x = supp y)
    (h₂ : ∀ e, x.get ((FinpermBij.mk ⟨1, by rw [h₁, one_perm]⟩).trans e) = y.get e) :
    x = y :=
  ext' h₁ h₂

/-- {name}`CorestrictR` is functorial from $`\mathbf{Set}` to $`\mathbf{Nom}_=`. -/
def CorestrictR.map (f : α → β) :
    CorestrictR s α →ₗ[𝔸] CorestrictR s β :=
  LinearMap.mkOfSuppEq
    {
      toFun x := ⟨supp x, f ∘ x.get⟩
      map_perm' _ _ := rfl
    }
    (λ _ ↦ rfl)

@[simp]
theorem CorestrictR.map_get (f : α → β)
    (x : CorestrictR s α) (e : FinpermBij (supp (map f x)) s) :
    get (map f x) e = f (x.get e) :=
  rfl

/-- The unit of the right restrict-corestrict adjunction. -/
def CorestrictR.unit [Nominal 𝔸 α] :
    α →ₗ[𝔸] CorestrictR s (Restrict s α) :=
  LinearMap.mkOfSuppEq
    {
      toFun x := ⟨supp x, λ e ↦ ⟨e.map x subset_rfl, e.supp_map x rfl⟩⟩
      map_perm' π x := by
        apply ext (by simp)
        intro e
        induction e using Quotient.inductionOn with | h e =>
        ext
        change (e.π * 1) ⬝ π ⬝ x = (e.π * π) ⬝ x
        simp
    }
    (λ _ ↦ rfl)

@[simp]
theorem CorestrictR.unit_get [Nominal 𝔸 α] (x : α)
    (e : FinpermBij (supp (unit x)) s) :
    get (unit x) e = ⟨e.map x subset_rfl, e.supp_map x rfl⟩ :=
  rfl

theorem CorestrictR.unit_naturality [Nominal 𝔸 α] [Nominal 𝔸 β]
    (f : α →ₗ[𝔸] β) (x : α) :
    unit (s := s) (f x) = map (Restrict.map f) (unit x) := by
  ext e
  · rw [supp_apply_eq, supp_apply_eq, supp_apply_eq, supp_apply_eq]
  · induction e using Quotient.inductionOn with | h e =>
    change (e.π * 1) ⬝ f x = f (e.π ⬝ x)
    simp

/-- The counit of the right restrict-corestrict adjunction. -/
def CorestrictR.counit
    (x : Restrict s (CorestrictR s α)) : α :=
  x.val.get (FinpermBij.mk ⟨1, by rw [one_perm, x.prop]⟩)

theorem CorestrictR.counit_naturality (f : α → β)
    (x : Restrict s (CorestrictR s α)) :
    counit (Restrict.map (map f) x) = f (counit x) :=
  rfl

@[simp]
theorem CorestrictR.left_triangle [Nominal 𝔸 α]
    (x : Restrict s α) :
    counit (Restrict.map unit x) = x := by
  ext
  exact one_perm _

@[simp]
theorem CorestrictR.right_triangle
    (x : CorestrictR s α) :
    map counit (unit x) = x := by
  ext e : 1
  · rw [supp_apply_eq, supp_apply_eq]
  induction e using Quotient.inductionOn with | h e =>
  change x.get _ = x.get _
  congr 1
  apply Quotient.sound
  intro a ha
  simp

/-- This has a slightly different presentation to the paper, so that we can
compute with the support directly and use {name}`FinpermBij` lemmas. -/
structure CorestrictL (s : Finset 𝔸) (α : Type*) where
  /-- The underlying element of {lean}`α`. -/
  val : α
  /-- A finite set constructively in bijection with {lean}`s`. -/
  supp' : Finset 𝔸
  /-- The bijection between {lean}`s` and {lit}`supp'` -/
  e' : FinpermBij s supp'

omit [Infinite 𝔸] in
theorem CorestrictL.ext' (x y : CorestrictL s α)
    (h₁ : x.val = y.val)
    (h₂ : x.supp' = y.supp')
    (h₃ : x.e'.trans (FinpermBij.mk ⟨1, by rw [h₂, one_perm]⟩) = y.e') :
    x = y := by
  obtain ⟨x, t, f⟩ := x
  obtain ⟨y, u, g⟩ := y
  cases h₁
  cases h₂
  simp only [mk.injEq, heq_eq_eq, true_and]
  dsimp only at h₃
  rw [← h₃]
  apply FinpermBij.ext
  intro a ha
  simp

instance : MulPerm 𝔸 (CorestrictL s α) where
  perm π x := {
    val := x.val
    supp' := π ⬝ x.supp'
    e' := x.e'.trans (FinpermBij.mk ⟨π, rfl⟩)
  }
  one_perm x := by
    apply CorestrictL.ext'
    case h₁ => rfl
    case h₂ => simp
    case h₃ => aesop
  mul_perm π₁ π₂ x := by
    apply CorestrictL.ext'
    case h₁ => rfl
    case h₂ => simp
    case h₃ => aesop

/-- Utility definition for the nominal instance on {name}`CorestrictL`. -/
def CorestrictL.supp'' :
    CorestrictL s α →ₗ[𝔸] Finset 𝔸 where
  toFun := CorestrictL.supp'
  map_perm' _ _ := rfl
  supports_of_map_supports' x t ht π hπ := by
    apply ext'
    case h₁ => rfl
    case h₂ => exact ht π hπ
    case h₃ =>
      ext a ha
      change ((x.e'.trans _).trans _).apply _ _ = _
      simp only [FinpermBij.trans_apply, FinpermBij.apply_mk, Finperm.perm_name_eq,
        Finperm.coe_one, id_eq]
      apply hπ
      rw [supports_iff, Finset.supp_name_eq, LinearMap.refl_apply] at ht
      apply ht
      exact x.e'.apply_mem a ha

instance : Nominal 𝔸 (CorestrictL s α) where
  finsupp x := Finsupp.liftNominal CorestrictL.supp'' x.supp' (by simp; rfl)

omit [Infinite 𝔸] in
@[simp]
theorem CorestrictL.perm_val (x : CorestrictL s α) (π : Finperm 𝔸) :
    (π ⬝ x).val = x.val :=
  rfl

/-- The bijection between {lean}`s` and {lit}`supp x` -/
def CorestrictL.e (x : CorestrictL s α) :
    FinpermBij s (supp x) :=
  x.e'

@[ext (iff := false)]
theorem CorestrictL.ext (x y : CorestrictL s α)
    (h₁ : x.val = y.val)
    (h₂ : supp (𝔸 := 𝔸) x = supp y)
    (h₃ : x.e.trans (FinpermBij.mk ⟨1, by rw [h₂, one_perm]⟩) = y.e) :
    x = y :=
  CorestrictL.ext' x y h₁ h₂ h₃

/-- {name}`CorestrictL` is functorial from $`\mathbf{Set}` to $`\mathbf{Nom}_=`. -/
def CorestrictL.map (f : α → β) :
    CorestrictL s α →ₗ[𝔸] CorestrictL s β :=
  LinearMap.mkOfSuppEq
    {
      toFun x := {
        val := f x.val
        supp' := supp x
        e' := x.e
      }
      map_perm' _ _ := rfl
    }
    (λ _ ↦ rfl)

/-- The unit of the left restrict-corestrict adjunction. -/
def CorestrictL.unit (x : α) : Restrict s (CorestrictL s α) where
  val := {
    val := x
    supp' := s
    e' := FinpermBij.refl s
  }
  prop := rfl

/-- The counit of the left restrict-corestrict adjunction. -/
@[simps!]
def CorestrictL.counit [Nominal 𝔸 α] :
    CorestrictL s (Restrict s α) →ₗ[𝔸] α :=
  LinearMap.mkOfSuppEq
    {
      toFun x := x.e.map x.val.val x.val.prop.subset
      map_perm' π := by
        rintro ⟨⟨x, rfl⟩, t, e⟩
        induction e using Quotient.inductionOn with | h e =>
        change (π * e.π) ⬝ _ = π ⬝ _
        erw [FinpermBij.map_mk]
        simp
    }
    (λ x ↦ by
      rw [EquivariantMap.mk_map, FinpermBij.supp_map]
      exact x.val.prop)

theorem CorestrictL.counit_naturality [Nominal 𝔸 α] [Nominal 𝔸 β] (f : α →ₗ[𝔸] β)
    (x : CorestrictL s (Restrict s α)) :
    counit (map (Restrict.map f) x) = f (counit x) := by
  obtain ⟨⟨x, rfl⟩, t, e⟩ := x
  induction e using Quotient.inductionOn with | h e =>
  simp only [counit_toFun]
  change e.π ⬝ f x = f (e.π ⬝ x)
  rw [map_perm]

theorem CorestrictL.left_triangle
    (x : CorestrictL s α) :
    counit (map unit x) = x := by
  obtain ⟨x, t, e⟩ := x
  induction e using Quotient.inductionOn with | h e =>
  ext : 1
  case h₁ => rfl
  case h₂ => exact e.hπ
  case h₃ =>
    ext a ha
    simp only [FinpermBij.trans_apply, FinpermBij.apply_mk, Finperm.perm_name_eq,
      Finperm.coe_one, id_eq]
    change (e.π * 1) a = e.π a
    simp

@[simp]
theorem CorestrictL.right_triangle [Nominal 𝔸 α]
    (x : Restrict s α) :
    Restrict.map counit (unit x) = x := by
  obtain ⟨x, rfl⟩ := x
  ext
  apply one_perm
