module

public import Mathlib.Data.Part
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Finset.Prod
public import Nominal.Basic.Homogeneity
public import Nominal.Constructors.List
public import Nominal.Modal.Components

@[expose] public section

/-!
# Dirichlet product

Here we define the nominal set equivalent of the Dirichlet product of combinatorial species.
See, e.g., either [this nLab page](https://ncatlab.org/nlab/show/species) or
[this other nLab page](https://ncatlab.org/johnbaez/show/Dirichlet+species+and+the+Hasse-Weil+zeta+function)
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
  {α β γ δ : Sort*} [Nominal 𝔸 α] [Nominal 𝔸 β]

structure DirichletProd' (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Sort*) [Nominal 𝔸 α] [Nominal 𝔸 β] where
  fst : α
  snd : β
  map : supp (𝔸 := 𝔸) fst → supp (𝔸 := 𝔸) snd → 𝔸
  map_nodup : ∀ a₁ a₂ b₁ b₂, map a₁ b₁ = map a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

structure DirichletProd'.Equiv (x y : DirichletProd' 𝔸 α β) where
  π₁ : Finperm 𝔸
  π₂ : Finperm 𝔸
  fst : y.fst = π₁ ⬝ x.fst
  snd : y.snd = π₂ ⬝ x.snd
  map : ∀ a b, y.map a b = x.map
    ⟨π₁⁻¹ a, by simpa [fst] using a.property⟩ ⟨π₂⁻¹ b, by simpa [snd] using b.property⟩

def DirichletProd'.Equiv.refl (x : DirichletProd' 𝔸 α β) : x.Equiv x :=
  ⟨1, 1, by simp, by simp, by simp⟩

def DirichletProd'.Equiv.symm {x y : DirichletProd' 𝔸 α β} (h : x.Equiv y) : y.Equiv x :=
  ⟨h.π₁⁻¹, h.π₂⁻¹, by simp [h.fst], by simp [h.snd], by simp [h.map]⟩

def DirichletProd'.Equiv.trans {x y z : DirichletProd' 𝔸 α β}
    (h₁ : x.Equiv y) (h₂ : y.Equiv z) : x.Equiv z :=
  ⟨h₂.π₁ * h₁.π₁, h₂.π₂ * h₁.π₂,
    by simp [h₁.fst, h₂.fst], by simp [h₁.snd, h₂.snd], by simp [h₁.map, h₂.map]⟩

instance DirichletProd'.instSetoid : Setoid (DirichletProd' 𝔸 α β) where
  r x y := Nonempty (x.Equiv y)
  iseqv := ⟨λ x ↦ ⟨Equiv.refl x⟩, λ h ↦ h.map .symm,
    λ h₁ h₂ ↦ h₁.elim (λ h₁' ↦ h₂.elim (λ h₂' ↦ ⟨h₁'.trans h₂'⟩))⟩

/-- The *Dirichlet product* of nominal sets `α` and `β`.
The type `α ⊠ β` represents disjoint ownership of `α`-many equal copies of `β`. -/
def DirichletProd (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Sort*) [Nominal 𝔸 α] [Nominal 𝔸 β] :=
  Quotient (DirichletProd'.instSetoid (𝔸 := 𝔸) (α := α) (β := β))

@[inherit_doc] notation:100 α:100 " ⊠[" 𝔸 "] " β:101 => DirichletProd 𝔸 α β

def DirichletProd.mk (x : DirichletProd' 𝔸 α β) : α ⊠[𝔸] β :=
  Quotient.mk' x

protected theorem DirichletProd.sound {x y : DirichletProd' 𝔸 α β} (h : x.Equiv y) :
    (mk x : α ⊠[𝔸] β) = mk y :=
  Quotient.sound ⟨h⟩

protected def DirichletProd.lift (f : DirichletProd' 𝔸 α β → γ)
    (h : (a b : DirichletProd' 𝔸 α β) → a.Equiv b → f a = f b) :
    α ⊠[𝔸] β → γ :=
  Quotient.lift f (λ a b hab ↦ hab.elim (h a b))

@[simp]
theorem DirichletProd.lift_mk (f : DirichletProd' 𝔸 α β → γ)
    (h : (a b : DirichletProd' 𝔸 α β) → a.Equiv b → f a = f b)
    (x : DirichletProd' 𝔸 α β) :
    DirichletProd.lift f h (mk x) = f x :=
  rfl

@[elab_as_elim]
protected theorem DirichletProd.inductionOn {motive : α ⊠[𝔸] β → Prop}
    (q : α ⊠[𝔸] β)
    (h : (a : DirichletProd' 𝔸 α β) → motive (DirichletProd.mk a)) : motive q :=
  Quotient.inductionOn q h

@[inline, elab_as_elim]
protected def DirichletProd.rec.{v} {motive : DirichletProd 𝔸 α β → Sort v}
    (f : (a : DirichletProd' 𝔸 α β) → motive (DirichletProd.mk a))
    (h : (a b : DirichletProd' 𝔸 α β) → (p : a.Equiv b) →
      Eq.ndrec (f a) (DirichletProd.sound p) = f b)
    (q : α ⊠[𝔸] β) : motive q :=
  Quotient.rec f (λ a b p ↦ p.elim (h a b)) q

@[simps]
def DirichletProd'.perm (π : Finperm 𝔸) (x : DirichletProd' 𝔸 α β) : DirichletProd' 𝔸 α β where
  fst := x.fst
  snd := x.snd
  map a b := π ⬝ x.map a b
  map_nodup _ _ _ _ h := by
    simp only [Finperm.perm_name_eq, EmbeddingLike.apply_eq_iff_eq] at h
    exact x.map_nodup _ _ _ _ h

instance : HasPerm 𝔸 (α ⊠[𝔸] β) where
  perm π := DirichletProd.lift (DirichletProd.mk ∘ DirichletProd'.perm π)
    (by
      rintro x y ⟨π₁, π₂, fst, snd, map⟩
      apply DirichletProd.sound
      refine ⟨π₁, π₂, fst, snd, ?_⟩
      intro a b
      simp only [DirichletProd'.perm_map, Finperm.perm_name_eq, EmbeddingLike.apply_eq_iff_eq]
      exact map a b)

@[simp]
theorem DirichletProd.perm_mk (x : DirichletProd' 𝔸 α β) (π : Finperm 𝔸) :
    π ⬝ mk x = mk (x.perm π) :=
  rfl

instance : MulPerm 𝔸 (α ⊠[𝔸] β) where
  one_perm x := by
    induction x using DirichletProd.inductionOn with | h x =>
    apply DirichletProd.sound
    refine ⟨1, 1, by simp, by simp, by simp⟩
  mul_perm π₁ π₂ x := by
    induction x using DirichletProd.inductionOn with | h x =>
    apply DirichletProd.sound
    refine ⟨1, 1, by simp, by simp, by simp⟩

protected def DirichletProd'.supp (x : DirichletProd' 𝔸 α β) : Finset 𝔸 :=
  (supp x.fst).attach.biUnion (λ a ↦ (supp x.snd).attach.image (x.map a))

@[simp]
theorem DirichletProd'.map_mem_supp (x : DirichletProd' 𝔸 α β)
    (a : supp x.fst) (b : supp x.snd) :
    x.map a b ∈ x.supp := by
  rw [DirichletProd'.supp]
  grind

theorem DirichletProd'.mem_supp_iff (x : DirichletProd' 𝔸 α β) (a : 𝔸) :
    a ∈ x.supp ↔ ∃ b c, a = x.map b c := by
  rw [DirichletProd'.supp]
  grind

theorem DirichletProd'.supp_eq_of_equiv (x y : DirichletProd' 𝔸 α β) (h : x.Equiv y) :
    x.supp = y.supp := by
  ext a
  rw [DirichletProd'.mem_supp_iff, DirichletProd'.mem_supp_iff]
  constructor
  · rintro ⟨b, c, rfl⟩
    obtain ⟨π₁, π₂, fst, snd, map⟩ := h.symm
    exact ⟨_, _, map b c⟩
  · rintro ⟨b, c, rfl⟩
    obtain ⟨π₁, π₂, fst, snd, map⟩ := h
    exact ⟨_, _, map b c⟩

@[simp]
theorem DirichletProd'.perm_supp (x : DirichletProd' 𝔸 α β) (π : Finperm 𝔸) :
    (x.perm π).supp = π ⬝ x.supp := by
  ext a
  simp only [mem_supp_iff, perm_map, Subtype.exists, perm_snd, perm_fst,
    Finset.mem_perm, perm_eq_iff_eq_inv_perm, inv_inv]
  rfl

protected def DirichletProd.supp : α ⊠[𝔸] β →ₗ[𝔸] Finset 𝔸 where
  toFun := DirichletProd.lift DirichletProd'.supp DirichletProd'.supp_eq_of_equiv
  map_perm' π x := by
    induction x using DirichletProd.inductionOn with | h x =>
    simp only [perm_mk, lift_mk, DirichletProd'.perm_supp]
  supports_of_map_supports' x s h π hπ := by
    induction x using DirichletProd.inductionOn with | h x =>
    simp only [Finset.supports_iff, supp_name_eq, Finset.singleton_subset_iff] at h
    apply DirichletProd.sound
    exact ⟨1, 1, by simp, by simp, by aesop⟩

instance : Nominal 𝔸 (α ⊠[𝔸] β) where
  finsupp x := Finsupp.liftNominal DirichletProd.supp x.supp (by simp)

@[simp]
theorem DirichletProd.supp_mk (x : DirichletProd' 𝔸 α β) :
    supp (mk x) = x.supp :=
  rfl

/-!
## Functoriality
-/

variable [Nominal 𝔸 γ] [Nominal 𝔸 δ]

@[simps]
def DirichletProd'.mapₑ {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ]
    (f : F) (g : G) (x : DirichletProd' 𝔸 α γ) :
    DirichletProd' 𝔸 β δ where
  fst := f x.fst
  snd := g x.snd
  map a b := x.map ⟨a, supp_apply_subset f x.fst a.property⟩
    ⟨b, supp_apply_subset g x.snd b.property⟩
  map_nodup _ _ _ _ h := by simpa using x.map_nodup _ _ _ _ h

def DirichletProd'.mapₑ_equiv {F G : Type*}
    [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ]
    (f : F) (g : G) (x y : DirichletProd' 𝔸 α γ) (h : x.Equiv y) :
    (mapₑ f g x).Equiv (mapₑ f g y) :=
  ⟨h.π₁, h.π₂, by simp [h.fst], by simp [h.snd], by simp [h.map]⟩

/-- Functoriality of Dirichlet product in the category of nominal sets and equivariant maps. -/
def DirichletProd.mapₑ {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ]
    (f : F) (g : G) :
    α ⊠[𝔸] γ →ₑ[𝔸] β ⊠[𝔸] δ where
  toFun := DirichletProd.lift (mk ∘ DirichletProd'.mapₑ f g)
    (λ x y h ↦ DirichletProd.sound (DirichletProd'.mapₑ_equiv _ _ _ _ h))
  map_perm' π x := by
    induction x using DirichletProd.inductionOn with | h x =>
    apply DirichletProd.sound
    exact ⟨1, 1, by simp, by simp, by aesop⟩

@[simp]
theorem DirichletProd.mapₑ_mk
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 γ δ]
    (f : F) (g : G) (x : DirichletProd' 𝔸 α γ) :
    mapₑ f g (mk x) = mk (x.mapₑ f g) :=
  rfl

/-- Functoriality of Dirichlet product in the category of nominal sets and linear maps. -/
def DirichletProd.mapₗ {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 γ δ]
    (f : F) (g : G) :
    α ⊠[𝔸] γ →ₗ[𝔸] β ⊠[𝔸] δ :=
  LinearMap.mkOfSuppEq (mapₑ f g) (by
    intro x
    induction x using DirichletProd.inductionOn with | h x =>
    ext a
    simp only [supp_mk, DirichletProd'.mem_supp_iff, Subtype.exists, mapₑ_mk,
      DirichletProd'.mapₑ_map, DirichletProd'.mapₑ_snd, DirichletProd'.mapₑ_fst]
    constructor
    · rintro ⟨b, hb, c, hc, rfl⟩
      exact ⟨b, by rwa [supp_apply_eq], c, by rwa [supp_apply_eq], rfl⟩
    · rintro ⟨b, hb, c, hc, rfl⟩
      exact ⟨b, by rwa [supp_apply_eq] at hb, c, by rwa [supp_apply_eq] at hc, rfl⟩)

/-!
# Monoidal structure
-/

@[simps]
def DirichletProd'.symm (x : DirichletProd' 𝔸 α β) : DirichletProd' 𝔸 β α where
  fst := x.snd
  snd := x.fst
  map a b := x.map b a
  map_nodup a₁ a₂ b₁ b₂ h := (x.map_nodup b₁ b₂ a₁ a₂ h).symm

def DirichletProd'.symm_of_equiv (x y : DirichletProd' 𝔸 α β) (h : x.Equiv y) :
    x.symm.Equiv y.symm where
  π₁ := h.π₂
  π₂ := h.π₁
  fst := h.snd
  snd := h.fst
  map a b := h.map b a

def DirichletProd.symm' : DirichletProd 𝔸 α β → DirichletProd 𝔸 β α :=
  DirichletProd.lift (mk ∘ DirichletProd'.symm)
    (λ x y h ↦ DirichletProd.sound (DirichletProd'.symm_of_equiv x y h))

def DirichletProd.symm : DirichletProd 𝔸 α β ≃[𝔸] DirichletProd 𝔸 β α where
  toFun := DirichletProd.symm'
  invFun := DirichletProd.symm'
  left_inv x := by induction x using DirichletProd.inductionOn with | h x => rfl
  right_inv x := by induction x using DirichletProd.inductionOn with | h x => rfl
  map_perm' π x := by induction x using DirichletProd.inductionOn with | h x => rfl

def DirichletProd'.evalπ [LinearOrder 𝔸] (x : DirichletProd' 𝔸 𝔸 α) : Finperm 𝔸 :=
  Finperm.ofInj (𝔸 := 𝔸) (s := supp x.snd) (t := x.supp)
    ⟨λ a ↦ ⟨x.map ⟨x.fst, by simp⟩ a, by aesop⟩,
      λ a₁ a₂ h ↦ (x.map_nodup _ _ _ _ (congr_arg Subtype.val h)).2⟩

def DirichletProd'.eval [LinearOrder 𝔸] (x : DirichletProd' 𝔸 𝔸 α) : α :=
  x.evalπ ⬝ x.snd

theorem DirichletProd'.eval_of_equiv [LinearOrder 𝔸]
    (x y : DirichletProd' 𝔸 𝔸 α) (h : x.Equiv y) :
    x.eval = y.eval := by
  rw [eval, eval]
  conv_rhs => right; rw [h.snd]
  rw [← mul_perm]
  apply (supp_supports x.snd).perm_eq_perm
  intro a ha
  rw [Finperm.coe_mul, Function.comp_apply, DirichletProd'.evalπ,
    Finperm.ofInj_apply_of_mem _ _ ha, DirichletProd'.evalπ, Finperm.ofInj_apply_of_mem]
  · simp [h.map, h.fst]
  · rw [h.snd]
    simp only [map_perm, Finset.mem_perm, Finperm.perm_name_eq, Finperm.inv_apply_self]
    exact ha

def DirichletProd.leftUnitInv [Inhabited 𝔸] [LinearOrder 𝔸] :
    α ≃[𝔸] 𝔸 ⊠[𝔸] α where
  toFun x := mk ⟨default, x, λ _ a ↦ a, by
    intros a₁ a₂ b₁ b₂ h
    have ha₁ := a₁.property
    have ha₂ := a₂.property
    simp only [supp_name_eq, Finset.mem_singleton] at ha₁ ha₂
    grind⟩
  invFun := DirichletProd.lift DirichletProd'.eval DirichletProd'.eval_of_equiv
  left_inv := by
    intro x
    simp only [supp_name_eq, lift_mk, DirichletProd'.eval]
    apply supp_supports x
    intro a ha
    rw [DirichletProd'.evalπ, Finperm.ofInj_apply_of_mem _ _ ha]
    rfl
  right_inv := by
    intro x
    induction x using DirichletProd.inductionOn with | h x =>
    apply DirichletProd.sound
    simp only [lift_mk, supp_name_eq]
    apply DirichletProd'.Equiv.symm
    refine ⟨Finperm.swap default x.fst, x.evalπ, by simp, by simp [DirichletProd'.eval], ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [supp_name_eq, Finset.mem_singleton] at ha
    cases ha
    simp only [supp_name_eq, Finperm.swap_inv, Finperm.swap_apply_left]
    simp only [DirichletProd'.eval, map_perm, Finset.mem_perm, Finperm.perm_name_eq] at hb
    have := Finperm.ofInj_apply_of_mem (𝔸 := 𝔸) (s := supp x.snd) (t := x.supp)
      ⟨λ a ↦ ⟨x.map ⟨x.fst, by simp⟩ a, by aesop⟩,
        λ a₁ a₂ h ↦ (x.map_nodup _ _ _ _ (congr_arg Subtype.val h)).2⟩ _ hb
    unfold DirichletProd'.evalπ at this
    simp only [supp_name_eq, Finperm.apply_inv_self, Function.Embedding.coeFn_mk] at this
    exact this
  map_perm' π x := by
    apply DirichletProd.sound
    exact ⟨1, π⁻¹, by simp, by simp, by simp⟩

def DirichletProd.leftUnit [Inhabited 𝔸] [LinearOrder 𝔸] :
    𝔸 ⊠[𝔸] α ≃[𝔸] α :=
  leftUnitInv.symm

/-- This lives in an unnecessarily high universe - that's fine. -/
structure DirichletProd3'.{u₀, u₁, u₂, u₃} (𝔸 : Type u₀) [DecidableEq 𝔸] [Infinite 𝔸]
    (α : Sort u₁) (β : Sort u₂) (γ : Sort u₃) [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] :
    Type (max u₀ u₁ u₂ u₃) where
  fst : α
  snd : β
  thd : γ
  map : supp (𝔸 := 𝔸) fst → supp (𝔸 := 𝔸) snd → supp (𝔸 := 𝔸) thd → 𝔸
  map_nodup : ∀ a₁ a₂ b₁ b₂ c₁ c₂, map a₁ b₁ c₁ = map a₂ b₂ c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂

structure DirichletProd3'.Equiv (x y : DirichletProd3' 𝔸 α β γ) where
  π₁ : Finperm 𝔸
  π₂ : Finperm 𝔸
  π₃ : Finperm 𝔸
  fst : y.fst = π₁ ⬝ x.fst
  snd : y.snd = π₂ ⬝ x.snd
  thd : y.thd = π₃ ⬝ x.thd
  map : ∀ a b  c, y.map a b c = x.map
    ⟨π₁⁻¹ a, by simpa [fst] using a.property⟩
    ⟨π₂⁻¹ b, by simpa [snd] using b.property⟩
    ⟨π₃⁻¹ c, by simpa [thd] using c.property⟩

def DirichletProd3'.Equiv.refl (x : DirichletProd3' 𝔸 α β γ) : x.Equiv x :=
  ⟨1, 1, 1, by simp, by simp, by simp, by simp⟩

def DirichletProd3'.Equiv.symm {x y : DirichletProd3' 𝔸 α β γ} (h : x.Equiv y) : y.Equiv x :=
  ⟨h.π₁⁻¹, h.π₂⁻¹, h.π₃⁻¹, by simp [h.fst], by simp [h.snd], by simp [h.thd], by simp [h.map]⟩

def DirichletProd3'.Equiv.trans {x y z : DirichletProd3' 𝔸 α β γ}
    (h₁ : x.Equiv y) (h₂ : y.Equiv z) : x.Equiv z :=
  ⟨h₂.π₁ * h₁.π₁, h₂.π₂ * h₁.π₂, h₂.π₃ * h₁.π₃,
    by simp [h₁.fst, h₂.fst], by simp [h₁.snd, h₂.snd], by simp [h₁.thd, h₂.thd],
    by simp [h₁.map, h₂.map]⟩

instance DirichletProd3'.instSetoid : Setoid (DirichletProd3' 𝔸 α β γ) where
  r x y := Nonempty (x.Equiv y)
  iseqv := ⟨λ x ↦ ⟨Equiv.refl x⟩, λ h ↦ h.map .symm,
    λ h₁ h₂ ↦ h₁.elim (λ h₁' ↦ h₂.elim (λ h₂' ↦ ⟨h₁'.trans h₂'⟩))⟩

/-- The Dirichlet triple product. -/
def DirichletProd3 (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β γ : Sort*) [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] :=
  Quotient (DirichletProd3'.instSetoid (𝔸 := 𝔸) (α := α) (β := β) (γ := γ))

def DirichletProd.assoc_aux (x : DirichletProd' 𝔸 (α ⊠[𝔸] β) γ)
    (x₁ : DirichletProd' 𝔸 α β) :
    Part (DirichletProd3 𝔸 α β γ) where
  Dom := mk x₁ = x.fst
  get hx :=
    Quotient.mk' ⟨x₁.fst, x₁.snd, x.snd, λ a b c ↦ x.map ⟨x₁.map a b, by simp [← hx]⟩ c, by
      intro a₁ a₂ b₁ b₂ c₁ c₂ h
      obtain ⟨h₁, h₂⟩ := x.map_nodup _ _ _ _ h
      have := x₁.map_nodup _ _ _ _ (Subtype.mk_eq_mk.mp h₁)
      exact ⟨this.1, this.2, h₂⟩⟩

def DirichletProd.assoc_aux₂ (x : DirichletProd' 𝔸 (α ⊠[𝔸] β) γ) :
    Part (DirichletProd3 𝔸 α β γ) :=
  DirichletProd.lift
    (DirichletProd.assoc_aux x)
    (by
      intro y z h
      apply Part.ext'
      · simp [assoc_aux, DirichletProd.sound h]
      intro h₁ h₂
      simp only [assoc_aux]
      apply Quotient.sound
      refine ⟨h.π₁, h.π₂, 1, h.fst, h.snd, by simp, by simp [h.map]⟩)
    x.fst

theorem DirichletProd.assoc_aux₂_dom (x : DirichletProd' 𝔸 (α ⊠[𝔸] β) γ) :
    (assoc_aux₂ x).Dom := by
  obtain ⟨x, y, map, map_nodup⟩ := x
  induction x using DirichletProd.inductionOn with | h x =>
  simp [assoc_aux₂, assoc_aux]

def DirichletProd.assoc_aux₃ : (α ⊠[𝔸] β) ⊠[𝔸] γ → DirichletProd3 𝔸 α β γ :=
  DirichletProd.lift (λ x ↦ (assoc_aux₂ x).get (assoc_aux₂_dom x))
    (by
      rintro ⟨x₁, y₁, m₁, h₁⟩ ⟨x₂, y₂, m₂, h₂⟩ h
      induction x₁ using DirichletProd.inductionOn with | h x₁ =>
      induction x₂ using DirichletProd.inductionOn with | h x₂ =>
      simp [assoc_aux₂, assoc_aux]
      apply Quotient.sound
      obtain ⟨π₁, π₂, fst, snd, map⟩ := h
      obtain ⟨π₁', π₂', fst', snd', map'⟩ := Quotient.exact fst
      simp only [perm_mk, supp_mk, Subtype.forall, DirichletProd'.perm_fst, DirichletProd'.perm_snd,
        DirichletProd'.perm_map, Finperm.perm_name_eq] at fst snd map fst' snd' map'
      refine ⟨π₁'⁻¹, π₂'⁻¹, π₂, by simp [fst'], by simp [snd'], snd, ?_⟩
      simp only [inv_inv, Subtype.forall]
      intro a ha b hb c hc
      generalize_proofs pf₁ pf₂ pf₃ pf₄ pf₅
      apply (map _ _ _ _).trans
      congr 1
      apply Subtype.ext
      dsimp only
      rw [← Finperm.perm_name_eq, inv_perm_eq_iff, Finperm.perm_name_eq]
      refine Eq.trans ?_ (map' (π₁' a) pf₂ (π₂' b) pf₃).symm
      simp)

def CInfinite.inject {𝔸 α : Type*} [LinearOrder α] [LinearOrder 𝔸] [CInfinite 𝔸]
    (s : Finset α) : s ↪ 𝔸 :=
  (Finset.computeEquivFin s).toEmbedding.trans
    ⟨λ n ↦ stream ∅ n, λ _ _ h ↦ Fin.eq_of_val_eq (stream_injective ∅ h)⟩

def DirichletProd3'.assocSet (x : DirichletProd3' 𝔸 α β γ) : Finset (𝔸 × 𝔸) :=
  (supp (𝔸 := 𝔸) x.fst).product (supp (𝔸 := 𝔸) x.snd)

def DirichletProd3'.assocSetGet [LinearOrder 𝔸] [CInfinite 𝔸]
    (x : DirichletProd3' 𝔸 α β γ) (a : 𝔸)
    (ha : a ∈ Set.range (CInfinite.inject (x.assocSet.map toLex.toEmbedding))) :
    Finset.map toLex.toEmbedding x.assocSet :=
  (x.assocSet.map toLex.toEmbedding).attach.choose
    (CInfinite.inject (𝔸 := 𝔸) (x.assocSet.map toLex.toEmbedding) · = a)
    (by obtain ⟨y, rfl⟩ := ha; simp)

theorem DirichletProd3'.assocSetGet_injective [LinearOrder 𝔸] [CInfinite 𝔸]
    {x : DirichletProd3' 𝔸 α β γ} {a₁ a₂ : 𝔸}
    {ha₁ : a₁ ∈ Set.range (CInfinite.inject (x.assocSet.map toLex.toEmbedding))}
    {ha₂ : a₂ ∈ Set.range (CInfinite.inject (x.assocSet.map toLex.toEmbedding))}
    (h : x.assocSetGet a₁ ha₁ = x.assocSetGet a₂ ha₂) : a₁ = a₂ := by
  rw [assocSetGet, Finset.choose_eq_iff] at h
  rw [← h.2]
  exact (x.assocSet.map toLex.toEmbedding).attach.choose_property
    (CInfinite.inject (𝔸 := 𝔸) (x.assocSet.map toLex.toEmbedding) · = a₂) _

def DirichletProd.assoc'_aux [LinearOrder 𝔸] [CInfinite 𝔸] :
    DirichletProd3 𝔸 α β γ → (α ⊠[𝔸] β) ⊠[𝔸] γ :=
  Quotient.lift
    (λ x ↦ mk ⟨
      mk ⟨x.fst, x.snd, λ a b ↦
        CInfinite.inject (𝔸 := 𝔸)
          (x.assocSet.map toLex.toEmbedding)
          ⟨toLex (a, b), by simp [DirichletProd3'.assocSet]⟩, by simp⟩,
      x.thd,
      λ a b ↦
        let t := x.assocSetGet a (by
          obtain ⟨a, ha⟩ := a
          rw [supp_mk, DirichletProd'.mem_supp_iff] at ha
          obtain ⟨c, d, rfl⟩ := ha
          simp)
        x.map
          ⟨(ofLex t.val).fst,
            by have := t.property; simp [DirichletProd3'.assocSet] at this; exact this.1⟩
          ⟨(ofLex t.val).snd,
            by have := t.property; simp [DirichletProd3'.assocSet] at this; exact this.2⟩ b,
      by
        rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h
        obtain ⟨h₁, h₂, h₃⟩ := x.map_nodup _ _ _ _ _ _ h
        refine ⟨?_, h₃⟩
        simp only [Subtype.mk.injEq] at h₁ h₂
        have := Prod.ext h₁ h₂
        simp only [EmbeddingLike.apply_eq_iff_eq, SetLike.coe_eq_coe] at this
        cases x.assocSetGet_injective this
        rfl⟩)
    (by
      rintro x y ⟨h⟩
      apply DirichletProd.sound
      refine ⟨1, 1, ?_, ?_, ?_⟩
      · apply DirichletProd.sound
        refine ⟨h.π₁⁻¹, h.π₂⁻¹, ?_, ?_, ?_⟩
        · simp [h.fst]
        · simp [h.snd]
        · rintro ⟨a, ha⟩ ⟨b, hb⟩
          simp
          sorry
      · sorry
      · sorry
      )

def DirichletProd.assoc :
    (α ⊠[𝔸] β) ⊠[𝔸] γ ≃[𝔸] α ⊠[𝔸] (β ⊠[𝔸] γ) where
  toFun := sorry
  invFun := sorry
  left_inv := sorry
  right_inv := sorry
  map_perm' := sorry
