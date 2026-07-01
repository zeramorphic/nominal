module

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
