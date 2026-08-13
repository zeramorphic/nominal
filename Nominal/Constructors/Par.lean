module

public import Mathlib.Data.Finset.SymmDiff
public import Nominal.Basic.Homogeneity
public import Nominal.Constructors.ArbitraryProd

public section

/-!
# Parallel composition

In this file, we define the *parallel composition* of nominal sets.
-/

open symmDiff

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
    {α β γ δ : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] [Nominal 𝔸 δ]

omit [Infinite 𝔸] in
theorem Finset.perm_inter (s t : Finset 𝔸) (π : Finperm 𝔸) :
    π ⬝ (s ∩ t) = (π ⬝ s) ∩ (π ⬝ t) :=
  by ext; simp

omit [Infinite 𝔸] in
theorem Finset.perm_symmDiff (s t : Finset 𝔸) (π : Finperm 𝔸) :
    π ⬝ (s ∆ t) = (π ⬝ s) ∆ (π ⬝ t) := by
  ext
  simp [Finset.mem_symmDiff]

@[expose]
def Par.Rel (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] (x y : α × β) : Prop :=
  ∃ π : Finperm 𝔸,
    (∀ a ∈ supp x.fst ∩ supp x.snd, π a = a) ∧
    π ⬝ x = y

theorem Par.rel_equivalence : Equivalence (Par.Rel 𝔸 (α := α) (β := β)) := by
  constructor
  case refl =>
    rintro ⟨x, y⟩
    use 1
    simp
  case symm =>
    rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩
    refine ⟨π⁻¹, ?_, by simp⟩
    intro a ha
    have := hπ (π⁻¹ a) (by aesop)
    rw [Finperm.apply_inv_self] at this
    rw [← this]
  case trans =>
    rintro ⟨x, y⟩ _ _ ⟨π₁, hπ₁, rfl⟩ ⟨π₂, hπ₂, rfl⟩
    refine ⟨π₂ * π₁, ?_, by simp⟩
    intro a ha
    rw [Finperm.coe_mul, Function.comp_apply]
    rw [hπ₂ (π₁ a), hπ₁ a ha]
    rw [Finset.mem_inter] at ha
    simpa

@[expose]
def parSetoid (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Setoid (α × β) where
  r := Par.Rel 𝔸
  iseqv := Par.rel_equivalence

@[expose]
def Par (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :=
    Quotient (parSetoid 𝔸 α β)

notation:100 α:100 " ⅋[" 𝔸 "] " β:101 => Par 𝔸 α β

@[expose]
def Par.mk (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α) (y : β) : α ⅋[𝔸] β :=
  Quotient.mk (parSetoid 𝔸 α β) (x, y)

theorem Par.eq_of_rel {x y : α × β} :
    Rel 𝔸 x y → Par.mk 𝔸 x.1 x.2 = Par.mk 𝔸 y.1 y.2 :=
  Quotient.sound (s := parSetoid 𝔸 α β)

theorem Par.sound {x₁ x₂ : α} {y₁ y₂ : β}
    (π : Finperm 𝔸) (hπ : ∀ a ∈ supp x₁ ∩ supp y₁, π a = a)
    (hπx : π ⬝ x₁ = x₂) (hπy : π ⬝ y₁ = y₂) :
    Par.mk 𝔸 x₁ y₁ = Par.mk 𝔸 x₂ y₂ :=
  Quotient.sound ⟨π, hπ, by rw [← hπx, ← hπy]; rfl⟩

theorem Par.sound' {x : α} {y : β}
    (π : Finperm 𝔸) (hπ : ∀ a ∈ supp x ∩ supp y, π a = a) :
    Par.mk 𝔸 (π ⬝ x) (π ⬝ y) = Par.mk 𝔸 x y :=
  (sound π hπ rfl rfl).symm

@[expose]
def Par.lift {γ : Sort*} (f : α × β → γ) :
    ((x y : α × β) → Par.Rel 𝔸 x y → f x = f y) → α ⅋[𝔸] β → γ :=
  Quotient.lift (s := (parSetoid 𝔸 α β)) f

@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem Par.inductionOn {motive : α ⅋[𝔸] β → Prop}
    (q : α ⅋[𝔸] β) (h : (x : α) → (y : β) → motive (Par.mk 𝔸 x y)) : motive q :=
  Quot.inductionOn q (λ x ↦ h x.1 x.2)

@[simp]
theorem Par.lift_mk {γ : Sort*} (f : α × β → γ)
    (h : (x y : α × β) → Par.Rel 𝔸 x y → f x = f y) (x : α) (y : β) :
    Par.lift f h (Par.mk 𝔸 x y) = f (x, y) :=
  rfl

theorem Par.exact {x₁ x₂ : α} {y₁ y₂ : β} :
    Par.mk 𝔸 x₁ y₁ = Par.mk 𝔸 x₂ y₂ → Par.Rel 𝔸 (x₁, y₁) (x₂, y₂) :=
  Quotient.exact

@[expose, inline, elab_as_elim]
def Par.rec {motive : α ⅋[𝔸] β → Sort*}
    (f : (x : α × β) → motive (mk 𝔸 x.1 x.2))
    (h : (x y : α × β) → (p : Par.Rel 𝔸 x y) → Eq.ndrec (f x) (eq_of_rel p) = f y)
    (q : α ⅋[𝔸] β) : motive q :=
  Quotient.rec f h q

theorem Par.mk_perm_eq_right {x : α} {y : β} (π : Finperm 𝔸)
    (h₁ : ∀ a, a ∈ supp x → a ∈ supp y → π a = a)
    (h₂ : ∀ a, a ∈ supp y → π a ∈ supp x → π a = a) :
    Par.mk 𝔸 x (π ⬝ y) = Par.mk 𝔸 x y := by
  have := (nonempty_linearOrder 𝔸).some
  set π' := Finperm.combine (π₁ := 1) (π₂ := π) (s₁ := supp x) (s₂ := supp y)
    (by simp only [Finperm.coe_one, id_eq]; grind)
    (by simp only [Finperm.coe_one, id_eq]; grind) with hπ
  symm
  apply sound π'
  · intro a ha
    rw [Finperm.combine_apply_of_mem₁, Finperm.coe_one, id_eq]
    exact Finset.mem_of_mem_filter a ha
  · rw [supp_supports]
    intro a ha
    rw [Finperm.combine_apply_of_mem₁ _ ha, Finperm.coe_one, id_eq]
  · rw [(supp_supports _).perm_eq_perm]
    intro a ha
    rw [Finperm.combine_apply_of_mem₂ _ ha]

def Par.freshen [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) : α × β :=
    Finperm.freshen (supp x.1 ∆ supp x.2) (supp x.1 ∪ supp x.2 ∪ s) ⬝ x

theorem Par.freshen_fresh [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) :
    Disjoint s (supp (freshen x s).1 ∆ supp (freshen x s).2) := by
  simp only [freshen, Finset.union_assoc, Prod.perm_fst, map_perm, Prod.perm_snd,
    ← Finset.perm_symmDiff, Finset.disjoint_iff_ne, Finset.mem_perm, Finperm.perm_name_eq, ne_eq]
  intro a ha b hb
  have := Finperm.freshen_notMem_of_mem (supp x.1 ∆ supp x.2) (supp x.1 ∪ supp x.2 ∪ s) _ hb
  simp only [Finset.union_assoc, Finperm.apply_inv_self, Finset.mem_union, not_or] at this
  grind

theorem Par.freshen_rel [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) :
    Rel 𝔸 x (freshen x s) := by
  refine ⟨Finperm.freshen (supp x.1 ∆ supp x.2) (supp x.1 ∪ supp x.2 ∪ s), ?_, rfl⟩
  intro a ha
  apply Finperm.freshen_apply_of_not_mem <;> grind [Finset.mem_symmDiff]

def Par.liftFresh [LinearOrder 𝔸] [CInfinite 𝔸] {γ : Sort*} (f : α × β → γ) (s : Finset 𝔸)
    (h : (x y : α × β) → Par.Rel 𝔸 x y →
      Disjoint s (supp x.1 ∆ supp x.2) → Disjoint s (supp y.1 ∆ supp y.2) → f x = f y) :
    α ⅋[𝔸] β → γ :=
  Par.lift (λ x ↦ f (freshen x s))
    (by
      intro x y hr
      refine h (freshen x s) (freshen y s) ?_ (freshen_fresh x s) (freshen_fresh y s)
      apply rel_equivalence.trans (rel_equivalence.symm (freshen_rel x s))
      exact rel_equivalence.trans hr (freshen_rel y s))

@[elab_as_elim]
theorem Par.inductionFresh {motive : α ⅋[𝔸] β → Prop} (s : Finset 𝔸)
    (q : α ⅋[𝔸] β) (h : (x : α) → (y : β) → Disjoint s (supp x ∆ supp y) →
      motive (Par.mk 𝔸 x y)) : motive q := by
  haveI := (nonempty_cInfinite 𝔸).some
  haveI := (nonempty_linearOrder 𝔸).some
  induction q with | h x y =>
  have := h (freshen (x, y) s).1 (freshen (x, y) s).2 (freshen_fresh _ _)
  rwa [Par.eq_of_rel (freshen_rel (x, y) s)]

theorem Par.liftFresh_mk [LinearOrder 𝔸] [CInfinite 𝔸] {γ : Sort*}
    (f : α × β → γ) (s : Finset 𝔸)
    (h : (x y : α × β) → Par.Rel 𝔸 x y →
      Disjoint s (supp x.1 ∆ supp x.2) → Disjoint s (supp y.1 ∆ supp y.2) → f x = f y)
    (x : α) (y : β) (hxy : Disjoint s (supp x ∆ supp y)) :
    liftFresh f s h (mk 𝔸 x y) = f (x, y) := by
  rw [liftFresh, lift_mk]
  apply h
  · exact rel_equivalence.symm (freshen_rel _ _)
  · exact freshen_fresh _ _
  · exact hxy

instance : HasPerm 𝔸 (α ⅋[𝔸] β) where
  perm π := Par.lift (λ x ↦ Par.mk 𝔸 (π ⬝ x.1) (π ⬝ x.2))
    (by
      rintro ⟨x, y⟩ _ ⟨π', hπ', rfl⟩
      apply Par.sound (π * π' * π⁻¹) _ (by simp) (by simp)
      intro a ha
      simp only [Finset.mem_inter, and_imp] at hπ'
      simp only [map_perm, Finset.mem_inter, Finset.mem_perm, Finperm.perm_name_eq] at ha
      simp only [Finperm.coe_mul, Function.comp_apply]
      rw [hπ' (π⁻¹ a) ha.1 ha.2, Finperm.apply_inv_self])

@[simp]
theorem Par.mk_perm (x : α) (y : β) (π : Finperm 𝔸) :
    π ⬝ Par.mk 𝔸 x y = Par.mk 𝔸 (π ⬝ x) (π ⬝ y) :=
  rfl

instance : MulPerm 𝔸 (α ⅋[𝔸] β) where
  one_perm x := by induction x; simp
  mul_perm π₁ π₂ x := by induction x; simp

instance : Nominal 𝔸 (α ⅋[𝔸] β) where
  finsupp x := {
    supp := Par.lift (λ x ↦ supp x.1 ∩ supp x.2)
      (by
        rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩
        ext a
        dsimp at hπ
        simp only [Prod.perm_mk, map_perm, ← Finset.perm_inter, Finset.mem_perm,
          Finperm.perm_name_eq]
        constructor
        · intro ha
          rwa [← hπ a ha, Finperm.inv_apply_self]
        · intro ha
          have := hπ (π⁻¹ a) ha
          rw [Finperm.apply_inv_self] at this
          rwa [this])
      x
    supports := by
      induction x with | h x y =>
      intro π hπ
      apply Par.sound π⁻¹ _ (by simp) (by simp)
      intro a ha
      simp only [map_perm, ← Finset.perm_inter, Finset.mem_perm, Finperm.perm_name_eq,
        Finset.mem_inter] at ha
      rw [← hπ (π⁻¹ a) (Finset.mem_inter_of_mem ha.1 ha.2), Finperm.apply_inv_self]
    isBot := by
      induction x with | h x y =>
      intro s a ha
      by_contra has
      simp only [Par.lift_mk] at ha
      have := Infinite.exists_notMem_finset ({a} ∪ supp x ∪ supp y ∪ s.supp)
      simp only [Finset.singleton_union, Finset.insert_union, Finset.union_assoc, Finset.mem_insert,
        Finset.mem_union, Support.mem_supp, not_or] at this
      obtain ⟨b, hba, hbx, hby, hbs⟩ := this
      have := s.supports (Finperm.swap a b) ?_
      swap
      · intro c hc
        rw [Finperm.swap_apply_of_ne_of_ne]
        · rintro rfl; grind
        · rintro rfl; rw [Support.mem_supp] at hc; grind
      rw [Par.mk_perm] at this
      obtain ⟨π, hπ₁, hπ₂⟩ := Par.exact this
      simp only [map_perm, Finset.mem_inter, Finset.mem_perm, Finperm.swap_inv,
        Finperm.perm_name_eq, and_imp] at hπ₁
      specialize hπ₁ b
      rw [Finset.mem_inter] at ha
      simp only [Finperm.swap_apply_right, ha, forall_const] at hπ₁
      simp only [Prod.perm_mk, Prod.mk.injEq] at hπ₂
      obtain ⟨hπx, hπy⟩ := hπ₂
      have := congr_arg (π b ∈ supp ·) hπx
      simp only [map_perm, Finset.mem_perm, Finperm.perm_name_eq, Finperm.inv_apply_self,
        Finperm.swap_inv, Finperm.swap_apply_right, eq_iff_iff] at this
      grind
  }

theorem Par.supp_mk (x : α) (y : β) :
    supp (𝔸 := 𝔸) (Par.mk 𝔸 x y) = supp x ∩ supp y :=
  rfl

/-!
## Functoriality
-/

@[expose]
def Par.map {F G : Type*} [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 β δ] (f : F) (g : G) :
    α ⅋[𝔸] β →ₗ[𝔸] γ ⅋[𝔸] δ :=
  LinearMap.mkOfSuppEq {
    toFun := lift (λ x ↦ mk 𝔸 (f x.1) (g x.2))
      (by
        rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩
        apply sound π ?_ (by simp) (by simp)
        intro a ha
        simp only [supp_apply_eq] at ha
        exact hπ a ha)
    map_perm' π x := by induction x; simp
  }
  (by intro x; induction x; simp [supp_mk, supp_apply_eq])

@[simp]
theorem Par.map_mk {F G : Type*} [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 β δ] (f : F) (g : G)
    (x : α) (y : β) :
    map f g (mk 𝔸 x y) = mk 𝔸 (f x) (g y) :=
  rfl

@[expose]
def Par.first {F : Type*} [LinearClass F 𝔸 α γ] (f : F) :
    α ⅋[𝔸] β →ₗ[𝔸] γ ⅋[𝔸] β :=
  map f (LinearMap.refl β)

@[simp]
theorem Par.first_mk {F : Type*} [LinearClass F 𝔸 α γ] (f : F)
    (x : α) (y : β) :
    first f (mk 𝔸 x y) = mk 𝔸 (f x) y :=
  rfl

@[expose]
def Par.second {G : Type*} [LinearClass G 𝔸 β δ] (g : G) :
    α ⅋[𝔸] β →ₗ[𝔸] α ⅋[𝔸] δ :=
  map (LinearMap.refl α) g

@[simp]
theorem Par.second_mk {G : Type*} [LinearClass G 𝔸 β δ] (g : G)
    (x : α) (y : β) :
    second g (mk 𝔸 x y) = mk 𝔸 x (g y) :=
  rfl

/-!
This operation obviously can't be unital. Less obviously, it can't be associative
(set `α = β = γ = Finset 𝔸` to see why; we retain too much information).
-/

@[expose]
def Par.symm :
    α ⅋[𝔸] β ≃[𝔸] β ⅋[𝔸] α where
  toFun := lift (λ x ↦ Par.mk 𝔸 x.2 x.1)
    (by rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩; apply sound π (by rwa [Finset.inter_comm]) rfl rfl)
  invFun := lift (λ x ↦ Par.mk 𝔸 x.2 x.1)
    (by rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩; apply sound π (by rwa [Finset.inter_comm]) rfl rfl)
  left_inv x := by induction x; rfl
  right_inv x := by induction x; rfl
  map_perm' π x := by induction x; rfl

@[simp]
theorem Par.symm_mk (x : α) (y : β) :
    symm (mk 𝔸 x y) = mk 𝔸 y x :=
  rfl

@[simp]
theorem Par.symm_symm :
    (symm (𝔸 := 𝔸) (α := α) (β := β)).symm = symm :=
  rfl
