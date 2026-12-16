module

public import Nominal.Basic.Homogeneity
public import Nominal.Constructors.ArbitraryProd
public import Nominal.Constructors.Sigma
public import Nominal.Modal.Equivariant
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Cotensor product

In this file, we define the *cotensor product* of nominal sets. This is a kind of symmetric
abstraction operation.
-/

open symmDiff

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
    {α β γ δ : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] [Nominal 𝔸 δ]

@[expose]
def Cotensor.Rel (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] (x y : α × β) : Prop :=
  ∃ π : Finperm 𝔸,
    (∀ a ∈ supp x.fst ∆ supp x.snd, π a = a) ∧
    π ⬝ x = y

theorem Cotensor.rel_equivalence : Equivalence (Cotensor.Rel 𝔸 (α := α) (β := β)) := by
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
    simpa

@[expose]
def cotensorSetoid (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Setoid (α × β) where
  r := Cotensor.Rel 𝔸
  iseqv := Cotensor.rel_equivalence

@[expose]
def Cotensor (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :=
    Quotient (cotensorSetoid 𝔸 α β)

notation:100 α:100 " ⅋[" 𝔸 "] " β:101 => Cotensor 𝔸 α β

@[expose]
def Cotensor.mk (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α) (y : β) : α ⅋[𝔸] β :=
  Quotient.mk (cotensorSetoid 𝔸 α β) (x, y)

theorem Cotensor.eq_of_rel {x y : α × β} :
    Rel 𝔸 x y → Cotensor.mk 𝔸 x.1 x.2 = Cotensor.mk 𝔸 y.1 y.2 :=
  Quotient.sound (s := cotensorSetoid 𝔸 α β)

theorem Cotensor.sound {x₁ x₂ : α} {y₁ y₂ : β}
    (π : Finperm 𝔸) (hπ : ∀ a ∈ supp x₁ ∆ supp y₁, π a = a)
    (hπx : π ⬝ x₁ = x₂) (hπy : π ⬝ y₁ = y₂) :
    Cotensor.mk 𝔸 x₁ y₁ = Cotensor.mk 𝔸 x₂ y₂ :=
  Quotient.sound ⟨π, hπ, by rw [← hπx, ← hπy]; rfl⟩

theorem Cotensor.sound' {x : α} {y : β}
    (π : Finperm 𝔸) (hπ : ∀ a ∈ supp x ∆ supp y, π a = a) :
    Cotensor.mk 𝔸 (π ⬝ x) (π ⬝ y) = Cotensor.mk 𝔸 x y :=
  (sound π hπ rfl rfl).symm

@[expose]
def Cotensor.lift {γ : Sort*} (f : α × β → γ) :
    ((x y : α × β) → Cotensor.Rel 𝔸 x y → f x = f y) → α ⅋[𝔸] β → γ :=
  Quotient.lift (s := (cotensorSetoid 𝔸 α β)) f

@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem Cotensor.inductionOn {motive : α ⅋[𝔸] β → Prop}
    (q : α ⅋[𝔸] β) (h : (x : α) → (y : β) → motive (Cotensor.mk 𝔸 x y)) : motive q :=
  Quot.inductionOn q (λ x ↦ h x.1 x.2)

@[simp]
theorem Cotensor.lift_mk {γ : Sort*} (f : α × β → γ)
    (h : (x y : α × β) → Cotensor.Rel 𝔸 x y → f x = f y) (x : α) (y : β) :
    Cotensor.lift f h (Cotensor.mk 𝔸 x y) = f (x, y) :=
  rfl

theorem Cotensor.exact {x₁ x₂ : α} {y₁ y₂ : β} :
    Cotensor.mk 𝔸 x₁ y₁ = Cotensor.mk 𝔸 x₂ y₂ → Cotensor.Rel 𝔸 (x₁, y₁) (x₂, y₂) :=
  Quotient.exact

@[expose, inline, elab_as_elim]
def Cotensor.rec {motive : α ⅋[𝔸] β → Sort*}
    (f : (x : α × β) → motive (mk 𝔸 x.1 x.2))
    (h : (x y : α × β) → (p : Cotensor.Rel 𝔸 x y) → Eq.ndrec (f x) (eq_of_rel p) = f y)
    (q : α ⅋[𝔸] β) : motive q :=
  Quotient.rec f h q

@[simp]
theorem Cotensor.rec_mk {motive : α ⅋[𝔸] β → Sort*}
    (f : (x : α × β) → motive (mk 𝔸 x.1 x.2))
    (h : (x y : α × β) → (p : Cotensor.Rel 𝔸 x y) → Eq.ndrec (f x) (eq_of_rel p) = f y)
    (x : α) (y : β) :
    Cotensor.rec f h (.mk 𝔸 x y) = f (x, y) :=
  rfl

@[expose]
def Cotensor.freshen [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) : α × β :=
    Finperm.freshen (supp x.1 ∩ supp x.2) (supp x.1 ∪ supp x.2 ∪ s) ⬝ x

theorem Cotensor.freshen_eq [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸)
    (h : x.1 #[𝔸] x.2) :
    freshen x s = x := by
  apply supp_supports
  intro a ha
  rw [Finperm.freshen_apply_of_not_mem]
  · rw [Nominal.fresh_iff, Finset.eq_empty_iff_forall_notMem] at h
    exact h a
  · rw [Prod.supp_eq] at ha
    exact Finset.mem_union_left s ha

theorem Cotensor.freshen_fresh [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) :
    Disjoint s (supp (freshen x s).1 ∩ supp (freshen x s).2) := by
  rw [freshen, Finset.union_assoc, Prod.perm_fst, map_perm, Prod.perm_snd,
    map_perm, ← Finset.perm_inter, Finset.disjoint_iff_ne]
  simp only [Finset.mem_perm]
  intro a ha b hb
  have := Finperm.freshen_notMem_of_mem
    (supp x.1 ∩ supp x.2) (supp x.1 ∪ supp x.2 ∪ s) _ hb
  simp only [Finset.union_assoc, Finperm.perm_name_eq, Finperm.apply_inv_self, Finset.mem_union,
    not_or] at this
  grind

theorem Cotensor.freshen_rel [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) :
    Rel 𝔸 x (freshen x s) := by
  refine ⟨Finperm.freshen (supp x.1 ∩ supp x.2) (supp x.1 ∪ supp x.2 ∪ s), ?_, rfl⟩
  intro a ha
  rw [Finset.mem_symmDiff] at ha
  apply Finperm.freshen_apply_of_not_mem <;> aesop

def Cotensor.liftFresh [LinearOrder 𝔸] [CInfinite 𝔸] {γ : Sort*} (f : α × β → γ) (s : Finset 𝔸)
    (h : (x y : α × β) → Cotensor.Rel 𝔸 x y →
      Disjoint s (supp x.1 ∩ supp x.2) → Disjoint s (supp y.1 ∩ supp y.2) → f x = f y) :
    α ⅋[𝔸] β → γ :=
  Cotensor.lift (λ x ↦ f (freshen x s))
    (by
      intro x y hr
      refine h (freshen x s) (freshen y s) ?_ (freshen_fresh x s) (freshen_fresh y s)
      apply rel_equivalence.trans (rel_equivalence.symm (freshen_rel x s))
      exact rel_equivalence.trans hr (freshen_rel y s))

@[elab_as_elim]
theorem Cotensor.inductionFresh {motive : α ⅋[𝔸] β → Prop} (s : Finset 𝔸)
    (q : α ⅋[𝔸] β) (h : (x : α) → (y : β) → Disjoint s (supp x ∩ supp y) →
      motive (Cotensor.mk 𝔸 x y)) : motive q := by
  have := (nonempty_cInfinite 𝔸).some
  have := (nonempty_linearOrder 𝔸).some
  induction q with | h x y =>
  have := h (freshen (x, y) s).1 (freshen (x, y) s).2 (freshen_fresh _ _)
  rwa [Cotensor.eq_of_rel (freshen_rel (x, y) s)]

theorem Cotensor.liftFresh_mk [LinearOrder 𝔸] [CInfinite 𝔸] {γ : Sort*}
    (f : α × β → γ) (s : Finset 𝔸)
    (h : (x y : α × β) → Cotensor.Rel 𝔸 x y →
      Disjoint s (supp x.1 ∩ supp x.2) → Disjoint s (supp y.1 ∩ supp y.2) → f x = f y)
    (x : α) (y : β) (hxy : Disjoint s (supp x ∩ supp y)) :
    liftFresh f s h (mk 𝔸 x y) = f (x, y) := by
  rw [liftFresh, lift_mk]
  apply h
  · exact rel_equivalence.symm (freshen_rel _ _)
  · exact freshen_fresh _ _
  · exact hxy

instance : HasPerm 𝔸 (α ⅋[𝔸] β) where
  perm π := Cotensor.lift (λ x ↦ Cotensor.mk 𝔸 (π ⬝ x.1) (π ⬝ x.2))
    (by
      rintro ⟨x, y⟩ _ ⟨π', hπ', rfl⟩
      apply Cotensor.sound (π * π' * π⁻¹) _ (by simp) (by simp)
      intro a ha
      simp only [map_perm, Finset.mem_symmDiff_perm] at ha
      simp only [Finperm.coe_mul, Function.comp_apply]
      rw [hπ' (π⁻¹ a) ha, Finperm.apply_inv_self])

@[simp]
theorem Cotensor.mk_perm (x : α) (y : β) (π : Finperm 𝔸) :
    π ⬝ Cotensor.mk 𝔸 x y = Cotensor.mk 𝔸 (π ⬝ x) (π ⬝ y) :=
  rfl

instance : MulPerm 𝔸 (α ⅋[𝔸] β) where
  one_perm x := by induction x; simp
  mul_perm π₁ π₂ x := by induction x; simp

instance : Nominal 𝔸 (α ⅋[𝔸] β) where
  finsupp x := {
    supp := Cotensor.lift (λ x ↦ supp x.1 ∆ supp x.2)
      (by
        rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩
        ext a
        dsimp at hπ
        simp only [Prod.perm_mk, map_perm, ← Finset.perm_symmDiff, Finset.mem_perm,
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
      apply Cotensor.sound π⁻¹ _ (by simp) (by simp)
      intro a ha
      simp only [map_perm, Finset.mem_symmDiff_perm] at ha
      have := hπ (π⁻¹ a) ha
      rw [Finperm.apply_inv_self] at this
      rw [← this]
    isBot := by
      induction x with | h x y =>
      intro s a ha
      by_contra has
      simp only [Cotensor.lift_mk] at ha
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
      rw [Cotensor.mk_perm] at this
      obtain ⟨π, hπ₁, hπ₂⟩ := Cotensor.exact this
      simp only [map_perm, Finset.mem_symmDiff_perm, Finperm.swap_inv] at hπ₁
      specialize hπ₁ b
      simp only [Finperm.swap_apply_right, ha, forall_const] at hπ₁
      simp only [Prod.perm_mk, Prod.mk.injEq] at hπ₂
      obtain ⟨hπx, hπy⟩ := hπ₂
      rw [Finset.mem_symmDiff] at ha
      obtain (⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩) := ha
      · have := congr_arg (π b ∈ supp ·) hπx
        simp at this
        grind
      · have := congr_arg (π b ∈ supp ·) hπy
        simp at this
        grind
  }

theorem Cotensor.supp_mk (x : α) (y : β) :
    supp (𝔸 := 𝔸) (Cotensor.mk 𝔸 x y) = supp x ∆ supp y :=
  rfl

theorem Cotensor.supp_freshen [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) :
    supp (𝔸 := 𝔸) (freshen x s).1 ∆ supp (freshen x s).2 =
    supp (𝔸 := 𝔸) x.1 ∆ supp x.2 :=
  (congr_arg (supp (𝔸 := 𝔸)) (eq_of_rel (freshen_rel x s))).symm

/-!
## Functoriality
-/

@[expose]
def Cotensor.map {F G : Type*} [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 β δ] (f : F) (g : G) :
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
theorem Cotensor.map_mk {F G : Type*} [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 β δ] (f : F) (g : G)
    (x : α) (y : β) :
    map f g (mk 𝔸 x y) = mk 𝔸 (f x) (g y) :=
  rfl

@[expose]
def Cotensor.mapEquiv (f : α ≃[𝔸] γ) (g : β ≃[𝔸] δ) :
    α ⅋[𝔸] β ≃[𝔸] γ ⅋[𝔸] δ where
  toFun := Cotensor.map f g
  invFun := Cotensor.map f.symm g.symm
  left_inv x := by induction x; simp
  right_inv x := by induction x; simp
  map_perm' := by simp

@[simp]
theorem Cotensor.mapEquiv_mk (f : α ≃[𝔸] γ) (g : β ≃[𝔸] δ) (x : α) (y : β) :
    mapEquiv f g (mk 𝔸 x y) = mk 𝔸 (f x) (g y) :=
  rfl

@[expose]
def Cotensor.first {F : Type*} [LinearClass F 𝔸 α γ] (f : F) :
    α ⅋[𝔸] β →ₗ[𝔸] γ ⅋[𝔸] β :=
  map f (LinearMap.refl β)

@[simp]
theorem Cotensor.first_mk {F : Type*} [LinearClass F 𝔸 α γ] (f : F)
    (x : α) (y : β) :
    first f (mk 𝔸 x y) = mk 𝔸 (f x) y :=
  rfl

@[simp]
theorem Cotensor.first_refl :
    first (LinearMap.refl α) = LinearMap.refl (α ⅋[𝔸] β) := by
  ext x; induction x; rfl

@[simp]
theorem Cotensor.first_trans {F G : Type*} [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 γ δ]
    (f : F) (g : G) (x : α ⅋[𝔸] β) :
    first g (first f x) = first (LinearClass.trans f g) x := by
  induction x; rfl

@[expose]
def Cotensor.second {G : Type*} [LinearClass G 𝔸 β δ] (g : G) :
    α ⅋[𝔸] β →ₗ[𝔸] α ⅋[𝔸] δ :=
  map (LinearMap.refl α) g

@[simp]
theorem Cotensor.second_mk {G : Type*} [LinearClass G 𝔸 β δ] (g : G)
    (x : α) (y : β) :
    second g (mk 𝔸 x y) = mk 𝔸 x (g y) :=
  rfl

@[simp]
theorem Cotensor.second_refl :
    second (LinearMap.refl β) = LinearMap.refl (α ⅋[𝔸] β) := by
  ext x; induction x; rfl

@[simp]
theorem Cotensor.second_trans {F G : Type*} [LinearClass F 𝔸 β γ] [LinearClass G 𝔸 γ δ]
    (f : F) (g : G) (x : α ⅋[𝔸] β) :
    second g (second f x) = second (LinearClass.trans f g) x := by
  induction x; rfl

/-!
## Monoidal structure
-/

@[expose]
def Cotensor.symm :
    α ⅋[𝔸] β ≃[𝔸] β ⅋[𝔸] α where
  toFun := lift (λ x ↦ Cotensor.mk 𝔸 x.2 x.1)
    (by rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩; apply sound π (by rwa [symmDiff_comm]) rfl rfl)
  invFun := lift (λ x ↦ Cotensor.mk 𝔸 x.2 x.1)
    (by rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩; apply sound π (by rwa [symmDiff_comm]) rfl rfl)
  left_inv x := by induction x; rfl
  right_inv x := by induction x; rfl
  map_perm' π x := by induction x; rfl

@[simp]
theorem Cotensor.symm_mk (x : α) (y : β) :
    symm (mk 𝔸 x y) = mk 𝔸 y x :=
  rfl

@[simp]
theorem Cotensor.symm_symm :
    (symm (𝔸 := 𝔸) (α := α) (β := β)).symm = symm :=
  rfl

theorem Cotensor.assoc'_aux {x : α} {y : β} {z : γ} {π : Finperm 𝔸}
    (hπ : ∀ a ∈ supp x ∆ supp y, π a = a)
    (h₁ : ∀ a ∈ supp (𝔸 := 𝔸) z, a ∈ supp x → a ∉ supp y)
    (h₂ : ∀ a ∈ supp z, π⁻¹ a ∈ supp x → π⁻¹ a ∉ supp y) :
    mk 𝔸 x (mk 𝔸 y z) = mk 𝔸 (π ⬝ x) (mk 𝔸 (π ⬝ y) z) := by
  have := Finperm.exists_combine π 1 (supp x ∪ supp y) (supp z) ?_ ?_
  · obtain ⟨π', hπ₁, hπ₂, hπ₃⟩ := this
    conv_rhs =>
      rw [(supp_supports x).perm_eq_perm π π' (by simp_all),
        (supp_supports y).perm_eq_perm π π' (by simp_all),
        ← supp_supports z π' (by simp_all)]
    rw [← mk_perm, ← mk_perm]
    symm
    apply supp_supports
    simp only [supp_mk, Finset.mem_symmDiff, not_or, not_and, Decidable.not_not]
    rintro a (⟨ha₁, ha₂, ha₃⟩ | ⟨⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩, ha₃⟩)
    · by_cases ha₄ : a ∈ supp y
      · have := h₁ a (ha₂ ha₄) ha₁
        contradiction
      rw [hπ₁ a (by simp_all), hπ a (by simp_all [Finset.mem_symmDiff])]
    · rw [hπ₁ a (by simp_all), hπ a (by simp_all [Finset.mem_symmDiff])]
    · rw [hπ₂ a ha₁, Finperm.coe_one, id_eq]
  · intro a ha₁ ha₂
    suffices a ∈ supp x ∆ supp y by simp [hπ a this]
    rw [Finset.mem_union] at ha₁
    rw [Finset.mem_symmDiff]
    cases ha₁ with
    | inl ha₁ =>
      simp only [ha₁, true_and, not_true_eq_false, and_false, or_false]
      intro ha₃
      grind
    | inr ha₁ =>
      simp only [ha₁, true_and, not_true_eq_false, and_false, false_or]
      intro ha₃
      grind
  · intro a ha₁ _ ha₂ rfl
    suffices a ∈ supp x ∆ supp y by simp [hπ a this]
    rw [Finset.mem_union] at ha₁
    rw [Finset.mem_symmDiff]
    cases ha₁ with
    | inl ha₁ =>
      simp only [ha₁, true_and, not_true_eq_false, and_false, or_false]
      intro ha₃
      have := h₂ (π a) ha₂ (by simpa)
      aesop
    | inr ha₁ =>
      simp only [ha₁, true_and, not_true_eq_false, and_false, false_or]
      intro ha₃
      have := h₂ (π a) ha₂ (by simpa)
      aesop

@[expose]
def Cotensor.assoc' [CInfinite 𝔸] [LinearOrder 𝔸] :
    (α ⅋[𝔸] β) ⅋[𝔸] γ → α ⅋[𝔸] (β ⅋[𝔸] γ) :=
  lift (λ x ↦ liftFresh (λ y ↦ mk 𝔸 y.1 (mk 𝔸 y.2 x.2)) (supp x)
      (by
        obtain ⟨x', z⟩ := x
        rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩ h₁ h₂
        simp only [Prod.supp_eq, Finset.disjoint_iff_inter_eq_empty,
          Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, Finset.mem_union, not_and] at h₁ h₂
        apply assoc'_aux hπ (by aesop) (by aesop)) x.1)
    (by
      rintro ⟨x, z⟩ _ ⟨π, hπ, rfl⟩
      induction x using inductionFresh (𝔸 := 𝔸) (supp z ∪ π⁻¹ ⬝ supp z) with | h x y hz =>
      dsimp only [supp_mk, lift_mk, Prod.perm_mk, mk_perm] at *
      erw [liftFresh_mk, liftFresh_mk]
      · simp only [← mk_perm]
        symm
        apply supp_supports
        intro a ha
        rw [supp_mk, supp_mk, ← symmDiff_assoc] at ha
        exact hπ a ha
      · rw [Finset.disjoint_iff_ne] at hz ⊢
        simp only [← mk_perm, ← Prod.perm_mk, map_perm, Finset.mem_perm, Finperm.perm_name_eq,
          Finset.mem_inter, ne_eq, and_imp]
        rintro a ha₁ _ ha₂ ha₃ rfl
        simp only [Prod.supp_eq, supp_mk, Finset.mem_union] at ha₁
        cases ha₁ with
        | inl ha₁ => simp [Finset.mem_symmDiff, ha₂, ha₃] at ha₁
        | inr ha₁ =>
          exact hz (π⁻¹ a) (by rw [Finset.mem_union]; exact Or.inl ha₁) (π⁻¹ a)
            (by rw [Finset.mem_inter]; exact ⟨ha₂, ha₃⟩) rfl
      · rw [Finset.disjoint_iff_ne] at hz ⊢
        simp only [Finset.mem_inter, ne_eq, and_imp]
        rintro a ha₁ _ ha₂ ha₃ rfl
        simp only [Prod.supp_eq, supp_mk, Finset.mem_union] at ha₁
        cases ha₁ with
        | inl ha₁ => simp [Finset.mem_symmDiff, ha₂, ha₃] at ha₁
        | inr ha₁ =>
          exact hz a (by rw [Finset.mem_union]; exact Or.inl ha₁) a
            (by rw [Finset.mem_inter]; exact ⟨ha₂, ha₃⟩) rfl)

theorem Cotensor.assoc'_mk [CInfinite 𝔸] [LinearOrder 𝔸]
    {x : α} {y : β} {z : γ} (h : supp (𝔸 := 𝔸) x ∩ supp y ∩ supp z = ∅) :
    assoc' (mk 𝔸 (mk 𝔸 x y) z) = mk 𝔸 x (mk 𝔸 y z) := by
  rw [assoc', lift_mk, liftFresh_mk]
  rw [Finset.disjoint_iff_inter_eq_empty, Prod.supp_eq, Finset.union_inter_distrib_right,
    Finset.union_eq_empty, supp_mk, Finset.eq_empty_iff_forall_notMem,
    Finset.eq_empty_iff_forall_notMem]
  rw [Finset.eq_empty_iff_forall_notMem] at h
  simp [Finset.mem_symmDiff]
  aesop

@[expose]
def Cotensor.assoc [CInfinite 𝔸] [LinearOrder 𝔸] :
    (α ⅋[𝔸] β) ⅋[𝔸] γ ≃[𝔸] α ⅋[𝔸] (β ⅋[𝔸] γ) where
  toFun := assoc'
  invFun x := first symm (symm (assoc' (first symm (symm x))))
  left_inv x := by
    induction x with | h x z =>
    induction x using inductionFresh (supp (𝔸 := 𝔸) z) with | h x y h =>
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm] at h
    rw [assoc'_mk h]
    dsimp only [symm_mk, first_mk]
    rw [assoc'_mk]
    · rfl
    simp_all [Finset.inter_comm]
  right_inv x := by
    induction x with | h x z =>
    induction z using inductionFresh (supp (𝔸 := 𝔸) x) with | h y z h =>
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm] at h
    dsimp only [symm_mk, first_mk]
    rw [assoc'_mk]
    · dsimp only [symm_mk, first_mk]
      rw [assoc'_mk]
      simp_all [Finset.inter_comm]
    · simp_all [Finset.inter_comm]
  map_perm' π x := by
    induction x with | h x z =>
    induction x using inductionFresh (supp (𝔸 := 𝔸) z) with | h x y h =>
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm] at h
    rw [mk_perm, mk_perm, assoc'_mk, assoc'_mk]
    · rfl
    · assumption
    · rw [map_perm, map_perm, map_perm, ← Finset.perm_inter, ← Finset.perm_inter, h]
      rfl

theorem Cotensor.assoc_mk [CInfinite 𝔸] [LinearOrder 𝔸]
    {x : α} {y : β} {z : γ} (h : supp (𝔸 := 𝔸) x ∩ supp y ∩ supp z = ∅) :
    assoc (mk 𝔸 (mk 𝔸 x y) z) = mk 𝔸 x (mk 𝔸 y z) :=
  Cotensor.assoc'_mk h

theorem Cotensor.assoc_symm_mk [CInfinite 𝔸] [LinearOrder 𝔸]
    {x : α} {y : β} {z : γ} (h : supp (𝔸 := 𝔸) x ∩ supp y ∩ supp z = ∅) :
    assoc.symm (mk 𝔸 x (mk 𝔸 y z)) = (mk 𝔸 (mk 𝔸 x y) z) := by
  rw [← Cotensor.assoc_mk h, LinearEquiv.symm_apply_apply]

@[expose]
def Cotensor.leftUnit : PUnit ⅋[𝔸] α ≃[𝔸] α where
  toFun := lift Prod.snd (by
    rintro ⟨⟨⟩, x⟩ _ ⟨π, hπ, rfl⟩
    simp only [Prod.perm_mk, IsDiscrete.perm_eq]
    apply (supp_supports x π _).symm
    intro a ha
    exact hπ a (by simp [Finset.mem_symmDiff, ha]))
  invFun x := mk 𝔸 .unit x
  left_inv x := by induction x; rfl
  map_perm' π x := by induction x; rfl

@[simp]
theorem Cotensor.leftUnit_mk (x : PUnit) (y : α) :
    leftUnit (mk 𝔸 x y) = y :=
  rfl

@[simp]
theorem Cotensor.leftUnit_symm (x : α) :
    leftUnit.symm x = mk 𝔸 .unit x :=
  rfl

@[expose]
def Cotensor.rightUnit : α ⅋[𝔸] PUnit ≃[𝔸] α where
  toFun := lift Prod.fst (by
    rintro ⟨x, ⟨⟩⟩ _ ⟨π, hπ, rfl⟩
    simp only [Prod.perm_mk, IsDiscrete.perm_eq]
    apply (supp_supports x π _).symm
    intro a ha
    exact hπ a (by simp [Finset.mem_symmDiff, ha]))
  invFun x := mk 𝔸 x .unit
  left_inv x := by induction x; rfl
  map_perm' π x := by induction x; rfl

@[simp]
theorem Cotensor.rightUnit_mk (x : α) (y : PUnit) :
    rightUnit (mk 𝔸 x y) = x :=
  rfl

@[simp]
theorem Cotensor.rightUnit_symm (x : α) :
    rightUnit.symm x = mk 𝔸 x .unit :=
  rfl

def Cotensor.countSecond : Cotensor 𝔸 α β → ℕ :=
  Cotensor.lift (λ x ↦ (supp (𝔸 := 𝔸) x.snd).card) (by rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩; simp)

theorem Cotensor.assoc_counterexample (a b : 𝔸) (h : a ≠ b) :
    mk 𝔸 (mk 𝔸 a a) b = mk 𝔸 (mk 𝔸 b b) b ∧
    mk 𝔸 a (mk 𝔸 a b) ≠ mk 𝔸 b (mk 𝔸 b b) := by
  constructor
  · congr 1
    apply sound (Finperm.swap a b) <;> simp
  · intro h'
    have := congr_arg countSecond h'
    simp only [countSecond, lift_mk, supp_mk, supp_name_eq, symmDiff_self, Finset.bot_eq_empty,
      Finset.card_empty, Finset.card_eq_zero, Finset.symmDiff_eq_empty,
      Finset.singleton_inj] at this
    contradiction

theorem Cotensor.pentagon [CInfinite 𝔸] [LinearOrder 𝔸] (x : ((α ⅋[𝔸] β) ⅋[𝔸] γ) ⅋[𝔸] δ) :
    assoc (assoc x) = second assoc (assoc (first assoc x)) := by
  induction x with | h x w =>
  induction x using inductionFresh (supp (𝔸 := 𝔸) w) with | h x z h₁ =>
  induction x using inductionFresh (supp (𝔸 := 𝔸) z ∪ supp w) with | h x y h₂ =>
  rw [supp_mk] at h₁
  simp only [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_inter, Finset.mem_symmDiff, not_and, Finset.mem_union] at h₁ h₂
  rw [assoc_mk, assoc_mk, first_mk, assoc_mk, assoc_mk, second_mk, assoc_mk]
  · grind
  · grind [supp_mk, Finset.mem_symmDiff]
  · grind
  · grind [supp_mk, Finset.mem_symmDiff]
  · grind [supp_mk, Finset.mem_symmDiff]

theorem Cotensor.triangle [CInfinite 𝔸] [LinearOrder 𝔸] (x : (α ⅋[𝔸] PUnit) ⅋[𝔸] β) :
    second leftUnit (assoc x) = first rightUnit x := by
  induction x with | h x z =>
  induction x with | h x y =>
  simp [assoc_mk]

def Cotensor.leftSuppSize : α ⅋[𝔸] β → ℕ :=
  Cotensor.lift (λ x ↦ (supp (𝔸 := 𝔸) x.1).card) (by rintro ⟨x, y⟩ _ ⟨π, h, rfl⟩; simp)

@[simp]
theorem Cotensor.leftSuppSize_def (x : α) (y : β) :
    leftSuppSize (mk 𝔸 x y) = (supp (𝔸 := 𝔸) x).card := by
  rfl

def Cotensor.rightSuppSize : α ⅋[𝔸] β → ℕ :=
  Cotensor.lift (λ x ↦ (supp (𝔸 := 𝔸) x.2).card) (by rintro ⟨x, y⟩ _ ⟨π, h, rfl⟩; simp)

@[simp]
theorem Cotensor.rightSuppSize_def (x : α) (y : β) :
    rightSuppSize (mk 𝔸 x y) = (supp (𝔸 := 𝔸) y).card := by
  rfl

/-- Cotensor commutes with coproducts. -/
def Cotensor.commutesSigma {γ : Type*} {δ : γ → Type*}
    [(c : γ) → Nominal 𝔸 (δ c)] :
    ((c : γ) × δ c) ⅋[𝔸] α ≃[𝔸] (c : γ) × (δ c ⅋[𝔸] α) where
  toFun := Cotensor.lift (λ z ↦ ⟨z.1.1, Cotensor.mk 𝔸 z.1.2 z.2⟩)
    (by
      rintro x _ ⟨π, h, rfl⟩
      ext
      · rfl
      simp only [Prod.perm_fst, Sigma.perm_fst, Sigma.perm_snd, Prod.perm_snd]
      apply heq_of_eq
      apply Cotensor.sound π _ rfl rfl
      aesop)
  invFun x := Cotensor.lift (λ z ↦ Cotensor.mk 𝔸 ⟨x.1, z.1⟩ z.2)
    (by
      rintro z _ ⟨π, h, rfl⟩
      simp only [Prod.perm_fst, Prod.perm_snd]
      apply Cotensor.sound π _ rfl rfl
      aesop)
    x.2
  left_inv x := by
    induction x
    rfl
  right_inv := by
    rintro ⟨x, y⟩
    induction y
    rfl
  map_perm' π x := by
    induction x
    rfl

theorem Cotensor.eqv_counterexample :
    IsEmpty (Eqv 𝔸 (Cotensor 𝔸 𝔸 𝔸) ≃ Cotensor 𝔸 (Eqv 𝔸 𝔸) (Eqv 𝔸 𝔸)) := by
  constructor
  intro e
  refine (e.isEmpty_congr.mpr ?_).elim' ?_
  · constructor
    intro x
    induction x using Cotensor.inductionOn with | h x y =>
    have := x.prop
    rw [equivariant_iff] at this
    simp at this
  · have a : 𝔸 := Nonempty.some inferInstance
    use Cotensor.mk 𝔸 a a
    rw [equivariant_iff, supp_mk]
    simp only [supp_name_eq, symmDiff_self, Finset.bot_eq_empty]
