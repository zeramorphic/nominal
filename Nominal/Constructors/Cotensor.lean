import Mathlib.Data.Finset.SymmDiff
import Nominal.Basic.Homogeneity
import Nominal.Constructors.ArbitraryProd

/-!
# Cotensor product

In this file, we define the *cotensor product* of nominal sets. This is a kind of symmetric
abstraction operation.
-/

open symmDiff

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
    {α β γ : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]

omit [Infinite 𝔸] in
theorem Finset.perm_inter (s t : Finset 𝔸) (π : Finperm 𝔸) :
    π ⬝ (s ∩ t) = (π ⬝ s) ∩ (π ⬝ t) :=
  by ext; simp

omit [Infinite 𝔸] in
theorem Finset.perm_symmDiff (s t : Finset 𝔸) (π : Finperm 𝔸) :
    π ⬝ (s ∆ t) = (π ⬝ s) ∆ (π ⬝ t) := by
  ext
  simp [Finset.mem_symmDiff]

omit [Infinite 𝔸] in
@[simp]
theorem Finset.mem_symmDiff_perm (a : 𝔸) (s t : Finset 𝔸) (π : Finperm 𝔸) :
    a ∈ (π ⬝ s) ∆ (π ⬝ t) ↔ π⁻¹ a ∈ s ∆ t := by
  rw [← Finset.perm_symmDiff, mem_perm, Finperm.perm_name_eq]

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

def cotensorSetoid (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Setoid (α × β) where
  r := Cotensor.Rel 𝔸
  iseqv := Cotensor.rel_equivalence

def Cotensor (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :=
    Quotient (cotensorSetoid 𝔸 α β)

notation:100 α:100 " ⅋[" 𝔸 "] " β:101 => Cotensor 𝔸 α β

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

def Cotensor.freshen [LinearOrder 𝔸] [CInfinite 𝔸] (x : α × β) (s : Finset 𝔸) : α × β :=
    Finperm.freshen (supp x.1 ∩ supp x.2) (supp x.1 ∪ supp x.2 ∪ s) ⬝ x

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
  haveI := (nonempty_cInfinite 𝔸).some
  haveI := (nonempty_linearOrder 𝔸).some
  induction q with | h x y =>
  have := h (freshen (x, y) s).1 (freshen (x, y) s).2 (freshen_fresh _ _)
  rwa [Cotensor.eq_of_rel (freshen_rel (x, y) s)]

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

/-!
## Monoidal structure
-/

def Cotensor.assoc' [CInfinite 𝔸] [LinearOrder 𝔸] :
    (α ⅋[𝔸] β) ⅋[𝔸] γ →ₑ[𝔸] α ⅋[𝔸] (β ⅋[𝔸] γ) where
  toFun := lift (λ x ↦ liftFresh (λ y ↦ mk 𝔸 y.1 (mk 𝔸 y.2 x.2)) (supp x)
    (by
      obtain ⟨x', z⟩ := x
      rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩ h₁ h₂
      dsimp only [Prod.perm_mk] at *
      simp only [Prod.supp_eq, Finset.disjoint_iff_inter_eq_empty, map_perm] at h₁ h₂
      simp only [Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, Finset.mem_union, not_and,
        Finset.mem_perm, Finperm.perm_name_eq] at h₁ h₂
      have := Finperm.exists_of_inj (𝔸 := 𝔸)
        (s := supp x ∪ supp y ∪ supp z) (t := π ⬝ supp x ∪ π ⬝ supp y ∪ supp z)
        ⟨λ a ↦ ⟨if a.val ∈ supp z then a else π a, ?_⟩, ?_⟩
      · obtain ⟨π', hπ₁, hπ₂⟩ := this
        have hx : π ⬝ x = π' ⬝ x := sorry
        have hy : π ⬝ y = π' ⬝ y := sorry
        have hz : z = π' ⬝ z := sorry
        conv_rhs => rw [hx, hy, hz]
        rw [← mk_perm, ← mk_perm]
        symm
        apply supp_supports
        rw [supp_mk, supp_mk]
        sorry
      · cases a
        sorry
        -- split_ifs <;> aesop
      · rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Subtype.mk.injEq]
        split_ifs with ha' hb' hb'
        · exact id
        · rintro rfl
          by_cases hbx : b ∈ supp x <;> by_cases hby : b ∈ supp y
          · cases h₂ (π b) (Or.inr ha') (by simpa) (by simpa)
          · exact hπ b (by simp [Finset.mem_symmDiff, hbx, hby])
          · exact hπ b (by simp [Finset.mem_symmDiff, hbx, hby])
          · simp [hbx, hby, hb'] at hb
        · rintro rfl
          by_cases hax : a ∈ supp x <;> by_cases hay : a ∈ supp y
          · cases h₂ (π a) (Or.inr hb') (by simpa) (by simpa)
          · exact (hπ a (by simp [Finset.mem_symmDiff, hax, hay])).symm
          · exact (hπ a (by simp [Finset.mem_symmDiff, hax, hay])).symm
          · simp [hax, hay, ha'] at ha
        · rw [← Finperm.inv_apply_eq_iff_eq, Finperm.inv_apply_self]
          exact id)
    x.1)
    (by
      rintro ⟨x, z⟩ _ ⟨π, hπ, rfl⟩
      induction x with | h x y =>
      dsimp only [supp_mk, lift_mk, Prod.perm_mk, mk_perm] at *
      sorry)
  map_perm' := sorry
