import Mathlib.Data.Finset.SymmDiff
import Nominal.Constructors.ArbitraryProd

/-!
# Cotensor product

In this file, we define the *cotensor product* of nominal sets. This is a kind of symmetric
abstraction operation.
-/

open symmDiff

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]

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
    (q : α ⅋[𝔸] β) (h : (a : α) → (b : β) → motive (Cotensor.mk 𝔸 a b)) : motive q :=
  Quot.inductionOn q (λ x ↦ h x.1 x.2)

@[simp]
theorem Cotensor.lift_mk {γ : Sort*} (f : α × β → γ)
    (h : (x y : α × β) → Cotensor.Rel 𝔸 x y → f x = f y) (x : α) (y : β) :
    Cotensor.lift f h (Cotensor.mk 𝔸 x y) = f (x, y) :=
  rfl

theorem Cotensor.exact {x₁ x₂ : α} {y₁ y₂ : β} :
    Cotensor.mk 𝔸 x₁ y₁ = Cotensor.mk 𝔸 x₂ y₂ → Cotensor.Rel 𝔸 (x₁, y₁) (x₂, y₂) :=
  Quotient.exact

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
