module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Defs

public section

open Equiv

structure Finperm (α : Type*) extends Perm α where
  support : Finset α
  mem_support_iff' : ∀ a, a ∈ support ↔ toFun a ≠ a

namespace Finperm

variable {α : Type*}

theorem ext' {π₁ π₂ : Finperm α}
    (h₁ : π₁.toFun = π₂.toFun) (h₂ : π₁.invFun = π₂.invFun) : π₁ = π₂ := by
  obtain ⟨π₁, s₁, hs₁⟩ := π₁
  obtain ⟨π₂, s₂, hs₂⟩ := π₂
  cases Equiv.ext (congr_fun h₁)
  suffices s₁ = s₂ by simp only [this]
  ext a
  rw [hs₁, hs₂]

instance : EquivLike (Finperm α) α α where
  coe π := π.toFun
  inv π := π.invFun
  left_inv π := π.left_inv
  right_inv π := π.right_inv
  coe_injective' _ _ := ext'

theorem mem_support_iff (π : Finperm α) : ∀ a, a ∈ π.support ↔ π a ≠ a :=
  π.mem_support_iff'

@[ext]
theorem ext {π₁ π₂ : Finperm α} (h : ∀ a, π₁ a = π₂ a) : π₁ = π₂ :=
  DFunLike.ext π₁ π₂ h

@[simp]
theorem toEquiv_apply (π : Finperm α) (a : α) :
    π.toEquiv a = π a :=
  rfl

@[simp]
theorem toEquiv_symm (π : Finperm α) :
    π.toEquiv.symm = π.symm :=
  rfl

def ofSubset [DecidableEq α] (π : Perm α) (s : Finset α) (hs : ∀ a, π a ≠ a → a ∈ s) :
    Finperm α where
  support := s.filter (λ a ↦ π a ≠ a)
  mem_support_iff' := by aesop
  __ := π

theorem ofSubset_support_subset [DecidableEq α]
    {π : Perm α} {s : Finset α} {hs : ∀ a, π a ≠ a → a ∈ s} :
    (ofSubset π s hs).support ⊆ s :=
  Finset.filter_subset _ _

@[expose]
protected def refl (α : Type*) : Finperm α where
  support := ∅
  mem_support_iff' := by simp
  __ := Equiv.refl α

@[expose]
protected def symm (π : Finperm α) : Finperm α where
  support := π.support
  mem_support_iff' := by
    simp only [π.mem_support_iff]
    simp [symm_apply_eq, ne_comm]
  __ := π.toEquiv.symm

@[expose]
protected def trans [DecidableEq α] (π₁ π₂ : Finperm α) : Finperm α :=
  ofSubset (π₁.toEquiv.trans π₂) (π₁.support ∪ π₂.support) (by
    simp [mem_support_iff]
    intro a
    contrapose!
    rintro ⟨ha₁, ha₂⟩
    rw [ha₁, ha₂])

instance [DecidableEq α] : Group (Finperm α) where
  mul π₁ π₂ := π₂.trans π₁
  mul_assoc := by aesop
  one := Finperm.refl α
  one_mul := by aesop
  mul_one := by aesop
  inv π := π.symm
  inv_mul_cancel := by
    intro π
    ext
    apply π.symm_apply_eq.mpr rfl

theorem one_apply [DecidableEq α] (a : α) :
    (1 : Finperm α) a = a := by
  rfl

theorem mul_apply [DecidableEq α] (π₁ π₂ : Finperm α) (a : α) :
    (π₁ * π₂) a = π₁ (π₂ a) := by
  rfl

@[simp]
theorem coe_one [DecidableEq α] :
    ((1 : Finperm α) : α → α) = id := by
  rfl

@[simp]
theorem coe_mul [DecidableEq α] (π₁ π₂ : Finperm α) :
    ((π₁ * π₂) : α → α) = π₁ ∘ π₂ := by
  rfl

@[simp]
theorem one_support [DecidableEq α] :
    (1 : Finperm α).support = ∅ := by
  rfl

theorem mul_support_subset [DecidableEq α] (π₁ π₂ : Finperm α) :
    (π₁ * π₂).support ⊆ π₁.support ∪ π₂.support := by
  apply ofSubset_support_subset.trans (subset_of_eq (Finset.union_comm _ _))
  simp [mem_support_iff]
  intro a
  contrapose!
  rintro ⟨ha₁, ha₂⟩
  rw [ha₁, ha₂]

@[simp]
theorem inv_apply_self [DecidableEq α] (π : Finperm α) (a : α) :
    π⁻¹ (π a) = a := by
  rw [← mul_apply, inv_mul_cancel, one_apply]

@[simp]
theorem apply_inv_self [DecidableEq α] (π : Finperm α) (a : α) :
    π (π⁻¹ a) = a := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

theorem inv_apply_eq_iff_eq [DecidableEq α] (π : Finperm α) (a b : α) :
    π⁻¹ a = b ↔ a = π b :=
  by aesop

@[simp]
theorem inv_support [DecidableEq α] (π : Finperm α) :
    π⁻¹.support = π.support := by
  rfl

@[simp]
theorem mk_apply (π : Perm α) (s : Finset α) (hs : ∀ a, a ∈ s ↔ π.toFun a ≠ a) (a : α) :
    (⟨π, s, hs⟩ : Finperm α) a = π a :=
  rfl

@[simp]
theorem mk_inv_apply [DecidableEq α] (π : Perm α) (s : Finset α)
    (hs : ∀ a, a ∈ s ↔ π.toFun a ≠ a) (a : α) :
    (⟨π, s, hs⟩ : Finperm α)⁻¹ a = π.symm a := by
  rfl

/-- Copy of a `Finperm` with a new `toFun` equal to the old one.
Useful to fix definitional equalities. -/
protected def copy (π : Finperm α) (f g : α → α)
    (h₁ : f = π) (h₂ : g = π.invFun) : Finperm α where
  toFun := f
  invFun := g
  left_inv := h₁.symm ▸ h₂.symm ▸ π.left_inv
  right_inv := h₁.symm ▸ h₂.symm ▸ π.right_inv
  support := π.support
  mem_support_iff' := h₁.symm ▸ π.mem_support_iff'

@[simp]
theorem coe_copy (π : Finperm α) (f g : α → α)
    (h₁ : f = π) (h₂ : g = π.invFun) :
    (π.copy f g h₁ h₂ : α → α) = f := by
  rfl

def swap [DecidableEq α] (a b : α) : Finperm α where
  support := if a = b then ∅ else {a, b}
  mem_support_iff' := by aesop (add norm Equiv.swap_apply_def)
  __ := Equiv.swap a b

theorem swap_apply_def [DecidableEq α] (a b c : α) :
    swap a b c = if c = a then b else if c = b then a else c := by
  rfl

@[simp]
theorem swap_apply_left [DecidableEq α] (a b : α) :
    swap a b a = b := by
  simp [swap_apply_def]

@[simp]
theorem swap_apply_right [DecidableEq α] (a b : α) :
    swap a b b = a := by
  simp [swap_apply_def]

theorem swap_apply_of_ne_of_ne [DecidableEq α] {a b c : α} :
    c ≠ a → c ≠ b → swap a b c = c := by
  rw [swap_apply_def]
  aesop

@[simp]
theorem swap_self [DecidableEq α] (a : α) :
    swap a a = 1 := by
  ext
  rw [swap_apply_def]
  aesop

theorem swap_comm [DecidableEq α] (a b : α) :
    swap a b = swap b a := by
  ext
  rw [swap_apply_def, swap_apply_def]
  aesop

@[simp]
theorem swap_swap [DecidableEq α] (a b : α) :
    swap a b * swap a b = 1 := by
  ext
  simp only [mul_apply, swap_apply_def]
  aesop

@[simp]
theorem swap_swap_apply [DecidableEq α] (a b c : α) :
    swap a b (swap a b c) = c := by
  rw [← mul_apply, swap_swap, one_apply]

@[simp]
theorem swap_inv [DecidableEq α] (a b : α) :
    (swap a b)⁻¹ = swap a b := by
  rw [inv_eq_iff_mul_eq_one, swap_swap]

theorem swap_triple [DecidableEq α] (a b c : α) (h₁ : a ≠ b) (h₂ : b ≠ c) :
    swap a b = swap a c * swap b c * swap a c := by
  ext d
  simp only [swap_apply_def, mul_apply]
  aesop

theorem swap_triple' [DecidableEq α] (a b c : α) (h₁ : a ≠ b) (h₂ : b ≠ c) :
    swap a c = swap a b * swap a c * swap b c := by
  ext d
  simp only [swap_apply_def, mul_apply]
  aesop

theorem swap_pair [DecidableEq α] (a b c : α) (h₁ : a ≠ b) (h₂ : b ≠ c) :
    swap b c * swap a c = swap a c * swap a b := by
  rw [swap_triple a b c h₁ h₂, ← mul_assoc, ← mul_assoc, swap_swap, one_mul]

def remove [DecidableEq α] (π : Finperm α) (a : α) : Finperm α :=
  ofSubset (π * swap a (π⁻¹ a)) π.support (by
    intro b hb
    simp [swap_apply_def] at hb
    rw [mem_support_iff]
    contrapose! hb
    split_ifs with h₁ h₂
    · aesop
    · rw [← hb, ← hb, h₂, apply_inv_self]
    · aesop)

theorem remove_apply [DecidableEq α] (π : Finperm α) (a b : α) :
    π.remove a b = π (swap a (π⁻¹ a) b) := by
  rfl

theorem remove_mul_eq [DecidableEq α] (π : Finperm α) (a : α) :
    π.remove a * swap a (π⁻¹ a) = π := by
  ext
  rw [mul_apply, remove_apply, swap_swap_apply]

theorem remove_support_subset [DecidableEq α] (π : Finperm α) (a : α) :
    (π.remove a).support ⊆ π.support :=
  Finset.filter_subset _ _

theorem notMem_remove_support [DecidableEq α] (π : Finperm α) (a : α) :
    a ∉ (π.remove a).support := by
  rw [mem_support_iff, remove_apply]
  simp

theorem remove_support_ssubset [DecidableEq α] (π : Finperm α)
    (a : α) (ha : a ∈ π.support) :
    (π.remove a).support ⊂ π.support := by
  rw [ssubset_iff_subset_not_subset]
  refine ⟨π.remove_support_subset a, ?_⟩
  rw [Finset.not_subset]
  exact ⟨a, ha, π.notMem_remove_support a⟩

@[elab_as_elim]
theorem swap_induction_right [DecidableEq α] (p : Finperm α → Prop)
    (one : p 1) (swap : ∀ π a b, a ∉ π.support → a ≠ b → p π → p (π * swap a b)) :
    ∀ π, p π := by
  rintro ⟨π, s, hs⟩
  induction s using Finset.strongInduction generalizing π
  case H s ih =>
    cases s using Finset.induction
    case empty =>
      suffices π = Equiv.refl α by
        cases this
        exact one
      aesop
    case insert a s has _ =>
      rw [← remove_mul_eq ⟨π, insert a s, hs⟩ a]
      apply swap
      · apply notMem_remove_support
      · rw [mk_inv_apply, ne_eq, eq_symm_apply]
        exact (hs a).mp (s.mem_insert_self a)
      exact ih _
        (remove_support_ssubset ⟨π, insert a s, hs⟩ a (by simp))
        (remove ⟨π, insert a s, hs⟩ a)
        (mem_support_iff _)

@[elab_as_elim]
theorem swap_induction_left [DecidableEq α] (p : Finperm α → Prop)
    (one : p 1) (swap : ∀ π a b, a ∉ π.support → a ≠ b → p π → p (swap a b * π)) :
    ∀ π, p π := by
  have := swap_induction_right (p := λ π ↦ p π⁻¹) ?_ ?_
  · intro π
    have := this π⁻¹
    rwa [inv_inv] at this
  · aesop
  · aesop

theorem mul_swap [DecidableEq α] (π : Finperm α) (a b : α) :
    π * swap a b = swap (π a) (π b) * π := by
  ext c
  simp only [coe_mul, Function.comp_apply]
  by_cases ha : c = a
  · cases ha
    simp only [swap_apply_left]
  by_cases hb : c = b
  · cases hb
    simp only [swap_apply_right]
  rw [swap_apply_of_ne_of_ne ha hb, swap_apply_of_ne_of_ne]
  · simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact ha
  · simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact hb

theorem swap_mul [DecidableEq α] (π : Finperm α) (a b : α) :
    swap a b * π = π * swap (π⁻¹ a) (π⁻¹ b) := by
  rw [mul_swap, apply_inv_self, apply_inv_self]

def toPerm [DecidableEq α] (π : Finperm α) (s t : Finset α)
    (h : s.image π = t) :
    s ≃ t where
  toFun x := ⟨π x, h ▸ Finset.mem_image_of_mem π x.prop⟩
  invFun x := ⟨π⁻¹ x, by
    obtain ⟨y, hy⟩ := Finset.mem_image.mp (by simpa only [← h] using x.prop)
    rw [eq_comm, ← inv_apply_eq_iff_eq] at hy
    exact hy.2 ▸ hy.1⟩
  left_inv a := Subtype.val_injective (inv_apply_self π a)
  right_inv a := Subtype.val_injective (apply_inv_self π a)

@[simp]
theorem toPerm_apply [DecidableEq α] {π : Finperm α} {s t : Finset α}
    (h : s.image π = t) (a : s) :
    π.toPerm s t h a = π a := by
  rfl

/-!
# Multiple swaps
-/

def swapsFun [DecidableEq α] {s t : Finset α} (π : s ≃ t) (a : α) : α :=
  if h : a ∈ s then
    π ⟨a, h⟩
  else if h : a ∈ t then
    π.symm ⟨a, h⟩
  else
    a

theorem swapsFun_involutive [DecidableEq α] {s t : Finset α} (hst : Disjoint s t) (π : s ≃ t) :
    Function.Involutive (swapsFun π) := by
  intro a
  unfold swapsFun
  rw [Finset.disjoint_iff_ne] at hst
  by_cases hs : a ∈ s
  · simp only [hs, ↓reduceDIte, Finset.coe_mem, Subtype.coe_eta, symm_apply_apply,
      dite_eq_right_iff]
    intro h
    cases hst _ h _ (π ⟨a, hs⟩).prop rfl
  by_cases ht : a ∈ t
  · simp only [hs, ↓reduceDIte, ht, Finset.coe_mem, Subtype.coe_eta, apply_symm_apply]
  · simp only [hs, ↓reduceDIte, ht]

def swaps [DecidableEq α] {s t : Finset α} (hst : Disjoint s t) (π : s ≃ t) : Finperm α where
  toFun := swapsFun π
  invFun := swapsFun π
  left_inv := swapsFun_involutive hst π
  right_inv := swapsFun_involutive hst π
  support := s ∪ t
  mem_support_iff' := by
    intro a
    rw [Finset.disjoint_iff_ne] at hst
    simp only [Finset.mem_union, swapsFun, ne_eq]
    split_ifs with h₁ h₂
    · simp only [h₁, true_or, true_iff]
      intro h
      have := (π ⟨a, h₁⟩).prop
      rw [h] at this
      exact hst a h₁ a this rfl
    · simp only [h₁, h₂, or_true, true_iff]
      intro h
      have := (π.symm ⟨a, h₂⟩).prop
      rw [h] at this
      contradiction
    · tauto

@[simp]
theorem swaps_inv [DecidableEq α] {s t : Finset α} (hst : Disjoint s t) (π : s ≃ t) :
    (swaps hst π)⁻¹ = swaps hst π := by
  rfl

@[simp]
theorem swaps_support [DecidableEq α] {s t : Finset α} (hst : Disjoint s t) (π : s ≃ t) :
    (swaps hst π).support = s ∪ t := by
  rfl

@[simp]
theorem swaps_swaps [DecidableEq α] {s t : Finset α} (hst : Disjoint s t) (π : s ≃ t) :
    swaps hst π * swaps hst π = 1 := by
  rw [mul_eq_one_iff_eq_inv]
  rfl

theorem swaps_eq_of_mem₁ [DecidableEq α] {s t : Finset α} {hst : Disjoint s t} {π : s ≃ t}
    (a : α) (ha : a ∈ s) :
    swaps hst π a = π ⟨a, ha⟩ := by
  change swapsFun _ _ = _
  simp [swapsFun, ha]

theorem swaps_eq_of_mem₂ [DecidableEq α] {s t : Finset α} {hst : Disjoint s t} {π : s ≃ t}
    (a : α) (ha : a ∈ t) :
    swaps hst π a = π.symm ⟨a, ha⟩ := by
  rw [Finset.disjoint_iff_ne] at hst
  change swapsFun _ _ = _
  simp [swapsFun, ha, show a ∉ s from λ ht ↦ hst a ht a ha rfl]

theorem swaps_eq_of_notMem [DecidableEq α] {s t : Finset α} {hst : Disjoint s t} {π : s ≃ t}
    (a : α) (has : a ∉ s) (hat : a ∉ t) :
    swaps hst π a = a := by
  change swapsFun _ _ = _
  simp [swapsFun, has, hat]

@[simp]
theorem Embedding.mk_apply {s t : Type*} (f : s → t) (h x) :
    Function.Embedding.mk f h x = f x :=
  rfl

@[simp]
theorem Equiv.mk_apply {s t : Type*} (f : s → t) (g : t → s) (h₁ h₂ x) :
    Equiv.mk f g h₁ h₂ x = f x :=
  rfl

end Finperm
