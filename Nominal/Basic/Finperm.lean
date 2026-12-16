module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Image
import Aesop.BuiltinRules
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.TypeStar

/-!
# Finite permutations

This file introduces {lit}`Finperm α`, the type of finite permutations on a given type {lit}`α`.
A permutation $`π` is called _finite_ if the set of points not fixed by $`π` is finite.

When introducing nominal sets, we usually fix {lit}`α = 𝔸`, an infinite decidable type of
_atomic names_ or _atomic resources_.

## Implementation details

We keep hold of the finite set of points not fixed by a given permutation $`π`, because
this data is very useful for performing computations.
-/

public section

open Equiv

/--
A finite permutation of {lean}`α`.
A permutation $`π` is called _finite_ if the set of points not fixed by $`π` is finite.
-/
structure Finperm (α : Type*) extends Perm α where
  /-- The collection of points not fixed by this permutation. -/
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

theorem apply_mem_support (π : Finperm α) (x : α) (h : x ∈ π.support) :
    π x ∈ π.support := by
  rw [mem_support_iff] at h ⊢
  rwa [ne_eq, EmbeddingLike.apply_eq_iff_eq, ← ne_eq]

@[ext]
theorem ext {π₁ π₂ : Finperm α} (h : ∀ a, π₁ a = π₂ a) : π₁ = π₂ :=
  DFunLike.ext π₁ π₂ h

@[simp]
theorem toEquiv_apply (π : Finperm α) (a : α) :
    π.toEquiv a = π a :=
  rfl

/-- A syntactic tautology. -/
example (π : Finperm α) :
    π.toEquiv.symm = π.symm :=
  rfl

/-- An alternative constructor for {lean}`Finperm` that doesn't require knowing the
exact finite subset of {lean}`α` that {lean}`π` fixes. -/
def ofSubset [DecidableEq α] (π : Perm α) (s : Finset α) (hs : ∀ a, π a ≠ a → a ∈ s) :
    Finperm α where
  support := s.filter (λ a ↦ π a ≠ a)
  mem_support_iff' := by aesop
  __ := π

theorem ofSubset_support_subset [DecidableEq α]
    {π : Perm α} {s : Finset α} {hs : ∀ a, π a ≠ a → a ∈ s} :
    (ofSubset π s hs).support ⊆ s :=
  Finset.filter_subset _ _

/-- The identity permutation is finite, since it fixes all points. -/
@[expose]
protected def refl (α : Type*) : Finperm α where
  support := ∅
  mem_support_iff' := by simp
  __ := Equiv.refl α

/-- Reversing a permutation preserves finiteness. -/
@[expose]
protected def symm (π : Finperm α) : Finperm α where
  support := π.support
  mem_support_iff' := by
    simp only [π.mem_support_iff]
    simp [symm_apply_eq, ne_comm]
  __ := π.toEquiv.symm

/-- The composition of two finite permutations is finite.
Note that the support of {lean}`π₁.trans π₂` is a _subset_ of the supports of
{lean}`π₁` and {lean}`π₂`, not equal in general. -/
@[expose]
protected def trans [DecidableEq α] (π₁ π₂ : Finperm α) : Finperm α :=
  ofSubset (π₁.toEquiv.trans π₂) (π₁.support ∪ π₂.support) (by
    simp only [trans_apply, toEquiv_apply, EquivLike.coe_coe, ne_eq, Finset.mem_union,
      mem_support_iff]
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
  simp only [trans_apply, toEquiv_apply, EquivLike.coe_coe, ne_eq, Finset.mem_union,
    mem_support_iff]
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

/-- Copy of a {lean}`Finperm` with a new {lit}`toFun` equal to the old one.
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

/-- The transposition that swaps {lean}`a` with {lean}`b`.
If {lean}`a = b`, this is the identity permutation. -/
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

/--
We are about to show that every finite permutation can be described as a composite
of transpositions. This is a gadget that lets us prove this.

Concretely, assuming {lean}`a ∈ π.support`,
{lean}`π.remove a` is a finite permutation that satisfies
{lean}`π = π.remove a * swap a (π⁻¹ a)` and {lean}`(π.remove a).support ⊂ π.support`.
Thus, {lean}`π` decomposes as the composite of a transposition ({lean}`swap a (π⁻¹ a)`)
and a new permutation {lean}`π.remove a` whose support is smaller than that of {lean}`π`. -/
def remove [DecidableEq α] (π : Finperm α) (a : α) : Finperm α :=
  ofSubset (π * swap a (π⁻¹ a)) π.support (by
    intro b hb
    simp only [EquivLike.coe_coe, coe_mul, Function.comp_apply, swap_apply_def, ne_eq] at hb
    rw [mem_support_iff]
    contrapose hb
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

/--
An induction principle for finite permutations that exploits the fact that every
finite permutation is a composite of transpositions.

To prove some property {lean}`p` holds for all finite permutations, it suffices to
show it for the identity permutation, and that it is preserved by precomposition
by a transposition.
-/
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

/--
An induction principle for finite permutations that exploits the fact that every
finite permutation is a composite of transpositions.

To prove some property {lean}`p` holds for all finite permutations, it suffices to
show it for the identity permutation, and that it is preserved by postcomposition
by a transposition.
-/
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

/-- The restriction of a finite permutation to a subtype, assuming that
the points moved by {lean}`π` are all in that subtype. -/
def subtype (π : Finperm α) (p : α → Prop) (hp : ∀ x ∈ π.support, p x) :
    Finperm {x : α // p x} where
  toFun x := ⟨π x.val, by
    by_cases h : x.val ∈ π.support
    · apply hp
      exact apply_mem_support π x h
    · rw [mem_support_iff, ne_eq, not_not] at h
      rw [h]
      exact x.prop⟩
  invFun x := ⟨π.symm x.val, by
    by_cases h : x.val ∈ π.symm.support
    · apply hp
      exact apply_mem_support π.symm x h
    · rw [mem_support_iff, ne_eq, not_not] at h
      rw [h]
      exact x.prop⟩
  left_inv _ := Subtype.val_injective (π.left_inv _)
  right_inv _ := Subtype.val_injective (π.right_inv _)
  support := π.support.attach.map ⟨λ x ↦ ⟨x.val, hp x.val x.prop⟩, λ x y h ↦ by aesop⟩
  mem_support_iff' := by
    rintro ⟨a, ha⟩
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, mem_support_iff, ne_eq,
      Subtype.mk.injEq]
    constructor
    · rintro ⟨b, hb, ⟨⟩⟩
      exact hb
    · rintro ha'
      exact ⟨a, ha', rfl⟩

/-- Extend a finite permutation from a subtype to a supertype. -/
def unsubtype {p : α → Prop} (π : Finperm {x : α // p x}) [DecidablePred p] :
    Finperm α where
  toFun x := if h : p x then π ⟨x, h⟩ else x
  invFun x := if h : p x then π.symm ⟨x, h⟩ else x
  left_inv x := by
    dsimp only
    split_ifs with h₁ h₂
    · exact congr_arg Subtype.val (π.left_inv ⟨x, h₁⟩)
    · cases h₂ (π ⟨x, h₁⟩).prop
    · rfl
  right_inv x := by
    dsimp only
    split_ifs with h₁ h₂
    · exact congr_arg Subtype.val (π.right_inv ⟨x, h₁⟩)
    · cases h₂ (π.symm ⟨x, h₁⟩).prop
    · rfl
  support := π.support.map ⟨Subtype.val, Subtype.val_injective⟩
  mem_support_iff' := by
    intro x
    simp only [Finset.mem_map, mem_support_iff, ne_eq, Function.Embedding.coeFn_mk, Subtype.exists,
      exists_and_right, exists_eq_right, dite_eq_right_iff, not_forall]
    constructor
    · rintro ⟨hx, h⟩
      use hx
      contrapose h
      apply Subtype.coe_injective
      exact h
    · aesop

theorem unsubtype_refl (p : α → Prop) [DecidablePred p] :
    unsubtype (Finperm.refl {x : α // p x}) = Finperm.refl _ := by
  ext
  simp [Finperm.refl, Finperm.unsubtype]

/--
An induction principle for finite permutations that exploits the fact that every
finite permutation that fixes a set {lean}`s` pointwise is a composite of transpositions
that themselves fix {lean}`s` pointwise.

This is a similar principle to {name}`swap_induction_right` (and is in fact a corollary of it).
-/
@[elab_as_elim]
theorem swap_induction_outside [DecidableEq α] (s : Finset α) (p : Finperm α → Prop)
    (one : p 1) (swap : ∀ π, ∀ a ∉ s, ∀ b ∉ s, p π → p (π * swap a b)) :
    ∀ π, (h : π.support ∩ s = ∅) → p π := by
  intro π hπ
  have := swap_induction_right (α := {x : α // x ∉ s})
    (λ π ↦ p π.unsubtype) ?_ ?_ (π.subtype (λ x ↦ x ∉ s) ?_)
  · convert this
    ext a
    suffices a ∈ s → π a = a by simpa [subtype, unsubtype]
    intro ha
    rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_ne] at hπ
    simp only [mem_support_iff, ne_eq, Finset.forall_mem_not_eq] at hπ
    grind
  · convert one
    exact unsubtype_refl _
  · intro ρ a b ha hb hρ
    convert swap ρ.unsubtype a a.prop b b.prop hρ
    ext c
    by_cases h : c ∈ s
    · suffices Finperm.swap a.val b.val c = c by simp [unsubtype, h, this]
      apply swap_apply_of_ne_of_ne
      · rintro rfl
        cases a.prop h
      · rintro rfl
        cases b.prop h
    · by_cases ha : c = a
      · simp [unsubtype, ha, a.prop, b.prop]
      by_cases hb : c = b
      · simp [unsubtype, hb, a.prop, b.prop]
      simp only [unsubtype, coe_mul, Function.comp_apply, dite_not, mk_apply, coe_fn_mk, h,
        ↓reduceDIte, swap_apply_of_ne_of_ne ha hb]
      congr
      apply swap_apply_of_ne_of_ne <;>
      · rintro rfl
        contradiction
  · rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_ne] at hπ
    grind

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

@[simp]
theorem Embedding.mk_apply {s t : Type*} (f : s → t) (h x) :
    Function.Embedding.mk f h x = f x :=
  rfl

@[simp]
theorem Equiv.mk_apply {s t : Type*} (f : s → t) (g : t → s) (h₁ h₂ x) :
    Equiv.mk f g h₁ h₂ x = f x :=
  rfl

end Finperm
