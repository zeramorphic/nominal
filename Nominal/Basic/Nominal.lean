module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Nominal.Basic.Supports
import Aesop.BuiltinRules
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.TypeStar

public section

/-!
# Nominal sets

In this file, we define nominal sets.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Sort*}

open Finperm

/-- A _support_ for {lean}`x` is a finite set of atomic names/resources {given}`supp : Finset 𝔸`,
such that {lean}`supp` supports {lean}`x`. -/
@[ext]
structure Support (𝔸 : Type*) [DecidableEq 𝔸] {α : Sort*} [HasPerm 𝔸 α] (x : α) where
  /-- The set of atoms that supports {lean}`x`. -/
  supp : Finset 𝔸
  supports : Supports supp x

instance [HasPerm 𝔸 α] {x : α} : PartialOrder (Support 𝔸 x) where
  le s t := s.supp ⊆ t.supp
  le_refl s := subset_rfl
  le_trans s t u := Finset.Subset.trans
  le_antisymm s t h₁ h₂ := Support.ext (subset_antisymm (α := Finset 𝔸) h₁ h₂)

instance [HasPerm 𝔸 α] {x : α} : SemilatticeSup (Support 𝔸 x) where
  sup s t := ⟨s.supp ∪ t.supp, s.supports.mono (Finset.subset_union_left)⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset

/-- Because the intersection of supports is a support, supports on {lean}`x` form a lattice. -/
instance [MulPerm 𝔸 α] [Infinite 𝔸] {x : α} : Lattice (Support 𝔸 x) where
  inf s t := ⟨s.supp ∩ t.supp, s.supports.inter t.supports⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ := Finset.subset_inter

/-- An object is called _finitely supported_ if it has a minimum finite support.
This is a data-carrying definition. Classically, the existence of any finite support is enough
to prove that a minimum such support exists. -/
structure Finsupp (𝔸 : Type*) [DecidableEq 𝔸] {α : Sort*} [HasPerm 𝔸 α] (x : α)
    extends Support 𝔸 x where
  isBot : IsBot toSupport

/-- {lean}`Finsupp` is a subsingleton: there is at most one minimum finite support for a given
inhabitant of a type. -/
@[ext]
theorem Finsupp.ext [HasPerm 𝔸 α] {x : α} (s₁ s₂ : Finsupp 𝔸 x) : s₁ = s₂ := by
  have := le_antisymm (s₁.isBot s₂.toSupport) (s₂.isBot s₁.toSupport)
  cases s₁
  cases s₂
  cases this
  rfl

instance [HasPerm 𝔸 α] {x : α} : SetLike (Support 𝔸 x) 𝔸 where
  coe s := s.supp
  coe_injective _ _ h := Support.ext (by simp_all)

@[simp]
theorem Support.mem_mk [HasPerm 𝔸 α] {x : α} (s : Finset 𝔸) (hs : Supports s x) (a : 𝔸) :
    a ∈ (⟨s, hs⟩ : Support 𝔸 x) ↔ a ∈ s :=
  Iff.rfl

@[simp]
theorem Support.mem_supp [HasPerm 𝔸 α] {x : α} (s : Support 𝔸 x) (a : 𝔸) :
    a ∈ s.supp ↔ a ∈ s :=
  Iff.rfl

@[simp]
theorem Support.mem_inf [MulPerm 𝔸 α] [Infinite 𝔸] {x : α} (s t : Support 𝔸 x) (a : 𝔸) :
    a ∈ s ⊓ t ↔ a ∈ s ∧ a ∈ t :=
  Finset.mem_inter

instance [HasPerm 𝔸 α] {x : α} : SetLike (Finsupp 𝔸 x) 𝔸 where
  coe s := s.supp
  coe_injective s t _ := Finsupp.ext s t

@[simp]
theorem Finsupp.mem_mk [HasPerm 𝔸 α] {x : α} (s : Support 𝔸 x) (hs : IsBot s) (a : 𝔸) :
    a ∈ (⟨s, hs⟩ : Finsupp 𝔸 x) ↔ a ∈ s :=
  Iff.rfl

theorem Finsupp.mem_supp [HasPerm 𝔸 α] {x : α} (s : Finsupp 𝔸 x) (a : 𝔸) :
    a ∈ s.supp ↔ a ∈ s :=
  Iff.rfl

@[simp]
theorem Finsupp.mem_toSupport [HasPerm 𝔸 α] {x : α} (s : Finsupp 𝔸 x) (a : 𝔸) :
    a ∈ s.toSupport ↔ a ∈ s :=
  Iff.rfl

/-!
## Definition of nominal sets
-/

/-- A type is called _nominal_ if each element of that type is finitely supported.
This is a data-carrying typeclass (although the data we carry is a subsingleton):
we remember the minimum finite support associated to each element of {lean}`α`. -/
class Nominal (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*)
    extends MulPerm 𝔸 α where
  /-- Every inhabitant of the type {lean}`α` is (constructively) finitely supported. -/
  finsupp (x : α) : Finsupp 𝔸 x

/-!
We show classically that every finitely supported object has a minimum support.
-/

instance commInter (α : Type*) [SemilatticeInf α] : Std.Commutative (α := α) (· ⊓ ·) :=
  ⟨inf_comm⟩

theorem Finset.le_fold_inter {α β : Type*} [SemilatticeInf α]
    {x₀ x : α} {f : β → α} {s : Finset β} :
    letI := commInter α
    x ≤ Finset.fold (· ⊓ ·) x₀ f s ↔ x ≤ x₀ ∧ ∀ y ∈ s, x ≤ f y := by
  classical
  induction s using Finset.induction <;> aesop

theorem Finset.fold_inter_le {α β : Type*} [SemilatticeInf α] {x₀ : α} {f : β → α}
    {s : Finset β} (y : β) (hy : y ∈ s) :
    letI := commInter α
    Finset.fold (· ⊓ ·) x₀ f s ≤ f y := by
  classical
  induction s using Finset.induction with
  | empty => simp at hy
  | insert z s hz ih =>
    simp only [fold_insert_idem]
    simp only [mem_insert] at hy
    cases hy with
    | inl hy => cases hy; exact inf_le_left
    | inr hy => exact inf_le_of_right_le (ih hy)

/-- Classically, every finitely supported object has a minimum support. -/
theorem Support.exists_finsupp [MulPerm 𝔸 α] [Infinite 𝔸] {x : α} (s : Support 𝔸 x) :
    Nonempty (Finsupp 𝔸 x) := by
  classical
  -- For each atom `a ∈ s`, pick a support for `x` that doesn't contain `a`
  -- if such a support exists.
  have : ∀ a ∈ s, ∃ t : Support 𝔸 x, (∃ u : Support 𝔸 x, a ∉ u) → a ∉ t := by
    intro a ha
    by_cases h : ∃ u : Support 𝔸 x, a ∉ u
    · obtain ⟨u, hu⟩ := h; use u; intro; exact hu
    · exact ⟨s, λ h' ↦ h.elim h'⟩
  choose t ht using this
  -- Take the intersection of these (finitely many) supports.
  use Finset.fold (· ⊓ ·) s (λ (a : s) ↦ t a a.prop) s.supp.attach
  -- Prove that the intersection is minimal.
  intro u a ha
  have := commInter (Finset 𝔸)
  rw [← Finset.fold_hom (m := λ (s : Support 𝔸 x) ↦ s.supp) (op' := (· ⊓ ·)) (by aesop),
    ← Finset.singleton_subset_iff] at ha
  change ({a} : Finset 𝔸) ≤ _ at ha
  rw [Finset.le_fold_inter] at ha
  simp only [Finset.singleton_subset_iff, Support.mem_supp, Subtype.forall] at ha
  by_contra ha'
  exact ht a ha.1 ⟨u, ha'⟩ (ha.2 a ha.1 (Finset.mem_attach _ _))

/-!
## Minimum supports

We prove a few useful results that give different conditions for being an element of
some minimum support.
-/

theorem Finsupp.mem_supp_iff {α : Sort*} [MulPerm 𝔸 α]
    (x : α) (sx : Finsupp 𝔸 x) (a : 𝔸) :
    a ∈ sx ↔ ∀ s : Support 𝔸 x, a ∈ s := by
  constructor
  · intro ha s
    exact sx.isBot s ha
  · intro hs
    exact hs sx.toSupport

theorem Finsupp.mem_supp_iff_names_infinite {α : Sort*} [MulPerm 𝔸 α]
    (x : α) (sx : Finsupp 𝔸 x) (a : 𝔸) :
    a ∈ sx ↔ {b | swap a b ⬝ x ≠ x}.Infinite := by
  constructor
  · intro h
    by_contra h'
    rw [Set.not_infinite] at h'
    obtain ⟨t, ht⟩ := h'.exists_finset
    rw [sx.mem_supp_iff] at h
    have := h ⟨t, ?_⟩
    · rw [Support.mem_mk] at this
      aesop
    · rw [Finperm.supports_iff]
      intro b c hb hc hbc
      rw [ht, Set.mem_ofPred_eq, not_not] at hb hc
      by_cases hac : c = a
      · subst hac
        rw [swap_comm, hb]
      · rw [swap_triple b c a hbc hac, mul_perm, mul_perm, swap_comm b, swap_comm c, hb, hc, hb]
  · intro h
    contrapose h
    rw [Set.not_infinite]
    apply (sx.supp ∪ {a}).finite_toSet.subset
    intro b hb
    by_contra hb'
    have := sx.supports
    rw [Finperm.supports_iff] at this
    exact hb (this a b h (by aesop) (by aesop))

theorem Finsupp.swap_perm_eq_of_swap_perm_eq {α : Sort*} [MulPerm 𝔸 α]
    (x : α) (a b c : 𝔸) (hbc : b ≠ c) (hca : c ≠ a) :
    swap a b ⬝ x = swap a c ⬝ x → swap a b ⬝ x = swap b c ⬝ x := by
  have := swap_triple b c a hbc hca
  rw [swap_comm b a, swap_comm c a] at this
  rw [this, mul_perm, mul_perm, perm_left_cancel_iff, ← inv_perm_eq_iff, swap_inv]
  tauto

theorem Finsupp.swap_perm_injOn {α : Type*} [MulPerm 𝔸 α] (x : α) (sx : Finsupp 𝔸 x)
    (a : 𝔸) (ha : a ∈ sx) :
    Set.InjOn (swap a · ⬝ x) ({b | swap a b ⬝ x ≠ x} \ sx) := by
  intro b ⟨hb₁, hb₂⟩ c ⟨hc₁, hc₂⟩ h
  by_contra hbc
  have h' := swap_perm_eq_of_swap_perm_eq x a b c (by aesop) (by aesop) h
  have := sx.supports
  rw [Finperm.supports_iff] at this
  rw [this b c hb₂ hc₂ hbc] at h'
  exact hb₁ h'

theorem Finsupp.mem_supp_iff_range_infinite [Infinite 𝔸] {α : Type*} [MulPerm 𝔸 α]
    (x : α) (sx : Finsupp 𝔸 x) (a : 𝔸) :
    a ∈ sx ↔ (Set.range (swap a · ⬝ x)).Infinite := by
  constructor
  · intro ha
    apply Set.infinite_of_injOn_mapsTo (swap_perm_injOn x sx a ha)
    · intro b _
      use b
    · apply Set.Infinite.sdiff
      · rwa [mem_supp_iff_names_infinite] at ha
      · exact Finset.finite_toSet sx.supp
  · intro ha
    rw [mem_supp_iff_names_infinite]
    contrapose ha
    rw [Set.not_infinite] at ha ⊢
    have := (ha.image (swap a · ⬝ x)).union (Set.finite_singleton x)
    apply this.subset
    rintro _ ⟨b, rfl⟩
    by_cases swap a b ⬝ x = x <;> aesop

theorem Support.mem_supp_iff_range_infinite [Infinite 𝔸] {α : Type*} [MulPerm 𝔸 α]
    (x : α) (sx : Support 𝔸 x) (a : 𝔸) :
    (Set.range (swap a · ⬝ x)).Infinite → a ∈ sx := by
  intro h
  obtain ⟨u⟩ := sx.exists_finsupp
  exact u.isBot sx ((u.mem_supp_iff_range_infinite x a).mpr h)

/-!
## Core instances

We prove that {lean}`𝔸` is a nominal set, and whenever {given}`α` is nominal,
so is {lean}`Finset α`. Crucially, {lean}`Finset 𝔸` is nominal.
These are two foundational instances that lay the groundwork for what follows.
-/

instance : MulPerm 𝔸 𝔸 where
  perm π a := π a
  one_perm := Finperm.one_apply
  mul_perm := Finperm.mul_apply

@[simp]
theorem Finperm.perm_name_eq (π : Finperm 𝔸) (a : 𝔸) :
    π ⬝ a = π a :=
  rfl

/-- {lean}`𝔸` is a nominal set under {lit}`π ⬝ a = π a` and {lit}`supp a = {a}`. -/
instance [Infinite 𝔸] : Nominal 𝔸 𝔸 where
  finsupp a := {
    supp := {a}
    supports π hπ := hπ _ (Finset.mem_singleton_self a)
    isBot s b h := by
      rw [Finset.mem_singleton] at h
      cases h
      by_contra ha
      obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (s.supp ∪ {a})
      rw [Finset.union_singleton, Finset.mem_insert, not_or] at hb
      have := s.supports (swap a b) ?_
      · aesop
      · intro c hc
        apply swap_apply_of_ne_of_ne <;> rintro rfl <;> tauto
  }

instance {α : Type*} [MulPerm 𝔸 α] : MulPerm 𝔸 (Finset α) where
  perm π s := s.map ⟨(π ⬝ ·), MulPerm.injective π⟩
  one_perm s := by ext; simp
  mul_perm π₁ π₂ s := by ext; simp

@[simp]
theorem Finset.mem_perm {α : Type*} [MulPerm 𝔸 α] (s : Finset α) (π : Finperm 𝔸) (x : α) :
    x ∈ π ⬝ s ↔ π⁻¹ ⬝ x ∈ s := by
  change x ∈ s.map _ ↔ _
  aesop

@[simp]
theorem Finset.perm_card {α : Type*} [MulPerm 𝔸 α] (s : Finset α) (π : Finperm 𝔸) :
    (π ⬝ s).card = s.card := by
  apply Finset.card_eq_of_equiv
  refine ⟨λ a ↦ ⟨π⁻¹ ⬝ a, ?_⟩, λ a ↦ ⟨π ⬝ a, ?_⟩, ?_, ?_⟩
  · have := a.property
    rwa [mem_perm] at this
  · rw [mem_perm, inv_perm_perm]
    exact a.property
  · intro a
    simp
  · intro a
    simp

/-- Given a support for each element of {lean}`s`, their union is a support for
{lean}`s` itself. -/
@[expose, simps]
def Finset.support {α : Type*} [MulPerm 𝔸 α] (s : Finset α) (hs : ∀ x : s, Support 𝔸 (x : α)) :
    Support 𝔸 s where
  supp := s.attach.biUnion (λ x ↦ (hs x).supp)
  supports π hπ := by
    simp only [mem_biUnion, mem_attach, true_and, Subtype.exists, forall_exists_index] at hπ
    ext x
    rw [Finset.mem_perm]
    constructor
    · intro hx
      have := (hs ⟨π⁻¹ ⬝ x, hx⟩).supports π ?_
      · simp only [perm_inv_perm] at this
        rwa [this]
      · intro a ha
        exact hπ a (π⁻¹ ⬝ x) hx ha
    · intro hx
      have := (hs ⟨x, hx⟩).supports π⁻¹ ?_
      · simp only at this
        rwa [this]
      · intro a ha
        conv_lhs => rw [← hπ a x hx ha, inv_apply_self]

/-- The minimal support for a finite set is the union of the minimal supports of its elements. -/
@[expose, simps!]
def Finset.finsupp {α : Type*} [MulPerm 𝔸 α] [Infinite 𝔸]
    (s : Finset α) (hs : ∀ x : s, Finsupp 𝔸 (x : α)) :
    Finsupp 𝔸 s where
  isBot t a ha := by
    simp only [support_supp, mem_biUnion, mem_attach, Support.mem_supp, Finsupp.mem_toSupport,
      true_and, Subtype.exists] at ha
    obtain ⟨x, hx, ha⟩ := ha
    rw [Finsupp.mem_supp_iff_range_infinite] at ha
    apply Support.mem_supp_iff_range_infinite
    contrapose ha
    rw [Set.not_infinite] at ha ⊢
    have := ha.biUnion (t := λ t ↦ (t : Set α)) (λ _ _ ↦ finite_toSet _)
    apply this.subset
    rintro _ ⟨b, rfl⟩
    simp only [Set.mem_range, Set.iUnion_exists, Set.iUnion_iUnion_eq', Set.mem_iUnion, mem_coe]
    use b
    rwa [Finset.mem_perm, inv_perm_perm]
  __ := Finset.support s (λ x ↦ (hs x).toSupport)

/-- {lean}`Finset α` is nominal, by {lit}`π ⬝ s = {π ⬝ x | x ∈ s}` and
{lit}`supp s = ⋃ x ∈ s, supp x`. -/
instance {α : Type*} [inst : Nominal 𝔸 α] [Infinite 𝔸] : Nominal 𝔸 (Finset α) where
  finsupp s := Finset.finsupp s (λ x ↦ inst.finsupp x)

theorem Finset.perm_inter (s t : Finset 𝔸) (π : Finperm 𝔸) :
    π ⬝ (s ∩ t) = (π ⬝ s) ∩ (π ⬝ t) :=
  by ext; simp

open symmDiff in
theorem Finset.perm_symmDiff (s t : Finset 𝔸) (π : Finperm 𝔸) :
    π ⬝ (s ∆ t) = (π ⬝ s) ∆ (π ⬝ t) := by
  ext
  simp [Finset.mem_symmDiff]

open symmDiff in
@[simp]
theorem Finset.mem_symmDiff_perm (a : 𝔸) (s t : Finset 𝔸) (π : Finperm 𝔸) :
    a ∈ (π ⬝ s) ∆ (π ⬝ t) ↔ π⁻¹ a ∈ s ∆ t := by
  rw [← Finset.perm_symmDiff, mem_perm, Finperm.perm_name_eq]
