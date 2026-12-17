module

public import Nominal.Basic.Support
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Freshness

In this file, we introduce what it means for two elements of nominal sets to be _fresh_ for
one another.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α α' β β' : Type*}

/-- {lean}`x` is _fresh for_ {lean}`y` when their supports are disjoint.
We write this in a slightly convoluted way to ensure that this is defined
even when the types {lean}`α` and {lean}`β` are not nominal. -/
@[expose]
def Fresh (𝔸 : Type*) [DecidableEq 𝔸]
    [HasPerm 𝔸 α] [HasPerm 𝔸 β] (x : α) (y : β) : Prop :=
  ∃ (s : Support 𝔸 x) (t : Support 𝔸 y), s.supp ∩ t.supp = ∅

@[inherit_doc] notation:50 x " #[" 𝔸:50 "] " y:50 => Fresh 𝔸 x y

/-- {lit}`x` is _fresh for_ {lit}`y` when their supports are disjoint. -/
binder_predicate x " #["𝔸:term"] " y:term => `($x #[$𝔸] $y)

theorem fresh_def [HasPerm 𝔸 α] [HasPerm 𝔸 β] (x : α) (y : β) :
    x #[𝔸] y ↔ ∃ (s : Support 𝔸 x) (t : Support 𝔸 y), s.supp ∩ t.supp = ∅ :=
  Iff.rfl

/-- This is the definition of freshness more commonly seen in the literature.
It requires that {lean}`α` and {lean}`β` be nominal. -/
theorem Nominal.fresh_iff [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (x : α) (y : β) :
    x #[𝔸] y ↔ (supp x : Finset 𝔸) ∩ supp y = ∅ := by
  simp only [fresh_def, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
    Support.mem_supp, not_and]
  constructor
  · rintro ⟨s, t, hst⟩
    intro a hx hy
    exact hst a (supp_subset x s.supports hx) (supp_subset y t.supports hy)
  · intro h
    exact ⟨⟨supp x, supp_supports x⟩, ⟨supp y, supp_supports y⟩, h⟩

theorem Fresh.perm [MulPerm 𝔸 α] [MulPerm 𝔸 β] {x : α} {y : β} (h : x #[𝔸] y) (π : Finperm 𝔸) :
    (π ⬝ x) #[𝔸] (π ⬝ y) := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨s.perm π, t.perm π, ?_⟩
  ext a
  rw [Finset.eq_empty_iff_forall_notMem] at h
  aesop

theorem Fresh.of_perm [MulPerm 𝔸 α] [MulPerm 𝔸 β] {x : α} {y : β} {π : Finperm 𝔸}
    (h : (π ⬝ x) #[𝔸] (π ⬝ y)) : x #[𝔸] y := by
  convert h.perm π⁻¹ <;> simp

theorem Fresh.perm_iff [MulPerm 𝔸 α] [MulPerm 𝔸 β] {x : α} {y : β} (π : Finperm 𝔸) :
    x #[𝔸] y ↔ (π ⬝ x) #[𝔸] (π ⬝ y) :=
  ⟨λ h ↦ h.perm π, λ h ↦ h.of_perm⟩

theorem Fresh.perm_left_iff [MulPerm 𝔸 α] [MulPerm 𝔸 β] {x : α} {y : β} {π : Finperm 𝔸} :
    (π ⬝ x) #[𝔸] y ↔ x #[𝔸] (π⁻¹ ⬝ y) := by
  convert perm_iff (x := π ⬝ x) (y := y) π⁻¹; simp

theorem Fresh.perm_right_iff [MulPerm 𝔸 α] [MulPerm 𝔸 β] {x : α} {y : β} {π : Finperm 𝔸} :
    x #[𝔸] (π ⬝ y) ↔ (π⁻¹ ⬝ x) #[𝔸] y := by
  convert perm_iff (x := x) (y := π ⬝ y) π⁻¹; simp

theorem Fresh.apply_left [HasPerm 𝔸 α] [HasPerm 𝔸 α'] [HasPerm 𝔸 β] {x : α} {y : β} (h : x #[𝔸] y)
    {F : Type*} [EquivariantClass F 𝔸 α α'] (f : F) :
    (f x) #[𝔸] y := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨s.apply f, t, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  simpa using h

theorem Fresh.apply_right [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 β'] {x : α} {y : β} (h : x #[𝔸] y)
    {F : Type*} [EquivariantClass F 𝔸 β β'] (f : F) :
    x #[𝔸] (f y) := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨s, t.apply f, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  simpa using h

theorem Fresh.lift_left [HasPerm 𝔸 α] [HasPerm 𝔸 α'] [HasPerm 𝔸 β] {x : α} {y : β}
    {F : Type*} [LinearClass F 𝔸 α α'] {f : F} (h : (f x) #[𝔸] y) :
    x #[𝔸] y := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨s.lift, t, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  simpa using h

theorem Fresh.lift_right [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 β'] {x : α} {y : β}
    {F : Type*} [LinearClass F 𝔸 β β'] {f : F} (h : x #[𝔸] (f y)) :
    x #[𝔸] y := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨s, t.lift, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem] at h ⊢
  simpa using h

theorem Fresh.symm [HasPerm 𝔸 α] [HasPerm 𝔸 β] {x : α} {y : β} (h : x #[𝔸] y) :
    y #[𝔸] x := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨t, s, ?_⟩
  rwa [Finset.inter_comm]

theorem Fresh.symm_iff [HasPerm 𝔸 α] [HasPerm 𝔸 β] (x : α) (y : β) :
    x #[𝔸] y ↔ y #[𝔸] x :=
  ⟨symm, symm⟩

@[simp]
theorem Finset.empty_fresh {β : Type*} [Nominal 𝔸 α] [MulPerm 𝔸 β] (x : α) :
    x #[𝔸] (∅ : Finset β) := by
  use (Nominal.finsupp x).toSupport
  use ⟨∅, by intro π hπ; ext; simp⟩
  simp

@[simp]
theorem Finset.fresh_empty {β : Type*} [Nominal 𝔸 α] [MulPerm 𝔸 β] (x : α) :
    (∅ : Finset β) #[𝔸] x := by
  use ⟨∅, by intro π hπ; ext; simp⟩
  use (Nominal.finsupp x).toSupport
  simp
