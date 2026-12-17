module

public import Nominal.Basic.Support
import Mathlib.Tactic.TypeStar

public section

/-!
# Equivariant inhabitants

In this file, we define what it means for some {lit}`x : α` to be _equivariant_:
it is fixed under all finite permutations of atoms {lit}`π`.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-- An inhabitant of a nominal set is called _equivariant_ if it is fixed under all
finite permutations of atoms. -/
@[expose]
def Equivariant (𝔸 : Type*) {α : Type*} [HasPerm 𝔸 α] (x : α) :=
  ∀ π : Finperm 𝔸, π ⬝ x = x

/-- Equivariant elements have empty (minimum) support. -/
@[expose]
def Equivariant.finsupp {α : Type*} [HasPerm 𝔸 α] {x : α}
    (h : Equivariant 𝔸 x) : Finsupp 𝔸 x where
  supp := ∅
  supports π _ := h π
  isBot _ := Finset.empty_subset _

omit [DecidableEq 𝔸] in
theorem Equivariant.apply {α β : Type*} [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    {x : α} (hx : Equivariant 𝔸 x)
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    Equivariant 𝔸 (f x) := by
  intro π
  rw [← map_perm, hx π]

omit [DecidableEq 𝔸] in
theorem Equivariant.supports {α : Type*} [HasPerm 𝔸 α]
    {x : α} (hx : Equivariant 𝔸 x) (s : Finset 𝔸) :
    Supports s x :=
  λ π _ ↦ hx π

theorem Equivariant.supp_eq_empty [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α]
    {x : α} (hx : Equivariant 𝔸 x) :
    supp (𝔸 := 𝔸) x = ∅ := by
  rw [← Finset.subset_empty]
  apply supp_subset
  exact Equivariant.supports hx _

theorem Equivariant.of_supp_eq_empty [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α]
    {x : α} (hx : supp (𝔸 := 𝔸) x = ∅) :
    Equivariant 𝔸 x := by
  intro π
  apply supp_supports
  intro a ha
  grind

theorem equivariant_iff [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α] {x : α} :
    Equivariant 𝔸 x ↔ supp (𝔸 := 𝔸) x = ∅ :=
  ⟨Equivariant.supp_eq_empty, Equivariant.of_supp_eq_empty⟩
