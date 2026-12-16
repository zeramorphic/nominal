module

public import Nominal.Basic.Support
import Mathlib.Tactic.TypeStar

public section

/-!
# Equivariant objects
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-- An object is called *equivariant* if it is fixed under all permutations of names. -/
@[expose]
def Equivariant (𝔸 : Type*) {α : Sort*} [HasPerm 𝔸 α] (x : α) :=
  ∀ π : Finperm 𝔸, π ⬝ x = x

@[expose]
def Equivariant.finsupp {α : Sort*} [HasPerm 𝔸 α] {x : α}
    (h : Equivariant 𝔸 x) : Finsupp 𝔸 x where
  supp := ∅
  supports π _ := h π
  isBot _ := Finset.empty_subset _

omit [DecidableEq 𝔸] in
theorem Equivariant.apply {α β : Sort*} [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    {x : α} (hx : Equivariant 𝔸 x)
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    Equivariant 𝔸 (f x) := by
  intro π
  rw [← map_perm, hx π]

omit [DecidableEq 𝔸] in
theorem Equivariant.supports {α : Sort*} [HasPerm 𝔸 α]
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
