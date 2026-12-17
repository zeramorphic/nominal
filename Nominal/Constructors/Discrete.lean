module

public import Nominal.Basic.Equivariant
public import Nominal.Basic.Fresh
public import Aesop.BuiltinRules
import Mathlib.Tactic.TypeStar

public section

/-!
# Discrete nominal sets

In this file, we define the nominal set structure on discrete types,
including particular useful types such as {lean}`PUnit`, {lean}`PEmpty`,
{lean}`ℕ`, and {lean}`Prop`.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-- A helper to endow a type with a discrete permutation structure. -/
@[expose, implicit_reducible]
def discreteMulPerm (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) : MulPerm 𝔸 α where
  perm _ := id
  one_perm _ := rfl
  mul_perm _ _ _ := rfl

/-- A helper to endow a type with a discrete nominal structure. -/
@[expose, implicit_reducible]
def discreteNominal (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) : Nominal 𝔸 α :=
  letI := discreteMulPerm 𝔸 α
  {
    finsupp _ := ⟨⟨∅, λ _ _ ↦ rfl⟩, λ _ _ ↦ (Finset.notMem_empty _).elim⟩
    __ := discreteMulPerm 𝔸 α
  }

/-- A class saying that every element of a nominal set is equivariant. -/
class IsDiscrete (𝔸 : Type*) (α : Sort*) [HasPerm 𝔸 α] : Prop where
  perm_eq : ∀ π : Finperm 𝔸, ∀ x : α, π ⬝ x = x

attribute [simp] IsDiscrete.perm_eq

theorem discreteNominal_isDiscrete {α : Sort*} :
    letI := discreteNominal 𝔸 α
    IsDiscrete 𝔸 α :=
  letI := discreteNominal 𝔸 α
  ⟨λ _ _ ↦ rfl⟩

instance : Nominal 𝔸 PUnit := discreteNominal 𝔸 PUnit
instance : IsDiscrete 𝔸 PUnit := discreteNominal_isDiscrete

instance : Nominal 𝔸 PEmpty := discreteNominal 𝔸 PEmpty
instance : IsDiscrete 𝔸 PEmpty := discreteNominal_isDiscrete

instance : Nominal 𝔸 ℕ := discreteNominal 𝔸 ℕ
instance : IsDiscrete 𝔸 ℕ := discreteNominal_isDiscrete

instance : Nominal 𝔸 Prop := discreteNominal 𝔸 Prop
instance : IsDiscrete 𝔸 Prop := discreteNominal_isDiscrete

omit [DecidableEq 𝔸] in
@[simp]
protected theorem IsDiscrete.equivariant {α : Type*} [HasPerm 𝔸 α] [IsDiscrete 𝔸 α]
    (x : α) : Equivariant 𝔸 x := by
  intro π
  simp

omit [DecidableEq 𝔸] in
@[simp]
protected theorem IsDiscrete.supports {α : Type*} [HasPerm 𝔸 α] [IsDiscrete 𝔸 α]
    (x : α) (s : Finset 𝔸) : Supports s x := by
  intro π hπ
  simp

@[simp]
protected theorem IsDiscrete.supp_eq [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α] [IsDiscrete 𝔸 α]
    (x : α) : supp (𝔸 := 𝔸) x = ∅ := by
  rw [← Finset.subset_empty]
  exact supp_subset _ (IsDiscrete.supports x ∅)

@[simp]
protected theorem IsDiscrete.fresh_left {α β : Type*} [HasPerm 𝔸 α] [HasPerm 𝔸 β] [IsDiscrete 𝔸 α]
    (x : α) (y : β) : x #[𝔸] y ↔ Nonempty (Support 𝔸 y) := by
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨t⟩
  · rintro ⟨t⟩
    exact ⟨⟨∅, IsDiscrete.supports x ∅⟩, t, by simp⟩

@[simp]
protected theorem IsDiscrete.fresh_right {α β : Type*} [HasPerm 𝔸 α] [HasPerm 𝔸 β] [IsDiscrete 𝔸 β]
    (x : α) (y : β) : x #[𝔸] y ↔ Nonempty (Support 𝔸 x) := by
  constructor
  · rintro ⟨s, t, h⟩
    exact ⟨s⟩
  · rintro ⟨s⟩
    exact ⟨s, ⟨∅, IsDiscrete.supports y ∅⟩, by simp⟩

/-- The unit type is terminal in $`\mathbf{Nom}`. -/
@[expose]
def PUnit.terminal {α : Type*} [HasPerm 𝔸 α] :
    α →ₑ[𝔸] PUnit where
  toFun x := .unit
  map_perm' := by simp

/-- The unit type (in particular) is subterminal in $`\mathbf{Nom}_=`, but not terminal. -/
instance PUnit.subterminal {α β : Type*} [HasPerm 𝔸 α] [HasPerm 𝔸 β] [Subsingleton β] :
    Subsingleton (α →ₗ[𝔸] β) where
  allEq _ _ := LinearMap.ext (λ _ ↦ Subsingleton.elim _ _)
