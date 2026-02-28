import Nominal.Basic.Fresh

/-!
# Discrete nominal sets

In this file, we define the nominal set structure on discrete types,
including particular useful types such as `PUnit`, `PEmpty`, `ℕ`, and `Prop`.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-- A helper to endow a type with a discrete permutation structure. -/
def discreteMulPerm (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) : MulPerm 𝔸 α where
  perm _ := id
  one_perm _ := rfl
  mul_perm _ _ _ := rfl

/-- A helper to endow a type with a discrete nominal structure. -/
def discreteNominal (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) : Nominal 𝔸 α :=
  letI := discreteMulPerm 𝔸 α
  {
    finsupp _ := ⟨⟨∅, λ _ _ ↦ rfl⟩, λ _ _ ↦ (Finset.notMem_empty _).elim⟩
    __ := discreteMulPerm 𝔸 α
  }

instance : Nominal 𝔸 PUnit := discreteNominal 𝔸 PUnit
instance : Nominal 𝔸 PEmpty := discreteNominal 𝔸 PEmpty
instance : Nominal 𝔸 ℕ := discreteNominal 𝔸 ℕ
instance : Nominal 𝔸 Prop := discreteNominal 𝔸 Prop
