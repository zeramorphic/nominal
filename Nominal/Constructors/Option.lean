module

public import Nominal.Basic.Support
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Option types
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

instance {α : Type*} [MulPerm 𝔸 α] : MulPerm 𝔸 (Option α) where
  perm π l := l.map (π ⬝ ·)
  one_perm l := by simp
  mul_perm π₁ π₂ l := by aesop

@[simp]
theorem Option.perm_none {α : Type*} [MulPerm 𝔸 α] (π : Finperm 𝔸) :
    π ⬝ (none : Option α) = none :=
  rfl

@[simp]
theorem Option.perm_some {α : Type*} [MulPerm 𝔸 α] (x : α) (π : Finperm 𝔸) :
    π ⬝ some x = some (π ⬝ x) :=
  rfl

instance [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α] : Nominal 𝔸 (Option α) where
  finsupp
    | none => {
        supp := ∅
        supports _ _ := rfl
        isBot _ := le_of_inf_eq rfl
      }
    | some x => {
        supp := supp x
        supports s hs := congr_arg some (supp_supports x s hs)
        isBot s := supp_subset x (t := s.supp)
          (λ π hπ ↦ Option.some_injective _ (s.supports π hπ))
      }
