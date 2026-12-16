module

public import Nominal.Constructors.InternalLinearMap
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.TypeStar

@[expose]
public section

namespace Examples

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]

def atomsEquiv : (𝔸 →ᵢₗ[𝔸] 𝔸) ≃[𝔸] PUnit where
  toFun _ := .unit
  invFun _ := ⟨∅, λ x _ ↦ x, by simp, by simp, by simp⟩
  left_inv f := by
    have hfs : supp (𝔸 := 𝔸) f = ∅ := by
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) f)
      have hx' : x #[𝔸] f := by simp [Nominal.fresh_iff]; grind
      have := congr_arg Finset.card (f.supp_apply_eq x hx')
      simp only [supp_name_eq, Finset.card_singleton, Finset.union_singleton, hx, not_false_eq_true,
        Finset.card_insert_of_notMem, Nat.right_eq_add, Finset.card_eq_zero] at this
      exact this
    apply InternalLinearMap.ext
    · simp [hfs]
    intro x hx hf
    simp only [InternalLinearMap.apply_mk_eq] at hx hf ⊢
    have := f.supp_apply_eq x hf
    simp only [supp_name_eq, hfs, Finset.subset_singleton_iff, true_or, sup_of_le_right,
      Finset.singleton_inj] at this
    rw [this]
  right_inv _ := rfl
  map_perm' _ _ := rfl

instance instIsEmptyInternal : IsEmpty (𝔸 →ᵢₗ[𝔸] PUnit) where
  false f := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) f)
    have hx' : x #[𝔸] f := by simp [Nominal.fresh_iff]; grind
    have := congr_arg Finset.card (f.supp_apply_eq x hx')
    simp only [IsDiscrete.supp_eq, Finset.card_empty, supp_name_eq, Finset.union_singleton, hx,
      not_false_eq_true, Finset.card_insert_of_notMem, Nat.right_eq_add, Nat.add_eq_zero_iff,
      Finset.card_eq_zero, one_ne_zero, and_false] at this

end Examples
