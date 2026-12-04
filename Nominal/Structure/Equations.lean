module

public import Nominal.Constructors.AddProd
public import Nominal.Constructors.Tensor
public import Nominal.Modal.Equivariant

@[expose]
public section

/-!
# Equations
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β : Type*}

def seely0 : Eqv 𝔸 (Finset 𝔸) ≃[𝔸] PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨∅, λ _ ↦ by ext; simp⟩
  left_inv := by
    rintro ⟨x, h⟩
    have := h.supp_eq_empty
    rw [Finset.supp_name_eq, LinearMap.refl_apply] at this
    cases this
    rfl
  map_perm' := by simp

def seely2 (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Eqv 𝔸 (α ⊗[𝔸] β) ≃[𝔸] Eqv 𝔸 α ⊗[𝔸] Eqv 𝔸 β where
  toFun x := ⟨
    ⟨x.val.fst, x.prop.apply Tensor.fst⟩,
    ⟨x.val.snd, x.prop.apply Tensor.snd⟩,
    by simp
  ⟩
  invFun x := ⟨⟨x.fst.val, x.snd.val,
    (by simp [Nominal.fresh_iff, x.fst.prop.supp_eq_empty])⟩,
    λ π ↦ Tensor.ext _ _ (x.fst.prop π) (x.snd.prop π)⟩
  map_perm' := by simp
