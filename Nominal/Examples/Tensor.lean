module

public import Nominal.Basic.Homogeneity
public import Nominal.Constructors.Tensor
import Mathlib.Tactic.TypeStar

@[expose]
public section

namespace Examples

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ δ : Type*}

def atom₀ [CInfinite 𝔸] : 𝔸 := CInfinite.getNotMem ∅
def atom₁ [CInfinite 𝔸] : 𝔸 := CInfinite.getNotMem {atom₀}

def atomPair [CInfinite 𝔸] : 𝔸 ⊗[𝔸] 𝔸 :=
  ⟨atom₀, atom₁, by simp [Nominal.fresh_iff, atom₁, CInfinite.getNotMem_notMem]⟩

theorem Tensor.ne [Infinite 𝔸] (x : 𝔸 ⊗[𝔸] 𝔸) : x.fst ≠ x.snd := by
  have := x.fresh
  simp only [Nominal.fresh_iff, supp_name_eq, Finset.singleton_inter, Finset.mem_singleton,
    ite_eq_right_iff, Finset.singleton_nonempty, Finset.Nonempty.ne_empty, imp_false] at this
  exact this

theorem Tensor.one_orbit [Infinite 𝔸] (x : 𝔸 ⊗[𝔸] 𝔸) (y : 𝔸 ⊗[𝔸] 𝔸) :
    ∃ π : Finperm 𝔸, π ⬝ x = y := by
  obtain ⟨π, hπ₁, hπ₂, hπ₃⟩ := Finperm.exists_swaps (Tensor.ne x) (Tensor.ne y)
  use π
  ext <;> simp [hπ₁, hπ₂]

def Tensor.atomsAtoms [CInfinite 𝔸] :
    (𝔸 ⊗[𝔸] 𝔸 →ₗ[𝔸] 𝔸 ⊗[𝔸] 𝔸) ≃ Bool where
  toFun f := (f atomPair).fst = atomPair.fst
  invFun
    | .true => LinearMap.refl _
    | .false => Tensor.symm.toLinearMap
  left_inv := by
    intro f
    have hf := supp_apply_eq f atomPair
    simp only [Tensor.supp_eq, supp_name_eq, Finset.singleton_union] at hf
    by_cases h₁ : (f atomPair).fst = atomPair.fst
    · simp only [h₁, decide_true]
      have h₂ : Tensor.snd atomPair = Tensor.snd (f atomPair) := by
        have := (Finset.ext_iff.mp hf atomPair.snd).mpr (by simp)
        simpa [h₁, Ne.symm (Tensor.ne atomPair)] using this
      ext x
      · obtain ⟨π, hπ⟩ := Tensor.one_orbit atomPair x
        have := congr_arg (π ⬝ ·) h₁
        simp only [← map_perm, hπ] at this
        exact this.symm
      · obtain ⟨π, hπ⟩ := Tensor.one_orbit atomPair x
        have := congr_arg (π ⬝ ·) h₂
        simp only [← map_perm, hπ] at this
        exact this
    · simp only [h₁, decide_false]
      have h₂ : Tensor.snd atomPair = Tensor.fst (f atomPair) := by
        have := (Finset.ext_iff.mp hf (f atomPair).fst).mp (by simp)
        simp only [Finset.mem_insert, h₁, Finset.mem_singleton, false_or] at this
        exact this.symm
      have h₃ : Tensor.fst atomPair = Tensor.snd (f atomPair) := by
        have := (Finset.ext_iff.mp hf atomPair.fst).mpr (by simp)
        simpa [Ne.symm h₁] using this
      ext x
      · obtain ⟨π, hπ⟩ := Tensor.one_orbit atomPair x
        have := congr_arg (π ⬝ ·) h₂
        simp only [← map_perm, hπ] at this
        exact this
      · obtain ⟨π, hπ⟩ := Tensor.one_orbit atomPair x
        have := congr_arg (π ⬝ ·) h₃
        simp only [← map_perm, hπ] at this
        exact this
  right_inv := by
    intro b
    cases b with
    | false =>
      simp only [LinearEquiv.toLinearMap_apply, Tensor.symm_snd, decide_eq_false_iff_not]
      exact Ne.symm (Tensor.ne atomPair)
    | true => simp

end Examples
