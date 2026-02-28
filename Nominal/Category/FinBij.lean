import Mathlib.CategoryTheory.Groupoid
import Nominal.Basic.Finperm

open CategoryTheory

variable {𝔸 : Type*}

/-- We want to consider bijections `s ≃ t`.
But statements of this kind are not very constructive, so we instead permutations
that map `s` to `t` bijectively, but forget precisely which permutation we used. -/
structure FinpermBij' (s t : Finset 𝔸) where
  π : Finperm 𝔸
  hπ : s.map ⟨π, EmbeddingLike.injective' π⟩ = t

instance FinpermBij'.setoid (s t : Finset 𝔸) : Setoid (FinpermBij' s t) where
  r f g := ∀ a ∈ s, f.π a = g.π a
  iseqv := by constructor <;> aesop

def FinpermBij (s t : Finset 𝔸) :=
  Quotient (FinpermBij'.setoid s t)

def FinpermBij.apply {s t : Finset 𝔸} (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ s) : 𝔸 :=
  Quotient.lift (s := FinpermBij'.setoid s t) (λ e ↦ e.π a) (λ _ _ h ↦ h a ha) e

theorem FinpermBij.apply_mem {s t : Finset 𝔸} (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ s) :
    e.apply a ha ∈ t := by
  induction e using Quotient.inductionOn with
  | h e =>
  rw [apply, Quotient.lift_mk, ← Finset.ext_iff.mp e.hπ, Finset.mem_map_mk]
  exact ha

@[ext, aesop apply safe]
theorem FinpermBij.ext {s t : Finset 𝔸} {e f : FinpermBij s t}
    (h : ∀ a, ∀ (ha : a ∈ s), e.apply a ha = f.apply a ha) : e = f := by
  induction e using Quotient.inductionOn with | h e =>
  induction f using Quotient.inductionOn with | h f =>
  exact Quotient.sound h

protected def FinpermBij.refl (s : Finset 𝔸) : FinpermBij s s :=
  Quotient.mk _ ⟨.refl 𝔸, by aesop⟩

@[simp]
theorem FinpermBij.refl_apply {s : Finset 𝔸} (a : 𝔸) (ha : a ∈ s) :
    (FinpermBij.refl s).apply a ha = a :=
  rfl

protected def FinpermBij.symm [DecidableEq 𝔸] {s t : Finset 𝔸} (e : FinpermBij s t) :
    FinpermBij t s :=
  Quotient.lift
    (λ e ↦ Quotient.mk _ ⟨e.π⁻¹, by ext; simp [← Finset.ext_iff.mp e.hπ]⟩)
    (by
      intro e₁ e₂ h
      apply Quotient.sound
      intro a ha
      have := h (e₁.π⁻¹ a) ?_
      · rw [Finperm.apply_inv_self] at this
        conv_rhs => rw [this]
        rw [Finperm.inv_apply_self]
      · rw [← e₁.hπ] at ha
        rw [Finset.mem_map, Function.Embedding.coeFn_mk] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        rwa [Finperm.inv_apply_self])
    e

@[simp]
theorem FinpermBij.symm_apply_apply [DecidableEq 𝔸] {s t : Finset 𝔸}
    (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ s) :
    e.symm.apply (e.apply a ha) (e.apply_mem a ha) = a := by
  induction e using Quotient.inductionOn with | h e =>
  apply Finperm.inv_apply_self

@[simp]
theorem FinpermBij.apply_symm_apply [DecidableEq 𝔸] {s t : Finset 𝔸}
    (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ t) :
    e.apply (e.symm.apply a ha) (e.symm.apply_mem a ha) = a := by
  induction e using Quotient.inductionOn with | h e =>
  apply Finperm.apply_inv_self

protected def FinpermBij.trans [DecidableEq 𝔸] {s t u : Finset 𝔸}
    (e : FinpermBij s t) (f : FinpermBij t u) : FinpermBij s u :=
  Quotient.lift₂ (λ e f ↦ Quotient.mk _ ⟨f.π * e.π,
      by ext; simp [← Finset.ext_iff.mp f.hπ, ← Finset.ext_iff.mp e.hπ]⟩)
    (by
      intro e₁ f₁ e₂ f₂ he hf
      apply Quotient.sound
      intro a ha
      rw [Finperm.coe_mul, Function.comp_apply, Finperm.coe_mul, Function.comp_apply,
        he a ha, hf]
      rwa [← Finset.ext_iff.mp e₂.hπ, Finset.mem_map_mk])
    e f

@[simp]
theorem FinpermBij.trans_apply [DecidableEq 𝔸] {s t u : Finset 𝔸}
    (e : FinpermBij s t) (f : FinpermBij t u) (a : 𝔸) (ha : a ∈ s) :
    (e.trans f).apply a ha = f.apply (e.apply a ha) (e.apply_mem a ha) := by
  induction e using Quotient.inductionOn with | h e =>
  induction f using Quotient.inductionOn with | h f =>
  apply Finperm.mul_apply

structure FinBij (𝔸 : Type*) where
  toBij ::
  ofBij : Finset 𝔸

instance [DecidableEq 𝔸] : Groupoid (FinBij 𝔸) where
  Hom s t := FinpermBij s.ofBij t.ofBij
  id s := .refl s.ofBij
  comp e f := e.trans f
  inv e := e.symm
