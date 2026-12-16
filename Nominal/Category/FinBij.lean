module

public import Mathlib.CategoryTheory.Groupoid
public import Nominal.Basic.Support
import Aesop.Frontend.Attribute
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-- We want to consider bijections {lit}`s ≃ t`.
But statements of this kind are not very constructive, so we instead permutations
that map {lit}`s` to {lit}`t` bijectively, but forget precisely which permutation we used. -/
structure FinpermBij' (s t : Finset 𝔸) where
  π : Finperm 𝔸
  hπ : π ⬝ s = t

instance FinpermBij'.setoid (s t : Finset 𝔸) : Setoid (FinpermBij' s t) where
  r f g := ∀ a ∈ s, f.π a = g.π a
  iseqv := by constructor <;> aesop

def FinpermBij (s t : Finset 𝔸) :=
  Quotient (FinpermBij'.setoid s t)

def FinpermBij.mk {s t : Finset 𝔸} (e : FinpermBij' s t) : FinpermBij s t :=
  Quotient.mk _ e

def FinpermBij.apply {s t : Finset 𝔸} (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ s) : 𝔸 :=
  Quotient.lift (s := FinpermBij'.setoid s t) (λ e ↦ e.π a) (λ _ _ h ↦ h a ha) e

@[simp]
theorem FinpermBij.apply_mk {s t : Finset 𝔸} (e : FinpermBij' s t) (a : 𝔸) (ha : a ∈ s) :
    FinpermBij.apply (FinpermBij.mk e) a ha = e.π ⬝ a := by
  rfl

theorem FinpermBij.apply_mem {s t : Finset 𝔸} (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ s) :
    e.apply a ha ∈ t := by
  induction e using Quotient.inductionOn with
  | h e =>
  simp only [apply, Quotient.lift_mk, ← Finset.ext_iff.mp e.hπ,
    Finset.mem_perm, Finperm.perm_name_eq, Finperm.inv_apply_self]
  exact ha

@[ext, aesop apply safe]
theorem FinpermBij.ext {s t : Finset 𝔸} {e f : FinpermBij s t}
    (h : ∀ a, ∀ (ha : a ∈ s), e.apply a ha = f.apply a ha) : e = f := by
  induction e using Quotient.inductionOn with | h e =>
  induction f using Quotient.inductionOn with | h f =>
  exact Quotient.sound h

theorem FinpermBij.empty {s : Finset 𝔸} (e : FinpermBij ∅ s) : s = ∅ := by
  induction e using Quotient.inductionOn with | h e =>
  rw [← e.hπ]
  ext
  simp

theorem FinpermBij.eq_of_empty {s : Finset 𝔸} (e f : FinpermBij ∅ s) : e = f := by
  induction e using Quotient.inductionOn with | h e =>
  induction f using Quotient.inductionOn with | h f =>
  ext a ha
  cases ha

def FinpermBij.toEquiv {s t : Finset 𝔸} : FinpermBij s t → s ≃ t :=
  Quotient.lift
    (λ π ↦ {
      toFun x := ⟨π.π x, by simp [← π.hπ]⟩
      invFun x := ⟨π.π⁻¹ x, by simpa [← π.hπ] using x.prop⟩
      left_inv _ := by simp
      right_inv _ := by simp
    })
    (by rintro ⟨π₁, hπ⟩ ⟨π₂, rfl⟩ h; ext ⟨x, hx⟩; aesop)

protected def FinpermBij.refl (s : Finset 𝔸) : FinpermBij s s :=
  Quotient.mk _ ⟨1, by aesop⟩

@[simp]
theorem FinpermBij.refl_apply {s : Finset 𝔸} (a : 𝔸) (ha : a ∈ s) :
    (FinpermBij.refl s).apply a ha = a := by
  rfl

protected def FinpermBij.symm {s t : Finset 𝔸} (e : FinpermBij s t) :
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
        rwa [Finset.mem_perm, Finperm.perm_name_eq] at ha)
    e

@[simp]
theorem FinpermBij.symm_apply_apply {s t : Finset 𝔸}
    (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ s) :
    e.symm.apply (e.apply a ha) (e.apply_mem a ha) = a := by
  induction e using Quotient.inductionOn with | h e =>
  apply Finperm.inv_apply_self

@[simp]
theorem FinpermBij.apply_symm_apply {s t : Finset 𝔸}
    (e : FinpermBij s t) (a : 𝔸) (ha : a ∈ t) :
    e.apply (e.symm.apply a ha) (e.symm.apply_mem a ha) = a := by
  induction e using Quotient.inductionOn with | h e =>
  apply Finperm.apply_inv_self

protected def FinpermBij.trans {s t u : Finset 𝔸}
    (e : FinpermBij s t) (f : FinpermBij t u) : FinpermBij s u :=
  Quotient.lift₂ (λ e f ↦ Quotient.mk _ ⟨f.π * e.π,
      by ext; simp [← Finset.ext_iff.mp f.hπ, ← Finset.ext_iff.mp e.hπ]⟩)
    (by
      intro e₁ f₁ e₂ f₂ he hf
      apply Quotient.sound
      intro a ha
      rw [Finperm.coe_mul, Function.comp_apply, Finperm.coe_mul, Function.comp_apply,
        he a ha, hf]
      rwa [← Finset.ext_iff.mp e₂.hπ, Finset.mem_perm, Finperm.perm_name_eq,
        Finperm.inv_apply_self])
    e f

@[simp]
theorem FinpermBij.trans_apply {s t u : Finset 𝔸}
    (e : FinpermBij s t) (f : FinpermBij t u) (a : 𝔸) (ha : a ∈ s) :
    (e.trans f).apply a ha = f.apply (e.apply a ha) (e.apply_mem a ha) := by
  induction e using Quotient.inductionOn with | h e =>
  induction f using Quotient.inductionOn with | h f =>
  apply Finperm.mul_apply

def FinpermBij.map [Infinite 𝔸] {s t : Finset 𝔸} {α : Type*} [Nominal 𝔸 α]
    (x : α) (hx : supp (𝔸 := 𝔸) x ⊆ s) :
    FinpermBij s t → α :=
  Quotient.lift (λ e ↦ e.π ⬝ x)
    (by
      intro e f h
      apply (supp_supports x).perm_eq_perm
      intro a ha
      exact h a (hx ha))

@[simp]
theorem FinpermBij.map_mk [Infinite 𝔸] {s t : Finset 𝔸} {α : Type*} [Nominal 𝔸 α]
    (x : α) (hx : supp (𝔸 := 𝔸) x ⊆ s) (e : FinpermBij' s t) :
    (FinpermBij.mk e).map x hx = e.π ⬝ x :=
  rfl

theorem FinpermBij.supp_map [Infinite 𝔸] {s t : Finset 𝔸} {α : Type*} [Nominal 𝔸 α]
    (x : α) (hx : supp (𝔸 := 𝔸) x = s) (e : FinpermBij s t) :
    supp (e.map x (subset_of_eq hx)) = t := by
  induction e using Quotient.inductionOn with | h e =>
  change supp (e.π ⬝ x) = t
  rw [map_perm, hx]
  exact e.hπ

@[ext]
structure FinBij (𝔸 : Type*) where
  toBij ::
  ofBij : Finset 𝔸

instance : Groupoid (FinBij 𝔸) where
  Hom s t := FinpermBij s.ofBij t.ofBij
  id s := .refl s.ofBij
  comp e f := e.trans f
  inv e := e.symm
