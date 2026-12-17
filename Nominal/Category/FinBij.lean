module

public import Mathlib.CategoryTheory.Groupoid
public import Nominal.Basic.Homogeneity
public import Nominal.Basic.Support
import Aesop.Frontend.Attribute
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

variable {𝔸 : Type*} [DecidableEq 𝔸]

/-!
# Bijections of finite sets

We want to develop the theory of bijections {lit}`s ≃ t`.
If {lit}`e : s ≃ t`, there is an induced map that converts {lit}`s`-supported elements of a nominal
set into {lit}`t`-supported elements. However, this isn't very constructive, as we have to pick a
permutation {lit}`π` that restricts to {lit}`e` on {lit}`s`. Instead, this file introduces a notion
of equivalence on finite sets in terms of permutations themselves.

Concretely, we define {lit}`FinpermBij s t` to be the type of permutations {lit}`π` such that
{lit}`π ⬝ s = t`, but quotiented in such a way that if {lit}`π₁` and {lit}`π₂` have the same
pointwise action on {lit}`s`, the corresponding elements of {lit}`FinpermBij` are equal.

This means that {lit}`FinpermBij s t ≃ (s ≃ t)`, as we show in `FinpermBij.equiv`.
-/

@[expose] public section

open CategoryTheory

/-- A finite permutation that maps {lean}`s` to {lean}`t`. -/
structure FinpermBij' (s t : Finset 𝔸) where
  /-- A finite permutation mapping {lean}`s` to {lean}`t`. -/
  π : Finperm 𝔸
  hπ : π ⬝ s = t

instance FinpermBij'.setoid (s t : Finset 𝔸) : Setoid (FinpermBij' s t) where
  r f g := ∀ a ∈ s, f.π a = g.π a
  iseqv := by constructor <;> aesop

/-- An equivalence {lean}`s ≃ t` -/
def FinpermBij (s t : Finset 𝔸) :=
  Quotient (FinpermBij'.setoid s t)

/-- The introduction principle for {name}`FinpermBij`. -/
def FinpermBij.mk {s t : Finset 𝔸} (e : FinpermBij' s t) : FinpermBij s t :=
  Quotient.mk _ e

/-- Any {lean}`FinpermBij s t` gives rise to an equivalence {lean}`s ≃ t`.
This function is the forward direction. -/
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

/-- Any {lean}`FinpermBij s t` gives rise to an equivalence {lean}`s ≃ t`.
Classically, {name}`toEquiv` is a bijection; see {lit}`toEquiv_bijective`. -/
def FinpermBij.toEquiv {s t : Finset 𝔸} : FinpermBij s t → s ≃ t :=
  Quotient.lift
    (λ π ↦ {
      toFun x := ⟨π.π x, by simp [← π.hπ]⟩
      invFun x := ⟨π.π⁻¹ x, by simpa [← π.hπ] using x.prop⟩
      left_inv _ := by simp
      right_inv _ := by simp
    })
    (by rintro ⟨π₁, hπ⟩ ⟨π₂, rfl⟩ h; ext ⟨x, hx⟩; aesop)

/-- The identity bijection. -/
protected def FinpermBij.refl (s : Finset 𝔸) : FinpermBij s s :=
  Quotient.mk _ ⟨1, by aesop⟩

@[simp]
theorem FinpermBij.refl_apply {s : Finset 𝔸} (a : 𝔸) (ha : a ∈ s) :
    (FinpermBij.refl s).apply a ha = a := by
  rfl

/-- The symmetry of a bijection. -/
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

/-- The composite of bijections. -/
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

/-- Any {lean}`FinpermBij s t` gives rise to a mapping $`X|_s → X_|t` for $`X` a nominal set. -/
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

/-- Assuming sufficient constructive information about {lean}`𝔸`, we have an equivalence
between {lean}`FinpermBij s t` and {lean}`s ≃ t`. -/
@[simps]
def FinpermBij.toEquivEquiv {𝔸 : Type*} [LinearOrder 𝔸] (s t : Finset 𝔸) :
    FinpermBij s t ≃ (s ≃ t) where
  toFun e := e.toEquiv
  invFun e := FinpermBij.mk ⟨Finperm.ofEquiv e, by
    ext a
    simp only [Finset.mem_perm, Finperm.ofEquiv_inv, Finperm.perm_name_eq]
    by_cases ha : a ∈ t
    · simp [ha, Finperm.ofEquiv_apply_of_mem]
    · simp only [ha, iff_false, ← Finperm.ofEquiv_inv]
      intro ha'
      have h₁ := Finperm.ofEquiv_apply_of_mem e _ ha'
      rw [Finperm.apply_inv_self] at h₁
      have h₂ := (e ⟨(Finperm.ofEquiv e)⁻¹ a, ha'⟩).prop
      rw [← h₁] at h₂
      contradiction
    ⟩
  left_inv e := by
    ext a ha
    simp only [apply_mk, Finperm.perm_name_eq]
    rw [Finperm.ofEquiv_apply_of_mem _ _ ha]
    induction e using Quotient.inductionOn
    rfl
  right_inv e := by
    ext a
    simp only [toEquiv, mk, Quotient.lift_mk, Finperm.ofEquiv_inv, Finperm.Equiv.mk_apply]
    rw [Finperm.ofEquiv_apply_of_mem]

/-- The mapping {lean}`FinpermBij s t → (s ≃ t)` is bijective. To get its inverse, we need to assume
(for instance) that {lean}`𝔸` is linearly ordered; see {name}`FinpermBij.toEquivEquiv` for this. -/
theorem FinpermBij.toEquiv_bijective {𝔸 : Type*} [instDecEq : DecidableEq 𝔸]
    (s t : Finset 𝔸) :
    Function.Bijective (FinpermBij.toEquiv (s := s) (t := t)) := by
  have instLinearOrder := (nonempty_linearOrder 𝔸).some
  have : instDecEq = instLinearOrder.toDecidableEq := by
    ext a b
    apply Subsingleton.elim
  cases this
  exact (FinpermBij.toEquivEquiv s t).bijective

/-- The category of finite sets and bijections.
The morphisms in this category carry more data than simple bijections:
see {name}`FinpermBij` for more. -/
@[ext]
structure FinBij (𝔸 : Type*) where
  /-- Convert an object in the category of finite sets and bijections back to a finite set. -/
  toBij ::
  /-- Convert a {lean}`Finset 𝔸` to an object in the category of finite sets and bijections. -/
  ofBij : Finset 𝔸

instance : Groupoid (FinBij 𝔸) where
  Hom s t := FinpermBij s.ofBij t.ofBij
  id s := .refl s.ofBij
  comp e f := e.trans f
  inv e := e.symm
