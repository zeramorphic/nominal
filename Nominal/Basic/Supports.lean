module

public import Nominal.Basic.HasPerm
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.TypeStar

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Type*}

/-!
# Supports

In this file, we define what it means for a finite set of atoms {lit}`s : Finset 𝔸` to
_support_ {lit}`x : α`.
-/

public section

open Finperm

/-- A finite set of names {lean}`s` *supports* {lean}`x` if {lit}`π ⬝ x = x` whenever
{lit}`π a = a` for all {lit}`a ∈ s`. -/
@[expose]
def Supports {α : Sort*} [HasPerm 𝔸 α] (s : Finset 𝔸) (x : α) : Prop :=
  ∀ π : Finperm 𝔸, (∀ a ∈ s, π a = a) → π ⬝ x = x

/-- If two permutations agree on a support for {lean}`x`, they agree at {lean}`x`. -/
theorem Supports.perm_eq_perm {α : Sort*} [MulPerm 𝔸 α] {s : Finset 𝔸} {x : α}
    (h : Supports s x) (π₁ π₂ : Finperm 𝔸) (hs : ∀ a ∈ s, π₁ a = π₂ a) :
    π₁ ⬝ x = π₂ ⬝ x := by
  have := h (π₂⁻¹ * π₁) ?_
  · rwa [mul_perm, inv_perm_eq_iff] at this
  · intro a ha
    rw [Finperm.mul_apply, inv_apply_eq_iff_eq]
    exact hs a ha

omit [DecidableEq 𝔸] in
theorem Supports.mono {α : Sort*} [HasPerm 𝔸 α] {s t : Finset 𝔸} {x : α}
    (h : Supports s x) (h' : s ⊆ t) : Supports t x :=
  λ π hπ ↦ h π (λ a ha ↦ hπ a (h' ha))

protected theorem Finperm.supports_iff' (𝔸 : Type*) [DecidableEq 𝔸] {α : Sort*} [MulPerm 𝔸 α]
    (s : Finset 𝔸) (x : α) :
    Supports s x ↔ ∀ a b, a ∉ s → b ∉ s → swap a b ⬝ x = x := by
  constructor
  · intro hs a b ha hb
    apply hs (swap a b)
    intro c hc
    apply swap_apply_of_ne_of_ne <;>
    · rintro rfl
      contradiction
  · intro h π hπ
    induction π using swap_induction_right
    case one => rw [one_perm]
    case swap π a b ha hab ih =>
      rw [mem_support_iff, not_ne_iff] at ha
      rw [mul_perm]
      by_cases ha' : a ∈ s
      · have := hπ a ha'
        simp only [coe_mul, Function.comp_apply, swap_apply_left] at this
        have := ha.trans this.symm
        rw [EmbeddingLike.apply_eq_iff_eq] at this
        contradiction
      by_cases hb' : b ∈ s
      · have := hπ b hb'
        simp only [coe_mul, Function.comp_apply, swap_apply_right] at this
        have := ha.symm.trans this
        contradiction
      rw [h a b ha' hb']
      apply ih
      intro c hc
      have := hπ c hc
      rwa [mul_apply, swap_apply_of_ne_of_ne] at this <;>
      · rintro rfl; contradiction

/-- A useful lemma for establishing supports: {lean}`s` supports {lean}`x` if and only if
transpositions of atoms not in {lean}`s` fix {lean}`x`. -/
protected theorem Finperm.supports_iff (𝔸 : Type*) [DecidableEq 𝔸] {α : Sort*} [MulPerm 𝔸 α]
    (s : Finset 𝔸) (x : α) :
    Supports s x ↔ ∀ a b, a ∉ s → b ∉ s → a ≠ b → swap a b ⬝ x = x := by
  rw [Finperm.supports_iff']
  constructor
  · tauto
  · intro h a b ha hb
    by_cases hab : a = b
    · cases hab
      rw [swap_self, one_perm]
    · exact h a b ha hb hab

/-- Intersections of supports are supports. This is a useful lemma that will allow us to prove
that every finitely supported object has a minimum support. -/
theorem Supports.inter [Infinite 𝔸] {α : Sort*} [MulPerm 𝔸 α]
    {s t : Finset 𝔸} {x : α}
    (hs : Supports s x) (ht : Supports t x) :
    Supports (s ∩ t) x := by
  rw [Finperm.supports_iff'] at hs ht
  rw [Finperm.supports_iff]
  intro a b ha hb hab
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (s ∪ t ∪ {a, b})
  simp at hc
  rw [swap_triple a b c hab (by tauto), mul_perm, mul_perm]
  rw [Finset.mem_inter, not_and] at ha hb
  have : swap a c ⬝ x = x := by
    by_cases ha' : a ∈ s
    · exact ht a c (ha ha') (by tauto)
    · exact hs a c ha' (by tauto)
  have : swap b c ⬝ x = x := by
    by_cases hb' : b ∈ s
    · exact ht b c (hb hb') (by tauto)
    · exact hs b c hb' (by tauto)
  aesop
