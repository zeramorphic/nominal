module

public import Nominal.Constructors.Option
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# List types
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

instance {α : Type*} [MulPerm 𝔸 α] : MulPerm 𝔸 (List α) where
  perm π l := l.map (π ⬝ ·)
  one_perm l := by simp
  mul_perm π₁ π₂ l := by simp

theorem List.perm_def {α : Type*} [MulPerm 𝔸 α] (xs : List α) (π : Finperm 𝔸) :
    π ⬝ xs = xs.map (π ⬝ ·) :=
  rfl

@[simp]
theorem List.perm_nil' {α : Type*} [MulPerm 𝔸 α] (π : Finperm 𝔸) :
    π ⬝ ([] : List α) = [] :=
  rfl

@[simp]
theorem List.cons_nil' {α : Type*} [MulPerm 𝔸 α] (x : α) (xs : List α) (π : Finperm 𝔸) :
    π ⬝ (x :: xs) = π ⬝ x :: π ⬝ xs :=
  rfl

@[simp]
theorem List.mem_perm_iff {α : Type*} [MulPerm 𝔸 α] (x : α) (xs : List α) (π : Finperm 𝔸) :
    x ∈ π ⬝ xs ↔ π⁻¹ ⬝ x ∈ xs := by
  induction xs <;> aesop

@[simp]
theorem List.getElem?_perm {α : Type*} [MulPerm 𝔸 α] (l : List α) (i : ℕ) (π : Finperm 𝔸) :
    (π ⬝ l)[i]? = π ⬝ l[i]? := by
  change (l.map _)[i]? = _
  rw [getElem?_map]
  rfl

@[simps]
def List.support {α : Type*} [MulPerm 𝔸 α] (l : List α) (hl : ∀ x ∈ l, Support 𝔸 x) :
    Support 𝔸 l where
  supp := (l.attach.map (λ x ↦ (hl x.val x.property).supp)).toFinset.biUnion id
  supports π hπ := by
    ext i x
    simp only [Finset.mem_biUnion, mem_toFinset, mem_map, mem_attach, true_and, Subtype.exists,
      id_eq, ↓existsAndEq, Support.mem_supp, forall_exists_index] at hπ
    simp only [getElem?_perm]
    rw [perm_eq_iff_eq_inv_perm, Option.perm_some]
    constructor
    · intro h
      have := (hl (π⁻¹ ⬝ x) (mem_of_getElem? h)).supports π
        (λ a ha ↦ hπ a (π⁻¹ ⬝ x) (mem_of_getElem? h) ha)
      rw [perm_inv_perm] at this
      rwa [this]
    · intro h
      have := (hl x (mem_of_getElem? h)).supports π
        (λ a ha ↦ hπ a x (mem_of_getElem? h) ha)
      rwa [← this, inv_perm_perm]

@[simps!]
def List.finsupp {α : Type*} [MulPerm 𝔸 α] (l : List α) (hl : ∀ x ∈ l, Finsupp 𝔸 x) :
    Finsupp 𝔸 l where
  isBot t a ha := by
    simp only [support_supp, Finset.mem_biUnion, mem_toFinset, mem_map, mem_attach, true_and,
      Subtype.exists, id_eq, ↓existsAndEq, Support.mem_supp] at ha
    obtain ⟨x, hx, ha⟩ := ha
    refine (hl x hx).isBot ⟨t.supp, ?_⟩ ha
    intro π hπ
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    have hi' := hi
    rwa [← t.supports π hπ, getElem?_perm, perm_eq_iff_eq_inv_perm, hi,
      Option.perm_some, Option.some_inj, ← perm_eq_iff_eq_inv_perm] at hi'
  __ := List.support l (λ x hx ↦ (hl x hx).toSupport)

instance {α : Type*} [inst : Nominal 𝔸 α] [Infinite 𝔸] : Nominal 𝔸 (List α) where
  finsupp l := List.finsupp l (λ x _ ↦ inst.finsupp x)

protected theorem List.supp_eq {α : Type*} [Infinite 𝔸] [Nominal 𝔸 α] (l : List α) :
    supp (𝔸 := 𝔸) l = (l.map (λ x ↦ supp x)).toFinset.biUnion id := by
  change Finset.biUnion _ _ = _
  simp only [map_subtype, unattach_attach]
  rfl

@[simp]
protected theorem List.supp_name_eq [Infinite 𝔸] (l : List 𝔸) :
    supp (𝔸 := 𝔸) l = l.toFinset := by
  ext s : 1
  simp [List.supp_eq]

theorem List.perm_pairwise' {α : Type*} [MulPerm 𝔸 α] (l : List α) (π : Finperm 𝔸)
    (p : α → α → Prop) :
    (π ⬝ l).Pairwise p → l.Pairwise (λ x y ↦ p (π ⬝ x) (π ⬝ y)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro h
    simp only [cons_nil', pairwise_cons] at h ⊢
    constructor
    · intro a ha
      exact h.1 (π ⬝ a) (by simpa)
    · exact ih h.2

@[simp]
theorem List.perm_pairwise {α : Type*} [MulPerm 𝔸 α] (l : List α) (π : Finperm 𝔸)
    (p : α → α → Prop) :
    (π ⬝ l).Pairwise p ↔ l.Pairwise (λ x y ↦ p (π ⬝ x) (π ⬝ y)) := by
  constructor
  · apply perm_pairwise'
  · intro h
    have := perm_pairwise' (π ⬝ l) π⁻¹ (λ x y ↦ p (π ⬝ x) (π ⬝ y))
    aesop

@[simp]
theorem List.perm_nodup_iff {α : Type*} [MulPerm 𝔸 α] (l : List α) (π : Finperm 𝔸) :
    (π ⬝ l).Nodup ↔ l.Nodup := by
  simp only [Nodup, ne_eq, perm_pairwise, perm_left_cancel_iff]

@[simp]
theorem List.perm_toFinset {α : Type*} [MulPerm 𝔸 α] (l : List α)
    [DecidableEq α] (π : Finperm 𝔸) :
    (π ⬝ l).toFinset = π ⬝ l.toFinset := by
  ext
  simp

def List.toFinsetₗ [Infinite 𝔸] {α : Type*} [DecidableEq α] [Nominal 𝔸 α] :
    List α →ₗ[𝔸] Finset α :=
  LinearMap.mkOfSuppEq ⟨toFinset, λ _ _ ↦ perm_toFinset _ _⟩
    (by intro xs; rw [List.supp_eq, Finset.supp_eq]; ext; simp)

theorem List.perm_eq_iff {α : Type*} [MulPerm 𝔸 α] (l : List α) (π : Finperm 𝔸) :
    π ⬝ l = l ↔ ∀ x ∈ l, π ⬝ x = x := by
  induction l <;> aesop

@[simp]
theorem List.perm_length {α : Type*} [MulPerm 𝔸 α] (l : List α) (π : Finperm 𝔸) :
    (π ⬝ l).length = l.length := by
  induction l <;> aesop
