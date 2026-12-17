module

public import Mathlib.Data.Finset.Sort
public import Nominal.Basic.Nominal
import Aesop.BuiltinRules
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.TypeStar

public section

variable {𝔸 : Type*} [LinearOrder 𝔸]

/-!
# Homogeneity

In this file, we prove various forms of the _homogeneity lemma_. Broadly speaking, this
lemma allows us to extend a given finite description of a permutation into a full
{lean}`Finperm 𝔸`. For example, we can produce a finite permutation extending a given bijection
{lit}`s ≃ t` of finite sets of atoms, and we can produce a finite permutation that maps
a given finite set {lit}`s` outside another given set {lit}`t`.

For good computational behaviour, we assume at various points that {lean}`𝔸` is linearly ordered
or is constructively infinite.
-/

/-- Like {lean}`Finset.equivFin` but computable, making use of a designated
linear order on {lean}`𝔸`. -/
def Finset.computeEquivFin (s : Finset 𝔸) :
    (s : Finset 𝔸) ≃ Fin s.card where
  toFun x := {
    val := s.sort.idxOf x.val,
    isLt := (List.idxOf_lt_length_of_mem (by simp)).trans_eq (by simp)
  }
  invFun n := {
    val := s.sort.get (n.cast (by simp)),
    property := by
      rw [← mem_sort (· ≤ ·)]
      simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_mem]
  }
  left_inv := by rintro ⟨x, h⟩; simp
  right_inv := by rintro ⟨x, h⟩; simp

omit [LinearOrder 𝔸] in
theorem Finset.sdiff_card_eq_sdiff_card [DecidableEq 𝔸] {s t : Finset 𝔸} (e : s ≃ t) :
    (t \ s).card = (s \ t).card := by
  rw [Finset.card_sdiff_eq_card_sdiff_iff]
  exact Finset.card_eq_of_equiv e.symm

/-- If {lean}`s` and {lean}`t` are equivalent finite sets, there is an equivalence between
{lean}`t \ s` and {lean}`s \ t`. -/
def Finperm.diffEquiv {s t : Finset 𝔸} (e : s ≃ t) :
    (t \ s : Finset 𝔸) ≃ (s \ t : Finset 𝔸) :=
  (t \ s).computeEquivFin.trans
    ((finCongr (Finset.sdiff_card_eq_sdiff_card e)).trans (s \ t).computeEquivFin.symm)

theorem Finperm.diffEquiv_symm {s t : Finset 𝔸} (e : s ≃ t)
    (a : (t \ s : Finset 𝔸)) :
    diffEquiv e.symm (diffEquiv e a) = a := by
  unfold diffEquiv
  simp

/-- The forward direction of the permutation to be produced by the homogeneity lemma. -/
def Finperm.ofEquivMap {s t : Finset 𝔸} (e : s ≃ t) (a : 𝔸) : 𝔸 :=
  if hs : a ∈ s then
    e ⟨a, hs⟩
  else if ht : a ∈ t then
    diffEquiv e ⟨a, by grind⟩
  else
    a

theorem Finperm.ofEquivMap_symm {s t : Finset 𝔸} (e : s ≃ t) (a : 𝔸) :
    ofEquivMap e.symm (ofEquivMap e a) = a := by
  unfold ofEquivMap
  by_cases hs : a ∈ s
  · simp [hs]
  by_cases ht : a ∈ t
  · simp only [hs, ht, ↓reduceDIte, Subtype.coe_eta, dite_eq_ite]
    have := (diffEquiv e ⟨a, by grind⟩).prop
    rw [Finset.mem_sdiff] at this
    simp only [this.2, ↓reduceDIte, this.1, ↓reduceIte, diffEquiv_symm]
  · simp only [hs, ht, ↓reduceDIte]

/-- The _homogeneity lemma_: there is a {lean}`Finperm 𝔸` extending any given equivalence
of finite sets {lean}`s ≃ t`, acting as the identity outside {lean}`s ∪ t` -/
def Finperm.ofEquiv {s t : Finset 𝔸} (e : s ≃ t) : Finperm 𝔸 where
  toFun := ofEquivMap e
  invFun := ofEquivMap e.symm
  left_inv := ofEquivMap_symm e
  right_inv := ofEquivMap_symm e.symm
  support := (s ∪ t).filter (λ x ↦ ofEquivMap e x ≠ x)
  mem_support_iff' a := by
    simp only [ne_eq, Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
    unfold ofEquivMap
    split_ifs <;> tauto

theorem Finperm.ofEquiv_apply_of_mem {s t : Finset 𝔸} (e : s ≃ t)
    (a : 𝔸) (ha : a ∈ s) :
    ofEquiv e a = e ⟨a, ha⟩ := by
  rw [ofEquiv, mk_apply, Equiv.coe_fn_mk, ofEquivMap, dite_eq_left ha]

theorem Finperm.ofEquiv_apply_of_not_mem {s t : Finset 𝔸} (e : s ≃ t)
    (a : 𝔸) (has : a ∉ s) (hat : a ∉ t) :
    ofEquiv e a = a := by
  rw [ofEquiv, mk_apply, Equiv.coe_fn_mk, ofEquivMap, dite_eq_right has, dite_eq_right hat]

@[simp]
theorem Finperm.ofEquiv_inv {s t : Finset 𝔸} (e : s ≃ t) :
    (ofEquiv e)⁻¹ = ofEquiv e.symm := by
  ext; rfl

omit [LinearOrder 𝔸] in
theorem Function.Embedding.toEquivRangeFinset_aux {s t : Finset 𝔸} (f : s ↪ t)
    (x : (s.attach.map f).map (subtype (· ∈ t))) :
    ∃! a : s, a ∈ s.attach ∧ (λ y ↦ (f y : 𝔸) = x) a := by
  obtain ⟨x, h⟩ := x
  simp only [Finset.mem_attach, true_and]
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, subtype_apply,
    exists_and_right, exists_eq_right] at h
  obtain ⟨hx, a, ha, h⟩ := h
  refine ⟨⟨a, ha⟩, congr_arg _ h, ?_⟩
  · intro b hb
    rw [Subtype.coe_eq_iff] at hb
    obtain ⟨h', hb⟩ := hb
    exact f.injective (hb.trans h.symm)

/-- A gadget used by one statement of the homogeneity lemma. -/
def Function.Embedding.toEquivRangeFinset {s t : Finset 𝔸} (f : s ↪ t) :
    s ≃ (s.attach.map f).map (subtype _) where
  toFun x := ⟨f x, by simp⟩
  invFun x := s.attach.choose (λ y ↦ (f y : 𝔸) = x) (toEquivRangeFinset_aux f x)
  left_inv := by
    rintro ⟨x, hx⟩
    simp only
    apply f.injective
    ext
    apply s.attach.choose_property (λ y ↦ (f y : 𝔸) = (f ⟨x, hx⟩))
  right_inv := by
    rintro ⟨x, hx⟩
    simp only [Subtype.mk.injEq]
    apply s.attach.choose_property (λ y ↦ (f y : 𝔸) = x)

/-- The _homogeneity lemma_: there is a {lean}`Finperm 𝔸` extending any given embedding
of finite sets {lean}`s ↪ t`, acting as the identity outside {lean}`s ∪ t` -/
def Finperm.ofInj {s t : Finset 𝔸} (f : s ↪ t) : Finperm 𝔸 :=
  Finperm.ofEquiv f.toEquivRangeFinset

theorem Finperm.ofInj_apply_of_mem {s t : Finset 𝔸} (f : s ↪ t)
    (a : 𝔸) (ha : a ∈ s) :
    ofInj f a = f ⟨a, ha⟩ := by
  rw [ofInj, ofEquiv_apply_of_mem]
  rfl

theorem Finperm.ofInj_apply_of_not_mem {s t : Finset 𝔸} (f : s ↪ t)
    (a : 𝔸) (has : a ∉ s) (hat : a ∉ t) :
    ofInj f a = a := by
  rw [ofInj, ofEquiv_apply_of_not_mem _ _ has]
  aesop

/-- An application of the homogeneity lemma, allowing us to combine two finite permutations. -/
def Finperm.combine {π₁ π₂ : Finperm 𝔸} {s₁ s₂ : Finset 𝔸}
    (_h₁ : ∀ a, a ∈ s₁ → a ∈ s₂ → π₁ a = π₂ a)
    (h₂ : ∀ a ∈ s₁, ∀ b ∈ s₂, π₁ a = π₂ b → a = b) :
    Finperm 𝔸 :=
  Finperm.ofInj (s := s₁ ∪ s₂) (t := π₁ ⬝ s₁ ∪ π₂ ⬝ s₂) {
    toFun a := if h : a.val ∈ s₁ then
      ⟨π₁ a, by
        simp only [Finset.mem_union, Finset.mem_perm, perm_name_eq, inv_apply_self]
        exact Or.inl h⟩
    else
      ⟨π₂ a, by
        have := a.prop
        simp only [Finset.mem_union, Finset.mem_perm, perm_name_eq,
          inv_apply_self, h, false_or] at this ⊢
        exact Or.inr this⟩
    inj' := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      dsimp only at h
      rw [Subtype.mk.injEq] at h ⊢
      split_ifs at h with hab hab' hab'
      · aesop
      · simp only [Finset.mem_union, hab', false_or] at hb
        exact h₂ a hab b hb h
      · simp only [Finset.mem_union, hab, false_or] at ha
        exact (h₂ b hab' a ha h.symm).symm
      · aesop
  }

theorem Finperm.combine_apply_of_mem₁ {π₁ π₂ : Finperm 𝔸} {s₁ s₂ : Finset 𝔸}
    {h₁ : ∀ a, a ∈ s₁ → a ∈ s₂ → π₁ a = π₂ a}
    {h₂ : ∀ a ∈ s₁, ∀ b ∈ s₂, π₁ a = π₂ b → a = b}
    (a : 𝔸) (ha : a ∈ s₁) : combine h₁ h₂ a = π₁ a := by
  simp only [combine, Finset.mem_union, ha, true_or, ofInj_apply_of_mem]
  conv_lhs => rhs; exact Embedding.mk_apply _ _ _
  simp [ha]

theorem Finperm.combine_apply_of_mem₂ {π₁ π₂ : Finperm 𝔸} {s₁ s₂ : Finset 𝔸}
    {h₁ : ∀ a, a ∈ s₁ → a ∈ s₂ → π₁ a = π₂ a}
    {h₂ : ∀ a ∈ s₁, ∀ b ∈ s₂, π₁ a = π₂ b → a = b}
    (a : 𝔸) (ha : a ∈ s₂) : combine h₁ h₂ a = π₂ a := by
  rw [combine, ofInj_apply_of_mem _ _ (Finset.mem_union_right _ ha)]
  conv_lhs => rhs; exact Embedding.mk_apply _ _ _
  split_ifs with ha'
  · exact h₁ a ha' ha
  · rfl

theorem Finperm.combine_apply_of_notMem {π₁ π₂ : Finperm 𝔸} {s₁ s₂ : Finset 𝔸}
    {h₁ : ∀ a, a ∈ s₁ → a ∈ s₂ → π₁ a = π₂ a}
    {h₂ : ∀ a ∈ s₁, ∀ b ∈ s₂, π₁ a = π₂ b → a = b}
    (a : 𝔸) (ha₁ : a ∉ s₁ ∪ s₂ ∪ π₁ ⬝ s₁ ∪ π₂ ⬝ s₂) : combine h₁ h₂ a = a := by
  rw [combine, ofInj_apply_of_not_mem] <;> aesop

/-!
## Noncomputable results
-/

theorem nonempty_linearOrder (𝔸 : Type*) : Nonempty (LinearOrder 𝔸) := by
  have : Std.Antisymm (α := 𝔸) (· = ·) := ⟨λ _ _ h _ ↦ h⟩
  have : IsPartialOrder 𝔸 (· = ·) := ⟨⟩
  obtain ⟨s, hs, -⟩ := extend_partialOrder (α := 𝔸) (· = ·)
  constructor
  exact {
    le := s
    le_refl := hs.refl
    le_trans := hs.trans
    le_antisymm := hs.antisymm
    le_total := hs.total
    toDecidableLE := Classical.decRel s
  }

omit [LinearOrder 𝔸] in
theorem Finperm.exists_of_equiv {s t : Finset 𝔸} (e : s ≃ t) :
    ∃ π : Finperm 𝔸,
    (∀ (a : 𝔸) (ha : a ∈ s), π a = e ⟨a, ha⟩) ∧
    (∀ a, a ∉ s → a ∉ t → π a = a) := by
  have := (nonempty_linearOrder 𝔸).some
  exact ⟨ofEquiv e, ofEquiv_apply_of_mem e, ofEquiv_apply_of_not_mem e⟩

omit [LinearOrder 𝔸] in
theorem Finperm.exists_of_inj {s t : Finset 𝔸} (f : s ↪ t) :
    ∃ π : Finperm 𝔸,
    (∀ (a : 𝔸) (ha : a ∈ s), π a = f ⟨a, ha⟩) ∧
    (∀ a, a ∉ s → a ∉ t → π a = a) := by
  have := (nonempty_linearOrder 𝔸).some
  exact ⟨ofInj f, ofInj_apply_of_mem f, ofInj_apply_of_not_mem f⟩

-- `omit [LinearOrder 𝔸]` doesn't actually work here because `LinearOrder` provides
-- a `DecidableEq` instance used by `∪`!
theorem Finperm.exists_combine {𝔸 : Type*} [DecidableEq 𝔸]
    (π₁ π₂ : Finperm 𝔸) (s₁ s₂ : Finset 𝔸)
    (h₁ : ∀ a, a ∈ s₁ → a ∈ s₂ → π₁ a = π₂ a)
    (h₂ : ∀ a ∈ s₁, ∀ b ∈ s₂, π₁ a = π₂ b → a = b) :
    ∃ π : Finperm 𝔸,
    (∀ a ∈ s₁, π a = π₁ a) ∧
    (∀ a ∈ s₂, π a = π₂ a) ∧
    (∀ a ∉ s₁ ∪ s₂ ∪ π₁ ⬝ s₁ ∪ π₂ ⬝ s₂, π a = a) := by
  have := (nonempty_linearOrder 𝔸).some
  refine ⟨combine h₁ h₂, combine_apply_of_mem₁, combine_apply_of_mem₂, ?_⟩
  convert combine_apply_of_notMem (h₁ := h₁) (h₂ := h₂)
  simp

omit [LinearOrder 𝔸] in
theorem Finperm.exists_swaps [DecidableEq 𝔸] {a b c d : 𝔸} (h : a ≠ b) (h' : c ≠ d) :
    ∃ π : Finperm 𝔸,
    π a = c ∧ π b = d ∧ ∀ e ∉ ({a, b, c, d} : Finset 𝔸), π e = e := by
  obtain ⟨π, h₁, h₂⟩ := Finperm.exists_of_inj (s := {a, b}) (t := {c, d})
      ⟨λ x ↦ if x = a then ⟨c, by simp⟩ else ⟨d, by simp⟩, λ _ ↦ by aesop⟩
  refine ⟨π, ?_, ?_, by aesop⟩
  · rw [h₁ a (by simp)]
    erw [Function.Embedding.coeFn_mk]
    simp
  · rw [h₁ b (by simp)]
    erw [Function.Embedding.coeFn_mk, ite_eq_right (by aesop)]

/-!
## Freshening
-/

/-- A constructive infinity principle. -/
class CInfinite (𝔸 : Type*) where
  /-- If {lean}`𝔸` is (constructively) infinite, we can always pick an inhabitant not in a
  given finite set. -/
  getNotMem : Finset 𝔸 → 𝔸
  getNotMem_notMem : ∀ s, getNotMem s ∉ s

theorem nonempty_cInfinite (𝔸 : Type*) [Infinite 𝔸] : Nonempty (CInfinite 𝔸) :=
  ⟨
    λ s ↦ (Infinite.exists_notMem_finset s).choose,
    λ s ↦ (Infinite.exists_notMem_finset s).choose_spec,
  ⟩

variable [CInfinite 𝔸]

instance : Infinite 𝔸 where
  not_finite h := by
    have := Fintype.ofFinite 𝔸
    have := CInfinite.getNotMem_notMem (𝔸 := 𝔸) Finset.univ
    simp at this

/-- Given a set {lean}`s`, generate a stream of distinct elements, disjoint from {lean}`s`. -/
def CInfinite.stream (s : Finset 𝔸) (n : ℕ) : 𝔸 :=
  getNotMem (s ∪ (Finset.range n).attach.image
    (λ k ↦ have := Finset.mem_range.mp k.prop; stream s k.val))

theorem CInfinite.stream_notMem (s : Finset 𝔸) (n : ℕ) :
    stream s n ∉ s := by
  rw [stream]
  have := getNotMem_notMem (s ∪ (Finset.range n).attach.image (λ k ↦ stream s k.val))
  grind

theorem CInfinite.stream_injective (s : Finset 𝔸) :
    Function.Injective (stream s) := by
  intro n₁ n₂ h
  wlog hn : n₁ < n₂
  · obtain (hn' | hn' | hn') := lt_trichotomy n₁ n₂
    · contradiction
    · exact hn'
    · exact (this s h.symm hn').symm
  have := getNotMem_notMem (s ∪ (Finset.range n₂).attach.image (λ k ↦ stream s k.val))
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, exists_prop, not_or, not_exists, not_and] at this
  conv_rhs at h => rw [stream]
  cases this.2 n₁ hn h

/-- Given sets {lean}`s` and {lean}`t`,
create a new set of the same size as {lean}`s`, but disjoint from {lean}`t`. -/
def CInfinite.freshen (s t : Finset 𝔸) : Finset 𝔸 :=
  (Finset.range s.card).map ⟨stream t, stream_injective t⟩

/-- Given sets {lean}`s` and {lean}`t`,
this is an equivalence between {lean}`s` and a new set disjoint from {lean}`t`. -/
def CInfinite.freshenEquiv (s t : Finset 𝔸) : s ≃ freshen s t :=
  s.computeEquivFin.trans
    ((finCongr (by rw [freshen, Finset.card_map, Finset.card_range])).trans
      (freshen s t).computeEquivFin.symm)

theorem CInfinite.freshen_disjoint (s t : Finset 𝔸) :
    Disjoint (freshen s t) t := by
  rw [Finset.disjoint_iff_ne]
  rintro a ha b hb rfl
  simp only [freshen, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at ha
  obtain ⟨n, hn, rfl⟩ := ha
  exact stream_notMem t n hb

/-- Another useful statement of the _homogeneity lemma_:
for any two finite sets {lean}`s` and {lean}`t`, there is a finite permutation
that maps {lean}`s` outside {lean}`t`, and is the identity on {lean}`t \ s`. -/
def Finperm.freshen (s t : Finset 𝔸) : Finperm 𝔸 :=
  Finperm.ofEquiv (CInfinite.freshenEquiv s t)

theorem Finperm.freshen_notMem_of_mem (s t : Finset 𝔸)
    (a : 𝔸) (ha : a ∈ s) :
    freshen s t a ∉ t := by
  rw [freshen, ofEquiv_apply_of_mem _ a ha]
  intro ha'
  have := CInfinite.freshen_disjoint s t
  rw [Finset.disjoint_iff_ne] at this
  exact this _ (((CInfinite.freshenEquiv s t) ⟨a, ha⟩).prop) _ ha' rfl

theorem Finperm.freshen_apply_of_not_mem (s t : Finset 𝔸)
    (a : 𝔸) (has : a ∉ s) (hat : a ∈ t) :
    freshen s t a = a := by
  rw [freshen, ofEquiv_apply_of_not_mem _ _ has]
  have := CInfinite.freshen_disjoint s t
  rw [Finset.disjoint_iff_ne] at this
  grind
