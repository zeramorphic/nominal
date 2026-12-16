module

public import Nominal.Constructors.Tensor
public import Nominal.Constructors.Cotensor
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# `⊗`-{lit}`⅋` distribution laws
-/

variable {𝔸 : Type*}

theorem linearDistrib''_aux [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    {x : α} {y : β × γ} (hy : x #[𝔸] Cotensor.mk 𝔸 y.1 y.2) {z : β × γ}
    (hz₁ : Disjoint (supp (𝔸 := 𝔸) x) (supp z.1 ∩ supp z.2)) (hz₂ : Cotensor.Rel 𝔸 y z) :
    x #[𝔸] z.1 := by
  simp only [Nominal.fresh_iff, Cotensor.supp_mk, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_inter, not_and, Finset.disjoint_iff_inter_eq_empty] at hz₁ hy ⊢
  intro a ha₁ ha₂
  apply hy a ha₁
  have := congr_arg (supp (𝔸 := 𝔸)) (Cotensor.eq_of_rel hz₂)
  rw [Cotensor.supp_mk, Cotensor.supp_mk] at this
  rw [this, Finset.mem_symmDiff]
  exact Or.inl ⟨ha₂, hz₁ a ha₁ ha₂⟩

@[expose]
def linearDistrib'' [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    (x : α) (y : β × γ) (hy : x #[𝔸] Cotensor.mk 𝔸 y.1 y.2) :
    α ⊗[𝔸] β ⅋[𝔸] γ :=
  Cotensor.mk 𝔸 ⟨x, (Cotensor.freshen (𝔸 := 𝔸) y (supp x)).fst,
    linearDistrib''_aux hy
      (Cotensor.freshen_fresh (𝔸 := 𝔸) y (supp x))
      (Cotensor.freshen_rel (𝔸 := 𝔸) y (supp x))⟩
    (Cotensor.freshen (𝔸 := 𝔸) y (supp x)).snd

theorem linearDistrib''_eq [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    {x : α} {y : β × γ} (hy : x #[𝔸] Cotensor.mk 𝔸 y.1 y.2) (z : β × γ)
    (hz₁ : Disjoint (supp (𝔸 := 𝔸) x) (supp z.1 ∩ supp z.2)) (hz₂ : Cotensor.Rel 𝔸 y z) :
    ∃ h, linearDistrib'' x y hy = Cotensor.mk 𝔸 ⟨x, z.1, h⟩ z.2 := by
  use linearDistrib''_aux hy hz₁ hz₂
  rw [linearDistrib'']
  have := Cotensor.rel_equivalence.trans (Cotensor.rel_equivalence.symm
    (Cotensor.freshen_rel y (supp x))) hz₂
  obtain ⟨π, hπ, rfl⟩ := this
  have := Finperm.exists_combine 1 π (supp x) (supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x))) ?_ ?_
  · obtain ⟨π', hπ₁, hπ₂, -⟩ := this
    apply (supp_supports _ π' _).symm.trans
    · simp only [Cotensor.mk_perm, Prod.perm_fst, Prod.perm_snd]
      congr 1
      · apply Tensor.ext
        · exact supp_supports _ _ hπ₁
        · exact Supports.perm_eq_perm
            ((supp_supports (Cotensor.freshen y (supp x))).apply (Prod.fstₑ (𝔸 := 𝔸))) _ _ hπ₂
      · exact Supports.perm_eq_perm
            ((supp_supports (Cotensor.freshen y (supp x))).apply (Prod.sndₑ (𝔸 := 𝔸))) _ _ hπ₂
    · intro a ha
      simp only [Cotensor.supp_mk, Tensor.supp_eq, Tensor.fst_mk, Tensor.snd_mk,
        Finset.mem_symmDiff, Finset.mem_union, not_or] at ha
      obtain (⟨ha₁ | ha₁, ha₂⟩ | ⟨ha₁, ha₂, ha₃⟩) := ha
      · rw [hπ₁ a ha₁, Finperm.coe_one, id_eq]
      · rw [hπ₂ a (by simp_all [Prod.supp_eq]), hπ]
        rw [Finset.mem_symmDiff]
        exact Or.inl ⟨ha₁, ha₂⟩
      · rw [hπ₂ a (by simp_all [Prod.supp_eq]), hπ]
        rw [Finset.mem_symmDiff]
        exact Or.inr ⟨ha₁, ha₃⟩
  · intro a ha₁ ha₂
    suffices a ∈ symmDiff (supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).1)
        (supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).2) by
      rw [hπ a this, Finperm.coe_one, id_eq]
    rw [Finset.mem_symmDiff]
    by_cases hay₁ : a ∈ supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).1 <;>
    by_cases hay₂ : a ∈ supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).2
    · have := Cotensor.freshen_fresh y (supp (𝔸 := 𝔸) x)
      rw [Finset.disjoint_iff_ne] at this
      cases this a ha₁ a (by simp_all) rfl
    · exact Or.inl ⟨hay₁, hay₂⟩
    · exact Or.inr ⟨hay₂, hay₁⟩
    · rw [Prod.supp_eq, Finset.mem_union] at ha₂
      simp [hay₁, hay₂] at ha₂
  · rintro _ ha₁ a ha₂ rfl
    suffices a ∈ symmDiff (supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).1)
        (supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).2) by
      rw [hπ a this]
    rw [Finset.mem_symmDiff]
    by_cases hay₁ : a ∈ supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).1 <;>
    by_cases hay₂ : a ∈ supp (Cotensor.freshen y (supp (𝔸 := 𝔸) x)).2
    · rw [Finset.disjoint_iff_ne] at hz₁
      cases hz₁ (π a) ha₁ (π a) (by simp_all) rfl
    · exact Or.inl ⟨hay₁, hay₂⟩
    · exact Or.inr ⟨hay₂, hay₁⟩
    · rw [Prod.supp_eq, Finset.mem_union] at ha₂
      simp [hay₁, hay₂] at ha₂

theorem linearDistrib'_aux [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] {x : α} {y : β} {z : γ}
    (π : Finperm 𝔸) (hπ : ∀ a ∈ symmDiff (supp y) (supp z), π a = a)
    (hx : x #[𝔸] Cotensor.mk 𝔸 (π ⬝ y) (π ⬝ z)) (hx' : x #[𝔸] Cotensor.mk 𝔸 y z) :
    linearDistrib'' x (y, z) hx' = linearDistrib'' x (π ⬝ y, π ⬝ z) hx := by
  have := linearDistrib''_eq (y := (π ⬝ y, π ⬝ z)) hx
    (Cotensor.freshen (y, z) (supp (𝔸 := 𝔸) x))
    (Cotensor.freshen_fresh _ _) ?_
  · have := linearDistrib''_eq (y := (y, z)) hx'
      (Cotensor.freshen (y, z) (supp (𝔸 := 𝔸) x))
      (Cotensor.freshen_fresh _ _) (Cotensor.freshen_rel _ _)
    obtain ⟨h, h'⟩ := this
    rw [h']
    obtain ⟨h, h'⟩ := this
    rw [h']
  · apply Cotensor.rel_equivalence.trans
      (Cotensor.rel_equivalence.symm _) (Cotensor.freshen_rel _ _)
    exact ⟨π, hπ, rfl⟩

private theorem cast_apply_eq {p q : Prop} {α : Sort*}
    (f : p → α) (hpq : p = q) (hp : p) (hq : q) :
    cast (show (p → α) = (q → α) by rw [hpq]) f hq = f hp := by
  cases hpq
  rfl

def linearDistrib' [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    (x : α ⊗[𝔸] (β ⅋[𝔸] γ)) : (α ⊗[𝔸] β) ⅋[𝔸] γ :=
  x.snd.rec (linearDistrib'' x.fst)
    (by
      rintro ⟨y, z⟩ _ ⟨π, hπ, rfl⟩
      simp only [Prod.perm_mk]
      ext hx
      have hx' : x.fst #[𝔸] Cotensor.mk 𝔸 y z := by
        simp only [Nominal.fresh_iff, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
          not_and] at hx ⊢
        intro a ha₁ ha₂
        apply hx a ha₁
        rw [Cotensor.supp_mk] at ha₂
        rw [← Cotensor.mk_perm, map_perm, Finset.mem_perm, Finperm.perm_name_eq,
          ← hπ a ha₂, Finperm.inv_apply_self]
        rwa [← Cotensor.supp_mk] at ha₂
      rw [eqRec_eq_cast, cast_apply_eq _ (by simp [hx, hx']) hx']
      exact linearDistrib'_aux π hπ hx hx')
    x.fresh

theorem linearDistrib'_def [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    (x : α) (y : β) (z : γ) (h : x #[𝔸] Cotensor.mk 𝔸 y z) :
    linearDistrib' (𝔸 := 𝔸) ⟨x, Cotensor.mk 𝔸 y z, h⟩ = linearDistrib'' x (y, z) h := by
  rfl

theorem Finset.symmDiff_union_eq_of_disjoint {α : Type*} [DecidableEq α]
    {s t u : Finset α} (h : Disjoint s u) :
    symmDiff (s ∪ t) u = s ∪ symmDiff t u := by
  ext a
  rw [Finset.disjoint_iff_ne] at h
  simp [Finset.mem_symmDiff]
  aesop

/-- The linear distribution `α ⊗ (β ⅋ γ) → (α ⊗ β) ⅋ γ`. -/
def linearDistrib [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] :
    α ⊗[𝔸] (β ⅋[𝔸] γ) →ₗ[𝔸] (α ⊗[𝔸] β) ⅋[𝔸] γ :=
  LinearMap.mkOfSuppEq {
    toFun := linearDistrib'
    map_perm' := by
      rintro π ⟨x, y, h⟩
      induction y using Cotensor.inductionFresh (supp (𝔸 := 𝔸) x) with | h y z hxyz =>
      simp only [Tensor.perm_mk, Cotensor.mk_perm, linearDistrib'_def]
      generalize_proofs _ h'
      have := linearDistrib''_eq h' (π ⬝ (Cotensor.freshen (y, z) (supp (𝔸 := 𝔸) x))) ?_ ?_
      · obtain ⟨ht, ht'⟩ := linearDistrib''_eq (y := (y, z)) h _
          (Cotensor.freshen_fresh _ _) (Cotensor.freshen_rel _ _)
        rw [ht']
        obtain ⟨ht, ht'⟩ := this
        rw [ht']
        rfl
      · have := Cotensor.freshen_fresh (y, z) (supp (𝔸 := 𝔸) x)
        rw [Finset.disjoint_iff_ne] at this ⊢
        simp only [Finset.mem_inter, ne_eq, and_imp, map_perm, Finset.mem_perm,
          Finperm.perm_name_eq, Prod.perm_fst, Prod.perm_snd] at this ⊢
        grind
      · obtain ⟨π', hπ₁, hπ₂⟩ := Cotensor.freshen_rel (y, z) (supp (𝔸 := 𝔸) x)
        exact ⟨π * π' * π⁻¹, by aesop, by aesop⟩
  }
  (by
    rintro ⟨x, y, h⟩
    induction y using Cotensor.inductionFresh (supp (𝔸 := 𝔸) x) with | h y z hxyz =>
    obtain ⟨ht, ht'⟩ := linearDistrib''_eq (y := (y, z)) h _
      (Cotensor.freshen_fresh _ _) (Cotensor.freshen_rel _ _)
    have h₂ := congr_arg (supp (𝔸 := 𝔸))
      (Cotensor.eq_of_rel (Cotensor.freshen_rel (y, z) (supp (𝔸 := 𝔸) x)))
    simp only [Cotensor.supp_mk, Tensor.supp_eq, Tensor.fst_mk, Tensor.snd_mk,
      EquivariantMap.mk_map, linearDistrib'_def, ht'] at h₂ ⊢
    rw [h₂, Finset.symmDiff_union_eq_of_disjoint]
    have h₃ := Cotensor.freshen_fresh (y, z) (supp (𝔸 := 𝔸) x)
    simp only [Finset.disjoint_iff_ne, Finset.mem_inter, ne_eq, and_imp,
      Finset.forall_mem_not_eq] at h₃ ⊢
    intro a ha ha'
    have := λ h ↦ h₃ a ha a h ha' rfl
    have := (iff_of_eq (congr_arg (a ∈ ·) h₂)).mpr (by simp [Finset.mem_symmDiff]; aesop)
    simp only [Nominal.fresh_iff, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_inter, not_and] at h
    have := h a ha
    rw [Cotensor.supp_mk] at this
    contradiction)

theorem linearDistrib_def [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    (a : α) (b : β) (c : γ) (h : a #[𝔸] Cotensor.mk 𝔸 b c) :
    linearDistrib (𝔸 := 𝔸) ⟨a, Cotensor.mk 𝔸 b c, h⟩ =
      Cotensor.mk 𝔸 ⟨a, (Cotensor.freshen (𝔸 := 𝔸) (b, c) (supp a)).fst,
        linearDistrib''_aux h
          (Cotensor.freshen_fresh (𝔸 := 𝔸) (b, c) (supp a))
          (Cotensor.freshen_rel (𝔸 := 𝔸) (b, c) (supp a))⟩
        (Cotensor.freshen (𝔸 := 𝔸) (b, c) (supp a)).snd := by
  rfl

theorem linearDistrib_eq_aux [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    {a : α} {b : β} {c : γ} (h : a #[𝔸] b) (h' : a #[𝔸] c) :
    a #[𝔸] Cotensor.mk 𝔸 b c := by
  rw [Nominal.fresh_iff] at h h' ⊢
  rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_ne] at h h' ⊢
  rintro x hxa _ hxb rfl
  rw [Cotensor.supp_mk, Finset.mem_symmDiff] at hxb
  obtain (hxb | hxb) := hxb
  · exact h x hxa x hxb.1 rfl
  · exact h' x hxa x hxb.1 rfl

theorem linearDistrib_eq [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    (a : α) (b : β) (c : γ) (hab : a #[𝔸] b) (hac : a #[𝔸] c) :
    linearDistrib (𝔸 := 𝔸) ⟨a, Cotensor.mk 𝔸 b c, linearDistrib_eq_aux hab hac⟩ =
    Cotensor.mk 𝔸 ⟨a, b, hab⟩ c := by
  rw [linearDistrib_def]
  symm
  simp only [Nominal.fresh_iff, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter,
    not_and] at hab hac
  apply Cotensor.sound (Finperm.freshen (supp b ∩ supp c) (supp b ∪ supp c ∪ supp a))
  · intro x hx
    simp only [Tensor.supp_eq, Tensor.fst_mk, Tensor.snd_mk, Finset.mem_symmDiff, Finset.mem_union,
      not_or] at hx
    rw [Finperm.freshen_apply_of_not_mem] <;> grind
  · simp only [Finset.union_assoc, Tensor.perm_mk, Cotensor.freshen,
      Prod.perm_mk, Tensor.mk.injEq, and_true]
    apply supp_supports
    intro x hx
    rw [Finperm.freshen_apply_of_not_mem] <;> grind
  · simp [Cotensor.freshen]

theorem linearDistrib_injective [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ] :
    Function.Injective (linearDistrib (𝔸 := 𝔸) (α := α) (β := β) (γ := γ)) := by
  rintro ⟨a₁, x₁, hx₁⟩ ⟨a₂, x₂, hx₂⟩ h
  induction x₁ using Cotensor.inductionFresh (supp (𝔸 := 𝔸) a₁) with | h b₁ c₁ h₁ =>
  induction x₂ using Cotensor.inductionFresh (supp (𝔸 := 𝔸) a₂) with | h b₂ c₂ h₂ =>
  -- Improve our knowledge of h₁ and h₂.
  open symmDiff in
  have h₁' : supp (𝔸 := 𝔸) a₁ ∩ (supp b₁ ∪ supp c₁) = ∅ := by
    rw [← symmDiff_sup_inf,
      Finset.inter_union_distrib_left, Finset.union_eq_empty]
    rw [Nominal.fresh_iff, Cotensor.supp_mk] at hx₁
    rw [Finset.disjoint_iff_inter_eq_empty] at h₁
    exact ⟨hx₁, h₁⟩
  have h₂' : supp (𝔸 := 𝔸) a₂ ∩ (supp b₂ ∪ supp c₂) = ∅ := by
    rw [← symmDiff_sup_inf,
      Finset.inter_union_distrib_left, Finset.union_eq_empty]
    rw [Nominal.fresh_iff, Cotensor.supp_mk] at hx₂
    rw [Finset.disjoint_iff_inter_eq_empty] at h₂
    exact ⟨hx₂, h₂⟩
  clear h₁ h₂
  rw [Tensor.mk.injEq]
  rw [linearDistrib_def, linearDistrib_def] at h
  apply Cotensor.exact at h
  obtain ⟨π, hπ₁, hπ₂⟩ := h
  -- Improve our knowledge about hπ₁.
  have hπ₁' : ∀ a : 𝔸, (a ∈ supp a₁ ∨ (a ∈ supp b₁ ∆ supp c₁)) → π a = a := by
    intro a ha
    apply hπ₁ a
    simp only [Tensor.supp_eq, Tensor.fst_mk, Tensor.snd_mk, Finset.mem_symmDiff,
      Finset.mem_union, not_or]
    by_cases ha₁ : a ∈ supp a₁
    · simp only [ha₁, true_or, true_and, not_true_eq_false, false_and, and_false, or_false]
      intro ha₂
      have : a ∉ _ := λ h ↦ Finset.disjoint_iff_ne.mp
        (Cotensor.freshen_fresh (b₁, c₁) (supp (𝔸 := 𝔸) a₁)) a ha₁ a
        (Finset.mem_inter_of_mem h ha₂) rfl
      have : a ∈ supp (𝔸 := 𝔸) (Cotensor.freshen (b₁, c₁) (supp (𝔸 := 𝔸) a₁)).1 ∆
          supp (Cotensor.freshen (b₁, c₁) (supp (𝔸 := 𝔸) a₁)).2 :=
        by simp [Finset.mem_symmDiff, ha₂, this]
      rw [Cotensor.supp_freshen] at this
      rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_ne] at h₁'
      exact h₁' a ha₁ a (Finset.symmDiff_subset_union this) rfl
    · simp only [ha₁, false_or, not_false_eq_true, true_and]
      rw [← Finset.mem_symmDiff, Cotensor.supp_freshen]
      simp only [ha₁, false_or] at ha
      exact ha
  clear hπ₁
  simp only [Prod.perm_mk, Tensor.perm_mk, Prod.mk.injEq, Tensor.mk.injEq] at hπ₂
  obtain ⟨⟨hπa, hπb⟩, hπc⟩ := hπ₂
  constructor
  · rw [← hπa]
    symm
    apply supp_supports
    intro a ha
    exact hπ₁' _ (Or.inl ha)
  · have hπ :
        π ⬝ (Cotensor.freshen (b₁, c₁) (supp (𝔸 := 𝔸) a₁)) =
        Cotensor.freshen (b₂, c₂) (supp (𝔸 := 𝔸) a₂) :=
      by ext <;> assumption
    have hπ' : Cotensor.Rel 𝔸
        (Cotensor.freshen (b₁, c₁) (supp (𝔸 := 𝔸) a₁))
        (Cotensor.freshen (b₂, c₂) (supp (𝔸 := 𝔸) a₂)) := by
      refine ⟨π, ?_, hπ⟩
      simp [Cotensor.supp_freshen]
      aesop
    have := Cotensor.rel_equivalence.trans
      (Cotensor.freshen_rel _ _)
      (Cotensor.rel_equivalence.trans hπ'
        (Cotensor.rel_equivalence.symm (Cotensor.freshen_rel _ _)))
    exact Cotensor.eq_of_rel this

/-- The canonical "mixor" map `α ⊗ β → α ⅋ β`,
c.f. [the nLab](https://ncatlab.org/nlab/show/linearly+distributive+category).
It is easy to see that this is not always an isomorphism: for instance, take `α = β = 𝔸`.
As a consequence, {name}`linearDistrib` is not always an isomorphism. -/
def mixor [CInfinite 𝔸] [LinearOrder 𝔸] {α β : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] : α ⊗[𝔸] β →ₗ[𝔸] α ⅋[𝔸] β :=
  LinearMap.trans (Tensor.secondₗ Cotensor.leftUnit.symm)
    (LinearMap.trans linearDistrib (Cotensor.first Tensor.rightUnit.{1}))

theorem mixor_injective [CInfinite 𝔸] [LinearOrder 𝔸] {α β : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Function.Injective (mixor (𝔸 := 𝔸) (α := α) (β := β)) := by
  intro a b h
  simp only [mixor, LinearMap.trans_def, LinearClass.trans_apply] at h
  apply congr_arg (Cotensor.first (𝔸 := 𝔸) Tensor.rightUnit.{1}.symm ·) at h
  simp only [Cotensor.first_trans, LinearClass.trans_symm, Cotensor.first_refl,
    LinearMap.refl_apply] at h
  apply linearDistrib_injective at h
  apply congr_arg (Tensor.secondₗ (𝔸 := 𝔸) Cotensor.leftUnit ·) at h
  simp only [Tensor.secondₗ_trans, LinearClass.symm_trans, Tensor.secondₗ_refl,
    LinearMap.refl_apply] at h
  exact h
