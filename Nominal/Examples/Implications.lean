module

public import Nominal.Basic.Restrict
public import Nominal.Constructors.AddMap
public import Nominal.Constructors.InternalLinearMap
public import Nominal.Constructors.Sum
public import Nominal.Modal.Equivariant
public import Nominal.Modal.Discrete
public import Nominal.Examples.Tensor

@[expose]
public section

namespace Examples

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {α β γ δ : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]

def addMapEquiv : (α →&[𝔸] β) ≃ (s : Finset 𝔸) × (Restrict s α → Restrict s β) where
  toFun f := ⟨supp f, λ x ↦ ⟨f x.val x.prop, f.map_supp_f x.val x.prop⟩⟩
  invFun f := ⟨f.fst, λ x hx ↦ (f.snd ⟨x, hx⟩).val, λ x hx ↦ (f.snd ⟨x, hx⟩).prop⟩

def eqvInternalLinearMapEquiv : (Eqv 𝔸 α →ᵢₗ[𝔸] β) ≃ (s : Finset 𝔸) × (Eqv 𝔸 α → Restrict s β) where
  toFun f := ⟨supp f, λ x ↦ ⟨f x (by simp), by simp⟩⟩
  invFun f := ⟨f.fst, λ x hx ↦ (f.snd x).val,
    (by
      intro x π hπ hx hxπ
      rw [IsDiscrete.perm_eq]
      symm
      apply supp_supports
      rwa [(f.snd x).prop]),
    by simp,
    by intro x hx s hs; rwa [supports_iff, (f.snd x).prop] at hs⟩

omit [DecidableEq 𝔸] in
theorem twoAtoms : ∃ a₁ a₂ : 𝔸, a₁ ≠ a₂ := by
  obtain ⟨a₁, -⟩ := Infinite.exists_notMem_finset (α := 𝔸) {}
  obtain ⟨a₂, h⟩ := Infinite.exists_notMem_finset {a₁}
  exact ⟨a₁, a₂, by aesop⟩

theorem addMap_oneAtom (a : 𝔸) :
    Nonempty (Restrict {a} (PUnit.{u + 1} →&[𝔸] 𝔸)) := by
  refine ⟨⟨{a}, λ b hb ↦ a, λ b hb ↦ ?_⟩, rfl⟩
  rw [IsDiscrete.supp_eq, eq_comm] at hb
  simp at hb

theorem internalMap_oneAtom (a : 𝔸) :
    Nonempty (Restrict {a} (Eqv 𝔸 PUnit.{u + 1} →ᵢₗ[𝔸] 𝔸)) := by
  refine ⟨⟨{a}, λ _ _ ↦ a, ?_, by simp, by simp⟩, rfl⟩
  intro x π hπ _ _
  exact (hπ a (by simp)).symm

theorem addMap_twoAtoms (a₁ a₂ : 𝔸) :
    Nonempty (Restrict {a₁, a₂} (PUnit.{u + 1} →&[𝔸] 𝔸)) := by
  refine ⟨⟨{a₁, a₂}, λ _ _ ↦ a₁, λ a ha ↦ ?_⟩, rfl⟩
  rw [IsDiscrete.supp_eq, eq_comm] at ha
  simp at ha

theorem internalMap_twoAtoms (a₁ a₂ : 𝔸) (h : a₁ ≠ a₂) :
    IsEmpty (Restrict {a₁, a₂} (Eqv 𝔸 PUnit.{u + 1} →ᵢₗ[𝔸] 𝔸)) := by
  constructor
  rintro ⟨f, hf⟩
  have := congr_arg Finset.card (f.supp_apply_eq ⟨.unit, by simp⟩ (by simp))
  simp only [supp_name_eq, Finset.card_singleton, hf, IsDiscrete.supp_eq, Finset.empty_subset,
    sup_of_le_left, Finset.card_pair h, Nat.reduceEqDiff] at this

theorem restrict_eqv {s : Finset 𝔸} (hs : s ≠ ∅) :
    IsEmpty (Restrict s (Eqv 𝔸 α)) := by
  constructor
  rintro ⟨x, hx⟩
  simp only [IsDiscrete.supp_eq] at hx
  rw [hx] at hs
  contradiction

def restrictEmptyDiscrete :
    Restrict (𝔸 := 𝔸) ∅ (Discrete α) ≃ α where
  toFun x := x.val.ofDisc
  invFun x := ⟨.disc x, by simp⟩

theorem nontrivialEmbedding (h₁ : Nontrivial α) (h₂ : Subsingleton β) : IsEmpty (α ↪ β) := by
  constructor
  intro f
  obtain ⟨x, y, hxy⟩ := h₁.exists_pair_ne
  exact f.injective.ne hxy (h₂.elim (f x) (f y))

/--
## Results
-/

theorem noEmbedding_addMap_internalEqv :
    IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] →
      (α →&[𝔸] β) ↪[𝔸] (Eqv 𝔸 α →ᵢₗ[𝔸] β)) := by
  constructor
  intro f
  obtain ⟨a₁, a₂, h⟩ := twoAtoms (𝔸 := 𝔸)
  have := Restrict.embedding (f PUnit 𝔸) {a₁, a₂}
  obtain ⟨x⟩ := addMap_twoAtoms a₁ a₂
  exact (internalMap_twoAtoms a₁ a₂ h).false (this x)

theorem noEmbedding_addMap_eqvInternal :
    IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] →
      (α →&[𝔸] β) ↪[𝔸] Eqv 𝔸 (α →ᵢₗ[𝔸] β)) := by
  constructor
  intro f
  have a : 𝔸 := Nonempty.some inferInstance
  have := Restrict.embedding (f PUnit 𝔸) {a}
  obtain ⟨x⟩ := addMap_oneAtom a
  refine (restrict_eqv (by simp)).false (this x)

theorem noEmbedding_internalEqv_eqvInternal :
    IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] →
      (Eqv 𝔸 α →ᵢₗ[𝔸] β) ↪[𝔸] Eqv 𝔸 (α →ᵢₗ[𝔸] β)) := by
  constructor
  intro f
  have a : 𝔸 := Nonempty.some inferInstance
  have := Restrict.embedding (f PUnit 𝔸) {a}
  obtain ⟨x⟩ := internalMap_oneAtom a
  refine (restrict_eqv (by simp)).false (this x)

theorem noEmbedding_eqvInternal_addMap :
    IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] →
      Eqv 𝔸 (α →ᵢₗ[𝔸] β) ↪[𝔸] (α →&[𝔸] β)) := by
  constructor
  intro f
  have : CInfinite 𝔸 := (nonempty_cInfinite 𝔸).some
  have := LinearEmbedding.trans InternalLinearMap.eqvEquiv.symm (f (𝔸 ⊗[𝔸] 𝔸) (𝔸 ⊗[𝔸] 𝔸))
  have := (restrictEmptyDiscrete.trans Tensor.atoms_atoms).symm.toEmbedding.trans (Restrict.embedding this ∅)
  refine (nontrivialEmbedding inferInstance ?_).elim this
  constructor
  intro x y
  ext as h₁ h₂ : 2
  · rw [x.prop, y.prop]
  · rw [x.prop, Tensor.supp_eq] at h₁
    simp at h₁

theorem noEmbedding_eqvInternal_internalEqv :
    IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] →
      Eqv 𝔸 (α →ᵢₗ[𝔸] β) ↪[𝔸] (Eqv 𝔸 α →ᵢₗ[𝔸] β)) := by
  constructor
  intro f
  have : CInfinite 𝔸 := (nonempty_cInfinite 𝔸).some
  have := LinearEmbedding.trans InternalLinearMap.eqvEquiv.symm (f (𝔸 ⊗[𝔸] 𝔸) (𝔸 ⊗[𝔸] 𝔸))
  have := (restrictEmptyDiscrete.trans Tensor.atoms_atoms).symm.toEmbedding.trans (Restrict.embedding this ∅)
  refine (nontrivialEmbedding inferInstance ?_).elim this
  constructor
  intro x y
  ext as h₁ h₂ : 2
  · rw [x.prop, y.prop]
  · have := as.supp_val
    rw [Tensor.supp_eq] at this
    simp at this

theorem noEmbedding_internalEqv_addMap :
    IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] →
      (Eqv 𝔸 α →ᵢₗ[𝔸] β) ↪[𝔸] (α →&[𝔸] β)) := by
  constructor
  intro f
  obtain ⟨a₁, a₂, h⟩ := twoAtoms (𝔸 := 𝔸)
  have ha : a₁ #[𝔸] a₂ := by
    simp only [Nominal.fresh_iff, supp_name_eq, Finset.mem_singleton, h, not_false_eq_true,
      Finset.singleton_inter_of_notMem]
  have := Restrict.embedding (f PUnit (𝔸 ⊗[𝔸] 𝔸)) {a₁, a₂}
  refine (nontrivialEmbedding ?_ ?_).elim this
  · constructor
    refine ⟨
      ⟨⟨{a₁, a₂}, λ _ _ ↦ ⟨a₁, a₂, ha⟩, by aesop, by aesop, ?_⟩, rfl⟩,
      ⟨⟨{a₁, a₂}, λ _ _ ↦ ⟨a₂, a₁, ha.symm⟩, by aesop, by aesop, ?_⟩, rfl⟩,
      ?_⟩
    · intro x hx s hs
      rw [supports_iff] at hs
      exact hs
    · intro x hx s hs
      rw [supports_iff, Tensor.supp_eq] at hs
      simp only [Tensor.fst_mk, supp_name_eq, Tensor.snd_mk, Finset.singleton_union] at hs
      apply subset_trans _ hs
      intro
      grind
    · intro hx
      exact h (congr_arg (λ x ↦ (x.val ⟨PUnit.unit, by simp⟩ (by simp)).fst) hx)
  · constructor
    intro x y
    ext as h₁ h₂ : 2
    · rw [x.prop, y.prop]
    rw [x.prop] at h₁
    symm at h₁
    simp at h₁

variable (𝔸) in
def Incomparable
    (F G : (α β : Type u) → [Nominal 𝔸 α] → [Nominal 𝔸 β] → Type u)
    [∀ α β, [Nominal 𝔸 α] → [Nominal 𝔸 β] → Nominal 𝔸 (F α β)]
    [∀ α β, [Nominal 𝔸 α] → [Nominal 𝔸 β] → Nominal 𝔸 (G α β)] : Prop :=
  IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] → F α β ↪[𝔸] G α β) ∧
  IsEmpty (∀ α β : Type u, [Nominal 𝔸 α] → [Nominal 𝔸 β] → G α β ↪[𝔸] F α β)

theorem incomparable :
    Incomparable 𝔸 (λ α β ↦ α →&[𝔸] β) (λ α β ↦ Eqv 𝔸 α →ᵢₗ[𝔸] β) ∧
    Incomparable 𝔸 (λ α β ↦ Eqv 𝔸 α →ᵢₗ[𝔸] β) (λ α β ↦ Eqv 𝔸 (α →ᵢₗ[𝔸] β)) ∧
    Incomparable 𝔸 (λ α β ↦ Eqv 𝔸 (α →ᵢₗ[𝔸] β)) (λ α β ↦ α →&[𝔸] β) :=
  ⟨
    ⟨noEmbedding_addMap_internalEqv, noEmbedding_internalEqv_addMap⟩,
    ⟨noEmbedding_internalEqv_eqvInternal, noEmbedding_eqvInternal_internalEqv⟩,
    ⟨noEmbedding_eqvInternal_addMap, noEmbedding_addMap_eqvInternal⟩
  ⟩
