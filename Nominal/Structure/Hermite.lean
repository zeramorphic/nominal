module

public import Mathlib.Data.Fin.Tuple.Basic
public import Nominal.Constructors.Tensor
public import Nominal.Constructors.Cotensor
public import Nominal.Constructors.Sigma

@[expose]
public section

variable {𝔸 : Type*} [DecidableEq 𝔸] [CInfinite 𝔸] {α β : Type*} [Nominal 𝔸 α]

def TensorPower'.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (α : Type u) [Nominal 𝔸 α] :
    ℕ → (β : Type u) × Nominal 𝔸 β
  | 0 => ⟨PUnit, inferInstance⟩
  | n + 1 =>
    letI := (TensorPower' 𝔸 α n).2
    ⟨(TensorPower' 𝔸 α n).1 ⊗[𝔸] α, inferInstance⟩

/-- The `n`th tensor-power of a nominal set `α`. -/
abbrev TensorPower.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α : Type u) [Nominal 𝔸 α] (n : ℕ) : Type u :=
  (TensorPower' 𝔸 α n).1

instance (n : ℕ) : Nominal 𝔸 (TensorPower 𝔸 α n) :=
  (TensorPower' 𝔸 α n).2

@[inherit_doc] notation:100 α:100 " ^⊗[" 𝔸 "] " n:101 => TensorPower 𝔸 α n

def CotensorPower'.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (α : Type u) [Nominal 𝔸 α] :
    ℕ → (β : Type u) × Nominal 𝔸 β
  | 0 => ⟨PUnit, inferInstance⟩
  | n + 1 =>
    letI := (CotensorPower' 𝔸 α n).2
    ⟨(CotensorPower' 𝔸 α n).1 ⅋[𝔸] α, inferInstance⟩

/-- The `n`th cotensor-power of a nominal set `α`. -/
abbrev CotensorPower.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α : Type u) [Nominal 𝔸 α] (n : ℕ) : Type u :=
  (CotensorPower' 𝔸 α n).1

instance (n : ℕ) : Nominal 𝔸 (CotensorPower 𝔸 α n) :=
  (CotensorPower' 𝔸 α n).2

@[inherit_doc] notation:100 α:100 " ^⅋[" 𝔸 "] " n:101 => CotensorPower 𝔸 α n

namespace Hermite

/-- The modified Hermite polynomial coefficients.
Concretely, `h n k` is the coefficient of `x^k` in the
modified Hermite polynomial of degree `n`. -/
def h : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ => 0
  | n + 1, 0 => h n 1
  | n + 1, k + 1 => h n k + (k + 2) * h n (k + 2)

structure HermiteIndex (n : ℕ) : Type _ where
  k : Fin (n + 1)
  i : Fin (h n k)

def HermiteIndex.equiv (n : ℕ) :
    HermiteIndex n ≃ Fin (h n 0) ⊕ ((k : Fin n) × Fin (h n (k + 1))) where
  toFun x := Fin.cases Sum.inl (λ i t ↦ Sum.inr ⟨i, t⟩) x.k x.i
  invFun
    | .inl x => ⟨0, x⟩
    | .inr x => ⟨x.1.succ, x.2⟩
  left_inv := by
    rintro ⟨k, i⟩
    cases k using Fin.cases <;> aesop
  right_inv := by
    rintro (x | x) <;> aesop

theorem HermiteIndex.equiv_symm_inl (n : ℕ) (x : Fin (h n 0)) :
    (equiv n).symm (.inl x) = ⟨0, x⟩ :=
  rfl

theorem HermiteIndex.equiv_symm_inr (n : ℕ) (x : (k : Fin n) × Fin (h n (k + 1))) :
    (equiv n).symm (.inr x) = ⟨x.1.succ, x.2⟩ :=
  rfl

variable (𝔸) in
abbrev ParAtoms (n : ℕ) := (t : HermiteIndex n) × 𝔸 ^⊗[𝔸] t.k

def hermiteZero : PUnit ≃[𝔸] ParAtoms 𝔸 0 where
  toFun _ := ⟨⟨0, (0 : Fin 1)⟩, PUnit.unit⟩
  invFun _ := PUnit.unit
  right_inv := by
    rintro ⟨⟨k, i⟩, a⟩
    cases Fin.eq_zero k
    cases Fin.eq_zero i
    rfl
  map_perm' := by aesop

def ParPower.zero : 𝔸 ^⊗[𝔸] 0 ⅋[𝔸] 𝔸 ≃[𝔸] 𝔸 :=
  Cotensor.leftUnit

instance (n : ℕ) : MulPerm 𝔸 (Fin n ↪ 𝔸) where
  perm π f := ⟨λ i ↦ π ⬝ f i, λ i j h ↦ by simpa using h⟩
  one_perm := by simp
  mul_perm := by simp

omit [CInfinite 𝔸] in
@[simp]
theorem finfun_perm {n : ℕ} (π : Finperm 𝔸) (f : Fin n ↪ 𝔸) (i : Fin n) :
    (π ⬝ f) i = π ⬝ f i :=
  rfl

def finfunSupp (n : ℕ) : (Fin n ↪ 𝔸) →ₗ[𝔸] Finset 𝔸 where
  toFun f := Finset.map f Finset.univ
  map_perm' π f := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, finfun_perm, Finperm.perm_name_eq, true_and,
      Finset.mem_perm, ← Finperm.inv_apply_eq_iff_eq, inv_inv]
  supports_of_map_supports' f s hs π hπ := by
    ext i
    have := supp_subset _ hs
    simp only [Finset.supp_name_eq, LinearMap.refl_apply, Finset.subset_iff, Finset.mem_map,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff] at this
    exact hπ _ (this i)

instance (n : ℕ) : Nominal 𝔸 (Fin n ↪ 𝔸) where
  finsupp f := Finsupp.liftNominal (finfunSupp n) (finfunSupp n f) (by simp)

theorem finfunSupp_def (n : ℕ) (f : Fin n ↪ 𝔸) :
    supp f = Finset.map f Finset.univ :=
  rfl

def ParPower.equiv : (n : ℕ) → 𝔸 ^⊗[𝔸] n ≃[𝔸] Fin n ↪ 𝔸
  | 0 => {
      toFun _ := Function.Embedding.ofIsEmpty
      invFun _ := PUnit.unit
      right_inv x := by
        ext y
        exact IsEmpty.elim inferInstance y
      map_perm' π x := by
        ext y
        exact IsEmpty.elim inferInstance y
    }
  | n + 1 => (Tensor.mapEquiv (ParPower.equiv n) (LinearEquiv.refl _)).trans {
      toFun x := ⟨Fin.cons x.2 x.1, λ i j h ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j =>
            have := x.fresh
            simp only [Fin.cons_zero, Fin.cons_succ] at h
            simp only [Nominal.fresh_iff, finfunSupp_def, supp_name_eq, Finset.inter_singleton,
              Finset.mem_map, Finset.mem_univ, true_and, ite_eq_right_iff,
              Finset.singleton_nonempty, Finset.Nonempty.ne_empty, imp_false, not_exists] at this
            cases this j h.symm
        | succ i =>
          induction j using Fin.cases with
          | zero =>
            have := x.fresh
            simp only [Fin.cons_zero, Fin.cons_succ] at h
            simp only [Nominal.fresh_iff, finfunSupp_def, supp_name_eq, Finset.inter_singleton,
              Finset.mem_map, Finset.mem_univ, true_and, ite_eq_right_iff,
              Finset.singleton_nonempty, Finset.Nonempty.ne_empty, imp_false, not_exists] at this
            cases this i h
          | succ j => simp_all⟩
      invFun x := {
        fst' := Function.Embedding.trans ⟨Fin.succ, Fin.succ_injective n⟩ x,
        snd' := x 0,
        fresh' := by simp [Nominal.fresh_iff, finfunSupp_def]
      }
      left_inv := by rintro ⟨f, x, h⟩; ext <;> rfl
      right_inv := by
        intro f
        ext i
        cases i using Fin.cases <;> rfl
      map_perm' π x := by
        ext i
        cases i using Fin.cases <;> rfl
    }

def ParPower.succCoreForwardAux (n : ℕ) (x : (_ : Fin (n + 1)) × (Fin n ↪ 𝔸)) :
    Fin (n + 1) ↪ 𝔸 where
  toFun := Fin.insertNth x.1 (CInfinite.getNotMem (supp x.2)) x.2
  inj' := by
    intro i j h
    induction i using Fin.succAboveCases x.1 with
    | x =>
      induction j using Fin.succAboveCases x.1 with
      | x => rfl
      | p j =>
        have := CInfinite.getNotMem_notMem (supp (𝔸 := 𝔸) x.snd)
        simp only [finfunSupp_def, Finset.mem_map, Finset.mem_univ, true_and,
          not_exists] at this
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        cases this j h.symm
    | p i =>
      induction j using Fin.succAboveCases x.1 with
      | x =>
        have := CInfinite.getNotMem_notMem (supp (𝔸 := 𝔸) x.snd)
        simp only [finfunSupp_def, Finset.mem_map, Finset.mem_univ, true_and,
          not_exists] at this
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
        cases this i h
      | p j => simp at h; cases h; rfl

theorem ParPower.succCoreForwardAux_spec (n : ℕ) (x : (_ : Fin (n + 1)) × (Fin n ↪ 𝔸)) :
    succCoreForwardAux n x x.1 = CInfinite.getNotMem (supp x.2) := by
  simp [succCoreForwardAux]

theorem ParPower.succCoreForwardAux_spec' (n : ℕ) (x : (_ : Fin (n + 1)) × (Fin n ↪ 𝔸))
    (i : Fin n) {pf} :
    succCoreForwardAux n x
      ((Fin.find (fun i ↦ (succCoreForwardAux n x) i =
        CInfinite.getNotMem (supp x.2)) pf).succAbove i) =
    x.2 i := by
  have := (succCoreForwardAux n x).injective
    ((Fin.find_spec pf).trans (succCoreForwardAux_spec n x).symm)
  rw [this]
  simp only [succCoreForwardAux, Finperm.Embedding.mk_apply, Fin.insertNth_apply_succAbove]

theorem ParPower.succCoreForwardAux_spec'' (n : ℕ)
    (i : Fin (n + 1)) (f : Fin (n + 1) ↪ 𝔸) {pf} :
    Cotensor.mk 𝔸 (succCoreForwardAux n ⟨i, ⟨i.removeNth f, pf⟩⟩)
      (CInfinite.getNotMem (supp (⟨i.removeNth f, pf⟩ : Fin n ↪ 𝔸))) =
    Cotensor.mk 𝔸 f (f i) := by
  symm
  apply Cotensor.sound (Finperm.swap (f i)
    (CInfinite.getNotMem (supp (⟨i.removeNth f, pf⟩ : Fin n ↪ 𝔸))))
  · intro a ha
    have : symmDiff (supp (𝔸 := 𝔸) f) (supp (f i)) = supp f \ supp (f i) := by
      simp only [supp_name_eq, Finset.symmDiff_def, sup_eq_left, sdiff_le_iff,
        Finset.singleton_union, Finset.subset_insert, sup_of_le_left, Finset.singleton_subset_iff]
      simp [finfunSupp_def]
    rw [this, Finset.mem_sdiff, supp_name_eq, Finset.mem_singleton] at ha
    apply Finperm.swap_apply_of_ne_of_ne ha.2
    intro ha'
    have := CInfinite.getNotMem_notMem (supp (𝔸 := 𝔸) (⟨i.removeNth f, pf⟩ : Fin n ↪ 𝔸))
    rw [← ha'] at this
    simp only [finfunSupp_def, Finset.mem_map, Finset.mem_univ, Finperm.Embedding.mk_apply,
      true_and, not_exists, Fin.removeNth_apply] at this
    simp only [finfunSupp_def, Finset.mem_map, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨j, hj₁⟩, hj₂⟩ := ha
    have hj := ne_of_apply_ne _ (hj₁.trans_ne hj₂)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact this k hj₁
  · ext j
    simp only [finfun_perm, Finperm.perm_name_eq, succCoreForwardAux, Function.Embedding.coeFn_mk,
      Fin.insertNth_removeNth, Finperm.Embedding.mk_apply]
    by_cases hji : j = i
    · cases hji
      simp
    rw [Function.update_of_ne hji, Finperm.swap_apply_of_ne_of_ne (by simp [hji])]
    intro hj
    have := CInfinite.getNotMem_notMem (supp (𝔸 := 𝔸) (⟨i.removeNth f, pf⟩ : Fin n ↪ 𝔸))
    rw [← hj] at this
    simp only [finfunSupp_def, Finset.mem_map, Finset.mem_univ, Finperm.Embedding.mk_apply,
      true_and, not_exists, Fin.removeNth_apply] at this
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact this k rfl
  · simp only [Finperm.perm_name_eq, Finperm.swap_apply_left]

def ParPower.succCoreForward (n : ℕ) :
    (Fin (n + 2) ↪ 𝔸) ⊕ (_ : Fin (n + 1)) × (Fin n ↪ 𝔸) →
    (Fin (n + 1) ↪ 𝔸) ⅋[𝔸] 𝔸 :=
  Sum.elim
    (λ f ↦ Cotensor.mk 𝔸
      (Function.Embedding.trans ⟨Fin.succ, Fin.succ_injective _⟩ f)
      (f 0))
    (λ x ↦ Cotensor.mk 𝔸
      (succCoreForwardAux n x)
      (CInfinite.getNotMem (supp x.2)))

def ParPower.succCoreBackward (n : ℕ) :
    (Fin (n + 1) ↪ 𝔸) ⅋[𝔸] 𝔸 →
    (Fin (n + 2) ↪ 𝔸) ⊕ (_ : Fin (n + 1)) × (Fin n ↪ 𝔸) :=
  Cotensor.lift
    (λ x ↦ if h : ∃ i, x.1 i = x.2 then
        Sum.inr ⟨Fin.find _ h, ⟨Fin.removeNth (Fin.find _ h) x.1, by
          obtain ⟨i, hi⟩ := h
          intro j k hjk
          simp [Fin.removeNth_apply] at hjk
          exact hjk⟩⟩
      else
        Sum.inl ⟨Fin.cons x.2 x.1, by
          intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases <;> aesop⟩)
    (by
      rintro ⟨f, x⟩ _ ⟨π, h, rfl⟩
      dsimp only [Prod.perm_mk, Finperm.perm_name_eq, finfun_perm, EmbeddingLike.apply_eq_iff_eq] at h ⊢
      split_ifs with h₁ h₂ h₂
      · simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
        Function.Embedding.mk.injEq, true_and]
        ext i
        obtain ⟨j, hj⟩ := h₁
        cases hj
        simp only [Fin.removeNth, EmbeddingLike.apply_eq_iff_eq, finfun_perm, Finperm.perm_name_eq]
        symm
        generalize_proofs pf
        apply h
        simp only [finfunSupp_def, supp_name_eq, Finset.symmDiff_def, sdiff_le_iff,
          Finset.singleton_union, Finset.subset_insert, sup_of_le_left, Finset.singleton_subset_iff,
          Finset.mem_map', Finset.mem_univ, Finset.mem_sdiff, Finset.mem_singleton,
          EmbeddingLike.apply_eq_iff_eq, true_and]
        intro hj
        have := Fin.succAbove_ne (Fin.find (fun k ↦ k = j) pf) i
        rw [hj] at this
        exact this (Fin.find_spec pf).symm
      · obtain ⟨i, rfl⟩ := h₁
        simp at h₂
      · obtain ⟨i, h⟩ := h₂
        simp at h
        cases h
        simp at h₁
      · simp only [Sum.inl.injEq, Function.Embedding.mk.injEq, Fin.cons_inj, DFunLike.coe_fn_eq]
        rw [Finset.symmDiff_eq_union] at h
        · constructor
          · rw [h]
            simp
          · symm
            apply supp_supports
            intro a ha
            apply h
            grind
        · rw [Finset.disjoint_iff_ne]
          intro a ha b hb
          simp only [supp_name_eq, Finset.mem_singleton] at hb
          cases hb
          simp only [finfunSupp_def, Finset.mem_map, Finset.mem_univ, true_and] at ha
          obtain ⟨i, rfl⟩ := ha
          intro h
          exact h₁ ⟨i, h⟩)

def ParPower.succCore (n : ℕ) :
    (Fin (n + 1) ↪ 𝔸) ⅋[𝔸] 𝔸 ≃[𝔸]
    (Fin (n + 2) ↪ 𝔸) ⊕ (_ : Fin (n + 1)) × (Fin n ↪ 𝔸) where
  toFun := ParPower.succCoreBackward n
  invFun := ParPower.succCoreForward n
  left_inv x := by
    induction x with | h f x =>
    simp only [succCoreBackward, Cotensor.lift_mk]
    split_ifs with h
    swap; simp [succCoreForward]
    have := Fin.find_spec h
    obtain ⟨i, rfl⟩ := h
    rw [EmbeddingLike.apply_eq_iff_eq] at this
    simp only [this]
    generalize_proofs pf₁ pf₂
    simp only [succCoreForward, Sum.elim_inr]
    apply succCoreForwardAux_spec''
  right_inv x := by
    cases x with
    | inl x =>
      simp only [succCoreBackward, succCoreForward, Sum.elim_inl, Cotensor.lift_mk,
        Function.Embedding.trans_apply, Finperm.Embedding.mk_apply, EmbeddingLike.apply_eq_iff_eq,
        Fin.succ_ne_zero, exists_const, ↓reduceDIte, Function.Embedding.coe_trans,
        Function.Embedding.coeFn_mk, Sum.inl.injEq]
      ext i
      cases i using Fin.cases <;> simp
    | inr x =>
      simp [succCoreBackward, succCoreForward]
      rw [dite_eq_left (by use x.fst; simp [succCoreForwardAux])]
      simp only [Sum.inr.injEq]
      ext
      · simp
        generalize_proofs pf₁ pf₂
        obtain ⟨h₁, h₂⟩ := Nat.find_spec pf₂
        conv_rhs at h₂ => rw [← succCoreForwardAux_spec n x]
        have := congr_arg Fin.val ((succCoreForwardAux n x).injective h₂)
        rw [← this]
      · rw [heq_eq_eq]
        ext i
        simp [Fin.removeNth_apply, succCoreForwardAux_spec']
  map_perm' π x := by
    induction x with | h f x =>
    simp only [succCoreBackward, Cotensor.mk_perm, Finperm.perm_name_eq, Cotensor.lift_mk,
      finfun_perm, EmbeddingLike.apply_eq_iff_eq]
    split_ifs with h
    · simp only [Sum.perm_inr, Sum.inr.injEq, Sigma.ext_iff, Sigma.perm_fst, Sigma.perm_snd,
      heq_eq_eq, true_and]
      ext j
      simp only [Finperm.Embedding.mk_apply, Fin.removeNth_apply,
        finfun_perm, Finperm.perm_name_eq]
    · simp only [Sum.perm_inl, Sum.inl.injEq]
      ext j
      cases j using Fin.cases <;> simp

def ParPower.succ (n : ℕ) :
    𝔸 ^⊗[𝔸] (n + 1) ⅋[𝔸] 𝔸 ≃[𝔸]
    𝔸 ^⊗[𝔸] (n + 2) ⊕ (_ : Fin (n + 1)) × 𝔸 ^⊗[𝔸] n :=
  (Cotensor.mapEquiv (ParPower.equiv (n + 1)) (LinearEquiv.refl 𝔸)).trans
    ((ParPower.succCore n).trans
      (Sum.mapEquiv
        (ParPower.equiv (n + 2)).symm
        (Sigma.mapEquiv (λ _ ↦ (ParPower.equiv (𝔸 := 𝔸) n).symm))))

def ParAtoms.succ {n : ℕ} : ParAtoms 𝔸 n ⅋[𝔸] 𝔸 ≃[𝔸] ParAtoms 𝔸 (n + 1) :=
  Cotensor.commutesSigma.trans
    ((Sigma.linearEquiv (HermiteIndex.equiv n).symm).symm.trans
      (Sigma.commutesSumLeft.trans
        ((Sum.mapEquiv
            (Sigma.mapEquiv (𝔸 := 𝔸) (α := Fin (h n 0))
              (β := λ x ↦ 𝔸 ^⊗[𝔸] 0 ⅋[𝔸] 𝔸)
              (γ := λ x ↦ 𝔸)
              (λ _ ↦ ParPower.zero)
            )
            (
              let t := (Sigma.mapEquiv (𝔸 := 𝔸) (α := (k : Fin n) × Fin (h n (↑k + 1)))
                (β := λ x ↦ 𝔸 ^⊗[𝔸] (x.1 + 1) ⅋[𝔸] 𝔸)
                (γ := λ x ↦ 𝔸 ^⊗[𝔸] (x.1 + 2) ⊕ (_ : Fin (x.1 + 1)) × 𝔸 ^⊗[𝔸] x.1)
                (λ x ↦ ParPower.succ x.1)).trans Sigma.commutesSumRight
              t
            )).trans
          (by dsimp [ParAtoms]; sorry))))

def hermiteSucc {n : ℕ} (f : 𝔸 ^⅋[𝔸] n ≃[𝔸] ParAtoms 𝔸 n) :
    (𝔸 ^⅋[𝔸] n) ⅋[𝔸] 𝔸 ≃[𝔸] ParAtoms 𝔸 (n + 1) :=
  (Cotensor.mapEquiv f (LinearEquiv.refl 𝔸)).trans ParAtoms.succ

def hermite : (n : ℕ) → 𝔸 ^⅋[𝔸] n ≃[𝔸] ParAtoms 𝔸 n
  | 0 => hermiteZero
  | n + 1 => hermiteSucc (hermite n)

end Hermite
