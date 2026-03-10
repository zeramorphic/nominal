import Nominal.Constructors.Tensor
import Nominal.Constructors.Cotensor

/-!
# Distribution laws
-/

variable {𝔸 : Type*}

def linearDistrib''_aux [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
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

def linearDistrib'' [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    (x : α) (y : β × γ) (hy : x #[𝔸] Cotensor.mk 𝔸 y.1 y.2) :
    α ⊗[𝔸] β ⅋[𝔸] γ :=
  Cotensor.mk 𝔸 ⟨x, (Cotensor.freshen (𝔸 := 𝔸) y (supp x)).fst,
    linearDistrib''_aux hy
      (Cotensor.freshen_fresh (𝔸 := 𝔸) y (supp x))
      (Cotensor.freshen_rel (𝔸 := 𝔸) y (supp x))⟩
    (Cotensor.freshen (𝔸 := 𝔸) y (supp x)).snd

theorem linearDistrib'_def [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    {x : α} {y : β × γ} {hy : x #[𝔸] Cotensor.mk 𝔸 y.1 y.2} (z : β × γ)
    (hz₁ :  Disjoint (supp (𝔸 := 𝔸) x) (supp z.1 ∩ supp z.2)) (hz₂ : Cotensor.Rel 𝔸 y z) :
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
  sorry

private def cast_apply_eq {p q : Prop} {α : Sort*}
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

-- def linearDistrib : α ⊗[𝔸] (β ⅋[𝔸] γ) ≃[𝔸] (α ⊗[𝔸] β) ⅋[𝔸] γ where
--   toFun x := x.snd.lift _ _
--   invFun := sorry
--   left_inv := sorry
--   right_inv := sorry
--   map_perm' := sorry
