module

public import Nominal.Constructors.AddProd
public import Nominal.Constructors.Cotensor
import Mathlib.Tactic.TypeStar

public section

/-!
# {lit}`&`-{lit}`⅋` distribution laws
-/

variable {𝔸 : Type*} [CInfinite 𝔸] [LinearOrder 𝔸] {α β γ : Type*}
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]

/-- The canonical distribution of cotensor product over additive product. -/
def addDistrib :
    α ⅋[𝔸] (β &[𝔸] γ) →ₗ[𝔸] (α ⅋[𝔸] β) &[𝔸] (α ⅋[𝔸] γ) :=
  LinearMap.mkOfSuppEq {
    toFun := Cotensor.lift (λ x ↦ .mk'
        (Cotensor.mk 𝔸 x.fst x.snd.fst) (Cotensor.mk 𝔸 x.fst x.snd.snd)
        (by simp [Cotensor.supp_mk, supp_apply_eq]))
      (by
        rintro ⟨x, y⟩ _ ⟨π, hπ, rfl⟩
        simp only [Prod.perm_mk, map_perm, ← Cotensor.mk_perm, AddProd.mk'_perm_rev]
        symm
        apply supp_supports
        intro a ha
        rw [AddProd.supp_eq_fst, AddProd.mk'_fst, Cotensor.supp_mk, supp_apply_eq] at ha
        exact hπ a ha)
    map_perm' π x := by induction x; rfl
  }
  (by intro x; induction x; rfl)
