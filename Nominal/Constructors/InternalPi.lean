import Nominal.Basic.Support
import Nominal.Constructors.Pullback

/-!
# Internal `Π` types

In this file, we describe the right adjoint to the base change functor.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Type*} [MulPerm 𝔸 β] [MulPerm 𝔸 γ]

/-- This structure is the internal dependent product type,
which is externally called `Π_g (t : γ → β)`. -/
structure InternalPi [MulPerm 𝔸 α] (g : β →ₗ[𝔸] α) (t : γ →ₗ[𝔸] β) where
  val' : α
  toFun : (b : β) → g b = val' → γ
  toFun_prop : ∀ b h, t (toFun b h) = b

theorem InternalPi.ext' [MulPerm 𝔸 α] {g : β →ₗ[𝔸] α} {t : γ →ₗ[𝔸] β} (f₁ f₂ : InternalPi g t)
    (hv : f₁.val' = f₂.val')
    (hb : ∀ (b : β) (hb₁ : g b = f₁.val') (hb₂ : g b = f₂.val'), f₁.toFun b hb₁ = f₂.toFun b hb₂) :
    f₁ = f₂ := by
  obtain ⟨v₁, f₁, h₁⟩ := f₁
  obtain ⟨v₂, f₂, h₂⟩ := f₂
  cases hv
  cases (show f₁ = f₂ from funext₂ (λ b h ↦ hb b h h))
  rfl

instance [MulPerm 𝔸 α] (g : β →ₗ[𝔸] α) (t : γ →ₗ[𝔸] β) : MulPerm 𝔸 (InternalPi g t) where
  perm π f := {
    val' := π ⬝ f.val'
    toFun b hb := π ⬝ f.toFun (π⁻¹ ⬝ b) (by simpa [inv_perm_eq_iff])
    toFun_prop b hb := by simp [f.toFun_prop]
  }
  one_perm f := by apply InternalPi.ext' <;> simp
  mul_perm π₁ π₂ f := by apply InternalPi.ext' <;> simp

def InternalPi.val [MulPerm 𝔸 α] {g : β →ₗ[𝔸] α} {t : γ →ₗ[𝔸] β} : InternalPi g t →ₗ[𝔸] α where
  toFun f := f.val'
  map_perm' _ _ := rfl
  supports_of_map_supports' f s hs π hπ := by
    apply ext' _ _ (hs π hπ)
    intro b hb₁ hb₂
    change π ⬝ _ = _
    erw [← inv_perm_eq_iff, ← map_perm] at hb₁
    have htb := f.toFun_prop (π⁻¹ ⬝ b) (by simpa [inv_perm_eq_iff])
    have h₁ : Supports s b := supports_of_map_supports g b s (hb₂ ▸ hs)
    have h₂ : Supports s (t (f.toFun (π⁻¹ ⬝ b) (by simpa [inv_perm_eq_iff]))) := by
      rwa [htb, ← h₁ π hπ, inv_perm_perm]
    have h₃ : Supports s (f.toFun (π⁻¹ ⬝ b) _) :=
      supports_of_map_supports t (f.toFun (π⁻¹ ⬝ b) (by simpa [inv_perm_eq_iff])) s h₂
    rw [h₃ π hπ]
    congr
    conv_lhs => rw [← h₁ π hπ, inv_perm_perm]

def InternalPi.coe [MulPerm 𝔸 α] {g : β →ₗ[𝔸] α} {t : γ →ₗ[𝔸] β} (f : InternalPi g t)
    (b : β) (hb : g b = val f) : γ :=
  f.toFun b hb

/-- External application of an internal linear function. -/
instance [MulPerm 𝔸 α] {g : β →ₗ[𝔸] α} {t : γ →ₗ[𝔸] β} : CoeFun (InternalPi g t)
    (λ f ↦ (b : β) → g b = InternalPi.val f → γ) where
  coe := InternalPi.coe

run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.Meta.registerCoercion ``InternalPi.coe
    (some { numArgs := 11, coercee := 10, type := .coeFun })

@[ext]
theorem InternalPi.ext [MulPerm 𝔸 α] {g : β →ₗ[𝔸] α} {t : γ →ₗ[𝔸] β} (f₁ f₂ : InternalPi g t)
    (hv : val f₁ = val f₂)
    (hb : ∀ (b : β) (hb₁ : g b = val f₁) (hb₂ : g b = val f₂), f₁ b hb₁ = f₂ b hb₂) :
    f₁ = f₂ :=
  InternalPi.ext' f₁ f₂ hv hb

@[simp]
theorem InternalPi.prop [MulPerm 𝔸 α] {g : β →ₗ[𝔸] α} {t : γ →ₗ[𝔸] β} (f : InternalPi g t)
    (b : β) (hb : g b = val f) :
    t (f b hb) = b :=
  f.toFun_prop b hb

instance [Infinite 𝔸] [Nominal 𝔸 α] (g : β →ₗ[𝔸] α) (t : γ →ₗ[𝔸] β) :
    Nominal 𝔸 (InternalPi g t) where
  finsupp f := Finsupp.liftNominal InternalPi.val (supp (InternalPi.val f)) rfl
