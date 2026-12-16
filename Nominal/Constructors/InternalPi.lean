module

public import Nominal.Constructors.Pullback
import Mathlib.Tactic.TypeStar

public section

/-!
# Internal {kw (of := PiNotation.piNotation)}`Π` types

In this file, we describe the right adjoint to the base change functor.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Type*} [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {G T : Type*}

/-- This structure is the internal dependent product type,
which is externally called `Π_g (t : γ → β)`. -/
structure InternalPi [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    (g : G) (t : T) where
  val' : α
  toFun : (b : β) → g b = val' → γ
  toFun_prop : ∀ b h, t (toFun b h) = b

theorem InternalPi.ext' [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (f₁ f₂ : InternalPi g t)
    (hv : f₁.val' = f₂.val')
    (hb : ∀ (b : β) (hb₁ : g b = f₁.val') (hb₂ : g b = f₂.val'), f₁.toFun b hb₁ = f₂.toFun b hb₂) :
    f₁ = f₂ := by
  obtain ⟨v₁, f₁, h₁⟩ := f₁
  obtain ⟨v₂, f₂, h₂⟩ := f₂
  cases hv
  cases (show f₁ = f₂ from funext₂ (λ b h ↦ hb b h h))
  rfl

instance [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β] (g : G) (t : T) :
    MulPerm 𝔸 (InternalPi g t) where
  perm π f := {
    val' := π ⬝ f.val'
    toFun b hb := π ⬝ f.toFun (π⁻¹ ⬝ b) (by simpa [inv_perm_eq_iff])
    toFun_prop b hb := by simp [f.toFun_prop]
  }
  one_perm f := by apply InternalPi.ext' <;> simp
  mul_perm π₁ π₂ f := by apply InternalPi.ext' <;> simp

@[expose]
def InternalPi.val [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β] {g : G} {t : T} :
    InternalPi g t →ₗ[𝔸] α where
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

@[simp]
theorem InternalPi.val_mk [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (a : α) (f hf) :
    val (⟨a, f, hf⟩ : InternalPi g t) = a :=
  rfl

@[simp]
theorem InternalPi.val_perm [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (f : InternalPi g t) (π : Finperm 𝔸) :
    val (π ⬝ f) = π ⬝ val f :=
  rfl

@[expose]
def InternalPi.coe [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (f : InternalPi g t)
    (b : β) (hb : g b = val f) : γ :=
  f.toFun b hb

/-- External application of an internal dependent function. -/
instance [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β] {g : G} {t : T} :
    CoeFun (InternalPi g t)
    (λ f ↦ (b : β) → g b = InternalPi.val f → γ) where
  coe := InternalPi.coe

run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.Meta.registerCoercion ``InternalPi.coe
    (some { numArgs := 15, coercee := 14, type := .coeFun })

@[simp]
theorem InternalPi.mk_apply [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (a : α) (f hf b hb) :
    (⟨a, f, hf⟩ : InternalPi g t) b hb = f b hb :=
  rfl

@[simp]
theorem InternalPi.perm_apply [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (f : InternalPi g t) (π : Finperm 𝔸) (b : β) (hb : g b = val (π ⬝ f)) :
    (π ⬝ f) b hb = π ⬝ f (π⁻¹ ⬝ b) (by simp_all) :=
  rfl

@[ext]
theorem InternalPi.ext [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (f₁ f₂ : InternalPi g t) (hv : val f₁ = val f₂)
    (hb : ∀ (b : β) (hb₁ : g b = val f₁) (hb₂ : g b = val f₂), f₁ b hb₁ = f₂ b hb₂) :
    f₁ = f₂ :=
  InternalPi.ext' f₁ f₂ hv hb

@[simp]
theorem InternalPi.prop [MulPerm 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    {g : G} {t : T} (f : InternalPi g t) (b : β) (hb : g b = val f) :
    t (f b hb) = b :=
  f.toFun_prop b hb

instance [Infinite 𝔸] [Nominal 𝔸 α] [LinearClass G 𝔸 β α] [LinearClass T 𝔸 γ β]
    (g : G) (t : T) :
    Nominal 𝔸 (InternalPi g t) where
  finsupp f := Finsupp.liftNominal InternalPi.val (supp (InternalPi.val f)) rfl

def InternalPi.unit [MulPerm 𝔸 α]
    [LinearClass G 𝔸 β α] (g : G)
    {U : Type*} {ζ : Type*} [MulPerm 𝔸 ζ] [LinearClass U 𝔸 ζ α] (u : U) :
    ζ →ₗ[𝔸] InternalPi g (Pullback.fstₗ (f := g) (g := u)) where
  toFun z := {
    val' := u z
    toFun b hb := ⟨b, z, hb⟩
    toFun_prop _ _ := rfl
  }
  map_perm' π x := by
    ext
    · change u (π ⬝ x) = π ⬝ (u x)
      simp
    · simp
    · simp
      rfl
  supports_of_map_supports' z s hs := by
    have : Supports s (u z) := hs.apply val
    rwa [Supports.apply_iff] at this

def InternalPi.counit [MulPerm 𝔸 α]
    [LinearClass G 𝔸 β α] (g : G)
    {U : Type*} {ζ : Type*} [MulPerm 𝔸 ζ] [LinearClass U 𝔸 ζ β] (u : U) :
    Pullback g (InternalPi.val (g := g) (t := u)) →ₗ[𝔸] ζ where
  toFun x := (Pullback.sndₗ x) (Pullback.fstₗ x) (Pullback.propₗ x)
  map_perm' π x := by simp
  supports_of_map_supports' x s hs := by
    have h₁ : Supports s (Pullback.fstₗ x) := by
      intro π hπ
      rw [← (Pullback.sndₗ x).prop (Pullback.fstₗ x), ← map_perm, hs π hπ]
    have h₂ : Supports s (Pullback.sndₗ x) := by rw [Supports.apply_iff] at h₁ ⊢; assumption
    intro π hπ
    ext : 1
    · exact h₁ π hπ
    · exact h₂ π hπ
