module

public import Nominal.Basic.Support

public section

/-!
# Connected components
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Sort*} [MulPerm 𝔸 α]

structure Components' (𝔸 : Type*) (α : Sort*) where
  val : α

instance Components'.instSetoid : Setoid (Components' 𝔸 α) where
  r x y := ∃ π : Finperm 𝔸, π ⬝ x.val = y.val
  iseqv := by
    constructor
    · intro x; use 1; simp
    · rintro x y ⟨π, hπ⟩; use π⁻¹; simp [← hπ]
    · rintro x y z ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩; use π₂ * π₁; simp [hπ₁, hπ₂]

def Components (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) [MulPerm 𝔸 α] :=
  Quotient (Components'.instSetoid (𝔸 := 𝔸) (α := α))

def Components.mk (x : α) : Components 𝔸 α :=
  Quotient.mk' ⟨x⟩

protected theorem Components.sound {x y : α} (h : ∃ π : Finperm 𝔸, π ⬝ x = y) :
    (mk x : Components 𝔸 α) = mk y :=
  Quotient.sound h

protected def Components.lift (f : α → β)
    (h : (a b : α) → (∃ π : Finperm 𝔸, π ⬝ a = b) → f a = f b) :
    Components 𝔸 α → β :=
  Quotient.lift (λ a ↦ f a.val) (λ a b ↦ h a.val b.val)

@[elab_as_elim]
protected theorem Components.inductionOn {motive : Components 𝔸 α → Prop}
    (q : Components 𝔸 α) (h : (a : α) → motive (Components.mk a)) : motive q :=
  Quotient.inductionOn q (λ a ↦ h a.val)
