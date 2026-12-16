module

public import Nominal.Constructors.Sum
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Sigma types

In this file, we define the nominal set structure on sigma types.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α : Type*} {β : α → Type*}

instance [(x : α) → MulPerm 𝔸 (β x)] : MulPerm 𝔸 ((x : α) × β x) where
  perm π := Sigma.map id (λ _ y ↦ π ⬝ y)
  one_perm := by aesop
  mul_perm := by aesop

@[simp]
theorem Sigma.perm_fst [(x : α) → MulPerm 𝔸 (β x)] (π : Finperm 𝔸) (z : (x : α) × β x) :
    (π ⬝ z).fst = z.fst :=
  rfl

@[simp]
theorem Sigma.perm_snd [(x : α) → MulPerm 𝔸 (β x)] (π : Finperm 𝔸) (z : (x : α) × β x) :
    (π ⬝ z).snd = π ⬝ z.snd :=
  rfl

def Sigma.supp' [Infinite 𝔸] [(x : α) → Nominal 𝔸 (β x)] :
    (x : α) × β x →ₗ[𝔸] Finset 𝔸 where
  toFun z := supp z.snd
  map_perm' π z := by erw [map_perm supp π z.snd]
  supports_of_map_supports' x s h π hπ := by
    ext; rfl
    simp only [perm_fst, perm_snd, heq_eq_eq]
    apply supp_supports
    intro a ha
    apply hπ a
    apply supp_subset _ h
    aesop

instance [Infinite 𝔸] [(x : α) → Nominal 𝔸 (β x)] : Nominal 𝔸 ((x : α) × β x) where
  finsupp z := Finsupp.liftNominal Sigma.supp' (supp z.snd)
    (by simp [Sigma.supp']; rfl)

@[simp]
theorem Sigma.supp_eq [Infinite 𝔸] [(x : α) → Nominal 𝔸 (β x)]
    (z : (x : α) × β x) :
    supp (𝔸 := 𝔸) z = supp z.snd :=
  rfl

def Sigma.linearEquiv [Infinite 𝔸] {α' : Type*}
    [(x : α) → Nominal 𝔸 (β x)] (e : α' ≃ α) :
    (x' : α') × β (e x') ≃[𝔸] (x : α) × β x where
  toFun z := ⟨e z.1, z.2⟩
  invFun z := ⟨e.symm z.1, cast (by rw [Equiv.apply_symm_apply]) z.2⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_perm' π z := rfl

def Sigma.equiv {γ : α → Type*}
    (e : (x : α) → β x ≃ γ x) :
    (x : α) × β x ≃ (x : α) × γ x where
  toFun x := ⟨x.1, e x.1 x.2⟩
  invFun x := ⟨x.1, (e x.1).symm x.2⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

def Sigma.mapEquiv [Infinite 𝔸] {γ : α → Type*}
    [(x : α) → Nominal 𝔸 (β x)] [(x : α) → Nominal 𝔸 (γ x)]
    (e : (x : α) → β x ≃[𝔸] γ x) :
    (x : α) × β x ≃[𝔸] (x : α) × γ x where
  toFun x := ⟨x.1, e x.1 x.2⟩
  invFun x := ⟨x.1, (e x.1).symm x.2⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_perm' π x := by
    ext; rfl
    simp only [perm_fst, perm_snd, heq_eq_eq]
    exact (e x.fst).map_perm' π x.2

def Sigma.commutesSumLeft [Infinite 𝔸] {α α' : Type*} {β : α ⊕ α' → Type*}
    [(x : _) → Nominal 𝔸 (β x)] :
    (x : α ⊕ α') × β x ≃[𝔸] (x : α) × β (.inl x) ⊕ (x : α') × β (.inr x) where
  toFun
    | ⟨.inl x, y⟩ => .inl ⟨x, y⟩
    | ⟨.inr x, y⟩ => .inr ⟨x, y⟩
  invFun
    | .inl ⟨x, y⟩ => ⟨.inl x, y⟩
    | .inr ⟨x, y⟩ => ⟨.inr x, y⟩
  left_inv := by rintro ⟨x | x, y⟩ <;> rfl
  right_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> rfl
  map_perm' := by aesop

def Sigma.commutesSumRight [Infinite 𝔸] {γ : α → Type*}
    [(x : α) → Nominal 𝔸 (β x)] [(x : α) → Nominal 𝔸 (γ x)] :
    (x : α) × (β x ⊕ γ x) ≃[𝔸] (x : α) × β x ⊕ (x : α) × γ x where
  toFun
    | ⟨x, .inl y⟩ => .inl ⟨x, y⟩
    | ⟨x, .inr y⟩ => .inr ⟨x, y⟩
  invFun
    | .inl ⟨x, y⟩ => ⟨x, .inl y⟩
    | .inr ⟨x, y⟩ => ⟨x, .inr y⟩
  left_inv := by rintro ⟨x, y | y⟩ <;> rfl
  right_inv := by rintro (⟨x, y⟩ | ⟨x, y⟩) <;> rfl
  map_perm' := by aesop

def Sigma.sigmaSigma {α : Type*} {β : α → Type*} {γ : (x : α) → β x → Type*}
    [(x : α) → (y : β x) → Nominal 𝔸 (γ x y)] :
    (x : α) × (y : β x) × γ x y ≃[𝔸]
    (x : (x : α) × β x) × γ x.1 x.2 where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  map_perm' := by aesop
