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

instance [Infinite 𝔸] [(x : α) → Nominal 𝔸 (β x)] : Nominal 𝔸 ((x : α) × β x) where
  finsupp := Finsupp.liftFinset (λ x ↦ supp x.snd) (λ π z ↦ by erw [map_perm supp π z.snd])
    (by
      intro x π hπ
      ext
      · rfl
      simp only [Sigma.perm_fst, Sigma.perm_snd, heq_eq_eq]
      apply supp_supports
      intro a ha
      exact hπ a ha)

@[simp]
theorem Sigma.supp_eq [Infinite 𝔸] [(x : α) → Nominal 𝔸 (β x)]
    (z : (x : α) × β x) :
    supp (𝔸 := 𝔸) z = supp z.snd :=
  rfl

/-- Transport a {lit}`Σ` type along an equivalence (left-hand side). -/
def Sigma.linearEquiv {α' : Type*}
    [(x : α) → Nominal 𝔸 (β x)] (e : α' ≃ α) :
    (x' : α') × β (e x') ≃[𝔸] (x : α) × β x where
  toFun z := ⟨e z.1, z.2⟩
  invFun z := ⟨e.symm z.1, cast (by rw [Equiv.apply_symm_apply]) z.2⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_perm' π z := rfl

/-- Transport a {lit}`Σ` type along an equivalence (right-hand side). -/
def Sigma.equiv {γ : α → Type*}
    (e : (x : α) → β x ≃ γ x) :
    (x : α) × β x ≃ (x : α) × γ x where
  toFun x := ⟨x.1, e x.1 x.2⟩
  invFun x := ⟨x.1, (e x.1).symm x.2⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Transport a {lit}`Σ` type along a linear equivalence (right-hand side). -/
def Sigma.mapEquiv {γ : α → Type*}
    [(x : α) → Nominal 𝔸 (β x)] [(x : α) → Nominal 𝔸 (γ x)]
    (e : (x : α) → β x ≃[𝔸] γ x) :
    (x : α) × β x ≃[𝔸] (x : α) × γ x where
  toFun x := ⟨x.1, e x.1 x.2⟩
  invFun x := ⟨x.1, (e x.1).symm x.2⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_perm' π x := by
    ext
    · rfl
    simp only [perm_fst, perm_snd, heq_eq_eq]
    exact (e x.fst).map_perm' π x.2

/-- {lit}`Σ` types commute with sums on the left. -/
def Sigma.commutesSumLeft {α α' : Type*} {β : α ⊕ α' → Type*}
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

/-- {lit}`Σ` types commute with sums on the right. -/
def Sigma.commutesSumRight {γ : α → Type*}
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

/-- Associativity for nominal {lit}`Σ` types. -/
def Sigma.sigmaSigma {α : Type*} {β : α → Type*} {γ : (x : α) → β x → Type*}
    [(x : α) → (y : β x) → Nominal 𝔸 (γ x y)] :
    (x : α) × (y : β x) × γ x y ≃[𝔸]
    (x : (x : α) × β x) × γ x.1 x.2 where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  map_perm' := by aesop
