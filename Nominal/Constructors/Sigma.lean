module

public import Nominal.Basic.Support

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
