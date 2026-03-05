import Nominal.Basic.Support

/-!
# Pullbacks

Pullbacks in the categories of nominal sets with equivariant and with linear maps
are created in the same way as in Set.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Sort*}

structure Pullback {F G : Type*} [FunLike F α γ] [FunLike G β γ]
    (f : F) (g : G) where
  fst : α
  snd : β
  prop : f fst = g snd

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    (f : F) (g : G) :
    MulPerm 𝔸 (Pullback f g) where
  perm π x := ⟨π ⬝ x.fst, π ⬝ x.snd, by rw [map_perm, map_perm, x.prop]⟩
  one_perm := by simp
  mul_perm := by simp

def Pullback.fstₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} :
    Pullback f g →ₑ[𝔸] α where
  toFun x := x.fst
  map_perm' _ _ := rfl

def Pullback.sndₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} :
    Pullback f g →ₑ[𝔸] β where
  toFun x := x.snd
  map_perm' _ _ := rfl

@[ext]
theorem Pullback.ext [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} (x y : Pullback f g) (h₁ : fstₑ x = fstₑ y) (h₂ : sndₑ x = sndₑ y) :
    x = y := by
  cases x; cases h₁; cases h₂; rfl

instance [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    (f : F) (g : G) :
    Nominal 𝔸 (Pullback f g) where
  finsupp x := {
    supp := supp (Pullback.fstₑ x) ∪ supp (Pullback.sndₑ x)
    supports π hπ := by
      ext <;>
      · rw [map_perm]
        apply supp_supports
        aesop
    isBot s a ha := by
      simp at ha
      have h₁ := supp_subset (Pullback.fstₑ x) (s.apply Pullback.fstₑ).supports
      have h₂ := supp_subset (Pullback.sndₑ x) (s.apply Pullback.sndₑ).supports
      aesop
  }
