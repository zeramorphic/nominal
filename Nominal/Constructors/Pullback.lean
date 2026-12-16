module

public import Nominal.Basic.Support
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Pullbacks

Pullbacks in the categories of nominal sets with equivariant and with linear maps
are created in the same way as in Set.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Type*}

structure Pullback {F G : Type*} [FunLike F α γ] [FunLike G β γ]
    (f : F) (g : G) where
  fst : α
  snd : β
  prop' : f fst = g snd

instance [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    (f : F) (g : G) :
    MulPerm 𝔸 (Pullback f g) where
  perm π x := ⟨π ⬝ x.fst, π ⬝ x.snd, by rw [map_perm, map_perm, x.prop']⟩
  one_perm := by simp
  mul_perm := by simp

@[expose]
def Pullback.fstₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} :
    Pullback f g →ₑ[𝔸] α where
  toFun x := x.fst
  map_perm' _ _ := rfl

@[simp]
theorem Pullback.fstₑ_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} (x : α) (y : β) (h : f x = g y) :
    fstₑ (⟨x, y, h⟩ : Pullback f g) = x :=
  rfl

@[expose]
def Pullback.sndₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} :
    Pullback f g →ₑ[𝔸] β where
  toFun x := x.snd
  map_perm' _ _ := rfl

@[simp]
theorem Pullback.sndₑ_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} (x : α) (y : β) (h : f x = g y) :
    sndₑ (⟨x, y, h⟩ : Pullback f g) = y :=
  rfl

theorem Pullback.propₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} (x : Pullback f g) :
    f (fstₑ x) = g (sndₑ x) :=
  x.prop'

@[ext 100]
theorem Pullback.extₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} (x y : Pullback f g) (h₁ : fstₑ x = fstₑ y) (h₂ : sndₑ x = sndₑ y) :
    x = y := by
  cases x; cases h₁; cases h₂; rfl

theorem Pullback.supportsₑ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} {x : Pullback f g}
    (s : Finset 𝔸) (h₁ : Supports s (fstₑ x)) (h₂ : Supports s (sndₑ x)) :
    Supports s x := by
  intro π hπ
  ext
  · simp [h₁ π hπ]
  · simp [h₂ π hπ]

/-- If {lean}`g` is linear, {name}`fst` is linear.
Note that it's {lean}`g` not {lean}`f` we're making the assumption on! -/
@[expose]
def Pullback.fstₗ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [LinearClass G 𝔸 β γ]
    {f : F} {g : G} :
    Pullback f g →ₗ[𝔸] α where
  toFun x := x.fst
  map_perm' _ _ := rfl
  supports_of_map_supports' x s hs := by
    apply supportsₑ s hs
    have := hs.apply f
    rw [x.prop'] at this
    exact supports_of_map_supports g _ s this

@[expose]
def Pullback.sndₗ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [LinearClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} :
    Pullback f g →ₗ[𝔸] β where
  toFun x := x.snd
  map_perm' _ _ := rfl
  supports_of_map_supports' x s hs := by
    apply supportsₑ s _ hs
    have := hs.apply g
    rw [← x.prop'] at this
    exact supports_of_map_supports f _ s this

@[simp]
theorem Pullback.fstₗ_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α γ] [LinearClass G 𝔸 β γ]
    {f : F} {g : G} (x : α) (y : β) (h : f x = g y) :
    fstₗ (⟨x, y, h⟩ : Pullback f g) = x :=
  rfl

@[simp]
theorem Pullback.sndₗ_mk [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [LinearClass F 𝔸 α γ] [EquivariantClass G 𝔸 β γ]
    {f : F} {g : G} (x : α) (y : β) (h : f x = g y) :
    sndₗ (⟨x, y, h⟩ : Pullback f g) = y :=
  rfl

theorem Pullback.propₗ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 β γ]
    {f : F} {g : G} (x : Pullback f g) :
    f (fstₗ x) = g (sndₗ x) :=
  x.prop'

@[ext]
theorem Pullback.extₗ [MulPerm 𝔸 α] [MulPerm 𝔸 β] [MulPerm 𝔸 γ]
    {F G : Type*} [LinearClass F 𝔸 α γ] [LinearClass G 𝔸 β γ]
    {f : F} {g : G} (x y : Pullback f g) (h₁ : fstₗ x = fstₗ y) (h₂ : sndₗ x = sndₗ y) :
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
