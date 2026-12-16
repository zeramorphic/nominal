module

public import Nominal.Constructors.Discrete
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Discrete modality
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

@[ext]
structure Discrete (α : Sort*) where
  disc ::
  ofDisc : α

instance {α : Sort*} : Nominal 𝔸 (Discrete α) := discreteNominal 𝔸 (Discrete α)
instance {α : Sort*} : IsDiscrete 𝔸 (Discrete α) := discreteNominal_isDiscrete

@[expose]
def Discrete.map {α β : Type*} (f : α → β) : Discrete α →ₗ[𝔸] Discrete β where
  toFun x := disc (f x.ofDisc)
  map_perm' := by simp
  supports_of_map_supports' := by simp

@[expose]
def Discrete.lift {α β : Type*} (e : α ≃ β) :
    Discrete α ≃[𝔸] Discrete β where
  toFun x := .disc (e x.ofDisc)
  invFun x := .disc (e.symm x.ofDisc)
  left_inv _ := by aesop
  right_inv _ := by aesop
  map_perm' _ _ := by rfl

@[expose]
def Discrete.equiv {α : Type*} :
    Discrete α ≃ α where
  toFun := Discrete.ofDisc
  invFun := Discrete.disc

@[expose]
def Discrete.discreteEquiv {α : Type*} [MulPerm 𝔸 α] [IsDiscrete 𝔸 α] :
    Discrete α ≃[𝔸] α where
  toFun := Discrete.ofDisc
  invFun := Discrete.disc
  map_perm' := by simp
