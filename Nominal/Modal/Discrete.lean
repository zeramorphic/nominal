module

public import Nominal.Constructors.Discrete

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

def Discrete.map {α β : Sort*} (f : α → β) : Discrete α →ₗ[𝔸] Discrete β where
  toFun x := disc (f x.ofDisc)
  map_perm' := by simp
  supports_of_map_supports' := by simp
