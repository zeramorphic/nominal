module

public import Nominal.Basic.Support
public import Nominal.Constructors.Function

@[expose] public section

/-!
# Resource sets

We define the notion of a *resource set*, and show that they are exactly equal to nominal sets.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β : Sort*}

class Resourced (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*) [MulPerm 𝔸 α] where
  res : α → Finset 𝔸
  res_mapPerm (π : Finperm 𝔸) (x : α) : res (π ⬝ x) = π ⬝ res x
  perm_eq_of_notMem_res (x : α) (a b : 𝔸) :
    a ∉ res x → b ∉ res x → Finperm.swap a b ⬝ x = x

omit [Infinite 𝔸] in
theorem Resourced.supports [MulPerm 𝔸 α] [Resourced 𝔸 α] (x : α) :
    Supports (𝔸 := 𝔸) (res x) x := by
  rw [Finperm.supports_iff']
  exact perm_eq_of_notMem_res x

def Resourced.resₑ [MulPerm 𝔸 α] [Resourced 𝔸 α] : α →ₑ[𝔸] Finset 𝔸 where
  toFun := res
  map_perm' := res_mapPerm

@[implicit_reducible]
def Resourced.nominal [MulPerm 𝔸 α] [Resourced 𝔸 α] :
    Nominal 𝔸 α where
  finsupp x := {
    supp := res x
    supports := supports x
    isBot s := by
      have := supp_subset (𝔸 := 𝔸) (res x) (s.supports.apply resₑ)
      rwa [Finset.supp_eq, Finset.biUnion_supp_name] at this
  }

@[implicit_reducible]
def Nominal.resourced [Nominal 𝔸 α] :
    Resourced 𝔸 α where
  res := supp
  res_mapPerm := by simp
  perm_eq_of_notMem_res x := by
    rw [← Finperm.supports_iff']
    exact supp_supports x
