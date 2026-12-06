module

public import Nominal.Basic.Restrict
public import Nominal.Constructors.AddMap
public import Nominal.Constructors.InternalLinearMap
public import Nominal.Modal.Equivariant
public import Nominal.Modal.Discrete

@[expose]
public section

namespace Examples

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β γ δ : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]

def addMapEquiv : (α →&[𝔸] β) ≃ (s : Finset 𝔸) × (Restrict s α → Restrict s β) where
  toFun f := ⟨supp f, λ x ↦ ⟨f x.val x.prop, f.map_supp_f x.val x.prop⟩⟩
  invFun f := ⟨f.fst, λ x hx ↦ (f.snd ⟨x, hx⟩).val, λ x hx ↦ (f.snd ⟨x, hx⟩).prop⟩

def eqvInternalLinearMapEquiv : (Eqv 𝔸 α →ᵢₗ[𝔸] β) ≃ (s : Finset 𝔸) × (Eqv 𝔸 α → Restrict s β) where
  toFun f := ⟨supp f, λ x ↦ ⟨f x (by simp), by simp⟩⟩
  invFun f := ⟨f.fst, λ x hx ↦ (f.snd x).val,
    (by
      intro x π hπ hx hxπ
      rw [IsDiscrete.perm_eq]
      symm
      apply supp_supports
      rwa [(f.snd x).prop]),
    by simp,
    by intro x hx s hs; rwa [supports_iff, (f.snd x).prop] at hs⟩
