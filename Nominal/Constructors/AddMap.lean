import Nominal.Constructors.AddProd

/-!
# Right adjoint to additive product

In this file we construct the right adjoint to the additive product `α &[𝔸] (-)`.
Its elements are called *additive maps*.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Sort*} [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]

/-- The type of additive maps from `α` to `β`.
Such a map consists of a support `s`, together with an `s`-supported map from
the `s`-supported elements of `α` to the `s`-supported elements of `β`.
We could write this in such a way that `α` and `β` need not be nominal,
but it's more of a hassle to do so. -/
structure AddMap (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Sort*) [Nominal 𝔸 α] [Nominal 𝔸 β] where
  supp' : Finset 𝔸
  toFun (x : α) : supp x = supp' → β
  map_perm' (x : α) (π : Finperm 𝔸) (hπ : ∀ a ∈ supp', π a = a)
    (hx₁ : supp x = supp') (hx₂ : supp (π ⬝ x) = supp') :
    toFun (π ⬝ x) hx₂ = π ⬝ toFun x hx₁
  map_supp' (x : α) (hx : supp x = supp') :
    supp (toFun x hx) = supp'

notation:25 (name := AddMapNotation) α " →&[" 𝔸:25 "] " β:0 => AddMap 𝔸 α β
