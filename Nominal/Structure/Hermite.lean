module

public import Nominal.Constructors.Tensor
public import Nominal.Constructors.Cotensor
public import Nominal.Constructors.Sigma

public section

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β : Type*} [Nominal 𝔸 α]

def TensorPower'.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (α : Type u) [Nominal 𝔸 α] :
    ℕ → (β : Type u) × Nominal 𝔸 β
  | 0 => ⟨PUnit, inferInstance⟩
  | n + 1 =>
    letI := (TensorPower' 𝔸 α n).2
    ⟨(TensorPower' 𝔸 α n).1 ⊗[𝔸] α, inferInstance⟩

/-- The `n`th tensor-power of a nominal set `α`. -/
abbrev TensorPower.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α : Type u) [Nominal 𝔸 α] (n : ℕ) : Type u :=
  (TensorPower' 𝔸 α n).1

instance (n : ℕ) : Nominal 𝔸 (TensorPower 𝔸 α n) :=
  (TensorPower' 𝔸 α n).2

@[inherit_doc] notation:100 α:100 " ^⊗[" 𝔸 "] " n:101 => TensorPower 𝔸 α n

def CotensorPower'.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (α : Type u) [Nominal 𝔸 α] :
    ℕ → (β : Type u) × Nominal 𝔸 β
  | 0 => ⟨PUnit, inferInstance⟩
  | n + 1 =>
    letI := (CotensorPower' 𝔸 α n).2
    ⟨(CotensorPower' 𝔸 α n).1 ⅋[𝔸] α, inferInstance⟩

/-- The `n`th cotensor-power of a nominal set `α`. -/
abbrev CotensorPower.{u} (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α : Type u) [Nominal 𝔸 α] (n : ℕ) : Type u :=
  (CotensorPower' 𝔸 α n).1

instance (n : ℕ) : Nominal 𝔸 (CotensorPower 𝔸 α n) :=
  (CotensorPower' 𝔸 α n).2

@[inherit_doc] notation:100 α:100 " ^⅋[" 𝔸 "] " n:101 => CotensorPower 𝔸 α n

namespace Hermite

/-- The modified Hermite polynomial coefficients.
Concretely, `h n k` is the coefficient of `x^k` in the
modified Hermite polynomial of degree `n`. -/
def h : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ => 0
  | n + 1, 0 => h n 1
  | n + 1, k + 1 => h n k + (k + 2) * h n (k + 2)

structure HermiteIndex (n : ℕ) : Type _ where
  k : Fin (n + 1)
  i : Fin (h n k)

variable (𝔸) in
abbrev ParAtoms (n : ℕ) := (t : HermiteIndex n) × 𝔸 ^⊗[𝔸] t.k

def hermiteZero : PUnit ≃[𝔸] ParAtoms 𝔸 0 where
  toFun _ := ⟨⟨0, (0 : Fin 1)⟩, PUnit.unit⟩
  invFun _ := PUnit.unit
  right_inv := by
    rintro ⟨⟨k, i⟩, a⟩
    cases Fin.eq_zero k
    cases Fin.eq_zero i
    rfl
  map_perm' := by aesop

def ParAtoms.succ {n : ℕ} : ParAtoms 𝔸 n ⅋[𝔸] 𝔸 ≃[𝔸] ParAtoms 𝔸 (n + 1) :=
  Cotensor.commutesSigma.trans _

def hermiteSucc {n : ℕ} (f : 𝔸 ^⅋[𝔸] n ≃[𝔸] ParAtoms 𝔸 n) :
    (𝔸 ^⅋[𝔸] n) ⅋[𝔸] 𝔸 ≃[𝔸] ParAtoms 𝔸 (n + 1) :=
  (Cotensor.mapEquiv f (LinearEquiv.refl 𝔸)).trans ParAtoms.succ

def hermite : (n : ℕ) → 𝔸 ^⅋[𝔸] n ≃[𝔸] ParAtoms 𝔸 n
  | 0 => hermiteZero
  | n + 1 => hermiteSucc (hermite n)

end Hermite
