module

public import Nominal.Constructors.Cotensor
import Mathlib.Tactic.TypeStar

public section

/-!
# Right adjoint to `A ⅋[𝔸] -`
-/

open symmDiff

variable {𝔸 : Type*} {α β γ : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
    [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]

structure CotensorMap (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸]
    (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] where
  supp' : Finset 𝔸
  toFun : α → β
  map_perm' (π : Finperm 𝔸) (h : ∀ a ∈ supp', π a = a) (x : α) : toFun (π ⬝ x) = π ⬝ toFun x
  map_supp' (x : α) : supp (𝔸 := 𝔸) (toFun x) = supp' ∆ supp x

notation:25 (name := CotensorMapNotation) α " →⅋[" 𝔸:25 "] " β:0 => CotensorMap 𝔸 α β

@[expose]
def CotensorMap.coe (f : α →⅋[𝔸] β) : α → β :=
  f.toFun

instance : CoeFun (α →⅋[𝔸] β) (λ _ ↦ α → β) where
  coe := CotensorMap.coe

run_cmd Lean.Elab.Command.liftTermElabM do
  Lean.Meta.registerCoercion ``CotensorMap.coe
    (some { numArgs := 8, coercee := 7, type := .coeFun })

@[simp]
theorem CotensorMap.toFun_eq_coe (f : α →⅋[𝔸] β) (x : α) :
    f.toFun x = f x :=
  rfl

theorem CotensorMap.ext' (f g : α →⅋[𝔸] β)
    (h₁ : f.supp' = g.supp') (h₂ : ∀ x, f x = g x) : f = g := by
  cases f; cases h₁; cases funext h₂; rfl

instance (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    MulPerm 𝔸 (CotensorMap 𝔸 α β) where
  perm π f := {
    supp' := π ⬝ f.supp'
    toFun x := π ⬝ f (π⁻¹ ⬝ x)
    map_perm' π' hπ' x := by
      have := f.map_perm' (π⁻¹ * π' * π) ?_ (π⁻¹ ⬝ x)
      · simp only [mul_perm, perm_inv_perm, CotensorMap.toFun_eq_coe] at this
        rw [this]
        simp
      · intro a ha
        have := hπ' (π ⬝ a) (by simpa)
        simp only [Finperm.perm_name_eq, Finperm.coe_mul, Function.comp_apply] at this ⊢
        rw [this, Finperm.inv_apply_self]
    map_supp' x := by
      simp only [map_perm]
      erw [f.map_supp' (π⁻¹ ⬝ x)]
      simp only [map_perm, Finset.perm_symmDiff, perm_inv_perm]
  }
  one_perm x := by simp; rfl
  mul_perm π₁ π₂ x := by simp; rfl

@[simp]
theorem CotensorMap.perm_apply (f : α →⅋[𝔸] β) (x : α) (π : Finperm 𝔸) :
    (π ⬝ f) x = π ⬝ f (π⁻¹ ⬝ x) :=
  rfl

@[expose]
def CotensorMap.supp'' : (α →⅋[𝔸] β) →ₗ[𝔸] Finset 𝔸 where
  toFun f := f.supp'
  map_perm' _ _ := rfl
  supports_of_map_supports' f s hs π hπ := by
    simp only [Finset.supports_iff, supp_name_eq, Finset.singleton_subset_iff] at hs
    apply CotensorMap.ext'
    · apply supp_supports
      simp only [Finset.supp_eq, Finset.biUnion_supp_name]
      grind
    · intro x
      simp only [CotensorMap.perm_apply]
      have := f.map_perm' π⁻¹ ?_ x
      · rw [CotensorMap.toFun_eq_coe] at this
        rw [this, CotensorMap.toFun_eq_coe, perm_inv_perm]
      · intro a ha
        conv_lhs => rw [← hπ a (by grind), Finperm.inv_apply_self]

instance (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Nominal 𝔸 (CotensorMap 𝔸 α β) where
  finsupp f := Finsupp.liftNominal (CotensorMap.supp'' (𝔸 := 𝔸)) f.supp' (by simp; rfl)

@[ext]
theorem CotensorMap.ext (f g : α →⅋[𝔸] β)
    (h₁ : supp (𝔸 := 𝔸) f = supp g) (h₂ : ∀ x, f x = g x) : f = g :=
  CotensorMap.ext' f g h₁ h₂

@[simp]
theorem CotensorMap.supp_mk (s : Finset 𝔸) (f : α → β) (h₁ h₂) :
    supp (𝔸 := 𝔸) (⟨s, f, h₁, h₂⟩ : α →⅋[𝔸] β) = s :=
  rfl

@[simp]
theorem CotensorMap.apply_mk (s : Finset 𝔸) (f : α → β) (h₁ h₂) (x : α) :
    (⟨s, f, h₁, h₂⟩ : α →⅋[𝔸] β) x = f x :=
  rfl

theorem CotensorMap.map_perm {f : α →⅋[𝔸] β}
    (π : Finperm 𝔸) (h : ∀ a ∈ supp f, π a = a) (x : α) :
    f (π ⬝ x) = π ⬝ f x :=
  f.map_perm' π h x

theorem CotensorMap.supp_apply_eq (f : α →⅋[𝔸] β) (x : α) :
    supp (𝔸 := 𝔸) (f x) = supp f ∆ supp x :=
  f.map_supp' x

@[expose]
def CotensorMap.eval : α ⅋[𝔸] (α →⅋[𝔸] β) →ₗ[𝔸] β :=
  LinearMap.mkOfSuppEq {
    toFun := Cotensor.lift (λ x ↦ x.2 x.1)
      (by
        rintro ⟨x, f⟩ _ ⟨π, hπ, rfl⟩
        simp only [Prod.perm_mk, perm_apply, inv_perm_perm]
        apply (supp_supports (f x) π _).symm
        rwa [f.supp_apply_eq, symmDiff_comm])
    map_perm' π x := by induction x; simp
  }
  (by intro x; induction x; simp [Cotensor.supp_mk, supp_apply_eq, symmDiff_comm])

@[simp]
theorem CotensorMap.eval_mk (x : α) (f : α →⅋[𝔸] β) :
    eval (Cotensor.mk 𝔸 x f) = f x :=
  rfl

@[expose]
def CotensorMap.curry {F : Type*} [LinearClass F 𝔸 (α ⅋[𝔸] γ) β] (f : F) :
    γ →ₗ[𝔸] α →⅋[𝔸] β :=
  LinearMap.mkOfSuppEq {
    toFun z := {
      supp' := supp z
      toFun x := f (Cotensor.mk 𝔸 x z)
      map_perm' π hπ x := by
        rw [← EquivariantClass.map_perm]
        congr
        exact (supp_supports z π hπ).symm
      map_supp' x := by rw [_root_.supp_apply_eq, Cotensor.supp_mk, symmDiff_comm]
    }
    map_perm' π z := by
      ext x : 1
      · simp
      · simp only [apply_mk, perm_apply, ← EquivariantClass.map_perm, Cotensor.mk_perm,
        perm_inv_perm]
  }
  (by simp)

@[simp]
theorem CotensorMap.curry_supp {F : Type*} [LinearClass F 𝔸 (α ⅋[𝔸] γ) β] (f : F) (z : γ) :
    supp (𝔸 := 𝔸) (curry (𝔸 := 𝔸) f z) = supp z :=
  rfl

@[simp]
theorem CotensorMap.curry_apply {F : Type*} [LinearClass F 𝔸 (α ⅋[𝔸] γ) β]
    (f : F) (z : γ) (x : α) :
    curry f z x = f (Cotensor.mk 𝔸 x z) :=
  rfl

@[expose]
def CotensorMap.uncurry {F : Type*} [LinearClass F 𝔸 γ (α →⅋[𝔸] β)] (f : F) :
    (α ⅋[𝔸] γ) →ₗ[𝔸] β :=
  (Cotensor.second f).trans eval

@[simp]
theorem CotensorMap.uncurry_curry {F : Type*} [LinearClass F 𝔸 (α ⅋[𝔸] γ) β]
    (f : F) (x : α ⅋[𝔸] γ) :
    uncurry (curry (𝔸 := 𝔸) f) x = f x := by
  induction x; rfl

@[simp]
theorem CotensorMap.curry_uncurry {F : Type*} [LinearClass F 𝔸 γ (α →⅋[𝔸] β)] (f : F) (z : γ) :
    curry (uncurry (𝔸 := 𝔸) f) z = f z := by
  ext x : 1
  · simp [_root_.supp_apply_eq]
  · simp [uncurry]

@[expose]
def CotensorMap.curryEquiv : (α ⅋[𝔸] γ →ₗ[𝔸] β) ≃ (γ →ₗ[𝔸] α →⅋[𝔸] β) where
  toFun := curry
  invFun := uncurry
  left_inv _ := by ext : 1; simp
  right_inv _ := by ext : 1; simp

@[simp]
theorem CotensorMap.curryEquiv_apply (f : α ⅋[𝔸] γ →ₗ[𝔸] β) :
    curryEquiv f = curry f :=
  rfl

@[simp]
theorem CotensorMap.curryEquiv_symm_apply (f : γ →ₗ[𝔸] α →⅋[𝔸] β) :
    curryEquiv.symm f = uncurry f :=
  rfl

/-!
## Composition
-/

@[expose]
def CotensorMap.precomp (f : α →ₗ[𝔸] β) :
    (β →⅋[𝔸] γ) →ₗ[𝔸] α →⅋[𝔸] γ :=
  curryEquiv ((Cotensor.first f).trans eval)

@[expose]
def CotensorMap.postcomp (f : β →ₗ[𝔸] γ) :
    (α →⅋[𝔸] β) →ₗ[𝔸] α →⅋[𝔸] γ :=
  curryEquiv (eval.trans f)
