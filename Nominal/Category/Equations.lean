module

public import Nominal.Structure.Equations
public import Nominal.Category.Graded
public import Nominal.Category.Lafont
public import Nominal.Category.LinearlyDistributive
public import Nominal.Constructors.AddMap
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Equations

Some useful equations relating different types.
-/

universe u u₀
open CategoryTheory ConcreteCategory MonoidalCategory MonoidalClosed

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

/-- $`!(A ⊗ B) ≅ (!{A}) ⊗ (!{B})` -/
def LinearCat.eqvTensor :
    tensor (LinearCat 𝔸) ⋙ eqvComonad.toFunctor ≅
    Functor.prod eqvComonad.toFunctor eqvComonad.toFunctor ⋙ tensor (LinearCat 𝔸) :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso (seely2 A B))
    (by aesop)

/-- $`!{A} ⊗ !{B} ≅ !{A} \& !{B}` -/
def tensorEquivAddProd (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β]
    [IsDiscrete 𝔸 α] [IsDiscrete 𝔸 β] :
    α ⊗[𝔸] β ≃[𝔸] α &[𝔸] β where
  toFun x := ⟨x.fst, x.snd, by simp⟩
  invFun x := ⟨x.fst, x.snd, by simp⟩
  map_perm' π x := by aesop

/-- $`!{A} ⊗ !{B} ≅ !{A} \& !{B}` -/
def LinearCat.eqvTensorEqvAddProd :
    Functor.prod eqvComonad.toFunctor eqvComonad.toFunctor ⋙ tensor (LinearCat 𝔸) ≅
    Functor.prod eqvComonad.toFunctor eqvComonad.toFunctor ⋙ Functor.uncurry.obj addProd :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso (tensorEquivAddProd (Eqv 𝔸 A) (Eqv 𝔸 B)))
    (by aesop)

/-- $`!(A \& B) ≅ (!{A}) \& (!{B})` -/
def AddProd.eqvEquiv (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Eqv 𝔸 (α &[𝔸] β) ≃[𝔸] Eqv 𝔸 α &[𝔸] Eqv 𝔸 β where
  toFun x := ⟨
    ⟨x.val.fst, by rw [equivariant_iff, ← supp_eq_fst, Eqv.supp_val]⟩,
    ⟨x.val.snd, by rw [equivariant_iff, ← supp_eq_snd, Eqv.supp_val]⟩,
    by simp
  ⟩
  invFun x := ⟨⟨x.fst.val, x.snd.val, by simp [supports_iff]⟩,
    λ π ↦ AddProd.ext _ _ (x.fst.prop π) (x.snd.prop π)⟩
  map_perm' := by aesop

/-- $`!(A \& B) ≅ (!{A}) \& (!{B})` -/
def LinearCat.eqvAddProd :
    Functor.uncurry.obj (addProd (𝔸 := 𝔸)) ⋙ eqvComonad.toFunctor ≅
    Functor.prod eqvComonad.toFunctor eqvComonad.toFunctor ⋙ Functor.uncurry.obj addProd :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso (AddProd.eqvEquiv A B))
    (by aesop)

/-- $`!{A} ⊗ !{B} ≅ !{A} ⅋ !{B}` -/
def tensorEquivCotensor (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β]
    [IsDiscrete 𝔸 α] [IsDiscrete 𝔸 β] :
    α ⊗[𝔸] β ≃[𝔸] α ⅋[𝔸] β where
  toFun x := Cotensor.mk 𝔸 x.fst x.snd
  invFun := Cotensor.lift (λ x ↦ ⟨x.fst, x.snd, by simp⟩)
    (by rintro x _ ⟨π, h, rfl⟩; simp)
  left_inv _ := rfl
  right_inv x := by induction x with | h x y => simp
  map_perm' π x := rfl

/-- $`!{A} ⊗ !{B} ≅ !{A} ⅋ !{B}` -/
def LinearCat.tensorEquivCotensor {𝔸 : Type*} [CInfinite 𝔸] [LinearOrder 𝔸] :
    Functor.prod eqvComonad.toFunctor eqvComonad.toFunctor ⋙ tensor (LinearCat 𝔸) ≅
    Functor.prod eqvComonad.toFunctor eqvComonad.toFunctor ⋙ cotensor (LinearCat 𝔸) :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso (_root_.tensorEquivCotensor (Eqv 𝔸 A) (Eqv 𝔸 B)))
    (by aesop)

/-- The coproduct functor on {name}`LinearCat`. -/
@[simps]
def sum : LinearCat.{u} 𝔸 ⥤ LinearCat.{u} 𝔸 ⥤ LinearCat.{u} 𝔸 where
  obj A := {
    obj B := ⟨A ⊕ B⟩
    map f := ⟨Sum.mapₗ (LinearMap.refl _) f.hom⟩
    map_id B := by ext (x | x) <;> rfl
    map_comp f g := by ext (x | x) <;> rfl
  }
  map f := {
    app B := ⟨Sum.mapₗ f.hom (LinearMap.refl _)⟩
    naturality _ _ _ := by ext (x | x) <;> rfl
  }
  map_id B := by ext _ (x | x) <;> rfl
  map_comp f g := by ext _ (x | x) <;> rfl

/-- $`!(A ⊕ B) ≅ !{A} ⊕ !{B}` -/
def Sum.eqvEquiv (α β : Type*) [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Eqv 𝔸 (α ⊕ β) ≃[𝔸] Eqv 𝔸 α ⊕ Eqv 𝔸 β where
  toFun
    | ⟨.inl x, h⟩ => .inl ⟨x, by simpa [equivariant_iff] using h⟩
    | ⟨.inr x, h⟩ => .inr ⟨x, by simpa [equivariant_iff] using h⟩
  invFun
    | .inl ⟨x, h⟩ => ⟨.inl x, by simpa [equivariant_iff] using h⟩
    | .inr ⟨x, h⟩ => ⟨.inr x, by simpa [equivariant_iff] using h⟩
  left_inv _ := by aesop
  right_inv _ := by aesop
  map_perm' := by aesop

/-- $`!(A ⊕ B) ≅ !{A} ⊕ !{B}` -/
def LinearCat.eqvSum :
    Functor.uncurry.obj (sum (𝔸 := 𝔸)) ⋙ eqvComonad.toFunctor ≅
    Functor.prod eqvComonad.toFunctor eqvComonad.toFunctor ⋙ Functor.uncurry.obj sum :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso (Sum.eqvEquiv A B))
    (by intro _ _ _; ext (x | x) <;> aesop)

variable (𝔸) in
/-- The property on objects of {name}`LinearCat` that they are discrete. -/
def LinearCat.Discrete : ObjectProperty (LinearCat.{u} 𝔸) :=
  λ A ↦ IsDiscrete 𝔸 A

variable (𝔸) in
/-- The property on objects of {name}`LinearCat` that they are nonempty and discrete. -/
def LinearCat.NonemptyDiscrete : ObjectProperty (LinearCat.{u} 𝔸) :=
  λ A ↦ Nonempty A ∧ IsDiscrete 𝔸 A

instance (A : (LinearCat.Discrete 𝔸).FullSubcategory) :
    IsDiscrete 𝔸 A.obj :=
  A.property

instance (A : (LinearCat.NonemptyDiscrete 𝔸).FullSubcategory) :
    Nonempty A.obj :=
  A.property.1

instance (A : (LinearCat.NonemptyDiscrete 𝔸).FullSubcategory) :
    IsDiscrete 𝔸 A.obj :=
  A.property.2

/-- $`(!{A}) ⊸ (!{B}) ≅ !((!{A}) ⊸ (!{B}))` -/
def LinearCat.internal1 :
    Functor.prod (NonemptyDiscrete 𝔸).ι.op (Discrete 𝔸).ι ⋙
      Functor.uncurry.obj (internalHom (C := LinearCat 𝔸)) ≅
    Functor.prod (NonemptyDiscrete 𝔸).ι.op (Discrete 𝔸).ι ⋙
      Functor.uncurry.obj (internalHom (C := LinearCat 𝔸)) ⋙
      eqvComonad.toFunctor :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso (InternalLinearMap.eqvEquiv' (α := A.unop.obj) (β := B.obj)).symm)
    (by aesop)

/-- $`!((!{A}) ⊸ (!{B})) ≅ \mathbf{Nom}_=(!{A}, !{B})` -/
def LinearCat.internal2 :
    Functor.prod (NonemptyDiscrete 𝔸).ι.op (Discrete 𝔸).ι ⋙
      Functor.uncurry.obj (internalHom (C := LinearCat 𝔸)) ⋙
      eqvComonad.toFunctor ≅
    Functor.prod (NonemptyDiscrete 𝔸).ι.op (Discrete 𝔸).ι ⋙
      Functor.hom (LinearCat 𝔸) ⋙ discrete :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso
      ((InternalLinearMap.eqvEquiv).trans
        (Discrete.lift (ConcreteCategory.homEquiv (C := LinearCat 𝔸)).symm)))
    (by aesop)

/-- If {lean}`α` and {lean}`β` are discrete types, all functions {lean}`α → β` are
equivariant and linear. -/
def LinearMap.equiv {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] [IsDiscrete 𝔸 α] [IsDiscrete 𝔸 β] :
    (α →ₗ[𝔸] β) ≃ (α → β) where
  toFun f := f
  invFun f := ⟨⟨f, by aesop⟩, by aesop⟩

/-- $`\mathbf{Nom}_=(!{A}, !{B}) ≅ \mathbf{Set}(!{A}, !{B})` -/
def LinearCat.internal3 :
    Functor.prod (NonemptyDiscrete 𝔸).ι.op (Discrete 𝔸).ι ⋙
      Functor.hom (LinearCat 𝔸) ⋙ discrete (𝔸 := 𝔸) ≅
    Functor.prod
        ((NonemptyDiscrete 𝔸).ι.op ⋙ (forget (LinearCat 𝔸)).op)
        ((Discrete 𝔸).ι ⋙ forget (LinearCat 𝔸)) ⋙
      Functor.hom (Type _) ⋙ discrete :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso
      (Discrete.lift ((ConcreteCategory.homEquiv (C := LinearCat 𝔸)).trans
        ((LinearMap.equiv (𝔸 := 𝔸) (α := A.unop.obj) (β := B.obj)).trans
          TypeCat.homEquiv.symm))))
    (by aesop)

/-- The cartesian internal hom functor on {name}`LinearCat`. -/
@[simps]
def addMap : (LinearCat.{max u u₀} 𝔸)ᵒᵖ ⥤ LinearCat.{max u u₀} 𝔸 ⥤ LinearCat.{max u u₀} 𝔸 where
  obj A := {
    obj B := ⟨A.unop →&[𝔸] B⟩
    map {B₁ B₂} f := ⟨AddMap.postcomp f.hom⟩
  }
  map f := {
    app _ := ⟨AddMap.precomp f.unop.hom⟩
  }

/-- $`\mathbf{Set}(!{A}, !{B}) ≅ !((!{B})^(!{A}))` -/
def LinearCat.internal4Aux {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]
    [IsDiscrete 𝔸 α] [IsDiscrete 𝔸 β] :
    _root_.Discrete (α → β) ≃[𝔸] Eqv 𝔸 (α →&[𝔸] β) where
  toFun f := ⟨⟨∅, λ x _ ↦ f.ofDisc x, by simp⟩, by simp [equivariant_iff]⟩
  invFun f := ⟨λ x ↦ f.val x (by simp)⟩
  left_inv _ := rfl
  right_inv _ := by aesop
  map_perm' := by aesop

/-- $`\mathbf{Set}(!{A}, !{B}) ≅ !((!{B})^(!{A}))` -/
def LinearCat.internal4 :
    Functor.prod
        ((NonemptyDiscrete 𝔸).ι.op ⋙ (forget (LinearCat 𝔸)).op)
        ((Discrete 𝔸).ι ⋙ forget (LinearCat 𝔸)) ⋙
      Functor.hom (Type _) ⋙ discrete (𝔸 := 𝔸) ≅
    Functor.prod (NonemptyDiscrete 𝔸).ι.op (Discrete 𝔸).ι ⋙
      Functor.uncurry.obj addMap ⋙ eqvComonad.toFunctor :=
  NatIso.ofComponents
    (λ (A, B) ↦ LinearCat.mkIso ((Discrete.lift TypeCat.homEquiv).trans
      (LinearCat.internal4Aux (α := A.unop.obj) (β := B.obj))))
    (by aesop)

/-- `?(Finset 𝔸) ≃ Finset 𝔸` -/
def GradedR.finsetEquiv :
    GradedR 𝔸 ⟨{0}⟩ (Finset 𝔸) ≃[𝔸] Finset 𝔸 where
  toFun x := x.set
  invFun x := ⟨x, ⟨_, λ _ ↦ x⟩, Iff.rfl, by simp⟩
  left_inv x := by
    apply GradedR.ext
    · rfl
    · apply Part.ext'
      · simp only [x.val_prop]
      · intro h₁ h₂
        have := x.supp_val h₂
        aesop
  right_inv _ := rfl
  map_perm' := by aesop

/-- `?1 ≃ Finset 𝔸` -/
def GradedR.unitEquiv :
    GradedR 𝔸 ⟨{0}⟩ PUnit ≃[𝔸] Finset 𝔸 where
  toFun x := x.set
  invFun x := ⟨x, ⟨_, λ _ ↦ PUnit.unit⟩, Iff.rfl, by aesop⟩
  left_inv x := by
    apply GradedR.ext
    · rfl
    · apply Part.ext'
      · rw [x.val_prop]
      · simp
  right_inv _ := rfl
  map_perm' := by aesop
