module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Nominal.Category.Monoidal
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose]
public section

/-!
# Lafont category structure

In this file, we state what a Lafont category is, and prove that $`\mathbf{Nom}_=` is one.

## Implementation notes

Some theory for comonoids is taken from mathlib, but extended to the commutative case.
-/

open CategoryTheory MonoidalCategory

universe u₀ u
variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A commutative comonoid structure on an object in a symmetric monoidal category. -/
@[ext]
class CComonStr {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    (A : 𝒞) where
  /-- The counit. -/
  counit : A ⟶ 𝟙_ 𝒞
  /-- The comultiplication. -/
  comul : A ⟶ A ⊗ A
  counit_comul (A) : comul ≫ counit ▷ A = (λ_ A).inv := by cat_disch
  comul_counit (A) : comul ≫ A ◁ counit = (ρ_ A).inv := by cat_disch
  comul_assoc (A) : comul ≫ A ◁ comul = comul ≫ (comul ▷ A) ≫ (α_ A A A).hom := by cat_disch
  cocomm (A) : comul ≫ (β_ A A).hom = comul := by cat_disch

namespace CComon

@[inherit_doc] scoped notation "Δ" => CComonStr.comul
@[inherit_doc] scoped notation "Δ[" M "]" => CComonStr.comul (A := M)
@[inherit_doc] scoped notation "ε" => CComonStr.counit
@[inherit_doc] scoped notation "ε[" M "]" => CComonStr.counit (A := M)

end CComon

/-- Bundled commutative comonoids in a category {lit}`𝒞`. -/
structure CComon (𝒞 : Type*) [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] where
  /-- The underlying object of a commutative comonoid. -/
  A : 𝒞
  /-- The commutative comonoid structure. -/
  [str : CComonStr A]

instance {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {M : CComon 𝒞} : CComonStr M.A :=
  M.str

open scoped CComon in
/-- A proposition-valued typeclass that asserts that a morphism between comonoid objects
is in fact a comonoid morphism. -/
class IsComonHom {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {M N : 𝒞} [CComonStr M] [CComonStr N] (f : M ⟶ N) : Prop where
  hom_counit (f) : f ≫ ε = ε := by cat_disch
  hom_comul (f) : f ≫ Δ = Δ ≫ (f ⊗ₘ f) := by cat_disch

attribute [simp] IsComonHom.hom_counit
attribute [simp] IsComonHom.hom_comul

/-- Bundled comonoid morphisms. -/
@[ext]
structure CComon.Hom {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    (M N : CComon 𝒞) where
  /-- The underlying morphism of objects. -/
  hom : M.A ⟶ N.A
  isComonHom_hom : IsComonHom hom

instance {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {M N : CComon 𝒞} (f : CComon.Hom M N) : IsComonHom f.hom :=
  f.isComonHom_hom

/-- The identity comonoid morphism. -/
@[simps]
def CComon.Hom.id {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    (M : CComon 𝒞) : Hom M M where
  hom := 𝟙 M.A
  isComonHom_hom := {}

/-- The composite of comonoid morphisms. -/
@[simps]
def CComon.Hom.comp {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {M N O : CComon 𝒞} (f : Hom M N) (g : Hom N O) : Hom M O where
  hom := f.hom ≫ g.hom
  isComonHom_hom := {
    hom_comul := by
      rw [Category.assoc, IsComonHom.hom_comul, ← Category.assoc, IsComonHom.hom_comul]
      simp
  }

instance (𝒞 : Type*) [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] :
    Category (CComon 𝒞) where
  Hom := CComon.Hom
  id := CComon.Hom.id
  comp := CComon.Hom.comp

/-- The forgetful functor from the category of commutative comonoids on {lean}`𝒞` to
{lean}`𝒞` itself. -/
def CComon.forget (𝒞 : Type*) [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] :
    CComon 𝒞 ⥤ 𝒞 where
  obj M := M.A
  map f := f.hom

/-- A monoidal closed category is called _Lafont_ if the forgetful functor
{lean}`CComon 𝒞 ⥤ 𝒞` is a left adjoint. This is a prop-valued typeclass. -/
class Lafont (𝒞 : Type*) [Category 𝒞]
    [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [MonoidalClosed 𝒞] : Prop where
  comonAdj : (CComon.forget 𝒞).IsLeftAdjoint

instance (A : Type (max u u₀)) : CComonStr (LinearCat.of (𝔸 := 𝔸) (_root_.Discrete A)) where
  counit := ⟨⟨λ _ ↦ PUnit.unit, by aesop⟩, by aesop⟩
  comul := ⟨⟨λ x ↦ ⟨x, x, by aesop⟩, by aesop⟩, by aesop⟩

instance (A : CComon (LinearCat.{max u₀ u} 𝔸)) : _root_.IsDiscrete 𝔸 A.A := by
  constructor
  intro π x
  have := supp_apply_eq A.str.counit.hom x
  simp only [LinearCat.tensorUnit, IsDiscrete.supp_eq] at this
  apply supp_supports
  simp [← this]

/-- The diagonal map on discrete nominal sets. -/
def diag (A : LinearCat.{max u₀ u} 𝔸) [IsDiscrete 𝔸 A] : A ⟶ A ⊗ A :=
  ⟨{
    toFun x := ⟨x, x, (IsDiscrete.fresh_left _ _).mpr ⟨_, supp_supports _⟩⟩
    map_perm' := by simp
    supports_of_map_supports' := by simp
  }⟩

open scoped CComon in
@[simp]
theorem LinearCat.Δ_eq (A : CComon (LinearCat.{max u₀ u} 𝔸)) :
    Δ[A.A] = diag A.A := by
  apply Hom.ext
  apply LinearMap.ext
  intro x
  apply Tensor.ext
  · simp only [tensorObj, diag, LinearMap.mk_map, EquivariantMap.mk_map, Tensor.fst_mk]
    exact congr_arg Tensor.fst (LinearMap.ext_iff.mp (Hom.ext_iff.mp A.str.comul_counit) x)
  · simp only [tensorObj, diag, LinearMap.mk_map, EquivariantMap.mk_map, Tensor.snd_mk]
    exact congr_arg Tensor.snd (LinearMap.ext_iff.mp (Hom.ext_iff.mp A.str.counit_comul) x)

/-- Every type has exactly one commutative comonoid nominal set structure on it. -/
def LinearCat.ccomonEquiv : CComon (LinearCat.{max u₀ u} 𝔸) ≌ Type (max u u₀) where
  functor := CComon.forget (LinearCat.{max u₀ u} 𝔸) ⋙ forget (LinearCat.{max u₀ u} 𝔸)
  inverse := {
    obj A := ⟨⟨_root_.Discrete A⟩⟩
    map f := ⟨⟨Discrete.map f.hom.toFun⟩, by aesop, by aesop⟩
  }
  unitIso := NatIso.ofComponents
    (λ A ↦ {
      hom := {
        hom := (LinearCat.mkIso (α := ⟨_root_.Discrete A.A⟩) Discrete.discreteEquiv).inv,
        isComonHom_hom := ⟨by aesop, by erw [Δ_eq, Δ_eq]; rfl⟩
      }
      inv := {
        hom := (LinearCat.mkIso (α := ⟨_root_.Discrete A.A⟩) Discrete.discreteEquiv).hom,
        isComonHom_hom := ⟨by aesop, by erw [Δ_eq, Δ_eq]; rfl⟩
      }
    })
    (by aesop)
  counitIso := NatIso.ofComponents
    (λ A ↦ Equiv.toIso Discrete.equiv)
    (by aesop)
  functor_unitIso_comp := by aesop

/-- Turn a type into its discrete nominal set. -/
def LinearCat.discrete : Type (max u₀ u) ⥤ LinearCat.{max u₀ u} 𝔸 where
  obj α := ⟨_root_.Discrete α⟩
  map {X Y} f := ⟨Discrete.map (𝔸 := 𝔸) f⟩

instance {α : Type (max u₀ u)} :
    _root_.IsDiscrete 𝔸 ((LinearCat.discrete (𝔸 := 𝔸)).obj α) :=
  inferInstanceAs (_root_.IsDiscrete 𝔸 (_root_.Discrete α))

/-- Turn a nominal set into its type of equivariant elements. -/
def LinearCat.eqv : LinearCat.{max u₀ u} 𝔸 ⥤ Type (max u₀ u) where
  obj α := Eqv 𝔸 α
  map {X Y} f := TypeCat.ofHom (Eqv.map f.hom)

/-- The discrete-equivariant adjunction. -/
def LinearCat.eqvAdjL : discrete.{u₀, u} ⊣ eqv (𝔸 := 𝔸) where
  unit := {
    app α := TypeCat.ofHom (λ x ↦ ⟨.disc x, IsDiscrete.equivariant _⟩)
  }
  counit := {
    app α := ⟨LinearMap.mkOfSuppEq
      ⟨λ x ↦ x.ofDisc.val, by
        intro π x
        simp only [Functor.id_obj, Functor.comp_obj, IsDiscrete.perm_eq]
        symm
        apply supp_supports
        erw [Eqv.supp_val]
        simp⟩
      (by intro x; erw [Eqv.supp_val]; simp)⟩
  }

instance : _root_.IsDiscrete 𝔸 ↑(𝟙_ (LinearCat 𝔸)) where
  perm_eq _ _ := rfl

instance : (LinearCat.discrete.{u₀, u} (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := LinearCat.mkIso (_root_.Discrete.discreteEquiv.symm)
    μIso A B := LinearCat.mkIso {
      toFun x := ⟨x.fst.ofDisc, x.snd.ofDisc⟩
      invFun x := ⟨.disc x.ofDisc.fst, .disc x.ofDisc.snd,
        (IsDiscrete.fresh_left _ _).mpr ⟨_, supp_supports _⟩⟩
      map_perm' := by aesop
    }
  }

instance : (LinearCat.eqv.{u₀, u} (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Equiv.toIso {
      toFun _ := ⟨PUnit.unit, by simp⟩
      invFun _ := PUnit.unit
    }
    μIso A B := Equiv.toIso {
      toFun x := ⟨
        ⟨x.fst.val, x.snd.val,
          by rw [Nominal.fresh_iff, x.fst.prop.supp_eq_empty, Finset.empty_inter]⟩,
        λ π ↦ Tensor.ext _ _ (by simp [x.fst.prop π]) (by simp [x.snd.prop π])⟩
      invFun x := ⟨
        ⟨x.val.fst, λ π ↦ congr_arg Tensor.fst (x.prop π)⟩,
        ⟨x.val.snd, λ π ↦ congr_arg Tensor.snd (x.prop π)⟩⟩
    }
  }

instance : (LinearCat.eqvAdjL.{u₀, u} (𝔸 := 𝔸)).IsMonoidal where

instance : (LinearCat.discrete.{u₀, u} (𝔸 := 𝔸)).IsLeftAdjoint where
  exists_rightAdjoint := ⟨LinearCat.eqv, ⟨LinearCat.eqvAdjL⟩⟩

/-- {lit}`!` is a comonad on $`\mathbf{Nom}_=`. -/
@[simps]
def LinearCat.eqvComonad : Comonad (LinearCat.{u} (𝔸 := 𝔸)) where
  obj α := ⟨Eqv 𝔸 α⟩
  map {X Y} f := ⟨Eqv.map f.hom⟩
  ε := ⟨λ A ↦ ⟨Eqv.val⟩, by aesop⟩
  δ := ⟨λ A ↦ ⟨Eqv.dup⟩, by aesop⟩

instance {α : LinearCat 𝔸} :
    _root_.IsDiscrete 𝔸 ((LinearCat.eqvComonad (𝔸 := 𝔸)).obj α) :=
  inferInstanceAs (_root_.IsDiscrete 𝔸 (Eqv 𝔸 α))

/-- The two definitions of the {lit}`!` comonad (from the discrete-equivariant adjunction,
and the direct definition) coincide. -/
def LinearCat.eqvIso : LinearCat.eqvAdjL.toComonad ≅ LinearCat.eqvComonad (𝔸 := 𝔸) :=
  ComonadIso.mk (NatIso.ofComponents
    (λ A ↦ LinearCat.mkIso (_root_.Discrete.discreteEquiv (α := Eqv 𝔸 A)))
    (by aesop))

instance : Coreflective (LinearCat.discrete.{u₀, u} (𝔸 := 𝔸)) where
  map_injective {A B} f g h := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congr_arg (λ y ↦ (y.hom (.disc x)).ofDisc) h
  map_surjective {A B} f := ⟨TypeCat.ofHom (λ a ↦ (f (.disc a)).ofDisc), by aesop⟩
  R := LinearCat.eqv
  adj := LinearCat.eqvAdjL

instance instComonadicLeftAdjointDiscrete :
    ComonadicLeftAdjoint (LinearCat.discrete.{u₀, u} (𝔸 := 𝔸)) :=
  inferInstance

/-- The functor {name}`LinearCat.discrete` lifts through the forgetful functor
{lit}`CComon (LinearCat 𝔸) ⥤ LinearCat 𝔸`; that's precisely the definition of
{lit}`LinearCat.ccomonEquiv.inverse`. -/
def LinearCat.ccomonEquivIso :
    (LinearCat.ccomonEquiv.{u₀, u}.inverse ⋙ CComon.forget (LinearCat 𝔸)) ≅
    LinearCat.discrete :=
  Iso.refl _

/-- The co-Kleisli category for {lit}`!` is equivalent to {lit}`Type`. -/
def LinearCat.cokleisliEquiv :
    Cokleisli (LinearCat.eqvComonad.{u₀, u} (𝔸 := 𝔸)) ≌ Type u where
  functor := {
    obj A := Eqv 𝔸 A.of
    map f := TypeCat.ofHom (λ a ↦ Eqv.map f.of.hom (Eqv.dup a))
  }
  inverse := {
    obj A := Cokleisli.mk _ ⟨_root_.Discrete A⟩
    map f := ⟨⟨Eqv.equiv.toLinearMap.trans (Discrete.map f)⟩⟩
  }
  unitIso := NatIso.ofComponents
    (λ A ↦ {
      hom := ⟨⟨Discrete.discreteEquiv.symm.toLinearMap⟩⟩
      inv := ⟨⟨Eqv.val.trans (Discrete.discreteEquiv.toLinearMap.trans Eqv.val)⟩⟩
    }) (by aesop)
  counitIso := NatIso.ofComponents
    (λ A ↦ Equiv.toIso {
      toFun x := x.val.ofDisc
      invFun x := ⟨.disc x, by simp⟩
    }) (by aesop)

/-- $`\mathbf{Nom}_=` is a Lafont category! -/
instance : Lafont (LinearCat 𝔸) where
  comonAdj :=
    (Functor.isLeftAdjoint_comp_iff_right
      (LinearCat.ccomonEquiv (𝔸 := 𝔸)).inverse
      (CComon.forget (LinearCat 𝔸))).mp
    (Functor.isLeftAdjoint_of_iso LinearCat.ccomonEquivIso.symm)
