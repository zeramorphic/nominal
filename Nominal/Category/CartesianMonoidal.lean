module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Nominal.Category.Nominal
public import Nominal.Category.Synonyms
public import Nominal.Constructors.ArbitraryProd
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Cartesian monoidal structure

We can define type synonyms to apply the cartesian monoidal structure to our categories
of nominal sets.
-/

open CategoryTheory MonoidalCategory

universe u u₀

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Constructor for {name}`Cart`. -/
@[simps]
def Cart.ofNominal (α : Type*) [Nominal 𝔸 α] : Cart (NominalCat 𝔸) where
  ofCart := .of α

instance : CoeSort (Cart (NominalCat 𝔸)) Type* where
  coe α := α.ofCart

instance (α : Cart (NominalCat 𝔸)) : Nominal 𝔸 α :=
  α.ofCart.str

instance NominalCat.instCartesianMonoidalCategory :
    CartesianMonoidalCategory (Cart (NominalCat.{u} 𝔸)) where
  tensorObj α β := .ofNominal (α × β)
  whiskerLeft _ _ _ f := .cart (ofHom (Prod.secondₑ f.ofCart.hom))
  whiskerRight f _ := .cart (ofHom (Prod.firstₑ f.ofCart.hom))
  tensorUnit := .ofNominal PUnit.{u + 1}
  associator _ _ _ := Cart.mkIso (NominalCat.mkIso Prod.assocₑ)
  leftUnitor _ := Cart.mkIso (NominalCat.mkIso Prod.leftUnitₑ)
  rightUnitor _ := Cart.mkIso (NominalCat.mkIso Prod.rightUnitₑ)
  isTerminalTensorUnit := .ofUniqueHom (λ α ↦ .cart (ofHom PUnit.terminal)) (by aesop)
  fst _ _ := .cart (ofHom Prod.fstₑ)
  snd _ _ := .cart (ofHom Prod.sndₑ)
  tensorProductIsBinaryProduct α β := .mk
    (λ s ↦ .cart (ofHom (Prod.liftₑ
      (Limits.BinaryFan.fst s).ofCart.hom
      (Limits.BinaryFan.snd s).ofCart.hom)))
    (by rintro s ⟨_ | _⟩ <;> rfl)
    (by
      intro s m h
      ext x
      apply Prod.ext
      · exact EquivariantMap.ext_iff.mp (Hom.ext_iff.mp (Cart.ext_iff.mp (h ⟨.left⟩))) x
      · exact EquivariantMap.ext_iff.mp (Hom.ext_iff.mp (Cart.ext_iff.mp (h ⟨.right⟩))) x)

set_option linter.checkUnivs false in
@[simp]
theorem Cart.NominalCat.tensorObj {α β : Cart (NominalCat 𝔸)} :
    (α ⊗ β) = .ofNominal (α × β) :=
  rfl

@[simp]
theorem Cart.NominalCat.tensorUnit :
    𝟙_ (Cart (NominalCat.{u} 𝔸)) = .ofNominal PUnit.{u + 1} :=
  rfl
