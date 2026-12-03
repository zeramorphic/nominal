module

public import Nominal.Category.Limits
public import Nominal.Category.Monoidal

@[expose]
public section

/-!
# Lafont category structure

Some theory is taken from mathlib, but extended to the commutative case.
-/

open CategoryTheory MonoidalCategory

universe u₀ u
variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A commutative comonoid structure on an object in a symmetric monoidal category. -/
@[ext]
class CComonStr {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    (A : 𝒞) where
  counit : A ⟶ 𝟙_ 𝒞
  comul : A ⟶ A ⊗ A
  counit_comul (A) : comul ≫ counit ▷ A = (λ_ A).inv := by cat_disch
  comul_counit (A) : comul ≫ A ◁ counit = (ρ_ A).inv := by cat_disch
  comul_assoc (A) : comul ≫ A ◁ comul = comul ≫ (comul ▷ A) ≫ (α_ A A A).hom := by cat_disch
  cocomm (A) : comul ≫ (β_ A A).hom = comul := by cat_disch

notation "Δ" => CComonStr.comul
notation "Δ[" M "]" => CComonStr.comul (A := M)
notation "ε" => CComonStr.counit
notation "ε[" M "]" => CComonStr.counit (A := M)

structure CComon (𝒞 : Type*) [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] where
  A : 𝒞
  [str : CComonStr A]

instance {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {M : CComon 𝒞} : CComonStr M.A :=
  M.str

class IsComonHom {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {M N : 𝒞} [CComonStr M] [CComonStr N] (f : M ⟶ N) : Prop where
  hom_counit (f) : f ≫ ε = ε := by cat_disch
  hom_comul (f) : f ≫ Δ = Δ ≫ (f ⊗ₘ f) := by cat_disch

attribute [simp] IsComonHom.hom_counit
attribute [simp] IsComonHom.hom_comul

@[ext]
structure CComon.Hom {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    (M N : CComon 𝒞) where
  hom : M.A ⟶ N.A
  isComonHom_hom : IsComonHom hom

instance {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    {M N : CComon 𝒞} (f : CComon.Hom M N) : IsComonHom f.hom :=
  f.isComonHom_hom

@[simps]
def CComon.Hom.id {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
    (M : CComon 𝒞) : Hom M M where
  hom := 𝟙 M.A
  isComonHom_hom := {}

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

def CComon.forget (𝒞 : Type*) [Category 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] :
    CComon 𝒞 ⥤ 𝒞 where
  obj M := M.A
  map f := f.hom

class Lafont (𝒞 : Type*) [Category 𝒞]
    [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] [MonoidalClosed 𝒞] : Prop where
  comonAdj : (CComon.forget 𝒞).IsLeftAdjoint

instance : Lafont (LinearCat 𝔸) where
  comonAdj := sorry
