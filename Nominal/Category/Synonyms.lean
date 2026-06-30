module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget

@[expose] public section

/-!
# Category synonyms
-/

open CategoryTheory

/-!
## Cart
-/

variable {α : Type*} [Category α]

@[ext]
structure Cart (α : Sort*) where
  cart ::
  ofCart : α

omit [Category α] in
@[simp]
theorem Cart.ofCart_mk (X : α) :
    (⟨X⟩ : Cart α).ofCart = X :=
  rfl

instance : Category (Cart α) where
  Hom X Y := Cart (X.ofCart ⟶ Y.ofCart)
  id X := .cart (𝟙 X.ofCart)
  comp f g := .cart (f.ofCart ≫ g.ofCart)

@[simp]
theorem Cart.hom_def {X Y : Cart α} :
    (X ⟶ Y) = Cart (X.ofCart ⟶ Y.ofCart) :=
  rfl

@[ext]
theorem Cart.hom_ext {X Y : Cart α} {f g : X ⟶ Y}
    (h : f.ofCart = g.ofCart) : f = g :=
  Cart.ext h

@[simp]
theorem Cart.id_def (X : Cart α) :
    𝟙 X = .cart (𝟙 X.ofCart) :=
  rfl

@[simp]
theorem Cart.trans_def {X Y Z : Cart α} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = .cart (f.ofCart ≫ g.ofCart) :=
  rfl

@[simps]
def Cart.mkIso {X Y : Cart α} (f : X.ofCart ≅ Y.ofCart) : X ≅ Y where
  hom := cart f.hom
  inv := cart f.inv
