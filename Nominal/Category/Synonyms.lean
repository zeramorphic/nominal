module

public import Mathlib.CategoryTheory.Iso
import Aesop.Main
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.TypeStar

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

/-!
## Cotensor
-/

@[ext]
structure Cot (α : Sort*) where
  cot ::
  ofCot : α

omit [Category α] in
@[simp]
theorem Cot.ofCot_mk (X : α) :
    (⟨X⟩ : Cot α).ofCot = X :=
  rfl

instance : Category (Cot α) where
  Hom X Y := Cot (X.ofCot ⟶ Y.ofCot)
  id X := .cot (𝟙 X.ofCot)
  comp f g := .cot (f.ofCot ≫ g.ofCot)

@[simp]
theorem Cot.hom_def {X Y : Cot α} :
    (X ⟶ Y) = Cot (X.ofCot ⟶ Y.ofCot) :=
  rfl

@[ext]
theorem Cot.hom_ext {X Y : Cot α} {f g : X ⟶ Y}
    (h : f.ofCot = g.ofCot) : f = g :=
  Cot.ext h

@[simp]
theorem Cot.id_def (X : Cot α) :
    𝟙 X = .cot (𝟙 X.ofCot) :=
  rfl

@[simp]
theorem Cot.trans_def {X Y Z : Cot α} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = .cot (f.ofCot ≫ g.ofCot) :=
  rfl

@[simps]
def Cot.mkIso {X Y : Cot α} (f : X.ofCot ≅ Y.ofCot) : X ≅ Y where
  hom := cot f.hom
  inv := cot f.inv

@[simps]
def Cot.ofIso {X Y : Cot α} (f : X ≅ Y) : X.ofCot ≅ Y.ofCot where
  hom := f.hom.ofCot
  inv := f.inv.ofCot
  hom_inv_id := congr_arg Cot.ofCot f.hom_inv_id
  inv_hom_id := congr_arg Cot.ofCot f.inv_hom_id
