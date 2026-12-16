module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Nominal.Basic.Nominal
public import Nominal.Basic.Map
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Category instances

This file uses the structure from `Mathlib.Algebra.Category.MonCat.Basic`.
-/

open CategoryTheory ConcreteCategory

variable {𝔸 : Type*} [DecidableEq 𝔸]

structure NominalCat.{u} (𝔸 : Type*) [DecidableEq 𝔸] where
  carrier : Type u
  [str : Nominal 𝔸 carrier]

structure LinearCat.{u} (𝔸 : Type*) [DecidableEq 𝔸] where
  carrier : Type u
  [str : Nominal 𝔸 carrier]

attribute [instance] NominalCat.str LinearCat.str

initialize_simps_projections NominalCat (carrier → coe, -str)
initialize_simps_projections LinearCat (carrier → coe, -str)

instance : CoeSort (NominalCat 𝔸) (Type*) :=
  ⟨NominalCat.carrier⟩

instance : CoeSort (LinearCat 𝔸) (Type*) :=
  ⟨LinearCat.carrier⟩

attribute [coe] NominalCat.carrier LinearCat.carrier

abbrev NominalCat.of (α : Type*) [Nominal 𝔸 α] : NominalCat 𝔸 := ⟨α⟩
abbrev LinearCat.of (α : Type*) [Nominal 𝔸 α] : LinearCat 𝔸 := ⟨α⟩

@[ext]
structure NominalCat.Hom.{u} (α β : NominalCat.{u} 𝔸) where
  mk ::
  hom' : α →ₑ[𝔸] β

@[ext]
structure LinearCat.Hom.{u} (α β : LinearCat.{u} 𝔸) where
  mk ::
  hom' : α →ₗ[𝔸] β

instance NominalCat.instCategory : Category (NominalCat 𝔸) where
  Hom X Y := Hom X Y
  id X := ⟨EquivariantMap.refl X⟩
  comp f g := ⟨f.hom'.trans g.hom'⟩

instance LinearCat.instCategory : Category (LinearCat 𝔸) where
  Hom X Y := Hom X Y
  id X := ⟨LinearMap.refl X⟩
  comp f g := ⟨f.hom'.trans g.hom'⟩

instance NominalCat.instConcreteCategory : ConcreteCategory (NominalCat 𝔸) (· →ₑ[𝔸] ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

instance LinearCat.instConcreteCategory : ConcreteCategory (LinearCat 𝔸) (· →ₗ[𝔸] ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

instance {X : NominalCat 𝔸} : Nominal 𝔸 ((forget (NominalCat 𝔸)).obj X) :=
  X.str

instance {X : LinearCat 𝔸} : Nominal 𝔸 ((forget (LinearCat 𝔸)).obj X) :=
  X.str

/-- Turn a morphism in {lean}`NominalCat` back into an {lean}`EquivariantMap`. -/
abbrev NominalCat.Hom.hom {X Y : NominalCat 𝔸} (f : Hom X Y) :=
  ConcreteCategory.hom (C := NominalCat 𝔸) f

/-- Turn a morphism in {lean}`LinearCat` back into a {lean}`LinearMap`. -/
abbrev LinearCat.Hom.hom {X Y : LinearCat 𝔸} (f : Hom X Y) :=
  ConcreteCategory.hom (C := LinearCat 𝔸) f

/-- Typecheck an {lean}`EquivariantMap` as a morphism in {lean}`NominalCat`. -/
abbrev NominalCat.ofHom {X Y : Type _} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    (f : X →ₑ[𝔸] Y) : of (𝔸 := 𝔸) X ⟶ of Y :=
  ConcreteCategory.ofHom (C := NominalCat 𝔸) f

/-- Typecheck a {lean}`LinearMap` as a morphism in {lean}`LinearCat`. -/
abbrev LinearCat.ofHom {X Y : Type _} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    (f : X →ₗ[𝔸] Y) : of (𝔸 := 𝔸) X ⟶ of Y :=
  ConcreteCategory.ofHom (C := LinearCat 𝔸) f

/-- Use the {name}`ConcreteCategory.hom` projection for {attr}`@[simps]` lemmas. -/
def NominalCat.Hom.Simps.hom (α β : NominalCat 𝔸) (f : Hom α β) :=
  f.hom

/-- Use the {name}`ConcreteCategory.hom` projection for {attr}`@[simps]` lemmas. -/
def LinearCat.Hom.Simps.hom (α β : LinearCat 𝔸) (f : Hom α β) :=
  f.hom

initialize_simps_projections NominalCat.Hom (hom' → hom)
initialize_simps_projections LinearCat.Hom (hom' → hom)

/-!
The results below duplicate the {lean}`ConcreteCategory` simp lemmas,
but we can keep them for {tactic}`dsimp`.
-/

lemma NominalCat.coe_id {X : NominalCat 𝔸} : (𝟙 X : X → X) = id := rfl

@[simp]
lemma NominalCat.coe_id' {X : NominalCat 𝔸} : ⇑(EquivariantMap.refl (𝔸 := 𝔸) X) = id := rfl

lemma LinearCat.coe_id {X : LinearCat 𝔸} : (𝟙 X : X → X) = id := rfl

@[simp]
lemma LinearCat.coe_id' {X : LinearCat 𝔸} : ⇑(LinearMap.refl (𝔸 := 𝔸) X) = id := rfl

lemma NominalCat.coe_comp {X Y Z : NominalCat 𝔸} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[simp]
lemma NominalCat.coe_comp' {X Y Z : NominalCat 𝔸} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f.hom.trans g.hom = g ∘ f := rfl

lemma LinearCat.coe_comp {X Y Z : LinearCat 𝔸} {f : X ⟶ Y} {g : Y ⟶ Z} :
    (f ≫ g : X → Z) = g ∘ f := rfl

@[simp]
lemma LinearCat.coe_comp' {X Y Z : LinearCat 𝔸} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f.hom.trans g.hom = g ∘ f := rfl

@[simp]
lemma NominalCat.forget_map {X Y : NominalCat 𝔸} (f : X ⟶ Y) :
    (forget (NominalCat 𝔸)).map f = (f : _ → _) := rfl

@[simp]
lemma LinearCat.forget_map {X Y : LinearCat 𝔸} (f : X ⟶ Y) :
    (forget (LinearCat 𝔸)).map f = (f : _ → _) := rfl

@[ext]
lemma NominalCat.ext {X Y : NominalCat 𝔸} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext]
lemma LinearCat.ext {X Y : LinearCat 𝔸} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

-- This is not `simp` to avoid rewriting in types of terms.
theorem NominalCat.coe_of (M : Type _) [Nominal 𝔸 M] :
    (NominalCat.of (𝔸 := 𝔸) M : Type _) = M := rfl

-- This is not `simp` to avoid rewriting in types of terms.
theorem LinearCat.coe_of (M : Type _) [Nominal 𝔸 M] :
    (LinearCat.of (𝔸 := 𝔸) M : Type _) = M := rfl

@[simp]
lemma NominalCat.hom_id {M : NominalCat 𝔸} : (𝟙 M : M ⟶ M).hom = EquivariantMap.refl M := rfl

@[simp]
lemma LinearCat.hom_id {M : LinearCat 𝔸} : (𝟙 M : M ⟶ M).hom = LinearMap.refl M := rfl

/- Provided for rewriting. -/
lemma NominalCat.id_apply (M : NominalCat 𝔸) (x : M) :
    (𝟙 M : M ⟶ M) x = x := by simp

/- Provided for rewriting. -/
lemma LinearCat.id_apply (M : LinearCat 𝔸) (x : M) :
    (𝟙 M : M ⟶ M) x = x := by simp

@[simp]
lemma NominalCat.hom_comp {M N T : NominalCat 𝔸} (f : M ⟶ N) (g : N ⟶ T) :
    (f ≫ g).hom = f.hom.trans g.hom := rfl

@[simp]
lemma LinearCat.hom_comp {M N T : LinearCat 𝔸} (f : M ⟶ N) (g : N ⟶ T) :
    (f ≫ g).hom = f.hom.trans g.hom := rfl

/- Provided for rewriting. -/
lemma NominalCat.comp_apply {M N T : NominalCat 𝔸} (f : M ⟶ N) (g : N ⟶ T) (x : M) :
    (f ≫ g) x = g (f x) := by simp

/- Provided for rewriting. -/
lemma LinearCat.comp_apply {M N T : LinearCat 𝔸} (f : M ⟶ N) (g : N ⟶ T) (x : M) :
    (f ≫ g) x = g (f x) := by simp

@[ext]
lemma NominalCat.hom_ext {M N : NominalCat 𝔸} {f g : M ⟶ N} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[ext]
lemma LinearCat.hom_ext {M N : LinearCat 𝔸} {f g : M ⟶ N} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp]
lemma NominalCat.hom_ofHom {M N : Type _} [Nominal 𝔸 M] [Nominal 𝔸 N] (f : M →ₑ[𝔸] N) :
    (ofHom f).hom = f := rfl

@[simp]
lemma LinearCat.hom_ofHom {M N : Type _} [Nominal 𝔸 M] [Nominal 𝔸 N] (f : M →ₗ[𝔸] N) :
    (ofHom f).hom = f := rfl

@[simp]
lemma NominalCat.ofHom_hom {M N : NominalCat 𝔸} (f : M ⟶ N) :
    ofHom (Hom.hom f) = f := rfl

@[simp]
lemma LinearCat.ofHom_hom {M N : LinearCat 𝔸} (f : M ⟶ N) :
    ofHom (Hom.hom f) = f := rfl

@[simp]
lemma NominalCat.ofHom_id {M : Type _} [Nominal 𝔸 M] :
    ofHom (EquivariantMap.refl M) = 𝟙 (of (𝔸 := 𝔸) M) := rfl

@[simp]
lemma LinearCat.ofHom_id {M : Type _} [Nominal 𝔸 M] :
    ofHom (LinearMap.refl M) = 𝟙 (of (𝔸 := 𝔸) M) := rfl

@[simp]
lemma NominalCat.ofHom_comp {M N P : Type _} [Nominal 𝔸 M] [Nominal 𝔸 N] [Nominal 𝔸 P]
    (f : M →ₑ[𝔸] N) (g : N →ₑ[𝔸] P) :
    ofHom (f.trans g) = ofHom f ≫ ofHom g :=
  rfl

@[simp]
lemma LinearCat.ofHom_comp {M N P : Type _} [Nominal 𝔸 M] [Nominal 𝔸 N] [Nominal 𝔸 P]
    (f : M →ₗ[𝔸] N) (g : N →ₗ[𝔸] P) :
    ofHom (f.trans g) = ofHom f ≫ ofHom g :=
  rfl

lemma NominalCat.ofHom_apply {X Y : Type _} [Nominal 𝔸 X] [Nominal 𝔸 Y] (f : X →ₑ[𝔸] Y) (x : X) :
    (ofHom f) x = f x := rfl

lemma LinearCat.ofHom_apply {X Y : Type _} [Nominal 𝔸 X] [Nominal 𝔸 Y] (f : X →ₗ[𝔸] Y) (x : X) :
    (ofHom f) x = f x := rfl

lemma NominalCat.inv_hom_apply {M N : NominalCat 𝔸} (e : M ≅ N) (x : M) : e.inv (e.hom x) = x := by
  simp

lemma LinearCat.inv_hom_apply {M N : LinearCat 𝔸} (e : M ≅ N) (x : M) : e.inv (e.hom x) = x := by
  simp

lemma NominalCat.hom_inv_apply {M N : NominalCat 𝔸} (e : M ≅ N) (s : N) : e.hom (e.inv s) = s := by
  simp

lemma LinearCat.hom_inv_apply {M N : LinearCat 𝔸} (e : M ≅ N) (s : N) : e.hom (e.inv s) = s := by
  simp

@[simps]
def NominalCat.mkIso {α β : NominalCat 𝔸} (f : α ≃[𝔸] β) : α ≅ β where
  hom := ofHom f.toEquivariantMap
  inv := ofHom f.symm.toEquivariantMap

@[simps]
def LinearCat.mkIso {α β : LinearCat 𝔸} (f : α ≃[𝔸] β) : α ≅ β where
  hom := ofHom f.toLinearMap
  inv := ofHom f.symm.toLinearMap
