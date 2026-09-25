module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Nominal.Basic.Restrict
public import Nominal.Category.Nominal

@[expose] public section

/-!
# Restrictions of nominal sets
-/

open CategoryTheory ConcreteCategory

universe u u₀

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

def res (s : Finset 𝔸) : LinearCat 𝔸 ⥤ Type _ where
  obj α := Restrict s α
  map f := TypeCat.ofHom (Restrict.map (hom f))

def coresR (s : Finset 𝔸) : Type _ ⥤ LinearCat 𝔸 where
  obj α := .of (CorestrictR s α)
  map f := ofHom (CorestrictR.map (hom f))

def resAdjR (s : Finset 𝔸) : res s ⊣ coresR s where
  unit := {
    app α := ofHom CorestrictR.unit
    naturality {α β} f := by
      ext x
      exact CorestrictR.unit_naturality _ _
  }
  counit := {
    app α := TypeCat.ofHom CorestrictR.counit
    naturality {α β} f := by
      ext x
      exact CorestrictR.counit_naturality _ _
  }
  left_triangle_components α := by
    ext x
    exact CorestrictR.left_triangle _
  right_triangle_components α := by
    ext x
    exact CorestrictR.right_triangle _

def coresL (s : Finset 𝔸) : Type _ ⥤ LinearCat 𝔸 where
  obj α := .of (CorestrictL s α)
  map f := ofHom (CorestrictL.map (hom f))

def resAdjL (s : Finset 𝔸) : coresL s ⊣ res s where
  unit := {
    app α := TypeCat.ofHom CorestrictL.unit
  }
  counit := {
    app α := ofHom CorestrictL.counit
    naturality {α β} f := by
      ext x
      exact CorestrictL.counit_naturality _ _
  }
  left_triangle_components α := by
    ext x
    exact CorestrictL.left_triangle _
  right_triangle_components α := by
    ext x
    exact CorestrictL.right_triangle _
