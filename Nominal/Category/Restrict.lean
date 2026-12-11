module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.PEmpty
public import Nominal.Basic.Restrict
public import Nominal.Category.Limits
public import Nominal.Constructors.Discrete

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

theorem resAdjR' : ¬(coresR.{u₀, u} (∅ : Finset 𝔸)).IsLeftAdjoint := by
  intro
  have : Limits.IsInitial (C := LinearCat.{max u u₀} 𝔸) ⟨PEmpty⟩ :=
    Limits.IsInitial.ofUniqueHom
      (λ A ↦ ⟨⟨PEmpty.elim, λ _ x ↦ x.elim⟩, λ x ↦ x.elim⟩)
      (λ A f ↦ LinearCat.hom_ext (LinearMap.ext (λ x ↦ x.elim)))
  have := (CategoryTheory.Limits.PreservesInitial.iso (coresR.{u₀, u} (∅ : Finset 𝔸))).trans
    (Limits.initialIsoIsInitial this)
  have := Iso.toEquiv ((forget (LinearCat 𝔸)).mapIso this)
  dsimp only [ToType, coresR] at this
  apply this.isEmpty.elim'
  have a : 𝔸 := (inferInstance : Nonempty 𝔸).some
  use {a}
  intro h
  have := h.toEquiv.isEmpty
  simp at this

theorem resAdjL' : ¬(coresL.{u₀, u₀} (∅ : Finset 𝔸)).IsRightAdjoint := by
  intro
  have : Limits.IsTerminal (C := LinearCat 𝔸) ⟨Finset 𝔸⟩ :=
    Limits.IsTerminal.ofUniqueHom (λ A ↦ ⟨supp⟩) (λ A f ↦ LinearCat.hom_ext (eq_supp _))
  have := ((coresL.{u₀, u₀} (∅ : Finset 𝔸)).mapIso Limits.Types.terminalIso.symm).trans
    ((CategoryTheory.Limits.PreservesTerminal.iso (coresL.{u₀, u₀} (∅ : Finset 𝔸))).trans
      (Limits.terminalIsoIsTerminal this))
  have := Iso.toEquiv ((forget (LinearCat 𝔸)).mapIso this)
  dsimp only [ToType, coresL] at this
  have subsingleton : Subsingleton (CorestrictL (𝔸 := 𝔸) ∅ PUnit.{u₀ + 1}) := by
    constructor
    rintro ⟨⟨⟩, s, hs⟩ ⟨⟨⟩, t, ht⟩
    cases hs.empty
    cases ht.empty
    simp
    exact FinpermBij.eq_of_empty hs ht
  have a : 𝔸 := (inferInstance : Nonempty 𝔸).some
  have x := this.symm.subsingleton.elim ∅ {a}
  exact (Finset.singleton_nonempty a).ne_empty x.symm
