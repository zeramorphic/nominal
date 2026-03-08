import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Nominal.Category.Monoidal
import Nominal.Modal.Discrete
import Nominal.Modal.Codiscrete

/-!
# Equivariant modality

We define the equivariant modality, its monoidal adjunction structure,
and the comonad that it induces.

Let `F : C ⥤ D` be any functor between small categories.
We have a precomposition-by-`F` map `(D ⥤ Type) ⥤ (C ⥤ Type)`.
Since `Type` is complete and cocomplete, we can use
[Kan extensions](https://ncatlab.org/nlab/show/Kan+extension) to build left and
right adjoints to this functor
(c.f. [here](https://ncatlab.org/nlab/show/geometric+morphism#BetweenPresheafToposes)).

In our situation, recall that `Lin` is equivalent to `FinBij 𝔸 ⥤ Type` (and of course,
`Type` itself is equivalent to `Unit ⥤ Type`). Moreover, if we define the functor
`I : Unit ⥤ FinBij 𝔸` by mapping `unit ↦ ∅`, the induced precomposition functor `Lin ⥤ Type`
can be identified with the equivariant modality. Therefore, this modality should have
both adjoints. We give explicit descriptions of these adjoints in this file.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸]

open CategoryTheory

def eqvₑ : NominalCat 𝔸 ⥤ Type _ where
  obj α := Eqv 𝔸 α
  map f := Eqv.map f.hom

def eqvₗ : LinearCat 𝔸 ⥤ Type _ where
  obj α := Eqv 𝔸 α
  map f := Eqv.map f.hom

def discₑ : Type _ ⥤ NominalCat 𝔸 where
  obj α := NominalCat.of (_root_.Discrete α)
  map f := NominalCat.ofHom (Discrete.map f).toEquivariantMap

def discₗ : Type _ ⥤ LinearCat 𝔸 where
  obj α := LinearCat.of (_root_.Discrete α)
  map f := LinearCat.ofHom (Discrete.map f)

def codiscₑ [Infinite 𝔸] : Type _ ⥤ NominalCat 𝔸 where
  obj α := NominalCat.of (_root_.Codiscrete 𝔸 α)
  map f := NominalCat.ofHom (Codiscrete.map f).toEquivariantMap
  map_id _ := by ext x; cases x <;> simp
  map_comp _ _ := by ext x; cases x <;> simp

def codiscₗ [Infinite 𝔸] : Type _ ⥤ LinearCat 𝔸 where
  obj α := LinearCat.of (_root_.Codiscrete 𝔸 α)
  map f := LinearCat.ofHom (Codiscrete.map f)
  map_id _ := by ext x; cases x <;> simp
  map_comp _ _ := by ext x; cases x <;> simp

instance {α : Type*} : _root_.IsDiscrete 𝔸 ((discₑ (𝔸 := 𝔸)).obj α) :=
  inferInstanceAs (_root_.IsDiscrete 𝔸 (_root_.Discrete α))

instance {α : Type*} : _root_.IsDiscrete 𝔸 ((discₗ (𝔸 := 𝔸)).obj α) :=
  inferInstanceAs (_root_.IsDiscrete 𝔸 (_root_.Discrete α))

instance [Infinite 𝔸] : (discₗ (𝔸 := 𝔸)).FullyFaithful where
  preimage {α β} f x := (f (.disc x)).ofDisc

instance [Infinite 𝔸] : (codiscₗ (𝔸 := 𝔸)).FullyFaithful where
  preimage {α β} f := Codiscrete.unmap f.hom
  map_preimage f := by ext x; exact Codiscrete.map_unmap f.hom x

/-- The global sections geometric morphism in the category
of nominal sets and equivariant functions. -/
def eqvAdjₑ : discₑ (𝔸 := 𝔸) ⊣ eqvₑ where
  unit := {
    app α x := ⟨.disc x, λ _ ↦ rfl⟩
  }
  counit := {
    app α := NominalCat.ofHom {
      toFun x := x.ofDisc.val
      map_perm' π x := (x.ofDisc.prop π).symm
    }
  }

def eqvAdjₗ : discₗ (𝔸 := 𝔸) ⊣ eqvₗ where
  unit := {
    app α x := ⟨.disc x, λ _ ↦ rfl⟩
  }
  counit := {
    app α := LinearCat.ofHom {
      toFun x := x.ofDisc.val
      map_perm' π x := (x.ofDisc.prop π).symm
      supports_of_map_supports' := by simp
    }
  }

def codiscAdj [Infinite 𝔸] : eqvₗ (𝔸 := 𝔸) ⊣ codiscₗ :=
  Adjunction.mkOfHomEquiv {
    homEquiv α β := {
      toFun f := LinearCat.ofHom (Codiscrete.lift f)
      invFun f := Codiscrete.unlift f.hom
      left_inv f := by ext x; exact Codiscrete.unlift_lift f x
      right_inv f := by ext x; exact Codiscrete.lift_unlift f.hom x
    }
    homEquiv_naturality_right {α β γ} f g := by ext x; exact Codiscrete.lift_naturality f g x
  }

instance [Infinite 𝔸] : (eqvₑ (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Equiv.toIso {
      toFun x := ⟨.unit, by simp⟩
      invFun x := .unit
    }
    μIso α β := Equiv.toIso {
      toFun x := ⟨⟨x.fst.val, x.snd.val, by simp [Nominal.fresh_iff]⟩,
        λ π ↦ Tensor.ext _ _ (x.fst.prop π) (x.snd.prop π)⟩
      invFun x := (⟨x.val.fst, x.prop.apply Tensor.fst⟩, ⟨x.val.snd, x.prop.apply Tensor.snd⟩)
    }
  }

instance [Infinite 𝔸] : (eqvₑ (𝔸 := 𝔸)).Braided where

instance [Infinite 𝔸] : (eqvₗ (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Equiv.toIso {
      toFun x := ⟨.unit, by simp⟩
      invFun x := .unit
    }
    μIso α β := Equiv.toIso {
      toFun x := ⟨⟨x.fst.val, x.snd.val, by simp [Nominal.fresh_iff]⟩,
        λ π ↦ Tensor.ext _ _ (x.fst.prop π) (x.snd.prop π)⟩
      invFun x := (⟨x.val.fst, x.prop.apply Tensor.fst⟩, ⟨x.val.snd, x.prop.apply Tensor.snd⟩)
    }
  }

instance [Infinite 𝔸] : (eqvₗ (𝔸 := 𝔸)).Braided where

instance [Infinite 𝔸] : (discₑ (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := NominalCat.mkIso {
      toFun := Discrete.disc
      invFun := Discrete.ofDisc
      map_perm' _ _ := rfl
    }
    μIso α β := NominalCat.mkIso {
      toFun x := .disc (x.fst.ofDisc, x.snd.ofDisc)
      invFun x := ⟨.disc x.ofDisc.fst, .disc x.ofDisc.snd, by simp⟩
      map_perm' _ _ := rfl
    }
  }

instance [Infinite 𝔸] : (discₑ (𝔸 := 𝔸)).Braided where

instance [Infinite 𝔸] : (discₗ (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := LinearCat.mkIso {
      toFun := Discrete.disc
      invFun := Discrete.ofDisc
      map_perm' _ _ := rfl
    }
    μIso α β := LinearCat.mkIso {
      toFun x := .disc (x.fst.ofDisc, x.snd.ofDisc)
      invFun x := ⟨.disc x.ofDisc.fst, .disc x.ofDisc.snd, by simp⟩
      map_perm' _ _ := rfl
    }
  }

instance [Infinite 𝔸] : (discₗ (𝔸 := 𝔸)).Braided where

instance [Infinite 𝔸] : (codiscₗ (𝔸 := 𝔸)).LaxMonoidal :=
  codiscAdj.rightAdjointLaxMonoidal

instance [Infinite 𝔸] : (eqvAdjₑ (𝔸 := 𝔸)).IsMonoidal where
instance [Infinite 𝔸] : (eqvAdjₗ (𝔸 := 𝔸)).IsMonoidal where
instance [Infinite 𝔸] : (codiscAdj (𝔸 := 𝔸)).IsMonoidal where

def eqvComonadₑ : Comonad (NominalCat 𝔸) where
  obj α := NominalCat.of (Eqv 𝔸 α)
  map f := NominalCat.ofHom (Eqv.map f.hom).toEquivariantMap
  ε := {
    app α := NominalCat.ofHom Eqv.val.toEquivariantMap
  }
  δ := {
    app α := NominalCat.ofHom Eqv.dup.toEquivariantMap
  }

def eqvComonadₗ : Comonad (LinearCat 𝔸) where
  obj α := LinearCat.of (Eqv 𝔸 α)
  map f := LinearCat.ofHom (Eqv.map f.hom)
  ε := {
    app α := LinearCat.ofHom Eqv.val
  }
  δ := {
    app α := LinearCat.ofHom Eqv.dup
  }

def codiscMonad [Infinite 𝔸] : Monad (LinearCat 𝔸) :=
  codiscAdj.toMonad

theorem codiscMonad_obj [Infinite 𝔸] {α : LinearCat 𝔸} :
    (codiscMonad (𝔸 := 𝔸)).obj α = LinearCat.of (Codiscrete 𝔸 (Eqv 𝔸 α)) :=
  rfl

def eqvCodiscAdj [Infinite 𝔸] :
    eqvComonadₗ.toFunctor ⊣ (codiscMonad (𝔸 := 𝔸)).toFunctor where
  unit := {
    app α := LinearCat.ofHom (Codiscrete.lift Eqv.dup)
    naturality α β f := by ext x; exact Codiscrete.adj_unit_naturality f.hom x
  }
  counit := {
    app α := LinearCat.ofHom (Codiscrete.counit.toLinearMap.trans Eqv.val)
    naturality α β f := by ext x; exact Codiscrete.adj_counit_naturality f.hom x
  }
  left_triangle_components α := by ext x; exact Codiscrete.left_triangle_components x
  right_triangle_components α := by ext x; exact Codiscrete.right_triangle_components x
