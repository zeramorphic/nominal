module

public import Nominal.Constructors.Junk
public import Nominal.Category.Monoidal
public import Nominal.Structure.SepMonoid

@[expose] public section

/-!
# Junk adjunction

In this file, we define the junk adjunction between the categories of nominal sets with equivariant
and with linear maps.
-/

open CategoryTheory ConcreteCategory

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]

@[simps]
def linForget : LinearCat 𝔸 ⥤ NominalCat 𝔸 where
  obj α := .of α
  map f := NominalCat.ofHom (f.hom.toEquivariantMap)

@[simps]
def junk : NominalCat 𝔸 ⥤ LinearCat 𝔸 where
  obj α := .of (Junk 𝔸 α)
  map f := LinearCat.ofHom (Junk.map f.hom)
  map_id α := by simp
  map_comp f g := by ext <;> simp

instance : (linForget (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl (NominalCat.of PUnit)
    μIso α β := Iso.refl (NominalCat.of (α ⊗[𝔸] β))
  }

def junkAdj : linForget (𝔸 := 𝔸) ⊣ junk where
  unit := {
    app α := ofHom Junk.unit
    naturality := by
      intro α β f
      ext x
      apply Junk.ext
      · rfl
      · erw [LinearClass.trans_apply, LinearClass.trans_apply, Junk.map_junk,
          LinearMap.toEquivariantMap_apply f.hom, Junk.unit_junk, Junk.unit_val x,
          supp_apply_eq f.hom x, Finset.sdiff_self, Finset.union_empty]
  }
  counit := {
    app α := ofHom Junk.val
  }
  right_triangle_components α := by
    ext x
    apply Junk.ext
    · rfl
    · simp
      erw [LinearCat.hom_ofHom, LinearCat.hom_ofHom, NominalCat.hom_ofHom, Junk.map_junk,
        Junk.unit_val x, Junk.unit_junk x, Finset.union_empty, Junk.supp_eq]
      have := x.fresh
      simp only [Nominal.fresh_iff, Finset.supp_eq, Finset.biUnion_supp_name,
        Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, not_and] at this
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto

instance : (junk (𝔸 := 𝔸)).LaxMonoidal :=
  junkAdj.rightAdjointLaxMonoidal

instance : (junkAdj (𝔸 := 𝔸)).IsMonoidal where
