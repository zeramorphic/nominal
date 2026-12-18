module

public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Nominal.Constructors.Junk
public import Nominal.Category.Limits
public import Nominal.Category.Monoidal
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.CategoryTheory.Limits.Connected

@[expose] public section

/-!
# Junk adjunction

In this file, we define the junk adjunction between the categories of nominal sets with equivariant
and with linear maps.
-/

open CategoryTheory ConcreteCategory

universe u u₀ u₁ u₂ v₁ v₂
variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The forgetful functor `$\mathbf{Nom}_= → \mathbf{Nom}`. -/
@[simps]
def linForget : LinearCat 𝔸 ⥤ NominalCat 𝔸 where
  obj α := .of α
  map f := NominalCat.ofHom (f.hom.toEquivariantMap)

/-- The junk functor `$\mathbf{Nom} → \mathbf{Nom}_=`. -/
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

/-- The junk adjunction. -/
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
    · simp only [Functor.id_obj, Functor.comp_obj, junk_map, LinearCat.hom_id,
        LinearMap.refl_apply]
      change Junk.junk (Junk.map Junk.val (Junk.unit x)) = Junk.junk x
      ext a
      erw [Junk.map_junk]
      simp only [Junk.unit_val, Junk.unit_junk, Finset.union_empty, Finset.mem_sdiff]
      erw [Junk.supp_eq]
      rw [Finset.mem_union]
      constructor
      · tauto
      · intro ha
        refine ⟨Or.inr ha, ?_⟩
        intro ha'
        have := x.fresh
        rw [Nominal.fresh_iff, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_ne] at this
        exact this a ha' a (by simpa using ha) rfl

instance : (junk (𝔸 := 𝔸)).LaxMonoidal :=
  junkAdj.rightAdjointLaxMonoidal

instance : (junkAdj (𝔸 := 𝔸)).IsMonoidal where

/-- Connected limits are created in $`\mathbf{Nom}_=` as in $`\mathbf{Nom}`. -/
def NominalCat.connectedLimitIsLimit
    {J : Type v₁} [Inhabited J] [Category.{v₂} J] [IsConnected J]
    (K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸) :
    Limits.IsLimit (linForget.mapCone (LinearCat.limit.{u} K)) where
  lift s := ⟨λ x ↦ ⟨supp (s.π.app default x), λ j ↦ s.π.app j x,
        λ j₁ j₂ f ↦ EquivariantMap.ext_iff.mp (NominalCat.hom_ext_iff.mp (s.w f)) x,
        λ j ↦ by
          refine Finset.eq_of_veq (congrArg Finset.val
            (CategoryTheory.induct_on_objects
              (p := {j : J | supp (𝔸 := 𝔸) (s.π.app j x) = supp (s.π.app default x)})
              rfl ?_ j))
          intro j₁ j₂ f
          simp only [Functor.comp_obj, Functor.const_obj_obj, Set.mem_ofPred_eq, ← s.w f,
            Functor.comp_map, linForget_map]
          change _ ↔ supp (K.map f _) = _
          erw [supp_apply_eq (K.map f).hom ((s.π.app j₁).hom' x)]
          rfl⟩,
      λ π x ↦ by aesop⟩
  fac s j := rfl
  uniq s m h := by
    ext x : 2
    apply LinearCat.Limit.ext
    · change (m x).supp' = supp (s.π.app default x)
      rw [((m x).get'_supp default).symm]
      rw [← h]
      rfl
    · intro j
      change (m x).get' j = (hom (s.π.app j)) x
      rw [← h j]
      rfl

instance instPreservesConnectedLimits
    (J : Type v₁) [Category.{v₂} J] [IsConnected J] :
    Limits.PreservesLimitsOfShape J (linForget.{u₀, max u u₀ v₁ v₂} (𝔸 := 𝔸)) where
  preservesLimit {K} :=
    Limits.preservesLimit_of_preserves_limit_cone (t := LinearCat.limit.{u} K)
    (LinearCat.limitIsLimit K)
    (letI : Inhabited J := ⟨Classical.arbitrary J⟩; NominalCat.connectedLimitIsLimit K)

instance : (linForget (𝔸 := 𝔸)).ReflectsIsomorphisms where
  reflects {A B} := by
    rintro ⟨f⟩ ⟨g, hg₁, hg₂⟩
    rw [NominalCat.Hom.ext_iff, EquivariantMap.ext_iff] at hg₁ hg₂
    exact (LinearCat.mkIso (𝔸 := 𝔸) ⟨f.toEquivariantMap, g, hg₁, hg₂⟩).isIso_hom

instance : Comonad.PreservesLimitOfIsCoreflexivePair (linForget.{u₀, max u u₀} (𝔸 := 𝔸)) where
  out _ _ _ _ _ :=
    (instPreservesConnectedLimits (J := Limits.WalkingParallelPair) (𝔸 := 𝔸)).preservesLimit

instance instLinForgetComonadic : ComonadicLeftAdjoint (linForget (𝔸 := 𝔸)) :=
  Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms junkAdj
