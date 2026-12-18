module

public import Nominal.Category.Monoidal
public import Nominal.Category.Synonyms
public import Nominal.Structure.TensorCotensor
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Linearly distributive categories

We prove that $`\mathbf{Nom}_=` is linearly distributive,
c.f. {cite "cockett1997"}[Cockett and Seely, _Weakly distributive categories_].
-/

open CategoryTheory MonoidalCategory

namespace AltMonoidalCategory

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategoryStruct (Cot 𝒞)]

/-- The alternative tensor product {lit}`⅋`. -/
abbrev tensorObj (X Y : 𝒞) : 𝒞 :=
  Cot.ofCot (MonoidalCategoryStruct.tensorObj (Cot.cot X) (Cot.cot Y))

/-- Left whiskering for the alternative tensor product {lit}`⅋`. -/
abbrev whiskerLeft (X : 𝒞) {Y₁ Y₂ : 𝒞} (f : Y₁ ⟶ Y₂) : tensorObj X Y₁ ⟶ tensorObj X Y₂ :=
  Cot.ofCot (MonoidalCategoryStruct.whiskerLeft (Cot.cot X) (Cot.cot f))

/-- Right whiskering for the alternative tensor product {lit}`⅋`. -/
abbrev whiskerRight {X₁ X₂ : 𝒞} (f : X₁ ⟶ X₂) (Y : 𝒞) : tensorObj X₁ Y ⟶ tensorObj X₂ Y :=
  Cot.ofCot (MonoidalCategoryStruct.whiskerRight (Cot.cot f) (Cot.cot Y))

/-- Bifunctoriality of the alternative tensor product {lit}`⅋`. -/
abbrev tensorHom {X₁ Y₁ X₂ Y₂ : 𝒞} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  Cot.ofCot (MonoidalCategoryStruct.tensorHom (X₁ := Cot.cot X₁) (Cot.cot f) (Cot.cot g))

variable (𝒞) in
/-- Unit for the alternative tensor product {lit}`⅋`. -/
abbrev tensorUnit : 𝒞 :=
  Cot.ofCot (MonoidalCategoryStruct.tensorUnit (Cot 𝒞))

/-- Associator for the alternative tensor product {lit}`⅋`. -/
abbrev associator : ∀ X Y Z : 𝒞, tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  λ X Y Z ↦ Cot.ofIso (MonoidalCategoryStruct.associator (Cot.cot X) (Cot.cot Y) (Cot.cot Z))

/-- Left unitor for the alternative tensor product {lit}`⅋`. -/
abbrev leftUnitor : ∀ X : 𝒞, tensorObj (tensorUnit 𝒞) X ≅ X :=
  λ X ↦ Cot.ofIso (MonoidalCategoryStruct.leftUnitor (Cot.cot X))

/-- Right unitor for the alternative tensor product {lit}`⅋`. -/
abbrev rightUnitor : ∀ X : 𝒞, tensorObj X (tensorUnit 𝒞) ≅ X :=
  λ X ↦ Cot.ofIso (MonoidalCategoryStruct.rightUnitor (Cot.cot X))

/-- Braiding for the alternative tensor product {lit}`⅋`. -/
abbrev braiding {𝒞 : Type*} [Category 𝒞] [MonoidalCategory (Cot 𝒞)] [BraidedCategory (Cot 𝒞)] :
    ∀ X Y : 𝒞, tensorObj X Y ≅ tensorObj Y X :=
  λ X Y ↦ Cot.ofIso (BraidedCategory.braiding (Cot.cot X) (Cot.cot Y))

@[inherit_doc] scoped infixr:70 " ⅋ " => tensorObj
@[inherit_doc] scoped infixr:81 " ◁' " => whiskerLeft
@[inherit_doc] scoped infixl:81 " ▷' " => whiskerRight
@[inherit_doc] scoped infixr:70 " ⅋ₘ " => tensorHom
@[inherit_doc] scoped notation "𝟙' " C:arg => tensorUnit C
@[inherit_doc] scoped notation "α'" => associator
@[inherit_doc] scoped notation "λ'" => leftUnitor
@[inherit_doc] scoped notation "ρ'" => rightUnitor
@[inherit_doc] scoped notation "β'" => braiding

end AltMonoidalCategory

open AltMonoidalCategory

/-- The cotensor bifunctor {lit}`⅋`. -/
@[simps]
def cotensor (𝒞 : Type*) [Category 𝒞] [MonoidalCategory (Cot 𝒞)] :
    𝒞 × 𝒞 ⥤ 𝒞 where
  obj X := X.fst ⅋ X.snd
  map f := f.fst ⅋ₘ f.snd
  map_id X := congr_arg Cot.ofCot
    ((tensor (Cot 𝒞)).map_id (Cot.cot X.fst, Cot.cot X.snd))
  map_comp {X Y Z} f g := congr_arg Cot.ofCot
    ((tensor (Cot 𝒞)).map_comp
      (X := (Cot.cot X.fst, Cot.cot X.snd))
      (Y := (Cot.cot Y.fst, Cot.cot Y.snd))
      (Z := (Cot.cot Z.fst, Cot.cot Z.snd))
      (Cot.cot f.fst, Cot.cot f.snd) (Cot.cot g.fst, Cot.cot g.snd))

/--
A *linearly distributive* category is one that admits two monoidal structures with a
distribution between them. They are used to model full intuitionistic linear logic.

We use a symmetric version of the definition from
{cite "cockett1997"}[Cockett and Seely, _Weakly distributive categories_].
Concretely, we only write the equations for $`δ_L^L`, and derive the others.
-/
class LinearlyDistributive (𝒞 : Type*)
    [Category 𝒞] [MonoidalCategory 𝒞] [MonoidalCategory (Cot 𝒞)]
    [SymmetricCategory 𝒞] [SymmetricCategory (Cot 𝒞)] where
  /-- The linear distributor. -/
  distributor (A B C : 𝒞) : A ⊗ (B ⅋ C) ⟶ (A ⊗ B) ⅋ C
  distributor_naturality {A A' B B' C C' : 𝒞} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
      distributor A B C ≫ ((f ⊗ₘ g) ⅋ₘ h) = (f ⊗ₘ (g ⅋ₘ h)) ≫ distributor A' B' C'
  /-- Cockett-Seely axiom 5. -/
  distributor_leftUnitor {A B : 𝒞} :
    distributor (𝟙_ 𝒞) A B ≫ ((λ_ A).hom ▷' B) = (λ_ (A ⅋ B)).hom
  /-- Cockett-Seely axiom 8. -/
  distributor_rightUnitor {A B : 𝒞} :
    distributor A B (𝟙' 𝒞) ≫ (ρ' (A ⊗ B)).hom = A ◁ (ρ' B).hom
  /-- Cockett-Seely axiom 9. -/
  distributor_assocTensor {A B C D : 𝒞} :
    distributor (A ⊗ B) C D ≫ ((α_ A B C).hom ▷' D) =
    (α_ A B (C ⅋ D)).hom ≫ (A ◁ distributor B C D) ≫ distributor A (B ⊗ C) D
  /-- Cockett-Seely axiom 12. -/
  distributor_assocCotensor {A B C D : 𝒞} :
    distributor A (B ⅋ C) D ≫ (distributor A B C ▷' D) ≫ (α' (A ⊗ B) C D).hom =
    (A ◁ (α' B C D).hom) ≫ distributor A B (C ⅋ D)

/-- Definition 6.2 from
"Proof Theory for Full Intuitionistic Linear Logic, Bilinear Logic, and Mix Categories",
Cockett and Seely, 1997. -/
class Mix (𝒞 : Type*)
    [Category 𝒞] [MonoidalCategory 𝒞] [MonoidalCategory (Cot 𝒞)]
    [SymmetricCategory 𝒞] [SymmetricCategory (Cot 𝒞)]
    [LinearlyDistributive 𝒞] where
  /-- The mix morphism. -/
  mix (𝒞) : 𝟙' 𝒞 ⟶ 𝟙_ 𝒞
  mix_property {A B : 𝒞} :
    (A ◁ (λ' B).inv) ≫ (A ◁ (mix ▷' B)) ≫
    LinearlyDistributive.distributor A (𝟙_ 𝒞) B ≫ ((ρ_ A).hom ▷' B) =
    ((ρ' A).inv ▷ B) ≫ ((A ◁' mix) ▷ B) ≫
    (β_ (A ⅋ 𝟙_ 𝒞) B).hom ≫ (B ◁ (β' A (𝟙_ 𝒞)).hom) ≫
    LinearlyDistributive.distributor B (𝟙_ 𝒞) A ≫
    (β' (B ⊗ 𝟙_ 𝒞) A).hom ≫ (A ◁' (ρ_ B).hom)

/-- Definition 6.5 from ibid. -/
class Isomix (𝒞 : Type*)
    [Category 𝒞] [MonoidalCategory 𝒞] [MonoidalCategory (Cot 𝒞)]
    [SymmetricCategory 𝒞] [SymmetricCategory (Cot 𝒞)] [LinearlyDistributive 𝒞] [Mix 𝒞] : Prop where
  mix_isIso : IsIso (Mix.mix 𝒞)

universe u u₀
open CategoryTheory ConcreteCategory

variable {𝔸 : Type u₀} [CInfinite 𝔸] [LinearOrder 𝔸]

namespace Cotensor

@[simps]
instance : MonoidalCategory (Cot (LinearCat.{u} 𝔸)) where
  tensorObj A B := Cot.cot ⟨A.ofCot ⅋[𝔸] B.ofCot⟩
  tensorUnit := Cot.cot ⟨PUnit⟩
  whiskerLeft A B₁ B₂ f := Cot.cot ⟨Cotensor.second f.ofCot.hom⟩
  whiskerRight {A₁ A₂} f B := Cot.cot ⟨Cotensor.first f.ofCot.hom⟩
  associator A B C := Cot.mkIso (LinearCat.mkIso Cotensor.assoc)
  leftUnitor A := Cot.mkIso (LinearCat.mkIso Cotensor.leftUnit)
  rightUnitor A := Cot.mkIso (LinearCat.mkIso Cotensor.rightUnit)
  tensorHom f g := Cot.cot ⟨Cotensor.map f.ofCot.hom g.ofCot.hom⟩
  tensorHom_def := by intros; ext x; induction x using Cotensor.inductionOn; rfl
  id_tensorHom_id := by intros; ext x; induction x using Cotensor.inductionOn; rfl
  tensorHom_comp_tensorHom := by intros; ext x; induction x using Cotensor.inductionOn; rfl
  associator_naturality {A₁ A₂ A₃ B₁ B₂ B₃} f g h := by
    ext x
    induction x using Cotensor.inductionOn with | h x z =>
    induction x using Cotensor.inductionFresh (𝔸 := 𝔸) (supp z) with | h x y hz =>
    rw [Finset.disjoint_iff_inter_eq_empty] at hz
    erw [Cotensor.assoc_mk]
    · simp only [Cot.ofCot_mk, Cot.trans_def, Cot.mkIso_hom_ofCot, LinearCat.mkIso_hom,
        LinearCat.hom_comp, hom_ofHom, LinearMap.trans_def, LinearClass.trans_apply,
        LinearEquiv.toLinearMap_apply]
      erw [Cotensor.assoc_mk (by grind)]
      rfl
    · rw [supp_apply_eq, supp_apply_eq, supp_apply_eq]
      grind
  pentagon A B C D := by
    ext x
    induction x using Cotensor.inductionOn with | h x w =>
    induction x using Cotensor.inductionFresh (𝔸 := 𝔸) (supp w) with | h x z hw =>
    induction x using Cotensor.inductionFresh (𝔸 := 𝔸) (supp w ∪ supp z) with | h x y hz =>
    change Cotensor.second Cotensor.assoc.toLinearMap
      (Cotensor.assoc (Cotensor.first Cotensor.assoc.toLinearMap _)) =
      Cotensor.assoc (Cotensor.assoc _)
    simp only [Cot.ofCot_mk, Cotensor.supp_mk, Finset.disjoint_iff_inter_eq_empty,
      Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, Finset.mem_symmDiff, not_and,
      disjoint_sup_left] at hw hz
    erw [Cotensor.assoc_mk, Cotensor.assoc_mk, Cotensor.first_mk,
      Cotensor.assoc_mk, Cotensor.assoc_mk, Cotensor.second_mk, Cotensor.assoc_mk]
    · grind
    · simp only [Cotensor.supp_mk, Finset.inter_assoc, Finset.eq_empty_iff_forall_notMem,
        Finset.mem_inter, Finset.mem_symmDiff, not_and]
      grind
    · grind
    · simp only [Cotensor.supp_mk, Finset.inter_assoc, Finset.eq_empty_iff_forall_notMem,
        Finset.mem_inter, Finset.mem_symmDiff, not_and]
      grind
    · simp only [Cotensor.supp_mk, Finset.inter_assoc, Finset.eq_empty_iff_forall_notMem,
        Finset.mem_inter, Finset.mem_symmDiff, not_and]
      grind
  leftUnitor_naturality := by intros; ext x; induction x using Cotensor.inductionOn; rfl
  rightUnitor_naturality := by intros; ext x; induction x using Cotensor.inductionOn; rfl
  triangle A B := by
    ext x
    induction x using Cotensor.inductionOn with | h x z =>
    induction x using Cotensor.inductionOn with | h x y =>
    simp only [Cot.ofCot_mk, Cot.mkIso_hom_ofCot, LinearCat.mkIso_hom, hom_ofHom, Cot.trans_def,
      LinearCat.hom_comp, LinearMap.trans_def, LinearClass.trans_apply,
      LinearEquiv.toLinearMap_apply]
    erw [Cotensor.assoc_mk (by simp)]
    rfl

end Cotensor

instance : SymmetricCategory (Cot (LinearCat.{u} 𝔸)) where
  braiding A B := Cot.mkIso (LinearCat.mkIso Cotensor.symm)
  braiding_naturality_left := by intros; ext x; induction x using Cotensor.inductionOn; rfl
  braiding_naturality_right := by intros; ext x; induction x using Cotensor.inductionOn; rfl
  hexagon_forward A B C := by
    ext x
    induction x using Cotensor.inductionOn with | h x z =>
    induction x using Cotensor.inductionFresh (𝔸 := 𝔸) (supp z) with | h x y hz =>
    rw [Finset.disjoint_iff_inter_eq_empty] at hz
    simp only [Cotensor.tensorObj_ofCot_coe, Cotensor.associator_def, Cot.ofCot_mk, Cot.trans_def,
      Cot.mkIso_hom_ofCot, LinearCat.mkIso_hom, LinearCat.hom_comp, hom_ofHom, LinearMap.trans_def,
      LinearClass.trans_apply, LinearEquiv.toLinearMap_apply, Cotensor.whiskerRight_ofCot_hom,
      Cotensor.whiskerLeft_ofCot_hom, Cotensor.first_mk, Cotensor.symm_mk]
    rw [Cotensor.assoc_mk (by grind), Cotensor.symm_mk, Cotensor.assoc_mk (by grind),
      Cotensor.assoc_mk (by grind), Cotensor.second_mk,
      LinearEquiv.toLinearMap_apply, Cotensor.symm_mk]
  hexagon_reverse A B C := by
    ext x
    induction x using Cotensor.inductionOn with | h x y =>
    induction y using Cotensor.inductionFresh (𝔸 := 𝔸) (supp x) with | h y z hx =>
    rw [Finset.disjoint_iff_inter_eq_empty] at hx
    simp only [Cotensor.tensorObj_ofCot_coe, Cotensor.associator_def, Cot.ofCot_mk, Cot.trans_def,
      Cot.mkIso_hom_ofCot, LinearCat.mkIso_hom, Cot.mkIso_inv_ofCot, LinearCat.mkIso_inv,
      LinearCat.hom_comp, hom_ofHom, LinearMap.trans_def, LinearClass.trans_apply,
      LinearEquiv.toLinearMap_apply, Cotensor.whiskerLeft_ofCot_hom,
      Cotensor.whiskerRight_ofCot_hom, Cotensor.second_mk, Cotensor.symm_mk]
    rw [Cotensor.assoc_symm_mk (by grind), Cotensor.symm_mk, Cotensor.assoc_symm_mk (by grind),
      Cotensor.assoc_symm_mk (by grind), Cotensor.first_mk,
      LinearEquiv.toLinearMap_apply, Cotensor.symm_mk]
  symmetry := by intros; ext x; induction x using Cotensor.inductionOn; rfl

set_option linter.style.multiGoal false in
instance : LinearlyDistributive (LinearCat 𝔸) where
  distributor A B C := ⟨linearDistrib⟩
  distributor_naturality {A A' B B' C C'} f g h := by
    ext x
    obtain ⟨x, y, hxy⟩ := x
    induction y using Cotensor.inductionFresh (𝔸 := 𝔸) (supp x) with | h y z hx =>
    rw [Finset.disjoint_iff_inter_eq_empty] at hx
    rw [Nominal.fresh_iff, Cotensor.supp_mk] at hxy
    have : supp (𝔸 := 𝔸) x ∩ supp y = ∅ := by
      simp only [Cot.ofCot_mk, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, not_and,
        Finset.mem_symmDiff, not_or, Decidable.not_not] at hx hxy ⊢
      aesop
    have : supp (𝔸 := 𝔸) x ∩ supp z = ∅ := by
      simp only [Cot.ofCot_mk, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, not_and,
        Finset.mem_symmDiff, not_or, Decidable.not_not] at hx hxy ⊢
      aesop
    change
      Cotensor.map (Tensor.mapₗ f.hom g.hom) h.hom (linearDistrib ⟨x, Cotensor.mk 𝔸 y z, _⟩) =
      linearDistrib (Tensor.mapₗ f.hom (Cotensor.map g.hom h.hom) ⟨x, Cotensor.mk 𝔸 y z, _⟩)
    simp only [Tensor.mapₗ_mk, Cotensor.map_mk]
    rw [linearDistrib_eq, linearDistrib_eq]
    · rfl
    · rwa [Nominal.fresh_iff, supp_apply_eq, supp_apply_eq]
    · rwa [Nominal.fresh_iff]
    · rwa [Nominal.fresh_iff]
  distributor_leftUnitor {A B} := by
    ext x
    obtain ⟨x, y, h⟩ := x
    induction y using Cotensor.inductionFresh (𝔸 := 𝔸) (supp x) with | h y z hx =>
    simp only [Cotensor.tensorObj_ofCot_coe, Cot.ofCot_mk, LinearCat.tensorUnit,
      LinearCat.tensorObj, LinearCat.hom_comp, Cotensor.whiskerRight_ofCot_hom,
      LinearMap.trans_def, LinearClass.trans_apply]
    erw [linearDistrib_eq]
    · rfl
    · simp
    · simp
  distributor_rightUnitor {A B} := by
    ext x
    obtain ⟨x, y, h⟩ := x
    induction y using Cotensor.inductionFresh (𝔸 := 𝔸) (supp x) with | h y z hx =>
    simp only [LinearCat.tensorObj, Cotensor.tensorObj_ofCot_coe, Cot.ofCot_mk,
      Cotensor.tensorUnit_ofCot_coe, Cot.ofIso_hom, Cotensor.rightUnitor_def, Cot.mkIso_hom_ofCot,
      LinearCat.mkIso_hom, LinearCat.hom_comp, hom_ofHom, LinearMap.trans_def,
      LinearClass.trans_apply, LinearEquiv.toLinearMap_apply, LinearCat.whiskerLeft,
      Tensor.secondₗ_mk, Cotensor.rightUnit_mk]
    erw [linearDistrib_eq]
    · rfl
    simp
  distributor_assocTensor {A B C D} := by
    ext x
    obtain ⟨⟨x, y, hxy⟩, z, hz⟩ := x
    induction z using Cotensor.inductionFresh (𝔸 := 𝔸) (supp x ∪ supp y) with | h z w hzw =>
    simp only [Nominal.fresh_iff, Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, not_and,
      LinearCat.tensorObj, Cotensor.tensorObj_ofCot_coe, Cot.ofCot_mk, Tensor.supp_eq,
      Tensor.fst_mk, Tensor.snd_mk, Cotensor.supp_mk, Finset.mem_union, Finset.mem_symmDiff, not_or,
      Decidable.not_not, disjoint_sup_left, Finset.disjoint_iff_inter_eq_empty] at hxy hz hzw
    change
      Cotensor.first Tensor.assoc.toLinearMap
        (linearDistrib ⟨Tensor.mk x y _, Cotensor.mk 𝔸 z w, _⟩) =
      linearDistrib
        (Tensor.secondₗ linearDistrib (Tensor.assoc ⟨Tensor.mk x y _, Cotensor.mk 𝔸 z w, _⟩))
    rw [Tensor.assoc_mk, Tensor.secondₗ_mk, linearDistrib_eq, Cotensor.first_mk,
      LinearEquiv.toLinearMap_apply, Tensor.assoc_mk]
    have := linearDistrib_eq (𝔸 := 𝔸) y z w ?_ ?_
    simp_rw [this]
    rw [linearDistrib_eq]
    all_goals
    · simp only [Nominal.fresh_iff, Tensor.supp_eq, Tensor.fst, EquivariantMap.mk_map, Tensor.snd,
        Finset.eq_empty_iff_forall_notMem]
      grind
  distributor_assocCotensor {A B C D} := by
    ext x
    obtain ⟨x, y, h⟩ := x
    induction y using Cotensor.inductionFresh (𝔸 := 𝔸) (supp x) with | h y w hx =>
    induction y using Cotensor.inductionFresh (𝔸 := 𝔸) (supp x ∪ supp w) with | h y z hw =>
    simp only [Cotensor.tensorObj_ofCot_coe, Cot.ofCot_mk, Nominal.fresh_iff, Cotensor.supp_mk,
      Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, Finset.mem_symmDiff, not_or, not_and,
      Decidable.not_not, not_imp, disjoint_sup_left, Finset.disjoint_iff_inter_eq_empty] at h hw hx
    change Cotensor.assoc (Cotensor.first linearDistrib
        (linearDistrib ⟨x, Cotensor.mk 𝔸 (Cotensor.mk 𝔸 y z) w, _⟩)) =
      linearDistrib ⟨x, Cotensor.assoc (Cotensor.mk 𝔸 (Cotensor.mk 𝔸 y z) w), _⟩
    have := Cotensor.assoc_mk (𝔸 := 𝔸) (x := y) (y := z) (z := w) ?_
    simp_rw [this]
    rw [linearDistrib_eq, linearDistrib_eq, Cotensor.first_mk, linearDistrib_eq, Cotensor.assoc_mk]
    all_goals
    · simp only [Nominal.fresh_iff, Tensor.supp_eq, Tensor.fst, EquivariantMap.mk_map, Tensor.snd,
        Finset.eq_empty_iff_forall_notMem, Cotensor.supp_mk, Finset.mem_symmDiff, Finset.mem_inter]
      grind

instance : Mix (LinearCat 𝔸) where
  mix := 𝟙 _
  mix_property {A B} := by
    ext x
    obtain ⟨x, y, h⟩ := x
    simp only [Cotensor.tensorObj_ofCot_coe, Cot.ofCot_mk, LinearCat.tensorObj,
      Cotensor.tensorUnit_ofCot_coe, Cot.ofIso_inv, Cotensor.leftUnitor_def, Cot.mkIso_inv_ofCot,
      LinearCat.mkIso_inv, LinearCat.tensorUnit, LinearCat.hom_comp, LinearCat.whiskerLeft,
      hom_ofHom, Cotensor.whiskerRight_ofCot_hom, LinearCat.hom_id, Cotensor.first_refl,
      Tensor.secondₗ_refl, LinearMap.trans_def, LinearClass.trans_apply, Tensor.secondₗ_mk,
      LinearEquiv.toLinearMap_apply, Cotensor.leftUnit_symm, LinearMap.refl_apply,
      Cotensor.rightUnitor_def, Cot.ofIso_hom, BraidedCategory.braiding_naturality_left_assoc,
      Cotensor.whiskerLeft_ofCot_hom, Cotensor.second_refl, Tensor.secondₗ_trans]
    change
      Cotensor.first Tensor.rightUnit.toLinearMap
        (linearDistrib ⟨x, Cotensor.mk 𝔸 PUnit.unit y, _⟩) =
      Cotensor.second _
        (Cotensor.symm (linearDistrib (Tensor.secondₗ _ (Tensor.symm _))))
    rw [Tensor.symm_mk, Tensor.secondₗ_mk]
    conv in LinearClass.trans _ _ _ => change Cotensor.mk 𝔸 PUnit.unit x
    rw [linearDistrib_eq _ _ _ (by simp) h, linearDistrib_eq _ _ _ (by simp) h.symm]
    rfl

instance : Isomix (LinearCat 𝔸) where
  mix_isIso := IsIso.id _
