module

public import Mathlib.CategoryTheory.Monad.EquivMon
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.Data.Part
public import Nominal.Category.Monoidal
public import Mathlib.Data.Set.BooleanAlgebra
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Graded comonads

We show that {lit}`!` forms a graded comonad on $`\mathbf{Nom}_=`.
-/

universe u u₀
open CategoryTheory ConcreteCategory MonoidalCategory

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

attribute [local instance] endofunctorMonoidalCategory

/-- A _grade_ {lit}`S` is a set of natural numbers.
An element of a nominal set {lit}`x : α` is {lit}`S`-graded if the number of resources
contained in {lit}`x` is an element of {lit}`S`, or formally, {lit}`(supp x).card ∈ S`. -/
structure Grade where
  /-- The underlying set of natural numbers. -/
  set : Set ℕ

/-- The complement of a grade. {lit}`x` is {lean}`S`-graded if and only if it is not
{lean}`S.compl`-graded. -/
def Grade.compl (S : Grade) : Grade where
  set := S.setᶜ

/-- We define the morphisms of grades as the set inclusions. -/
@[ext, nolint structureInType]
structure Grade.Hom (S T : Grade) : Type where
  h : S.set ⊆ T.set

instance : Category Grade where
  Hom := Grade.Hom
  id _ := ⟨subset_rfl⟩
  comp f g := ⟨subset_trans f.h g.h⟩

/-- Grades are isomorphic precisely if they are equal. -/
def Grade.mkIso {S T : Grade} (h : S.set = T.set) : S ≅ T := {
  hom := ⟨by rw [h]⟩
  inv := ⟨by rw [h]⟩
}

@[simps]
instance : MonoidalCategory Grade where
  tensorObj S T := ⟨S.set ∩ T.set⟩
  tensorUnit := ⟨.univ⟩
  leftUnitor S := Grade.mkIso (by simp)
  rightUnitor S := Grade.mkIso (by simp)
  associator S T U := Grade.mkIso (by simp [Set.inter_assoc])
  whiskerLeft S T U f := ⟨Set.inter_subset_inter subset_rfl f.h⟩
  whiskerRight f U := ⟨Set.inter_subset_inter f.h subset_rfl⟩

variable (𝔸) in
/-- The collection of {lean}`S`-graded elements of {lean}`α` is the set of elements
{given}`x : α` for which {lean}`(supp (𝔸 := 𝔸) x).card ∈ S.set`. -/
@[ext]
structure Graded (S : Grade) (α : Type*) [Nominal 𝔸 α] where
  /-- The underlying value. -/
  val : α
  supp_card : (supp (𝔸 := 𝔸) val).card ∈ S.set

instance {S : Grade} {α : Type*} [Nominal 𝔸 α] : MulPerm 𝔸 (Graded 𝔸 S α) where
  perm π x := ⟨π ⬝ x.val, by rw [map_perm, Finset.perm_card]; exact x.supp_card⟩
  one_perm := by simp
  mul_perm := by simp

@[simp]
theorem Graded.perm_val {S : Grade} {α : Type*} [Nominal 𝔸 α] (π : Finperm 𝔸) (x : Graded 𝔸 S α) :
    (π ⬝ x).val = π ⬝ x.val :=
  rfl

/-- Gadget to define the nominal instance on {name}`Graded`. -/
def Graded.supp' {S : Grade} {α : Type*} [Nominal 𝔸 α] :
    Graded 𝔸 S α →ₗ[𝔸] α where
  toFun x := x.val
  map_perm' := by aesop
  supports_of_map_supports' := by
    intro x s hs π hπ
    ext
    exact hs π hπ

instance {S : Grade} {α : Type*} [Nominal 𝔸 α] : Nominal 𝔸 (Graded 𝔸 S α) where
  finsupp _ := Finsupp.lift (f := Graded.supp') (Nominal.finsupp _)

theorem Graded.supp_def {S : Grade} {α : Type*} [Nominal 𝔸 α] (x : Graded 𝔸 S α) :
    supp (𝔸 := 𝔸) x = supp x.val :=
  rfl

/-- {name}`Graded` is functorial with respect to linear morphisms. -/
def Graded.map {S : Grade} {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} (f : F) [LinearClass F 𝔸 α β] :
    Graded 𝔸 S α →ₗ[𝔸] Graded 𝔸 S β :=
  LinearMap.mkOfSuppEq
    ⟨λ x ↦ ⟨f x.val, by rw [supp_apply_eq]; exact x.supp_card⟩, λ π hπ ↦ Graded.ext (by simp)⟩
    (by simp [Graded.supp_def, supp_apply_eq])

/-- If {lit}`S ⊆ T`, there's an inclusion {lit}`Graded S α ↪ Graded T α`. -/
def Graded.hom {S T : Grade} {α : Type*} [Nominal 𝔸 α] (h : S ⟶ T) :
    Graded 𝔸 S α →ₗ[𝔸] Graded 𝔸 T α :=
  LinearMap.mkOfSuppEq
    ⟨λ x ↦ ⟨x.val, h.h x.supp_card⟩, λ π hπ ↦ Graded.ext (by simp)⟩
    (by simp [Graded.supp_def])

/-- {name}`Graded` is bifunctorial in both grades and linear morphisms. -/
@[simps]
def graded : Grade ⥤ LinearCat 𝔸 ⥤ LinearCat 𝔸 where
  obj S := {
    obj A := ⟨Graded 𝔸 S A⟩
    map {A B} f := ⟨Graded.map f.hom⟩
  }
  map {S T} h := {
    app A := ⟨Graded.hom h⟩
  }

/-- The unit isomorphism. -/
def Graded.unitEquiv {α : Type*} [Nominal 𝔸 α] :
    α ≃[𝔸] Graded 𝔸 (𝟙_ Grade) α where
  toFun x := ⟨x, by simp⟩
  invFun x := x.val
  map_perm' := by aesop

/-- The multiplication isomorphism. -/
def Graded.compEquiv {S T : Grade} {α : Type*} [Nominal 𝔸 α] :
    Graded 𝔸 T (Graded 𝔸 S α) ≃[𝔸] Graded 𝔸 (S ⊗ T) α where
  toFun x := ⟨x.val.val, by
    simp only [tensorObj_set, Set.mem_inter_iff, x.val.supp_card, true_and]
    rw [← Graded.supp_def]
    exact x.supp_card⟩
  invFun x := ⟨⟨x.val,
    by
      have := x.supp_card
      simp only [tensorObj_set, Set.mem_inter_iff] at this
      exact this.1⟩,
    by
      have := x.supp_card
      simp only [tensorObj_set, Set.mem_inter_iff] at this
      exact this.2⟩
  map_perm' := by aesop

instance gradedMonoidal : (graded (𝔸 := 𝔸)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := NatIso.ofComponents (λ A ↦ LinearCat.mkIso Graded.unitEquiv) (by aesop)
    μIso S T := NatIso.ofComponents (λ A ↦ LinearCat.mkIso Graded.compEquiv) (by aesop)
  }

/-- Comonads on {lean}`𝒞` are just monads on {lean}`𝒞ᵒᵖ`...
and the category of such comonads is op-equivalent to the category of such monads. -/
def _root_.CategoryTheory.comonadEquiv {𝒞 : Type*} [Category 𝒞] : Comonad 𝒞 ≌ (Monad 𝒞ᵒᵖ)ᵒᵖ where
  functor := {
    obj G := ⟨CategoryTheory.Monad.mk
      G.op
      { app X := ⟨G.ε.app X.unop⟩ }
      { app X := ⟨G.δ.app X.unop⟩ }
    ⟩
    map {G H} f := ⟨{ app X := ⟨f.app X.unop⟩ }⟩
  }
  inverse := {
    obj T := CategoryTheory.Comonad.mk
      T.unop.toFunctor.unop
      { app X := (T.unop.η.app (.op X)).unop,
        naturality {X Y} f := (congr_arg Opposite.unop (T.unop.η.naturality (.op f))).symm }
      { app X := (T.unop.μ.app (.op X)).unop,
        naturality {X Y} f := (congr_arg Opposite.unop (T.unop.μ.naturality (.op f))).symm }
      (coassoc := λ X ↦ congr_arg Opposite.unop (T.unop.assoc (.op X)))
      (left_counit := λ X ↦ congr_arg Opposite.unop (T.unop.left_unit (.op X)))
      (right_counit := λ X ↦ congr_arg Opposite.unop (T.unop.right_unit (.op X)))
    map {T U} f := {
      app X := (f.unop.app (.op X)).unop
      naturality {X Y} g := (congr_arg Opposite.unop (f.unop.naturality (.op g))).symm
      app_ε X := congr_arg Opposite.unop (f.unop.app_η (.op X))
      app_δ X := congr_arg Opposite.unop (f.unop.app_μ (.op X))
    }
  }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance instOpUnopEquivFunctorMonoidal
    {𝒞 : Type*} [Category 𝒞] : (Functor.opUnopEquiv 𝒞 𝒞).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    μIso_hom_natural_right := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    associativity := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    left_unitality := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    right_unitality := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
  }

instance instOpUnopEquivInverseMonoidal
    {𝒞 : Type*} [Category 𝒞] : (Functor.opUnopEquiv 𝒞 𝒞).inverse.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    μIso_hom_natural_right := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    associativity := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    left_unitality := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
    right_unitality := by intros; ext; simp [Functor.opUnopEquiv, Functor.opHom]
  }

instance {𝒞 : Type*} [Category 𝒞] : (Functor.opUnopEquiv 𝒞 𝒞).IsMonoidal where
  leftAdjoint_ε := by
    ext X
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  leftAdjoint_μ X Y := by
    ext Z
    change 𝟙 _ = (_ ≫ 𝟙 _) ≫ 𝟙 _
    simp [Functor.opUnopEquiv]

/-- Oh, comonads are just comonoids in the category of endofunctors! -/
@[simps!]
def _root_.CategoryTheory.Comonad.comonadComonEquiv {𝒞 : Type*} [Category 𝒞] :
    Comonad 𝒞 ≌ Comon (𝒞 ⥤ 𝒞) :=
  comonadEquiv.trans ((CategoryTheory.Equivalence.op ((Monad.monadMonEquiv _).trans
    (Equivalence.mapMon ((Functor.opUnopEquiv 𝒞 𝒞).symm)))).trans
      (Comon.Comon_EquivMon_OpOp _).symm)

instance (S : Grade) : ComonObj S where
  counit := ⟨by simp⟩
  comul := ⟨by simp⟩

/-- Every grade has a unique comonoid structure. -/
def comonGradeEquiv : Comon Grade ≌ Grade where
  functor := Comon.forget Grade
  inverse := {
    obj S := ⟨S⟩
    map {S T} f := Comon.Hom.mk' f Grade.Hom.ext Grade.Hom.ext
  }
  unitIso := NatIso.ofComponents (λ X ↦ {
    hom := Comon.Hom.mk' (𝟙 X.X) Grade.Hom.ext Grade.Hom.ext
    inv := Comon.Hom.mk' (𝟙 X.X) Grade.Hom.ext Grade.Hom.ext
  }) (by aesop)
  counitIso := Iso.refl _

/-- Given any grade {lit}`S`, {lit}`!_S` is a comonad on $`\mathbf{Nom}_=`. -/
def gradeComonad : Grade ⥤ Comonad (LinearCat 𝔸) :=
    comonGradeEquiv.inverse ⋙ (graded (𝔸 := 𝔸)).mapComon ⋙ Comonad.comonadComonEquiv.inverse

/-- This is the functor that maps {lit}`S` to {lit}`!_S (Finset 𝔸)`. -/
def gradeToLinearCat : Grade ⥤ LinearCat 𝔸 where
  obj S := (graded.obj S).obj ⟨Finset 𝔸⟩
  map f := (graded.map f).app _

/-- An alternative definition of {lit}`graded`. -/
def graded' : Grade ⥤ LinearCat.{u₀} 𝔸 ⥤ LinearCat.{u₀} 𝔸 :=
  gradeToLinearCat ⋙ addProd

/-- The two definitions of {name}`graded` coincide. -/
def Graded.equiv {S : Grade} {α : Type*} [Nominal 𝔸 α] :
    Graded 𝔸 S α ≃[𝔸] Graded 𝔸 S (Finset 𝔸) &[𝔸] α where
  toFun x := {
    fst' := ⟨supp x.val, by simp only [Finset.supp_name_eq]; exact x.supp_card⟩
    snd' := x.val
    supports_iff_supports' := by intro s; simp [supports_iff, supp_def]
  }
  invFun x := {
    val := x.snd
    supp_card := by rw [← AddProd.supp_eq_snd, AddProd.supp_eq_fst]; exact x.fst.supp_card
  }
  left_inv := by intro; rfl
  right_inv x := by
    apply AddProd.ext
    · apply Graded.ext
      simp only [AddProd.fst_mk]
      rw [← AddProd.supp_eq_snd, AddProd.supp_eq_fst, x.fst.supp_def, Finset.supp_name_eq]
      rfl
    · rfl
  map_perm' := by aesop

/-- The two definitions of {name}`graded` coincide. -/
@[simps!]
def gradeIso : graded (𝔸 := 𝔸) ≅ graded' :=
  NatIso.ofComponents (λ S ↦ NatIso.ofComponents
    (λ A ↦ LinearCat.mkIso Graded.equiv)
    (by
      intro A B f
      ext x
      obtain ⟨x, h⟩ := x
      apply AddProd.ext _ _ _ (by rfl)
      apply Graded.ext
      change supp _ = supp _
      erw [supp_apply_eq]))
    (by aesop)

variable (𝔸) in
/-- This type is kept as constructively simple as we can make it,
avoiding as much type dependency as possible. -/
@[ext]
structure GradedR (S : Grade) (α : Type*) [Nominal 𝔸 α] where
  /-- The support of a hypothetical element of {lit}`α`. -/
  set : Finset 𝔸
  /-- An actual element of {lit}`α` with support equal to {lit}`set`, if one indeed exists. -/
  val : Part α
  /-- We only allow elements if {lit}`set`'s cardinality is an element of {lit}`S`. -/
  val_prop : val.Dom ↔ set.card ∈ S.set
  supp_val : ∀ h, supp (val.get h) = set

instance {S : Grade} {α : Type*} [Nominal 𝔸 α] : MulPerm 𝔸 (GradedR 𝔸 S α) where
  perm π x := {
    set := π ⬝ x.set
    val := ⟨x.val.Dom, λ h ↦ π ⬝ x.val.get h⟩
    val_prop := by simp [x.val_prop]
    supp_val := by simp [x.supp_val]
  }
  one_perm := by aesop
  mul_perm := by aesop

@[simp]
theorem GradedR.perm_val {S : Grade} {α : Type*} [Nominal 𝔸 α]
    (x : GradedR 𝔸 S α) (π : Finperm 𝔸) (h : x.val.Dom) :
    (π ⬝ x).val.get h = π ⬝ x.val.get h :=
  rfl

instance {S : Grade} {α : Type*} [Nominal 𝔸 α] : Nominal 𝔸 (GradedR 𝔸 S α) where
  finsupp := Finsupp.liftFinset GradedR.set (by aesop)
    (by
      intro x π hπ
      ext : 1
      · apply supp_supports
        aesop
      · apply Part.ext'
        · rfl
        intro hπx hx
        simp only [GradedR.perm_val]
        apply supp_supports
        rw [x.supp_val]
        aesop)

/-- {name}`GradedR` is functorial. -/
@[simps!]
def GradedR.map {S : Grade} {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) :
    GradedR 𝔸 S α →ₗ[𝔸] GradedR 𝔸 S β :=
  LinearMap.mkOfSuppEq
    ⟨λ x ↦ {
      set := x.set
      val := x.val.map f
      val_prop := by simp [x.val_prop]
      supp_val h := by simp [x.supp_val, Part.map, supp_apply_eq]
    },
    by
      rintro π ⟨s, v, h₁, h₂⟩
      ext : 1
      · rfl
      apply Part.ext'
      · rfl
      · simp [Part.map]⟩
    (λ _ ↦ rfl)

/-- {name}`GradedR` is op-functorial in grade inclusions. -/
@[simps!]
def GradedR.hom {S T : Grade} {α : Type*} [Nominal 𝔸 α] (h : S ⟶ T) :
    GradedR 𝔸 T α →ₗ[𝔸] GradedR 𝔸 S α :=
  LinearMap.mkOfSuppEq
    ⟨λ x ↦ {
      set := x.set
      val := ⟨x.set.card ∈ S.set, λ hx ↦ x.val.get (by rw [val_prop]; exact h.h hx)⟩
      val_prop := Iff.rfl
      supp_val h' := by rw [x.supp_val]
    },
    by
      rintro π ⟨s, v, h₁, h₂⟩
      ext : 1
      · rfl
      apply Part.ext'
      · change (π ⬝ s).card ∈ S.set ↔ s.card ∈ S.set
        simp only [Finset.perm_card]
      · simp⟩
    (λ _ ↦ rfl)

/-- The {name}`GradedR` bifunctor. -/
def gradedR : Gradeᵒᵖ ⥤ LinearCat 𝔸 ⥤ LinearCat 𝔸 where
  obj S := {
    obj A := ⟨GradedR 𝔸 S.unop A⟩
    map {A B} f := ⟨GradedR.map f.hom⟩
  }
  map {S T} f := {
    app A := ⟨GradedR.hom f.unop⟩
  }
  map_id S := by
    ext A x : 4
    change GradedR.hom (𝟙 _) x = x
    ext : 1
    · rfl
    · apply Part.ext'
      · rw [GradedR.val_prop, GradedR.val_prop]
        rfl
      · intros
        rfl
  map_comp f g := by
    ext A x : 4
    simp only [unop_comp, NatTrans.comp_app, LinearCat.hom_comp, LinearMap.trans_def,
      LinearClass.trans_apply]
    change GradedR.hom (g.unop ≫ f.unop) x = GradedR.hom g.unop (GradedR.hom f.unop x)
    ext : 1
    · rfl
    · apply Part.ext'
      · rw [GradedR.val_prop, GradedR.val_prop]
        rfl
      · intros
        rfl

/-- The {name}`GradedR` adjunction unit. -/
@[simps!]
def Graded.unit (S : Grade) (α : Type*) [Nominal 𝔸 α] :
    α →ₗ[𝔸] GradedR 𝔸 S (Graded 𝔸 S α) :=
  LinearMap.mkOfSuppEq
    ⟨λ x ↦ {
      set := supp x
      val := ⟨(supp (𝔸 := 𝔸) x).card ∈ S.set, λ h ↦ ⟨x, h⟩⟩
      val_prop := Iff.rfl
      supp_val _ := rfl
    },
    λ π x ↦ by
      ext : 1
      · change supp (π ⬝ x) = π ⬝ supp x
        simp
      · apply Part.ext'
        · rw [GradedR.val_prop, GradedR.val_prop]
          change (supp (π ⬝ x)).card ∈ _ ↔ (π ⬝ supp x).card ∈ _
          simp
        · intros
          rfl⟩
    (λ _ ↦ rfl)

/-- The {name}`GradedR` adjunction counit. -/
def Graded.counit (S : Grade) (α : Type*) [Nominal 𝔸 α] :
    Graded 𝔸 S (GradedR 𝔸 S α) →ₗ[𝔸] α :=
  LinearMap.mkOfSuppEq
    ⟨λ x ↦ x.val.val.get (by rw [x.val.val_prop]; exact x.supp_card), λ π x ↦ rfl⟩
    (λ x ↦ by rw [x.supp_def, EquivariantMap.mk_map, x.val.supp_val]; rfl)

/-- The {name}`GradedR` adjunction. -/
def gradeAdjoint (S : Grade) : (graded (𝔸 := 𝔸)).obj S ⊣ gradedR.obj (.op S) where
  unit := {
    app A := ⟨Graded.unit S A⟩
    naturality {A B} f := by
      ext x
      change Graded.unit S B (f x) = GradedR.map (Graded.map f.hom) (Graded.unit S A x)
      apply GradedR.ext
      · simp [supp_apply_eq]
      · apply Part.ext'
        · simp [supp_apply_eq]
        · intro h₁ h₂
          ext
          erw [Graded.unit_toFun_val_get_val]
  }
  counit := {
    app A := ⟨Graded.counit S A⟩
  }
  right_triangle_components A := by
    ext x
    change GradedR.map (Graded.counit S A) (Graded.unit S (GradedR 𝔸 S A) x) = x
    apply GradedR.ext
    · simp only [GradedR.map_toFun_set]
      erw [Graded.unit_toFun_set]
    · apply Part.ext'
      · simp only [GradedR.map_toFun_val_Dom]
        erw [Graded.unit_toFun_val_Dom]
        rw [x.val_prop]
        rfl
      · intro h₁ h₂
        erw [GradedR.map_toFun_val_get]
