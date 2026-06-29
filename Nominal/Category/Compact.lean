module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.Tactic.CategoryTheory.CheckCompositions
public import Nominal.Basic.Nominal

@[expose] public section

/-!
# G-compactness
-/

open CategoryTheory Limits

variable {𝔸 : Type} [DecidableEq 𝔸]
  {C : Type*} [Category C] [HasLimitsOfSize.{0, 0} C]

abbrev G (𝔸 : Type) [DecidableEq 𝔸] (C : Type*) [Category C] :=
  SingleObj (Finperm 𝔸) ⥤ C

abbrev G.forget : G 𝔸 C ⥤ C := {
  obj X := X.obj (.star _)
  map f := f.app (.star _)
}

/-- Given a `G`-set `X`, we define the object *supported by* a given set of atoms `s`. -/
noncomputable def SuppBy (X : G 𝔸 C) (s : Finset 𝔸) : C :=
  equalizer
    (Pi.lift (λ (π : {π : Finperm 𝔸 // ∀ a ∈ s, π a = a}) ↦ X.map π))
    (Pi.lift (λ _ ↦ 𝟙 (X.obj (.star _))))

noncomputable def SuppBy.ι (X : G 𝔸 C) (s : Finset 𝔸) :
    SuppBy X s ⟶ X.obj (.star _) :=
  equalizer.ι _ _

@[reassoc]
theorem SuppBy.condition (X : G 𝔸 C) (s : Finset 𝔸) (π : Finperm 𝔸) (hπ : ∀ a ∈ s, π a = a) :
    ι X s ≫ X.map π = ι X s := by
  have := equalizer.condition_assoc
    (Pi.lift (λ (π : {π : Finperm 𝔸 // ∀ a ∈ s, π a = a}) ↦ X.map π))
    (Pi.lift (λ _ ↦ 𝟙 (X.obj (.star _))))
    (Pi.π (λ (π : {π : Finperm 𝔸 // ∀ a ∈ s, π a = a}) ↦ X.obj (.star _)) ⟨π, hπ⟩)
  simp only [Pi.lift_π, Category.comp_id] at this
  exact this

noncomputable def SuppBy.lift (X : G 𝔸 C) (s : Finset 𝔸) {Y : C}
    (f : Y ⟶ X.obj (.star _)) (hf : ∀ π : Finperm 𝔸, (∀ a ∈ s, π a = a) → f ≫ X.map π = f) :
    Y ⟶ SuppBy X s :=
  equalizer.lift f (Pi.hom_ext _ _ (λ π ↦ by simpa [Pi.lift_π] using hf π.val π.property))

@[reassoc(attr := simp)]
theorem SuppBy.lift_ι (X : G 𝔸 C) (s : Finset 𝔸) {Y : C}
    (f : Y ⟶ X.obj (.star _)) (hf : ∀ π : Finperm 𝔸, (∀ a ∈ s, π a = a) → f ≫ X.map π = f) :
    lift X s f hf ≫ ι X s = f :=
  equalizer.lift_ι _ _

@[ext]
theorem SuppBy.hom_ext {X : G 𝔸 C} {s : Finset 𝔸} {Y : C}
    (f g : Y ⟶ SuppBy X s) (h : f ≫ ι X s = g ≫ ι X s) : f = g :=
  equalizer.hom_ext h

variable [HasColimitsOfSize.{0, 0} C]

structure FinIncl (𝔸 : Type*) [DecidableEq 𝔸] where
  toIncl ::
  ofIncl : Finset 𝔸

instance (𝔸 : Type*) [DecidableEq 𝔸] : Category (FinIncl 𝔸) where
  Hom s t := PLift.{0} (s.ofIncl ⊆ t.ofIncl)
  id s := .up (Finset.Subset.rfl)
  comp h₁ h₂ := .up (Finset.Subset.trans h₁.down h₂.down)

@[simps, implicit_reducible]
noncomputable def Supps : G 𝔸 C ⥤ FinIncl 𝔸 ⥤ C where
  obj X := {
    obj s := SuppBy X s.ofIncl
    map {s t} f := SuppBy.lift _ _ (SuppBy.ι X s.ofIncl)
        (λ π hπ ↦ SuppBy.condition X s.ofIncl π (λ a ha ↦ hπ a (f.down ha)))
  }
  map {X Y} f := {
    app s := SuppBy.lift _ _ (SuppBy.ι _ _ ≫ f.app (.star _))
      (by
        intro π hπ
        simp only [Category.assoc]
        rw [← f.naturality, SuppBy.condition_assoc X s.ofIncl π hπ])
  }

@[implicit_reducible, simps!]
noncomputable def compactify : G 𝔸 C ⥤ C :=
  Supps ⋙ colim

@[simps]
noncomputable def compactifyCone (X : G 𝔸 C) : Cocone (Supps.obj X) where
  pt := X.obj (.star _)
  ι := {
    app s := SuppBy.ι X s.ofIncl
    naturality {s t} f := by simp [Functor.const]
  }

attribute [local implicit_reducible] Functor.const Functor.comp colim Cocone.precompose in
@[simps]
noncomputable def compactify.ι : compactify (𝔸 := 𝔸) (C := C) ⟶ G.forget where
  app X := colimit.desc _ (compactifyCone X)
  naturality {X Y} f := by
    apply colimit.hom_ext
    simp [compactifyCone]

variable (𝔸 C) in
/-- A G-set `X` is called *G-compact* if the canonical morphism `Compactify X ⟶ X` is iso. -/
def IsCompact : ObjectProperty (G 𝔸 C) :=
  λ X ↦ IsIso (compactify.ι.app X)

theorem isCompact_iff (X : G 𝔸 C) :
    IsCompact 𝔸 C X ↔ Nonempty (IsColimit (compactifyCone X)) := by
  rw [IsCompact, compactify.ι_app]
  constructor
  · intro h
    constructor
    exact (colimit.isColimit (Supps.obj X)).ofPointIso (i := h)
  · rintro ⟨h⟩
    exact (IsColimit.coconePointUniqueUpToIso h (colimit.isColimit (Supps.obj X))).isIso_inv

omit [HasColimitsOfSize C] in
theorem isLinear_square {X Y : G 𝔸 C} (f : X ⟶ Y) (s : Finset 𝔸) :
    (Supps.map f).app (.toIncl s) ≫ SuppBy.ι Y s = SuppBy.ι X s ≫ f.app (.star _) := by
  simp

def IsLinear : MorphismProperty (G 𝔸 C) :=
  λ {X Y} f ↦ ∀ s, IsPullback
    ((Supps.map f).app (.toIncl s)) (SuppBy.ι X s) (SuppBy.ι Y s) (f.app (.star _))

omit [HasColimitsOfSize C] in
theorem id_isLinear (X : G 𝔸 C) : IsLinear (𝟙 X) := by
  intro s
  simp only [Supps_obj_obj, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact IsPullback.of_id_fst

omit [HasColimitsOfSize C] in
theorem comp_isLinear {X Y Z : G 𝔸 C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsLinear f) (hg : IsLinear g) : IsLinear (f ≫ g) := by
  intro s
  simp only [Supps_obj_obj, Functor.map_comp, NatTrans.comp_app, Supps_map_app]
  exact IsPullback.paste_horiz (hf s) (hg s)

omit [HasColimitsOfSize C] in
theorem isLinear_of_comp_isLinear {X Y Z : G 𝔸 C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : IsLinear g) (hfg : IsLinear (f ≫ g)) : IsLinear f := by
  intro s
  specialize hfg s
  have := IsPullback.paste_horiz_iff (hg s) (isLinear_square f s)
  cat_disch

variable (𝔸 C) in
/-- The full subcategory of the G-compact objects. -/
abbrev Compact := (IsCompact 𝔸 C).FullSubcategory

variable (𝔸 C) in
/-- The full subcategory of the G-compact objects and the linear maps. -/
structure Linear where
  obj : G 𝔸 C
  property : IsCompact 𝔸 C obj

@[ext]
structure Linear.Hom (X Y : Linear 𝔸 C) : Type where
  hom : X.obj ⟶ Y.obj
  property : IsLinear hom

@[simps!]
instance : Category (Linear 𝔸 C) where
  Hom := Linear.Hom
  id X := ⟨𝟙 X.obj, id_isLinear X.obj⟩
  comp f g := ⟨f.hom ≫ g.hom, comp_isLinear f.hom g.hom f.property g.property⟩

@[simps!]
noncomputable def Ψ₀ : G 𝔸 C :=
  SingleObj.functor (X := ∐ (λ (_ : Finset 𝔸) ↦ ⊤_ C)) {
    toFun π := Sigma.desc (λ (s : Finset 𝔸) ↦ Sigma.ι (λ (_ : Finset 𝔸) ↦ ⊤_ C) (π ⬝ s))
    map_one' := by
      apply Sigma.hom_ext
      intro s
      simp [Sigma.ι_desc]
    map_mul' π₁ π₂ := by
      apply Sigma.hom_ext
      intro s
      simp [Sigma.ι_desc, Sigma.ι_desc_assoc]
  }

/-- Informally, `s` is fixed under permutations that fix `s`. -/
noncomputable def Ψ₀_ι (s : Finset 𝔸) : ⊤_ C ⟶ SuppBy Ψ₀ s :=
  SuppBy.lift Ψ₀ s (Sigma.ι (λ (_ : Finset 𝔸) ↦ ⊤_ C) s)
    (λ π h ↦ by
      simp [Ψ₀, SingleObj.functor]
      rw [Sigma.ι_desc]
      congr
      ext a
      simp only [Finset.mem_perm, Finperm.perm_name_eq]
      constructor
      · intro ha
        have h' := h _ ha
        rw [Finperm.apply_inv_self] at h'
        rwa [h']
      · intro ha
        rwa [← h _ ha, Finperm.inv_apply_self])

noncomputable def Ψ₀_compactifyCone : IsColimit (compactifyCone (Ψ₀ (𝔸 := 𝔸) (C := C))) where
  desc c := Sigma.desc (λ s ↦ Ψ₀_ι s ≫ c.ι.app (.toIncl s))
  fac c s := sorry
  uniq := sorry

theorem Ψ₀_isCompact : IsCompact 𝔸 C Ψ₀ :=
  (isCompact_iff _).mpr ⟨Ψ₀_compactifyCone⟩
