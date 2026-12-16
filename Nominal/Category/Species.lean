module

public import Nominal.Category.FinBij
public import Nominal.Category.Nominal
public import Nominal.Constructors.Tensor
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose] public section

open CategoryTheory

universe u u₀

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

/-!
# Linear nominal sets are presheaves on {lean}`(FinBij 𝔸)ᵒᵖ`

In this file we prove an important theorem: the category of nominal sets and
linear maps between them is equivalent to the category of presheaves on
{lean}`(FinBij 𝔸)ᵒᵖ`, the category of finite sets of atoms and bijections.
This is the same as the category of combinatorial species.
-/

@[ext]
structure SuppEq (α : Type*) [Nominal 𝔸 α] (s : Finset 𝔸) where
  val : α
  supp_eq : supp val = s

def SuppEq.map {α : Type*} [Nominal 𝔸 α] {s t : Finset 𝔸} (x : SuppEq α s) :
    FinpermBij s t → SuppEq α t :=
  Quotient.lift
    (λ f ↦ ⟨f.π ⬝ x.val, by simp only [map_perm, ← f.hπ, x.supp_eq]⟩)
    (by
      intro f g h
      ext
      apply (supp_supports (𝔸 := 𝔸) x.val).perm_eq_perm
      rw [x.supp_eq]
      exact h)

@[simp]
theorem SuppEq.map_mk {α : Type*} [Nominal 𝔸 α] {s t : Finset 𝔸}
    (f : FinpermBij' s t) (x : SuppEq α s) :
    (x.map (FinpermBij.mk f)).val = f.π ⬝ x.val :=
  rfl

@[simp]
theorem SuppEq.map_refl {α : Type*} [Nominal 𝔸 α] {s : Finset 𝔸} (x : SuppEq α s) :
    x.map (.refl s) = x := by
  ext
  simp only [map, FinpermBij.refl, Quotient.lift_mk, one_perm]

@[simp]
theorem SuppEq.map_eqToHom {α : Type*} [Nominal 𝔸 α] {s t : FinBij 𝔸}
    (x : SuppEq α s.ofBij) (h : s = t) :
    (x.map (eqToHom h)).val = x.val := by
  cases h
  change (x.map (.refl s.ofBij)).val = _
  simp

@[simp]
theorem SuppEq.map_trans {α : Type*} [Nominal 𝔸 α] {s t u : Finset 𝔸} (x : SuppEq α s)
    (f : FinpermBij s t) (g : FinpermBij t u) :
    x.map (f.trans g) = (x.map f).map g := by
  induction f using Quotient.inductionOn with | h f =>
  induction g using Quotient.inductionOn with | h g =>
  ext
  simp only [map, FinpermBij.trans, Quotient.lift_mk]
  conv_lhs => rhs; apply Quotient.lift_mk
  simp only [mul_perm]

@[simps]
def SuppEq.comap {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] {s : Finset 𝔸} (x : SuppEq α s)
    (f : α →ₗ[𝔸] β) :
    SuppEq β s where
  val := f x.val
  supp_eq := by rw [supp_apply_eq, x.supp_eq]

@[simp]
theorem SuppEq.comap_map {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] {s t : Finset 𝔸} (x : SuppEq α s)
    (f : α →ₗ[𝔸] β) (g : FinpermBij s t) :
    (x.comap f).map g = (x.map g).comap f := by
  induction g using Quotient.inductionOn with | h g =>
  ext
  simp only [map, comap, Quotient.lift_mk, map_perm]

@[simps]
def linearToPsh : LinearCat.{u} 𝔸 ⥤ FinBij 𝔸 ⥤ Type u where
  obj α := {
    obj s := SuppEq α s.ofBij
    map {s t} f := TypeCat.ofHom (λ x ↦ x.map f)
    map_id α := by
      ext
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, id_apply]
      erw [SuppEq.map_refl]
    map_comp f g := by
      ext
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, comp_apply]
      erw [SuppEq.map_trans]
  }
  map f := {
    app α := TypeCat.ofHom (λ x ↦ x.comap f.hom)
  }

structure PshToLinear (P : FinBij 𝔸 ⥤ Type u) : Type (max u u₀) where
  supp : Finset 𝔸
  val : P.obj (.toBij supp)

omit [Infinite 𝔸] in
theorem PshToLinear.ext {P : FinBij 𝔸 ⥤ Type _} {x y : PshToLinear P}
    (f : x.supp = y.supp) (hf : P.map (eqToHom (FinBij.ext f)) x.val = y.val) :
    x = y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  cases f
  simpa using hf

omit [Infinite 𝔸] in
theorem FinpermBij.comp_eq_trans {s t u : FinBij 𝔸} (f : s ⟶ t) (g : t ⟶ u) :
    f ≫ g = f.trans g :=
  rfl

omit [Infinite 𝔸] in
theorem FinpermBij.eqToHom_apply {s t : FinBij 𝔸} (h : s = t) (a : 𝔸) (ha : a ∈ s.ofBij) :
    (eqToHom h).apply a ha = a := by
  cases h
  rfl

instance (P : FinBij 𝔸 ⥤ Type _) : MulPerm 𝔸 (PshToLinear P) where
  perm π x := ⟨π ⬝ x.supp, P.map (FinpermBij.mk ⟨π, rfl⟩) x.val⟩
  one_perm x := by
    apply PshToLinear.ext (one_perm x.supp)
    rw [← types_comp_apply (P.map _) (P.map _), ← P.map_comp]
    conv_rhs => rw [← types_id_apply (P.obj _) x.val, ← P.map_id]
    apply congr_arg (P.map · x.val)
    apply FinpermBij.ext
    intro a ha
    rw [FinpermBij.comp_eq_trans, FinpermBij.trans_apply, FinpermBij.eqToHom_apply]
    rfl
  mul_perm π₁ π₂ x := by
    apply PshToLinear.ext (mul_perm π₁ π₂ x.supp)
    rw [← types_comp_apply (P.map _) (P.map _), ← P.map_comp]
    rw [← types_comp_apply (P.map _) (P.map _), ← P.map_comp]
    apply congr_arg (P.map · x.val)
    apply FinpermBij.ext
    intro a ha
    simp only [FinpermBij.comp_eq_trans, FinpermBij.trans_apply, FinpermBij.apply_mk,
      Finperm.perm_name_eq, Finperm.coe_mul, Function.comp_apply, FinpermBij.eqToHom_apply]

omit [Infinite 𝔸] in
theorem PshToLinear.perm_supp (P : FinBij 𝔸 ⥤ Type _) (π : Finperm 𝔸) (x : PshToLinear P) :
    (π ⬝ x).supp = π ⬝ x.supp :=
  rfl

omit [Infinite 𝔸] in
theorem PshToLinear.perm_val (P : FinBij 𝔸 ⥤ Type _) (π : Finperm 𝔸) (x : PshToLinear P) :
    (π ⬝ x).val = P.map ⟦⟨π, rfl⟩⟧ x.val :=
  rfl

@[simps]
def PshToLinear.supp' {P : FinBij 𝔸 ⥤ Type _} :
    PshToLinear P →ₑ[𝔸] Finset 𝔸 where
  toFun x := x.supp
  map_perm' _ _ := rfl

instance (P : FinBij 𝔸 ⥤ Type _) : Nominal 𝔸 (PshToLinear P) where
  finsupp x := {
    supp := x.supp
    supports := by
      intro π hπ
      have : (π ⬝ x).supp = x.supp := by apply supp_supports (𝔸 := 𝔸) x.supp π; simpa
      apply PshToLinear.ext this
      erw [PshToLinear.perm_val, ← types_comp_apply (P.map _) (P.map _), ← P.map_comp]
      conv_rhs => rw [← types_id_apply (P.obj _) x.val, ← P.map_id]
      apply congr_arg (P.map · x.val)
      apply FinpermBij.ext
      intro a ha
      erw [FinpermBij.comp_eq_trans, FinpermBij.trans_apply, FinpermBij.eqToHom_apply]
      exact hπ a ha
    isBot t := by
      have := (t.supports.apply (PshToLinear.supp' (𝔸 := 𝔸)))
      simp only [PshToLinear.supp'_toFun, Finset.supports_iff, supp_name_eq,
        Finset.singleton_subset_iff, Support.mem_supp] at this
      exact this
  }

@[simps]
def pshToLinear : (FinBij 𝔸 ⥤ Type u) ⥤ LinearCat.{max u u₀} 𝔸 where
  obj P := .of (PshToLinear P)
  map {P Q} f := LinearCat.ofHom (LinearMap.mkOfSuppEq ⟨λ x ↦ ⟨x.supp, f.app ⟨x.supp⟩ x.val⟩,
    by
      rintro π ⟨s, v⟩
      apply congr_arg (PshToLinear.mk _)
      rw [← types_comp_apply (f.app _) (Q.map _), ← f.naturality (FinpermBij.mk ⟨π, rfl⟩)]
      rfl⟩ (λ _ ↦ rfl))
  map_id _ := by simp; rfl
  map_comp _ _ := by simp; rfl

theorem eqToHom_hom {X Y : Type _} (h : X = Y) (x : X) :
    ConcreteCategory.hom (eqToHom h) x = cast h x := by
  cases h
  rfl

theorem SuppEq.cast_val_eq {α : Type*} [Nominal 𝔸 α] {s t : Finset 𝔸} (x : SuppEq α s)
    (h : SuppEq α s = SuppEq α t) (h' : s = t) :
    (cast h x).val = x.val := by
  cases h'
  cases h
  rfl

def LinearCat.unitIso (α : LinearCat 𝔸) :
    α ≅ pshToLinear.obj (linearToPsh.obj α) :=
  mkIso {
    toFun x := ⟨supp x, x, rfl⟩
    map_perm' π x := by
      apply PshToLinear.ext (by simp; rfl)
      apply SuppEq.ext
      rw [eqToHom_map, eqToHom_hom]
      erw [SuppEq.cast_val_eq]
      · rfl
      · simp
        rfl
    invFun x := x.val.val
    left_inv _ := rfl
    right_inv := by
      intro ⟨s, x, h⟩
      cases h
      rfl
  }

@[simp]
theorem SuppEq.map_mk' {P : FinBij 𝔸 ⥤ Type _} {s t : Finset 𝔸}
    (f : FinpermBij' s t) (x : SuppEq (PshToLinear P) s) :
    (x.map ⟦f⟧).val.val = P.map ⟦⟨f.π, rfl⟩⟧ x.val.val :=
  rfl

def PshToLinear.counitIso (P : FinBij 𝔸 ⥤ Type (max u u₀)) :
    linearToPsh.obj (pshToLinear.obj P) ≅ P :=
  NatIso.ofComponents
    (λ s ↦ Equiv.toIso {
      toFun x := P.map (eqToHom (FinBij.ext x.supp_eq)) x.val.val
      invFun x := ⟨⟨s.ofBij, x⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨s, x⟩, h⟩
        cases h
        apply SuppEq.ext
        simp [eqToHom_map]
        rfl
      right_inv x := by
        simp [eqToHom_map]
        rfl
    })
    (by
      intro α β f
      induction f using Quotient.inductionOn with | h f =>
      ext x
      simp only [TypeCat.Fun.toFun_apply, comp_apply, Equiv.toIso_hom_hom_apply]
      change (P.map _ ≫ P.map _) _ = (P.map _ ≫ P.map _) _
      erw [← Functor.map_comp, ← Functor.map_comp]
      congr 3
      apply FinpermBij.ext
      intro a ha
      erw [FinpermBij.comp_eq_trans, FinpermBij.comp_eq_trans,
        FinpermBij.trans_apply, FinpermBij.eqToHom_apply,
        FinpermBij.trans_apply]
      conv_rhs => lhs; erw [FinpermBij.eqToHom_apply _ a ha]
      rfl)

def linearEquiv : LinearCat.{max u u₀} 𝔸 ≌ (FinBij 𝔸 ⥤ Type (max u u₀)) where
  functor := linearToPsh
  inverse := pshToLinear
  unitIso := NatIso.ofComponents LinearCat.unitIso (by
    intro α β f
    ext x
    apply PshToLinear.ext (supp_apply_eq f.hom x)
    apply SuppEq.ext
    rw [eqToHom_map, eqToHom_hom]
    erw [SuppEq.cast_val_eq]
    · rfl
    change supp (f x) = supp x
    exact supp_apply_eq (f := f.hom') x)
  counitIso := NatIso.ofComponents PshToLinear.counitIso (by
    intro P Q f
    ext s x
    obtain ⟨s⟩ := s
    obtain ⟨x, hx⟩ := x
    cases hx
    unfold PshToLinear.counitIso
    simp only [Functor.id_obj, Functor.comp_obj, Functor.comp_map, pshToLinear_map, eqToHom_map,
      NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.id_map]
    rfl)
  functor_unitIso_comp α := by
    ext s x
    apply SuppEq.ext
    simp only [NatIso.ofComponents_hom_app, Functor.id_obj, Functor.comp_obj, LinearCat.unitIso,
      LinearCat.mkIso_hom, PshToLinear.counitIso, linearToPsh_obj_map, NatTrans.comp_app,
      linearToPsh_map_app, ConcreteCategory.hom_ofHom, TypeCat.Fun.toFun_apply, NatTrans.id_app,
      id_apply]
    erw [SuppEq.map_eqToHom]
    rfl

/-!
## Equivalences
-/

def singletons : FinBij 𝔸 ⥤ Type (max u u₀) where
  obj s := PUnit ≃ s.ofBij
  map f := TypeCat.ofHom (λ e ↦ e.trans f.toEquiv)
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro e
    apply Equiv.equiv_subsingleton_dom.elim
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro e
    apply Equiv.equiv_subsingleton_dom.elim

def sets : FinBij 𝔸 ⥤ Type (max u u₀) :=
  (Functor.const _).obj PUnit

def singletonsEquivAux (s : Finset 𝔸) :
    SuppEq 𝔸 s ≃ (PUnit.{u₀ + 1} ≃ s) where
  toFun x := {
    toFun _ := ⟨x.val, by simp [← x.supp_eq]⟩
    invFun _ := .unit
    left_inv _ := rfl
    right_inv := by
      rintro ⟨a, ha⟩
      simp only [← x.supp_eq, supp_name_eq, Finset.mem_singleton] at ha
      simp only [ha]
  }
  invFun x := {
    val := x .unit
    supp_eq := by
      simp only [supp_name_eq]
      symm
      rw [Finset.eq_singleton_iff_unique_mem]
      constructor
      · simp
      · intro a ha
        exact congr_arg Subtype.val
          ((Equiv.subsingleton x.symm).elim ⟨a, ha⟩ (x .unit))
  }

def singletonsEquiv :
    linearEquiv.functor.obj ⟨𝔸⟩ ≅ singletons (𝔸 := 𝔸) :=
  NatIso.ofComponents
    (λ s ↦ Equiv.toIso (singletonsEquivAux s.ofBij))
    (by rintro s t ⟨f⟩; induction f with | mk π hπ => aesop)

def setsEquivAux (s : Finset 𝔸) :
    SuppEq (Finset 𝔸) s ≃ PUnit where
  toFun _ := .unit
  invFun _ := ⟨s, by simp⟩
  left_inv := by
    rintro ⟨t, ht⟩
    simp only [SuppEq.mk.injEq, Finset.supp_name_eq, LinearMap.refl_apply] at ht ⊢
    rw [ht]
  right_inv _ := rfl

def setsEquiv :
    linearEquiv.functor.obj ⟨Finset 𝔸⟩ ≅ sets (𝔸 := 𝔸) :=
  NatIso.ofComponents
    (λ s ↦ Equiv.toIso (setsEquivAux s.ofBij))
    (by aesop)

@[ext]
structure ProductSpecies (F G : FinBij 𝔸 ⥤ Type (max u u₀)) (s : FinBij 𝔸) where
  suppFst : FinBij 𝔸
  suppSnd : FinBij 𝔸
  fst : F.obj suppFst
  snd : G.obj suppSnd
  union : suppFst.ofBij ∪ suppSnd.ofBij = s.ofBij
  inter : suppFst.ofBij ∩ suppSnd.ofBij = ∅

def ProductSpecies.equiv (α β : Type (max u u₀)) [Nominal 𝔸 α] [Nominal 𝔸 β] (s : FinBij 𝔸) :
    ((linearEquiv (𝔸 := 𝔸)).functor.obj ⟨α ⊗[𝔸] β⟩).obj s ≃
    ProductSpecies (linearEquiv.functor.obj ⟨α⟩) (linearEquiv.functor.obj ⟨β⟩) s where
  toFun x := {
    suppFst := ⟨supp x.val.fst⟩
    suppSnd := ⟨supp x.val.snd⟩
    fst := ⟨x.val.fst, rfl⟩
    snd := ⟨x.val.snd, rfl⟩
    union := by simp [← x.supp_eq, Tensor.supp_eq]
    inter := by simp only [← Nominal.fresh_iff]; apply Tensor.fresh
  }
  invFun x := {
    val := {
      fst' := x.fst.val
      snd' := x.snd.val
      fresh' := by
        rw [Nominal.fresh_iff, x.fst.supp_eq, x.snd.supp_eq]
        exact x.inter
    }
    supp_eq := by simp [Tensor.supp_eq, x.fst.supp_eq, x.snd.supp_eq, x.union]
  }
  left_inv _ := by rfl
  right_inv := by
    rintro ⟨⟨t⟩, ⟨u⟩, ⟨x, hx⟩, ⟨y, hy⟩, h₁, h₂⟩
    cases hx
    cases hy
    rfl
