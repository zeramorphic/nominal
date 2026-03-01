import Nominal.Basic.Support
import Nominal.Category.FinBij
import Nominal.Category.Nominal

/-!
# Linear nominal sets are presheaves on `(FinBij 𝔸)ᵒᵖ`

In this file we prove our first main theorem: the category of nominal sets and
linear maps between them is equivalent to the category of presheaves on
`(FinBij 𝔸)ᵒᵖ`, the category of finite sets of atoms and bijections.
-/

open CategoryTheory

universe u u₀

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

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
    (x.map ⟦f⟧).val = f.π ⬝ x.val :=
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
  simp only [map, FinpermBij.trans, Quotient.lift_mk, mul_perm]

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
    map f x := x.map f
    map_id α := by ext; erw [SuppEq.map_refl]; rfl
    map_comp f g := by ext; erw [SuppEq.map_trans]; rfl
  }
  map f := {
    app α x := x.comap f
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
  perm π x := ⟨π ⬝ x.supp, P.map ⟦⟨π, rfl⟩⟧ x.val⟩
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
      rw [PshToLinear.perm_val, ← types_comp_apply (P.map _) (P.map _), ← P.map_comp]
      conv_rhs => rw [← types_id_apply (P.obj _) x.val, ← P.map_id]
      apply congr_arg (P.map · x.val)
      apply FinpermBij.ext
      intro a ha
      simp only [FinpermBij.comp_eq_trans, FinpermBij.trans_apply, FinpermBij.eqToHom_apply]
      exact hπ a ha
    isBot t := by
      simpa using t.supports.apply (PshToLinear.supp' (𝔸 := 𝔸))
  }

@[simps]
def pshToLinear : (FinBij 𝔸 ⥤ Type u) ⥤ LinearCat.{max u u₀} 𝔸 where
  obj P := .of (PshToLinear P)
  map {P Q} f := LinearMap.mkOfSuppEq ⟨λ x ↦ ⟨x.supp, f.app ⟨x.supp⟩ x.val⟩,
    by
      rintro π ⟨s, v⟩
      apply congr_arg (PshToLinear.mk _)
      rw [← types_comp_apply (f.app _) (Q.map _), ← f.naturality ⟦⟨π, rfl⟩⟧]
      rfl⟩ (λ _ ↦ rfl)
  map_id _ := by simp; rfl
  map_comp _ _ := by simp; rfl

def LinearCat.unitIso (α : LinearCat 𝔸) :
    α ≅ pshToLinear.obj (linearToPsh.obj α) :=
  mkIso {
    toFun x := ⟨supp x, x, rfl⟩
    map_perm' π x := by
      apply PshToLinear.ext (by simp; rfl)
      apply SuppEq.ext
      simp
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
      dsimp at x
      simp only [pshToLinear_obj, linearToPsh_obj_obj, LinearCat.of_α, Equiv.toIso_hom,
        Equiv.coe_fn_mk, types_comp_apply, linearToPsh_obj_map]
      erw [SuppEq.map_mk' f x]
      rw [← types_comp_apply (P.map _) (P.map _), ← P.map_comp]
      erw [← types_comp_apply (P.map _) (P.map _), ← P.map_comp]
      apply congr_arg (P.map · x.val.val)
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
    dsimp at x
    apply PshToLinear.ext (supp_apply_eq (show α →ₗ[𝔸] β from f) x)
    apply SuppEq.ext
    simp
    rfl)
  counitIso := NatIso.ofComponents PshToLinear.counitIso (by
    intro P Q f
    ext s x
    simp
    change _ = f.app _ _
    unfold PshToLinear.counitIso
    simp only [pshToLinear_obj, linearToPsh_obj_obj, LinearCat.of_α, NatIso.ofComponents_hom_app,
      Equiv.toIso_hom, Equiv.coe_fn_mk, SuppEq.comap_val]
    rw [← types_comp_apply (P.map _) (f.app _), f.naturality]
    rfl)
  functor_unitIso_comp α := by
    ext s x
    apply SuppEq.ext
    simp only [Functor.id_obj, Functor.comp_obj, pshToLinear_obj, NatIso.ofComponents_hom_app,
      LinearCat.unitIso, LinearCat.of_α, PshToLinear.counitIso, linearToPsh_obj_obj,
      linearToPsh_obj_map, FunctorToTypes.comp, linearToPsh_map_app, Equiv.toIso_hom,
      Equiv.coe_fn_mk, SuppEq.comap_val, NatTrans.id_app, types_id_apply]
    erw [SuppEq.map_eqToHom]
    rfl
