module

public import Nominal.Basic.Support
public import Nominal.Category.Nominal
public import Mathlib.CategoryTheory.Limits.HasLimits
import Aesop.BuiltinRules
import Aesop.Frontend.Tactic
import Aesop.Main

@[expose] public section

/-!
# Limits and colimits in $`\mathbf{Nom}` and $`\mathbf{Nom_=}`
-/

universe u u₀ v₁ v₂
open CategoryTheory ConcreteCategory

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

variable {J : Type v₁} [Category.{v₂} J]

/-!
## $`\mathbf{Nom}`
-/

section Nom
variable (K : J ⥤ NominalCat.{max u u₀ v₁ v₂} 𝔸)

structure NominalCat.Limit : Type (max u u₀ v₁ v₂) where
  supp' : Finset 𝔸
  get' (j : J) : K.obj j
  hom' (j₁ j₂ : J) (f : j₁ ⟶ j₂) : K.map f (get' j₁) = get' j₂
  supp_isLUB : IsLUB {supp (get' j) | j : J} supp'

instance : MulPerm 𝔸 (NominalCat.Limit.{u} K) where
  perm π x := ⟨π ⬝ x.supp', λ j ↦ π ⬝ x.get' j,
    λ j₁ j₂ f ↦ by rw [map_perm, x.hom'],
    by
      constructor
      · rintro _ ⟨j, rfl⟩ a ha
        have := x.supp_isLUB.1 ⟨j, rfl⟩
        aesop
      · rintro s hs a ha
        have := @x.supp_isLUB.2 (π⁻¹ ⬝ s) ?_
        · have := @this (π⁻¹ a) (by aesop)
          simpa
        rintro _ ⟨j, rfl⟩ b hb
        have := hs ⟨j, rfl⟩
        have := @this (π ⬝ b) (by simpa)
        simpa⟩
  one_perm := by aesop
  mul_perm := by aesop

def NominalCat.Limit.supp'' :
    NominalCat.Limit.{u} K →ₑ[𝔸] Finset 𝔸 where
  toFun := supp'
  map_perm' := by aesop

instance : Nominal 𝔸 (NominalCat.Limit.{u} K) where
  finsupp := Finsupp.transposition (NominalCat.Limit.supp'' K)
    (by
      intro ⟨s, f, hf, hs⟩ a ha b hb
      simp only [NominalCat.Limit.supp'', EquivariantMap.mk_map] at ha hb
      erw [NominalCat.Limit.mk.injEq]
      constructor
      · apply supp_supports
        intro c hc
        rw [Finperm.swap_apply_of_ne_of_ne (by aesop) (by aesop)]
      · ext j
        apply supp_supports
        intro c hc
        rw [Finperm.swap_apply_of_ne_of_ne]
        · have := hs.1 ⟨j, rfl⟩ hc
          aesop
        · have := hs.1 ⟨j, rfl⟩ hc
          aesop)

theorem NominalCat.Limit.supp_def (k : NominalCat.Limit.{u} K) :
    supp (𝔸 := 𝔸) k = k.supp' :=
  rfl

variable {K} in
def NominalCat.Limit.get (j : J) : NominalCat.Limit.{u} K →ₑ[𝔸] K.obj j :=
  ⟨λ x ↦ x.get' j, by aesop⟩

def NominalCat.limit : Limits.Cone K where
  pt := ⟨NominalCat.Limit.{u} K⟩
  π := {
    app j := ⟨Limit.get j⟩
    naturality {j₁ j₂} f := by
      ext k
      exact (k.hom' j₁ j₂ f).symm
  }

variable {K} in
@[ext]
theorem NominalCat.Limit.ext (k₁ k₂ : NominalCat.Limit.{u} K)
    (h₁ : supp (𝔸 := 𝔸) k₁ = supp k₂) (h₂ : ∀ j, k₁.get j = k₂.get j) :
    k₁ = k₂ := by
  cases k₁; cases k₂; aesop

open scoped Classical in
noncomputable def NominalCat.limitLift (s : Limits.Cone K) (x : s.pt) : Limit.{u} K where
  supp' := (supp x).filter (λ a ↦ ∃ j : J, a ∈ supp (s.π.app j x))
  get' j := s.π.app j x
  hom' j₁ j₂ f := EquivariantMap.ext_iff.mp (NominalCat.hom_ext_iff.mp (s.w f)) x
  supp_isLUB := by
    constructor
    · rintro _ ⟨j, rfl⟩ a ha
      simp only [Functor.const_obj_obj, Finset.mem_filter]
      exact ⟨supp_apply_subset (s.π.app j).hom x ha, j, ha⟩
    · rintro t ht a ha
      simp only [Functor.const_obj_obj, Finset.mem_filter] at ha
      obtain ⟨ha, j, hj⟩ := ha
      exact ht ⟨j, rfl⟩ hj

open scoped Classical in
noncomputable def NominalCat.limit_isLimit : Limits.IsLimit (NominalCat.limit.{u} K) where
  lift s := ⟨NominalCat.limitLift K s,
    by
      intro π x
      apply Limit.ext
      · rw [Limit.supp_def]
        erw [map_perm supp π (limitLift K s x)]
        rw [Limit.supp_def]
        simp only [limitLift]
        aesop
      · intro j
        simp [limitLift, Limit.get]
        aesop⟩
  fac s j := rfl
  uniq s m h := by
    ext x : 2
    apply NominalCat.Limit.ext
    · change _ = Finset.filter _ _
      ext a
      simp only [Functor.const_obj_obj, Finset.mem_filter]
      have := (m x).supp_isLUB
      constructor
      · intro ha
        have := @this.2
          ((supp x).filter (λ a ↦ ∃ j : J, a ∈ supp (s.π.app j x))) ?_
        · have := this ha
          simp only [Functor.const_obj_obj, Finset.mem_filter] at this
          exact this
        · rintro _ ⟨j, rfl⟩ b hb
          simp only [Functor.const_obj_obj, Finset.mem_filter]
          constructor
          · have := (m x).supp_isLUB.1 ⟨j, rfl⟩ hb
            exact supp_apply_subset m.hom x this
          · use j
            rw [← h]
            exact hb
      · rintro ⟨ha, j, hj⟩
        rw [← h] at hj
        exact supp_apply_subset ((limit K).π.app j).hom _ hj
    · intro j
      change (m x).get' j = (hom (s.π.app j)) x
      rw [← h j]
      rfl

instance : Limits.HasLimits (NominalCat.{max u u₀} 𝔸) where
  has_limits_of_shape _ _ := ⟨λ K ↦ ⟨NominalCat.limit K, NominalCat.limit_isLimit K⟩⟩

end Nom

/-!
## $`\mathbf{Nom}_=`
-/

section NomEquals
variable (K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸)

structure LinearCat.Limit : Type (max u u₀ v₁ v₂) where
  supp' : Finset 𝔸
  get' (j : J) : K.obj j
  hom' (j₁ j₂ : J) (f : j₁ ⟶ j₂) : K.map f (get' j₁) = get' j₂
  get'_supp (j : J) : supp (get' j) = supp'

instance : MulPerm 𝔸 (LinearCat.Limit.{u} K) where
  perm π x := ⟨π ⬝ x.supp', λ j ↦ π ⬝ x.get' j,
    λ j₁ j₂ f ↦ by rw [map_perm, x.hom'], λ j ↦ by rw [map_perm, x.get'_supp j]⟩
  one_perm := by aesop
  mul_perm := by aesop

def LinearCat.Limit.supp'' :
    LinearCat.Limit.{u} K →ₑ[𝔸] Finset 𝔸 where
  toFun := supp'
  map_perm' := by aesop

instance : Nominal 𝔸 (LinearCat.Limit.{u} K) where
  finsupp := Finsupp.transposition (LinearCat.Limit.supp'' K)
    (by
      rintro ⟨s, f, hf⟩ a ha b hb
      simp only [LinearCat.Limit.supp'', EquivariantMap.mk_map] at ha hb
      erw [LinearCat.Limit.mk.injEq]
      constructor
      · apply supp_supports
        intro c hc
        rw [Finperm.swap_apply_of_ne_of_ne (by aesop) (by aesop)]
      · ext j
        apply supp_supports
        intro c hc
        rw [Finperm.swap_apply_of_ne_of_ne (by aesop) (by aesop)])

variable {K} in
def LinearCat.Limit.get (j : J) : LinearCat.Limit.{u} K →ₗ[𝔸] K.obj j :=
  LinearMap.mkOfSuppEq ⟨λ x ↦ x.get' j, by aesop⟩
    (λ x ↦ by simp only [EquivariantMap.mk_map, x.get'_supp]; rfl)

def LinearCat.limit : Limits.Cone K where
  pt := ⟨LinearCat.Limit.{u} K⟩
  π := {
    app j := ⟨Limit.get j⟩
    naturality {j₁ j₂} f := by
      ext k
      exact (k.hom' j₁ j₂ f).symm
  }

variable {K} in
@[ext]
theorem LinearCat.Limit.ext (k₁ k₂ : LinearCat.Limit.{u} K)
    (h₁ : supp (𝔸 := 𝔸) k₁ = supp k₂) (h₂ : ∀ j, k₁.get j = k₂.get j) :
    k₁ = k₂ := by
  cases k₁; cases k₂; aesop

def LinearCat.limit_isLimit : Limits.IsLimit (LinearCat.limit.{u} K) where
  lift s := ⟨LinearMap.mkOfSuppEq
    ⟨λ x ↦ ⟨supp x, λ j ↦ s.π.app j x,
        λ j₁ j₂ f ↦ LinearMap.ext_iff.mp (LinearCat.hom_ext_iff.mp (s.w f)) x,
        λ j ↦ supp_apply_eq (s.π.app j).hom x⟩,
      λ π x ↦ by aesop⟩
    (λ _ ↦ rfl)⟩
  fac s j := rfl
  uniq s m h := by
    ext x : 2
    apply LinearCat.Limit.ext
    · erw [supp_apply_eq m.hom x]
      rfl
    · intro j
      change (m x).get' j = (hom (s.π.app j)) x
      rw [← h j]
      rfl

instance : Limits.HasLimits (LinearCat.{max u u₀} 𝔸) where
  has_limits_of_shape _ _ := ⟨λ K ↦ ⟨LinearCat.limit K, LinearCat.limit_isLimit K⟩⟩

@[ext]
structure LinearCat.Colimit' : Type (max u u₀ v₁ v₂) where
  j : J
  x : K.obj j

def LinearCat.ColimitRel (x y : Colimit'.{u} K) : Prop :=
  ∃ f : x.j ⟶ y.j, K.map f x.x = y.x

def LinearCat.Colimit := Quot (LinearCat.ColimitRel.{u} K)

instance : MulPerm 𝔸 (LinearCat.Colimit.{u} K) where
  perm π := Quot.map (λ x ↦ ⟨x.j, π ⬝ x.x⟩) (by rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ ⟨f, h⟩; use f; simp_all)
  one_perm := by
    rintro ⟨j, x⟩
    aesop
  mul_perm := by
    rintro π₁ π₂ ⟨j, x⟩
    aesop

omit [Infinite 𝔸] in
theorem LinearCat.Colimit'.perm_def (π : Finperm 𝔸) (x : Colimit.{u} K) :
    π ⬝ x =
    Quot.map (λ x ↦ ⟨x.j, π ⬝ x.x⟩) (by rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ ⟨f, h⟩; use f; simp_all) x :=
  rfl

def LinearCat.Colimit.supp' :
    Colimit.{u} K →ₗ[𝔸] Finset 𝔸 where
  toFun := Quot.lift (λ x ↦ supp x.x) (by rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ ⟨f, h⟩; rw [← h, supp_apply_eq])
  map_perm' π x := by
    induction x using Quot.induction_on with | h x =>
    obtain ⟨j, x⟩ := x
    erw [LinearCat.Colimit'.perm_def, Quot.map]
    simp
  supports_of_map_supports' x s hs := by
    induction x using Quot.induction_on with | h x =>
    simp only [Finset.supports_iff, supp_name_eq, Finset.singleton_subset_iff] at hs
    obtain ⟨j, x⟩ := x
    intro π hπ
    erw [LinearCat.Colimit'.perm_def, Quot.map]
    apply Quot.sound
    use 𝟙 j
    simp only [CategoryTheory.Functor.map_id, hom_id, map_perm, LinearMap.refl_apply]
    apply supp_supports x π
    aesop

instance : Nominal 𝔸 (LinearCat.Colimit.{u} K) where
  finsupp x := Finsupp.liftNominal
    (LinearCat.Colimit.supp' K) (LinearCat.Colimit.supp' K x) (by simp)

theorem LinearCat.Colimit'.mk_supp (x : Colimit'.{u} K) :
    supp (𝔸 := 𝔸) (α := Colimit.{u} K) (Quot.mk _ x) = supp x.x :=
  rfl

def LinearCat.colimit : Limits.Cocone K where
  pt := ⟨LinearCat.Colimit.{u} K⟩
  ι := {
    app j := ⟨LinearMap.mkOfSuppEq ⟨λ x ↦ Quot.mk _ ⟨j, x⟩, by aesop⟩ (by aesop)⟩
    naturality {j₁ j₂} f := by
      ext x
      symm
      apply Quot.sound
      use f
      rfl
  }

def LinearCat.colimit_isColimit : Limits.IsColimit (LinearCat.colimit.{u} K) where
  desc s := ⟨LinearMap.mkOfSuppEq ⟨Quot.lift (λ x ↦ s.ι.app x.j x.x)
      (by
        rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ ⟨f, h⟩
        simp only [Functor.const_obj_obj] at h ⊢
        rw [← h]
        simp only [NatTrans.naturality_apply, Functor.const_obj_obj, Functor.const_obj_map, hom_id,
          LinearMap.refl_apply]),
      (by
        intro π x
        induction x using Quot.induction_on with | h x =>
        obtain ⟨j, x⟩ := x
        erw [Colimit'.perm_def, Quot.map]
        simp)⟩
    (by
      intro x
      induction x using Quot.induction_on with | h x =>
      obtain ⟨j, x⟩ := x
      change supp x = supp (s.ι.app j x)
      rw [supp_apply_eq])⟩
  fac := by aesop
  uniq s m h := by
    ext x : 2
    induction x using Quot.induction_on with | h x =>
    obtain ⟨j, x⟩ := x
    change _ = s.ι.app j x
    rw [← h]
    rfl

instance : Limits.HasColimits (LinearCat.{max u u₀} 𝔸) where
  has_colimits_of_shape _ _ := ⟨λ K ↦ ⟨LinearCat.colimit K, LinearCat.colimit_isColimit K⟩⟩

end NomEquals
