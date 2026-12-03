module

public import Mathlib.CategoryTheory.Limits.Connected
public import Nominal.Basic.Support
public import Nominal.Category.Nominal

@[expose] public section

/-!
# Limits and colimits in `Nom_=`
-/

universe u u₀ v₁ v₂
open CategoryTheory ConcreteCategory

variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

structure LinearCat.Limit
    {J : Type v₁} [Category.{v₂} J]
    (K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸) : Type (max u u₀ v₁ v₂) where
  supp' : Finset 𝔸
  get' (j : J) : K.obj j
  hom' (j₁ j₂ : J) (f : j₁ ⟶ j₂) : K.map f (get' j₁) = get' j₂
  get'_supp (j : J) : supp (get' j) = supp'

instance {J : Type v₁} [Category.{v₂} J]
    (K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸) :
    MulPerm 𝔸 (LinearCat.Limit.{u} K) where
  perm π x := ⟨π ⬝ x.supp', λ j ↦ π ⬝ x.get' j,
    λ j₁ j₂ f ↦ by rw [map_perm, x.hom'], λ j ↦ by rw [map_perm, x.get'_supp j]⟩
  one_perm := by aesop
  mul_perm := by aesop

def LinearCat.Limit.supp'' {J : Type v₁} [Category.{v₂} J]
    {K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸} :
    LinearCat.Limit.{u} K →ₑ[𝔸] Finset 𝔸 where
  toFun := supp'
  map_perm' := by aesop

instance {J : Type v₁} [Category.{v₂} J]
    (K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸) :
    Nominal 𝔸 (LinearCat.Limit.{u} K) where
  finsupp := Finsupp.transposition LinearCat.Limit.supp''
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

def LinearCat.Limit.get {J : Type v₁} [Category.{v₂} J]
    {K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸} (j : J) :
    LinearCat.Limit.{u} K →ₗ[𝔸] K.obj j :=
  LinearMap.mkOfSuppEq ⟨λ x ↦ x.get' j, by aesop⟩
    (λ x ↦ by simp only [EquivariantMap.mk_map, x.get'_supp]; rfl)

def LinearCat.limit
    {J : Type v₁} [Category.{v₂} J] (K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸) :
    Limits.Cone K where
  pt := ⟨LinearCat.Limit.{u} K⟩
  π := {
    app j := ⟨Limit.get j⟩
    naturality {j₁ j₂} f := by
      ext k
      exact (k.hom' j₁ j₂ f).symm
  }

@[ext]
theorem LinearCat.Limit.ext
    {J : Type v₁} [Category.{v₂} J]
    {K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸} (k₁ k₂ : LinearCat.Limit.{u} K)
    (h₁ : supp (𝔸 := 𝔸) k₁ = supp k₂) (h₂ : ∀ j, k₁.get j = k₂.get j) :
    k₁ = k₂ := by
  cases k₁; cases k₂; aesop

def LinearCat.limit_isLimit
    {J : Type v₁} [Category.{v₂} J] (K : J ⥤ LinearCat.{max u u₀ v₁ v₂} 𝔸) :
    Limits.IsLimit (LinearCat.limit.{u} K) where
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
