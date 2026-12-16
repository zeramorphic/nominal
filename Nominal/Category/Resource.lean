module

public import Nominal.Basic.Resource
public import Nominal.Category.Nominal
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Equivalence of resource sets and linear nominal sets
-/

open CategoryTheory

universe u₀
variable {𝔸 : Type u₀} [DecidableEq 𝔸] [Infinite 𝔸]

structure ResourceCat.{u} (𝔸 : Type*) [DecidableEq 𝔸] where
  carrier : Type u
  [str₁ : MulPerm 𝔸 carrier]
  [str₂ : Resourced 𝔸 carrier]

attribute [instance] ResourceCat.str₁ ResourceCat.str₂

initialize_simps_projections ResourceCat (carrier → coe, -str₁, -str₂)

instance : CoeSort (ResourceCat 𝔸) (Type*) :=
  ⟨ResourceCat.carrier⟩

attribute [coe] ResourceCat.carrier LinearCat.carrier

abbrev ResourceCat.of (α : Type*) [MulPerm 𝔸 α] [Resourced 𝔸 α] : ResourceCat 𝔸 := ⟨α⟩

@[ext]
structure ResourceCat.Hom.{u} (α β : ResourceCat.{u} 𝔸) where
  mk ::
  hom' : α →ₑ[𝔸] β
  property : ∀ x, Resourced.res x = Resourced.res (𝔸 := 𝔸) (hom' x)

instance : Category (ResourceCat 𝔸) where
  Hom X Y := ResourceCat.Hom X Y
  id X := ⟨EquivariantMap.refl X, λ x ↦ rfl⟩
  comp f g := ⟨f.hom'.trans g.hom', λ x ↦ (f.property _).trans (g.property _)⟩

def resourceEquiv.{u} : ResourceCat.{max u u₀} 𝔸 ≌ LinearCat.{max u u₀} 𝔸 where
  functor := {
    obj X := @LinearCat.of 𝔸 _ X Resourced.nominal
    map {X Y} f := ⟨@LinearMap.mkOfSuppEq 𝔸 _ X Y _
      Resourced.nominal Resourced.nominal f.hom' f.property⟩
  }
  inverse := {
    obj X := @ResourceCat.of 𝔸 _ X _ Nominal.resourced
    map {X Y} f := ⟨f.hom'.toEquivariantMap, λ x ↦ (supp_apply_eq f.hom' _).symm⟩
  }
  unitIso := NatIso.ofComponents (λ X ↦ {
    hom := ⟨EquivariantMap.refl _, λ _ ↦ rfl⟩
    inv := ⟨EquivariantMap.refl _, λ _ ↦ rfl⟩
  })
  counitIso :=  NatIso.ofComponents (λ X ↦ {
    hom := ⟨EquivariantMap.refl _, λ _ _ ↦ id⟩
    inv := ⟨EquivariantMap.refl _, λ _ _ ↦ id⟩
  })
