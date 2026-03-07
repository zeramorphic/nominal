import Nominal.Constructors.Junk
import Nominal.Category.Monoidal
import Nominal.Structure.SepMonoid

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

def junkμ {α β : Sort*} [Nominal 𝔸 α] [Nominal 𝔸 β] :
    Junk 𝔸 α ⊗[𝔸] Junk 𝔸 β →ₗ[𝔸] Junk 𝔸 (α ⊗[𝔸] β) :=
  (Tensor.mapₗ Junk.equiv Junk.equiv).trans
    (LinearClass.trans
      (LinearClass.trans
        Tensor.assoc
        (LinearClass.trans
          (Tensor.secondₗ (LinearClass.trans Tensor.symm
            (LinearClass.trans Tensor.assoc (Tensor.secondₗ (sepMul (𝔸 := 𝔸))))))
          Tensor.assoc.symm))
      Junk.equiv.symm)

theorem junkμ_natural_left {α β γ : Sort*} [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    (f : α →ₑ[𝔸] β) (x : Junk 𝔸 α ⊗[𝔸] Junk 𝔸 γ) :
    junkμ (Tensor.firstₗ (Junk.map f) x) = Junk.map (Tensor.firstₑ f) (junkμ x) := by
  obtain ⟨⟨x, jx, hx⟩, ⟨y, jy, hy⟩, h⟩ := x
  ext a
  · simp [junkμ]
  · simp [junkμ]
  · have := supp_apply_subset f x (a := a)
    rw [Nominal.fresh_iff, Finset.eq_empty_iff_forall_notMem] at hx hy h
    simp [junkμ, Junk.map_junk, Tensor.supp_eq]
    aesop

instance : (junk (𝔸 := 𝔸)).LaxMonoidal where
  ε := ofHom Junk.unit
  μ α β := ofHom junkμ
  μ_natural_left {α β} f γ := by ext x; exact junkμ_natural_left f.hom x
  μ_natural_right := sorry
  associativity := sorry
  left_unitality := sorry
  right_unitality := sorry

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
      erw [LinearClass.trans_apply, LinearMap.refl_apply x, Junk.map_junk, Junk.unit_val x,
        Junk.unit_junk x, Finset.union_empty, Junk.supp_eq]
      have := x.fresh
      simp only [Nominal.fresh_iff, Finset.supp_eq, Finset.biUnion_supp_name,
        Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, not_and] at this
      ext
      grind

instance : (junkAdj (𝔸 := 𝔸)).IsMonoidal where
  leftAdjoint_μ := sorry
