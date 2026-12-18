module

public import Nominal.Constructors.Tensor
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

@[expose]
public section

/-!
# Junk functor

This file introduces the *junk* functor $`J : \mathbf{Nom} → \mathbf{Nom}_=`,
defined on objects by `J A = A ⊗ Finset 𝔸`, and defined on morphisms
in such a way that equivariant maps are transported to linear maps.
Concretely, it is defined by:
$$`J (A \xrightarrow{f} B) (a, s) = (f(a), |a| - |f(a)| + s)`
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Type*}

structure Junk (𝔸 : Type*) [DecidableEq 𝔸] (α : Type*) [MulPerm 𝔸 α] where
  val' : α
  junk' : Finset 𝔸
  fresh' : val' #[𝔸] junk'

instance [MulPerm 𝔸 α] : MulPerm 𝔸 (Junk 𝔸 α) where
  perm π x := ⟨π ⬝ x.val', π ⬝ x.junk', x.fresh'.perm π⟩
  one_perm := by simp
  mul_perm := by simp

def Junk.val [MulPerm 𝔸 α] : Junk 𝔸 α →ₑ[𝔸] α where
  toFun := val'
  map_perm' _ _ := rfl

@[simp]
theorem Junk.val_mk [MulPerm 𝔸 α] (x : α) (s : Finset 𝔸) (h : x #[𝔸] s) :
    val ⟨x, s, h⟩ = x :=
  rfl

def Junk.junk [MulPerm 𝔸 α] : Junk 𝔸 α →ₑ[𝔸] Finset 𝔸 where
  toFun := junk'
  map_perm' _ _ := rfl

@[simp]
theorem Junk.junk_mk [MulPerm 𝔸 α] (x : α) (s : Finset 𝔸) (h : x #[𝔸] s) :
    junk ⟨x, s, h⟩ = s :=
  rfl

theorem Junk.fresh [MulPerm 𝔸 α] (x : Junk 𝔸 α) :
    (val x) #[𝔸] (junk x) :=
  x.fresh'

@[ext, aesop apply safe]
theorem Junk.ext [MulPerm 𝔸 α] (x y : Junk 𝔸 α)
    (hx : val x = val y) (hj : junk x = junk y) :
    x = y := by
  cases x; cases hx; cases hj; rfl

/-- The junk functor is given on objects by `Junk 𝔸 α ≃ α ⊗ Finset 𝔸`. -/
def Junk.equiv [MulPerm 𝔸 α] : Junk 𝔸 α ≃[𝔸] α ⊗[𝔸] Finset 𝔸 where
  toFun x := ⟨x.val, x.junk, x.fresh⟩
  invFun x := ⟨x.fst, x.snd, x.fresh⟩
  map_perm' _ _ := rfl

@[simp]
theorem Junk.equiv_fst [MulPerm 𝔸 α] (x : Junk 𝔸 α) :
    (equiv x).fst = val x :=
  rfl

@[simp]
theorem Junk.equiv_snd [MulPerm 𝔸 α] (x : Junk 𝔸 α) :
    (equiv x).snd = junk x :=
  rfl

@[simp]
theorem Junk.equiv_symm_val [MulPerm 𝔸 α] (x : α ⊗[𝔸] Finset 𝔸) :
    val (equiv.symm x) = x.fst :=
  rfl

@[simp]
theorem Junk.equiv_symm_junk [MulPerm 𝔸 α] (x : α ⊗[𝔸] Finset 𝔸) :
    junk (equiv.symm x) = x.snd :=
  rfl

theorem Junk.supports [Infinite 𝔸] [MulPerm 𝔸 α] (s : Finset 𝔸) (x : Junk 𝔸 α)
    (hx : Supports s (val x)) (hj : junk x ⊆ s) :
    Supports s x := by
  intro π hπ
  ext : 1
  · exact hx π hπ
  · apply supp_supports (junk x) π
    aesop

instance [Infinite 𝔸] [Nominal 𝔸 α] : Nominal 𝔸 (Junk 𝔸 α) where
  finsupp x := {
    supp := supp x.val ∪ x.junk
    supports := x.supports _
      ((supp_supports _).mono (Finset.subset_union_left))
      (Finset.subset_union_right)
    isBot s a ha := by
      simp only [Finset.mem_union] at ha
      cases ha with
      | inl ha => exact supp_subset _ (s.supports.apply Junk.val) ha
      | inr ha =>
        have := s.supports.apply Junk.junk
        simp only [Finset.supports_iff, supp_name_eq, Finset.singleton_subset_iff,
          Support.mem_supp] at this
        exact this a ha
  }

@[simp]
theorem Junk.supp_eq [Infinite 𝔸] [Nominal 𝔸 α] (x : Junk 𝔸 α) :
    supp x = supp (val x) ∪ junk x :=
  rfl

def Junk.map [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    Junk 𝔸 α →ₗ[𝔸] Junk 𝔸 β :=
  LinearMap.mkOfSuppEq {
      toFun x := {
        val' := f (val x),
        junk' := supp (val x) \ supp (f (val x)) ∪ junk x,
        fresh' := by
          have := x.fresh
          simp only [Nominal.fresh_iff, Finset.supp_eq, Finset.biUnion_supp_name,
            Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, not_and, Finset.mem_union,
            Finset.mem_sdiff, not_or, Decidable.not_not] at this ⊢
          intro a ha
          have := this a (supp_apply_subset f (val x) ha)
          tauto
      }
      map_perm' _ _ := by ext : 1 <;> aesop
    }
    (by
      intro x
      ext a
      have := supp_apply_subset f (val x)
      simp
      grind)

@[simp]
theorem Junk.map_val [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) (x : Junk 𝔸 α) :
    val (map f x) = f (val x) :=
  rfl

@[aesop apply unsafe 50%]
theorem Junk.map_junk [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) (x : Junk 𝔸 α) :
    junk (map f x) = supp (val x) \ supp (f (val x)) ∪ junk x :=
  rfl

@[simp]
theorem Junk.map_junk_of_linear [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) (x : Junk 𝔸 α) :
    junk (map f x) = junk x := by
  rw [map_junk, supp_apply_eq, sdiff_self, Finset.bot_eq_empty, Finset.empty_union]

@[simp]
theorem Junk.map_refl [Infinite 𝔸] [Nominal 𝔸 α] :
    map (EquivariantMap.refl α) = .refl (Junk 𝔸 α) := by
  ext : 2 <;> simp [map_junk]

@[simp]
theorem Junk.map_trans [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] [Nominal 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 β γ] (f : F) (g : G) :
    map (EquivariantClass.trans f g) = (map f).trans (map g) := by
  ext x : 2
  · simp
  · ext a
    have := supp_apply_subset f (val x)
    have := supp_apply_subset g (f (val x))
    simp only [map_junk, EquivariantClass.trans_apply, Finset.mem_union, Finset.mem_sdiff,
      LinearMap.trans_def, LinearClass.trans_apply, map_val]
    grind

/-!
## Adjunction
-/

def Junk.lift [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    α →ₗ[𝔸] Junk 𝔸 β :=
  LinearMap.mkOfSuppEq {
      toFun x := {
        val' := f x,
        junk' := supp x \ supp (f x),
        fresh' := by simp only [Nominal.fresh_iff, Finset.supp_eq, Finset.biUnion_supp_name,
          Finset.inter_sdiff_self]
      }
      map_perm' _ _ := by ext : 1 <;> aesop
    }
    (by
      intro x
      ext a
      have := supp_apply_subset f x
      simp
      tauto)

@[simp]
theorem Junk.lift_val [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) (x : α) :
    val (lift f x) = f x :=
  rfl

theorem Junk.lift_junk [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) (x : α) :
    junk (lift f x) = supp x \ supp (f x) :=
  rfl

@[simp]
theorem Junk.lift_junk_of_linear [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) (x : α) :
    junk (lift f x) = ∅ := by
  rw [lift_junk, supp_apply_eq, sdiff_self, Finset.bot_eq_empty]

def Junk.unit [Nominal 𝔸 α] : α →ₗ[𝔸] Junk 𝔸 α where
  toFun x := ⟨x, ∅, by simp⟩
  map_perm' π x := rfl
  supports_of_map_supports' x s hs := hs.apply val

@[simp]
theorem Junk.unit_val [Nominal 𝔸 α] (x : α) :
    val (unit (𝔸 := 𝔸) x) = x :=
  rfl

@[simp]
theorem Junk.unit_junk [Nominal 𝔸 α] (x : α) :
    junk (unit (𝔸 := 𝔸) x) = ∅ :=
  rfl

def Junk.drop [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α (Junk 𝔸 β)] (f : F) :
    α →ₑ[𝔸] β :=
  EquivariantClass.trans f val

@[simp]
theorem Junk.drop_apply [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α (Junk 𝔸 β)] (f : F) (x : α) :
    drop f x = val (f x) :=
  rfl

@[simp]
theorem Junk.drop_lift [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) (x : α) :
    drop (lift f) x = f x :=
  rfl

@[simp]
theorem Junk.lift_drop [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α (Junk 𝔸 β)] (f : F) (x : α) :
    lift (drop f) x = f x := by
  ext : 1
  · simp
  · rw [lift_junk, drop_apply]
    have := supp_apply_eq f x
    simp only [supp_eq, Finset.ext_iff, Finset.mem_union, Finset.mem_sdiff] at this ⊢
    intro a
    constructor
    · rintro ⟨h₁, h₂⟩
      apply ((this a).mpr h₁).elim (λ h₃ ↦ (h₂ h₃).elim) id
    · intro ha
      refine ⟨(this a).mp (Or.inr ha), ?_⟩
      have := (f x).fresh
      simp [Nominal.fresh_iff, Finset.eq_empty_iff_forall_notMem] at this
      tauto
