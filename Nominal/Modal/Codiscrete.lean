module

public import Nominal.Modal.Equivariant
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# Codiscrete nominal sets

In this file, we define the right adjoint to the equivariant modality in the category
of nominal sets and linear functions. For each type {lit}`α`, this defines a type
{lit}`Codiscrete 𝔸 α` such that
```
Type(Eqv 𝔸 α, β) ≅ Nom_=(α, Codiscrete 𝔸 α)
```
Such objects are called [codiscrete objects](https://ncatlab.org/nlab/show/codiscrete+object).

Note that this theory only works in the category with linear maps, not equivariant maps.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Type*}

inductive Codiscrete (𝔸 : Type*) [DecidableEq 𝔸] (α : Sort*)
  | injVal : α → Codiscrete 𝔸 α
  | injSet (s : Finset 𝔸) : s ≠ ∅ → Codiscrete 𝔸 α

@[simp]
theorem Finset.perm_eq_empty_iff {s : Finset 𝔸} {π : Finperm 𝔸} :
    π ⬝ s = ∅ ↔ s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h a
    have := h (π a)
    simp only [mem_perm, Finperm.perm_name_eq, Finperm.inv_apply_self] at this
    exact this
  · aesop

theorem Finset.perm_ne_empty_iff {s : Finset 𝔸} {π : Finperm 𝔸} :
    π ⬝ s ≠ ∅ ↔ s ≠ ∅ := by
  simp

instance : HasPerm 𝔸 (Codiscrete 𝔸 α) where
  perm π
    | .injVal x => .injVal x
    | .injSet s hs => .injSet (π ⬝ s) (by aesop)

@[simp]
theorem Codiscrete.perm_injVal (x : α) (π : Finperm 𝔸) :
    π ⬝ injVal (𝔸 := 𝔸) x = injVal x :=
  rfl

@[simp]
theorem Codiscrete.perm_injSet (s : Finset 𝔸) (hs : s ≠ ∅) (π : Finperm 𝔸) :
    π ⬝ injSet (α := α) s hs = injSet (π ⬝ s) (Finset.perm_ne_empty_iff.mpr hs) :=
  rfl

instance [Infinite 𝔸] : Nominal 𝔸 (Codiscrete 𝔸 α) where
  one_perm x := by cases x <;> simp
  mul_perm π₁ π₂ x := by cases x <;> simp
  finsupp
    | .injVal x => {
        supp := ∅
        supports _ := by simp
        isBot _ _ := by simp
      }
    | .injSet s hs => {
        supp := s
        supports π hπ := by
          rw [Codiscrete.perm_injSet, Codiscrete.injSet.injEq]
          apply supp_supports s π
          aesop
        isBot t a ha := by
          simp at ha
          refine supp_subset s (t := t.supp) ?_ (by aesop)
          intro π hπ
          have := t.supports π hπ
          simp only [Codiscrete.perm_injSet, Codiscrete.injSet.injEq] at this
          exact this
      }

@[simp]
theorem Codiscrete.supp_injVal [Infinite 𝔸] (x : α) :
    supp (𝔸 := 𝔸) (injVal (𝔸 := 𝔸) x) = ∅ :=
  rfl

@[simp]
theorem Codiscrete.supp_injSet [Infinite 𝔸] (s : Finset 𝔸) (hs : s ≠ ∅) :
    supp (𝔸 := 𝔸) (injSet (α := α) s hs) = s :=
  rfl

def Codiscrete.map (f : α → β) :
    Codiscrete 𝔸 α →ₗ[𝔸] Codiscrete 𝔸 β where
  toFun
    | .injVal x => .injVal (f x)
    | .injSet s hs => .injSet s hs
  map_perm' π x := by cases x <;> rfl
  supports_of_map_supports' x s hs := by
    cases x with
    | injVal x => intro π hπ; rfl
    | injSet t ht => intro π hπ; have := hs π hπ; simpa

@[simp]
theorem Codiscrete.map_injVal (f : α → β) (x : α) :
    map f (injVal (𝔸 := 𝔸) x) = injVal (f x) := by
  rfl

@[simp]
theorem Codiscrete.map_injSet (f : α → β) (s : Finset 𝔸) (hs : s ≠ ∅) :
    map f (injSet (α := α) s hs) = injSet s hs := by
  rfl

def Codiscrete.lift [Infinite 𝔸] [Nominal 𝔸 α]
    (f : Eqv 𝔸 α → β) :
    α →ₗ[𝔸] Codiscrete 𝔸 β :=
  LinearMap.mkOfSuppEq {
    toFun x :=
      if h : supp (𝔸 := 𝔸) x = ∅
      then .injVal (f ⟨x, by rwa [equivariant_iff]⟩)
      else .injSet (supp x) h
    map_perm' π x := by
      split_ifs with h₁ h₂ h₂
      · congr
        exact supp_supports x π (by aesop)
      · aesop
      · aesop
      · simp
  }
  (by
    intro x
    rw [EquivariantMap.mk_map]
    split_ifs with h
    · simpa
    · simp)

theorem Codiscrete.lift_apply [Infinite 𝔸] [Nominal 𝔸 α]
    (f : Eqv 𝔸 α → β) (x : α) :
    lift f x =
      if h : supp (𝔸 := 𝔸) x = ∅
      then .injVal (f ⟨x, by rwa [equivariant_iff]⟩)
      else .injSet (supp x) h := by
  rfl

@[simp]
theorem Codiscrete.eqv_map_lift_apply [Infinite 𝔸] [Nominal 𝔸 α]
    (f : Eqv 𝔸 α → β) (x : Eqv 𝔸 α) :
    Eqv.map (lift f) x = ⟨.injVal (f x), λ _ ↦ rfl⟩ := by
  apply Eqv.ext
  simp only [Eqv.map, lift_apply, Eqv.supp_val, ↓reduceDIte, LinearMap.mk_map,
    EquivariantMap.mk_map, Eqv.val_mk]
  rfl

@[simp]
theorem Codiscrete.lift_naturality [Infinite 𝔸] [Nominal 𝔸 α]
    (f : Eqv 𝔸 α → β) (g : β → γ) (x : α) :
    lift (g ∘ f) x = map g (lift f x) := by
  simp only [lift_apply]
  split_ifs <;> simp

def Codiscrete.unwrap [Infinite 𝔸] : Eqv 𝔸 (Codiscrete 𝔸 α) → α
  | ⟨.injVal x, _⟩ => x
  | ⟨.injSet s hs, hs'⟩ => by rw [equivariant_iff, supp_injSet] at hs'; contradiction

def Codiscrete.unlift [Infinite 𝔸] [HasPerm 𝔸 α]
    {F : Type*} [EquivariantClass F 𝔸 α (Codiscrete 𝔸 β)] (f : F) (x : Eqv 𝔸 α) : β :=
  unwrap (x.map f)

@[simp]
theorem Codiscrete.unlift_lift [Infinite 𝔸] [Nominal 𝔸 α]
    (f : Eqv 𝔸 α → β) (x : Eqv 𝔸 α) :
    unlift (lift f) x = f x := by
  rw [unlift, eqv_map_lift_apply, unwrap.eq_def]

/-- Note: this only works when {lean}`f` is linear!
For this reason, the codiscrete adjunction is only valid for the category of nominal sets
and linear maps, not equivariant maps. -/
@[simp]
theorem Codiscrete.lift_unlift [Infinite 𝔸] [Nominal 𝔸 α]
    {F : Type*} [LinearClass F 𝔸 α (Codiscrete 𝔸 β)] (f : F) (x : α) :
    lift (unlift f) x = f x := by
  simp only [lift_apply]
  split_ifs with h
  · rw [unlift, Eqv.map]
    simp only [LinearMap.mk_map, EquivariantMap.mk_map, Eqv.val_mk]
    generalize_proofs pf
    revert pf
    generalize hy : f x = y
    intro pf
    cases y with
    | injVal y => rfl
    | injSet s hs => simp [equivariant_iff] at pf; contradiction
  · generalize hy : f x = y
    cases y with
    | injVal y =>
      have := congr_arg (supp (𝔸 := 𝔸)) hy
      simp only [supp_apply_eq, supp_injVal] at this
      contradiction
    | injSet s hs =>
      have := congr_arg (supp (𝔸 := 𝔸)) hy
      simp only [supp_apply_eq, supp_injSet] at this
      cases this
      rfl

def Codiscrete.unmap [Infinite 𝔸] {F : Type*} [LinearClass F 𝔸 (Codiscrete 𝔸 α) (Codiscrete 𝔸 β)]
    (f : F) (x : α) : β :=
  Codiscrete.unwrap ⟨f (.injVal x), λ π ↦ (map_perm f π _).symm⟩

@[simp]
theorem Codiscrete.map_unmap [Infinite 𝔸] {F : Type*}
    [LinearClass F 𝔸 (Codiscrete 𝔸 α) (Codiscrete 𝔸 β)]
    (f : F) (x : Codiscrete 𝔸 α) :
    map (unmap f) x = f x := by
  cases x with
  | injVal x =>
    rw [map_injVal, unmap]
    generalize_proofs pf
    revert pf
    generalize hy : f (injVal x) = y
    intro pf
    cases y with
    | injVal y => rfl
    | injSet s hs => simp [equivariant_iff] at pf; contradiction
  | injSet s hs =>
    rw [map_injSet]
    generalize hy : f (injSet s hs) = y
    cases y with
    | injVal y =>
      have := congr_arg (supp (𝔸 := 𝔸)) hy
      simp only [supp_apply_eq, supp_injVal] at this
      contradiction
    | injSet s hs =>
      have := congr_arg (supp (𝔸 := 𝔸)) hy
      simp only [supp_apply_eq, supp_injSet] at this
      cases this
      rfl

def Codiscrete.unit [Infinite 𝔸] [Nominal 𝔸 α] :
    α →ₗ[𝔸] Codiscrete 𝔸 α :=
  lift Eqv.val

theorem Codiscrete.unit_map [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) (x : α) :
    unit (𝔸 := 𝔸) (f x) = Codiscrete.map f (unit x) := by
  rw [unit, unit, lift_apply, lift_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · simp [supp_apply_eq] at h₁
    contradiction
  · simp only [supp_apply_eq, Finset.ne_empty_iff_nonempty] at h₁
    rw [← Finset.ne_empty_iff_nonempty] at h₁
    contradiction
  · simp [supp_apply_eq]

def Codiscrete.counit [Infinite 𝔸] [Nominal 𝔸 α] :
    Eqv 𝔸 (Codiscrete 𝔸 (Eqv 𝔸 α)) ≃[𝔸] Eqv 𝔸 α where
  toFun x := Codiscrete.unwrap x
  invFun x := ⟨.injVal x, by simp [equivariant_iff]⟩
  left_inv x := by
    obtain ⟨x | ⟨s, hs⟩, h⟩ := x
    · rfl
    · simp [equivariant_iff] at h
      contradiction
  map_perm' _ _ := by simp

theorem Codiscrete.adj_unit_naturality [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) (x : α) :
    lift Eqv.dup (f x) = map (Eqv.map (Eqv.map f)) (lift Eqv.dup x) := by
  rw [lift_apply, lift_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · simp [supp_apply_eq] at h₁
    contradiction
  · simp only [supp_apply_eq, Finset.ne_empty_iff_nonempty] at h₁
    rw [← Finset.ne_empty_iff_nonempty] at h₁
    contradiction
  · simp [supp_apply_eq]

theorem Codiscrete.adj_counit_naturality [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) (x : Eqv 𝔸 (Codiscrete 𝔸 (Eqv 𝔸 α))) :
    (counit (x.map (map (Eqv.map f)))).val = f (counit x).val := by
  obtain ⟨x | ⟨s, hs⟩, h⟩ := x
  · rfl
  · simp [equivariant_iff] at h
    contradiction

theorem Codiscrete.left_triangle_components [Infinite 𝔸] [Nominal 𝔸 α] (x : Eqv 𝔸 α) :
    (counit (x.map (lift Eqv.dup))).val = x := by
  simp only [counit, unwrap, ne_eq, Eqv.map, lift_apply, Eqv.supp_val, ↓reduceDIte,
    LinearMap.mk_map, EquivariantMap.mk_map, LinearEquiv.mk_apply]
  rfl

theorem Codiscrete.right_triangle_components [Infinite 𝔸] [Nominal 𝔸 α]
    (x : Codiscrete 𝔸 (Eqv 𝔸 α)) :
    map (Eqv.map (counit.toLinearMap.trans Eqv.val)) (lift Eqv.dup x) = x := by
  cases x with
  | injVal x => rfl
  | injSet s hs => simp [lift_apply, map, hs]
