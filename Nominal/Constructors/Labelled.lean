module

public import Nominal.Basic.Support
public import Nominal.Constructors.List
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

/-!
# Labellings of supports
-/

@[expose]
public section

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β γ δ : Type*}

structure Labelled (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (α : Type*) [MulPerm 𝔸 α] where
  val' : α
  atoms' : List 𝔸
  atoms'_nodup : atoms'.Nodup
  supports' : Supports atoms'.toFinset val'
  isBot' : IsBot (Support.mk atoms'.toFinset supports')

theorem Labelled.ext' [MulPerm 𝔸 α] {x y : Labelled 𝔸 α}
    (h : x.val' = y.val') (h' : x.atoms' = y.atoms') :
    x = y := by
  cases x; cases y; cases h; cases h'; rfl

def Labelled.finsupp' [MulPerm 𝔸 α] (x : Labelled 𝔸 α) :
    Finsupp 𝔸 x.val' where
  supp := x.atoms'.toFinset
  supports := x.supports'
  isBot := x.isBot'

instance Labelled.instMulPerm [MulPerm 𝔸 α] : MulPerm 𝔸 (Labelled 𝔸 α) where
  perm π x := {
    val' := π ⬝ x.val'
    atoms' := π ⬝ x.atoms'
    atoms'_nodup := (List.perm_nodup_iff _ _).mpr x.atoms'_nodup
    supports' := by
      convert (x.finsupp'.perm π).supports
      simp [Labelled.finsupp', Finsupp.perm, Support.perm]
    isBot' := by
      convert (x.finsupp'.perm π).isBot
      simp [Labelled.finsupp', Finsupp.perm, Support.perm]
  }
  one_perm := by aesop
  mul_perm := by aesop

def Labelled.val [MulPerm 𝔸 α] : Labelled 𝔸 α →ₗ[𝔸] α where
  toFun := Labelled.val'
  map_perm' _ _ := rfl
  supports_of_map_supports' x s hs π hπ := by
    apply ext'
    · apply hs π hπ
    · apply supp_supports
      intro a ha
      apply hπ
      rw [List.supp_name_eq] at ha
      exact x.isBot' ⟨_, hs⟩ ha

def Labelled.atoms [MulPerm 𝔸 α] : Labelled 𝔸 α →ₗ[𝔸] List 𝔸 where
  toFun := Labelled.atoms'
  map_perm' _ _ := rfl
  supports_of_map_supports' x s hs π hπ := by
    apply ext'
    · apply x.supports'
      intro a ha
      apply hπ
      rw [supports_iff] at hs
      aesop
    · apply hs π hπ

def Labelled.Simps.val [MulPerm 𝔸 α] (x : Labelled 𝔸 α) : α :=
  x.val

def Labelled.Simps.atoms [MulPerm 𝔸 α] (x : Labelled 𝔸 α) : List 𝔸 :=
  x.atoms

initialize_simps_projections Labelled (val' → val, atoms' → atoms)

@[simp]
theorem Labelled.val_mk [MulPerm 𝔸 α]
    (val' : α) (atoms' : List 𝔸) (atoms'_nodup : atoms'.Nodup)
    (supports' : Supports atoms'.toFinset val')
    (isBot' : IsBot (Support.mk atoms'.toFinset supports')) :
    val ⟨val', atoms', atoms'_nodup, supports', isBot'⟩ = val' :=
  rfl

@[simp]
theorem Labelled.atoms_mk [MulPerm 𝔸 α]
    (val' : α) (atoms' : List 𝔸) (atoms'_nodup : atoms'.Nodup)
    (supports' : Supports atoms'.toFinset val')
    (isBot' : IsBot (Support.mk atoms'.toFinset supports')) :
    atoms ⟨val', atoms', atoms'_nodup, supports', isBot'⟩ = atoms' :=
  rfl

@[simp]
theorem Labelled.perm_val [MulPerm 𝔸 α] (x : Labelled 𝔸 α) (π : Finperm 𝔸) :
    (π ⬝ x).val = π ⬝ x.val :=
  rfl

@[simp]
theorem Labelled.perm_atoms [MulPerm 𝔸 α] (x : Labelled 𝔸 α) (π : Finperm 𝔸) :
    (π ⬝ x).atoms = π ⬝ x.atoms :=
  rfl

@[ext]
theorem Labelled.ext [MulPerm 𝔸 α] {x y : Labelled 𝔸 α}
    (h : x.val = y.val) (h' : x.atoms = y.atoms) :
    x = y :=
  Labelled.ext' h h'

theorem Labelled.atoms_nodup [MulPerm 𝔸 α] (x : Labelled 𝔸 α) :
    x.atoms.Nodup :=
  x.atoms'_nodup

theorem Labelled.supports [MulPerm 𝔸 α] (x : Labelled 𝔸 α) :
    Supports x.atoms.toFinset x.val :=
  x.supports'

theorem Labelled.isBot [MulPerm 𝔸 α] (x : Labelled 𝔸 α) :
    IsBot (Support.mk x.atoms.toFinset x.supports') :=
  x.isBot'

def Labelled.finsupp [MulPerm 𝔸 α] (x : Labelled 𝔸 α) :
    Finsupp 𝔸 x.val' where
  supp := x.atoms.toFinset
  supports := x.supports
  isBot := x.isBot

theorem Labelled.mem_atoms_iff [Nominal 𝔸 α] (x : Labelled 𝔸 α) (a : 𝔸) :
    a ∈ x.atoms ↔ a ∈ supp x.val := by
  constructor
  · intro ha
    have := @x.finsupp.isBot ⟨_, supp_supports x.val⟩ a
    simp only [finsupp, List.mem_toFinset] at this
    exact this ha
  · intro ha
    have := supp_subset _ x.supports ha
    rwa [List.mem_toFinset] at this

@[simps]
def Labelled.mapₑ [MulPerm 𝔸 α] [Nominal 𝔸 β] {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) :
    Labelled 𝔸 α →ₑ[𝔸] Labelled 𝔸 β where
  toFun x := {
    val' := f x.val
    atoms' := x.atoms.filter (· ∈ supp (f x.val))
    atoms'_nodup := by
      rw [List.Nodup, List.pairwise_filter]
      apply x.atoms_nodup.imp
      grind
    supports' := by
      convert supp_supports (𝔸 := 𝔸) (f x.val)
      ext a
      simp only [List.toFinset_filter, decide_eq_true_eq, Finset.mem_filter, List.mem_toFinset,
        and_iff_right_iff_imp]
      intro h
      have := supp_subset _ (x.finsupp'.supports.apply f) h
      simp only [finsupp', List.mem_toFinset] at this
      exact this
    isBot' s a ha := by
      apply supp_subset (𝔸 := 𝔸) (f x.val) s.supports
      simp only [List.toFinset_filter, decide_eq_true_eq, Finset.mem_filter,
        List.mem_toFinset] at ha
      exact ha.2
  }
  map_perm' π x := by
    ext : 1
    · simp
      rfl
    classical
    simp only [map_perm, Finset.mem_perm, Finperm.perm_name_eq, atoms_mk]
    conv_rhs => rw [List.perm_def]
    erw [List.map_filter]
    · congr 1
      aesop
    · intro
      simp

@[simps]
def Labelled.mapₗ [MulPerm 𝔸 α] [MulPerm 𝔸 β] {F : Type*} [LinearClass F 𝔸 α β] (f : F) :
    Labelled 𝔸 α →ₗ[𝔸] Labelled 𝔸 β where
  toFun x := {
    val' := f x.val
    atoms' := x.atoms
    atoms'_nodup := x.atoms_nodup
    supports' := x.supports.apply f
    isBot' s a ha := by
      simp only [List.mem_toFinset] at ha
      have := @x.isBot _ _ _ _ _ ⟨_, supports_of_map_supports f x.val _ s.supports⟩ a
      simp only [List.mem_toFinset, Support.mem_supp] at this
      exact this ha
  }
  map_perm' π x := by ext : 1 <;> simp <;> rfl
  supports_of_map_supports' x s hs := by
    apply supports_of_map_supports val
    apply supports_of_map_supports f
    exact hs.apply val

instance [MulPerm 𝔸 α] : Nominal 𝔸 (Labelled 𝔸 α) where
  finsupp _ := Finsupp.liftNominal Labelled.atoms _ rfl

theorem Labelled.supp_eq [MulPerm 𝔸 α] (x : Labelled 𝔸 α) :
    supp (𝔸 := 𝔸) x = supp x.atoms :=
  rfl
