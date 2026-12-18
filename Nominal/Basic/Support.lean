module

public import Nominal.Basic.Nominal
public import Nominal.Basic.Map
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.TypeStar

public section

/-!
# The support map

In this file, we define the equivariant and linear map {lit}`supp : α → Finset 𝔸`,
and prove a number of basic properties about it.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β : Type*}

/-- Transport a support along an equality of inhabitants. -/
@[expose]
def Support.cast [MulPerm 𝔸 α] {x y : α} (s : Support 𝔸 x) (h : x = y) :
    Support 𝔸 y where
  supp := s.supp
  supports := h ▸ s.supports

@[simp]
theorem Support.mem_cast [MulPerm 𝔸 α] {x y : α} (s : Support 𝔸 x) (h : x = y) (a : 𝔸) :
    a ∈ s.cast h ↔ a ∈ s :=
  Iff.rfl

/-- Transport a support along an equality of underlying sets. -/
@[expose]
def Support.change [MulPerm 𝔸 α] {x : α} (s : Support 𝔸 x) (t : Finset 𝔸) (h : s.supp = t) :
    Support 𝔸 x where
  supp := t
  supports := h ▸ s.supports

@[simp]
theorem Support.mem_change [MulPerm 𝔸 α] {x : α} (s : Support 𝔸 x)
    (t : Finset 𝔸) (h : s.supp = t) (a : 𝔸) :
    a ∈ s.change t h ↔ a ∈ t :=
  Iff.rfl

/-- Transport a minimum support along an equality of underlying sets. -/
@[expose]
def Finsupp.change [MulPerm 𝔸 α] {x : α} (s : Finsupp 𝔸 x) (t : Finset 𝔸) (h : s.supp = t) :
    Finsupp 𝔸 x where
  supp := t
  supports := h ▸ s.supports
  isBot := h ▸ s.isBot

@[simp]
theorem Finsupp.mem_change [MulPerm 𝔸 α] {x : α} (s : Finsupp 𝔸 x)
    (t : Finset 𝔸) (h : s.supp = t) (a : 𝔸) :
    a ∈ s.change t h ↔ a ∈ t :=
  Iff.rfl

theorem Supports.perm {α : Sort*} [MulPerm 𝔸 α] {s : Finset 𝔸} {x : α}
    (h : Supports s x) (π : Finperm 𝔸) :
    Supports (π ⬝ s) (π ⬝ x) := by
  intro π' hπ'
  rw [← inv_perm_eq_iff, ← mul_perm, ← mul_perm, h]
  aesop

theorem Supports.unperm_iff {α : Sort*} [MulPerm 𝔸 α] {s : Finset 𝔸} {x : α} (π : Finperm 𝔸) :
    Supports s (π ⬝ x) ↔ Supports (π⁻¹ ⬝ s) x :=
  ⟨by convert (Supports.perm · π⁻¹); simp, by convert (Supports.perm · π); simp⟩

/-- If {lean}`s` supports {lean}`x`, then {lit}`π ⬝ s` supports {lit}`π ⬝ x`. -/
@[expose]
def Support.perm [MulPerm 𝔸 α] {x : α} (s : Support 𝔸 x) (π : Finperm 𝔸) :
    Support 𝔸 (π ⬝ x) where
  supp := π ⬝ s.supp
  supports := s.supports.perm π

@[simp]
theorem Support.mem_perm [MulPerm 𝔸 α] {x : α} (s : Support 𝔸 x) (π : Finperm 𝔸) (a : 𝔸) :
    a ∈ s.perm π ↔ π⁻¹ a ∈ s := by
  rw [perm]
  simp

/-- If {given (type := "Finset 𝔸")}`s` supports {lean}`π ⬝ x`, then {lean}`π⁻¹ ⬝ s` supports
{lean}`x`. -/
@[expose]
def Support.unperm [MulPerm 𝔸 α] {x : α} {π : Finperm 𝔸} (s : Support 𝔸 (π ⬝ x)) :
    Support 𝔸 x :=
  (s.perm π⁻¹).cast (inv_perm_perm π x)

/-- If {given (type := "Finset 𝔸")}`s` is the minimum support for {lean}`x`,
then {lean}`π ⬝ s` is the minimum support for {lean}`π ⬝ x`. -/
@[expose]
def Finsupp.perm [MulPerm 𝔸 α] {x : α} (s : Finsupp 𝔸 x) (π : Finperm 𝔸) :
    Finsupp 𝔸 (π ⬝ x) where
  isBot := by
    intro t a ha
    simp only [Support.mem_supp, Support.mem_perm, mem_toSupport] at ha
    have := s.isBot t.unperm ha
    simpa [Support.unperm] using this
  __ := s.toSupport.perm π

/-!
## The support map
-/

/-- The map that sends every element of a nominal set to its minimum support.
This is equivariant and linear. -/
@[expose]
def supp [Infinite 𝔸] [Nominal 𝔸 α] : α →ₗ[𝔸] Finset 𝔸 where
  toFun x := (Nominal.finsupp x).supp
  map_perm' π x := by
    change _ = ((Nominal.finsupp x).perm π).supp
    rw [Finsupp.ext (Nominal.finsupp (π ⬝ x))]
  supports_of_map_supports' x s hs := by
    have := (Nominal.finsupp (Nominal.finsupp x).supp).isBot ⟨s, hs⟩
    apply (Nominal.finsupp x).supports.mono
    intro a ha
    apply this
    erw [Finset.mem_biUnion]
    use ⟨a, ha⟩
    simp only [Finset.mem_attach, Support.mem_supp, Finsupp.mem_toSupport, true_and]
    exact Finset.mem_singleton_self a

theorem supp_supports [Infinite 𝔸] [Nominal 𝔸 α] (x : α) :
    Supports (supp (𝔸 := 𝔸) x) x :=
  (Nominal.finsupp x).supports

theorem supp_subset [Infinite 𝔸] [Nominal 𝔸 α] (x : α) {t : Finset 𝔸} (ht : Supports t x) :
    supp x ⊆ t :=
  (Nominal.finsupp x).isBot ⟨t, ht⟩

/-- {lean}`t` supports {lean}`x` if and only if
{lean}`t` is a superset of the minimum support of {lean}`x`. -/
theorem supports_iff [Infinite 𝔸] [Nominal 𝔸 α] (x : α) {t : Finset 𝔸} :
    Supports t x ↔ supp x ⊆ t :=
  ⟨supp_subset x, (supp_supports x).mono⟩

instance [Infinite 𝔸] {α : Type*} [Nominal 𝔸 α] (x : α) : Inhabited (Support 𝔸 x) :=
  ⟨⟨supp x, supp_supports x⟩⟩

@[simp]
theorem Nominal.support_nonempty {α : Sort*} [Nominal 𝔸 α] (x : α) :
    Nonempty (Support 𝔸 x) :=
  ⟨(Nominal.finsupp x).toSupport⟩

/-- Equivariant injections are linear. -/
@[expose]
def LinearMap.mkOfInjective [Nominal 𝔸 α] [Nominal 𝔸 β] (f : α →ₑ[𝔸] β)
    (hf : Function.Injective f) : α →ₗ[𝔸] β where
  toEquivariantMap := f
  supports_of_map_supports' x s hs := by
    intro π hπ
    have : π ⬝ f x = f x := hs π hπ
    rw [← map_perm] at this
    exact hf this

/-- An alternative way to construct linear maps: if {lean}`f` is equivariant and support-enlarging,
it is linear. -/
@[expose]
def LinearMap.mkOfSuppSubset [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (f : α →ₑ[𝔸] β)
    (hf : ∀ x, supp (𝔸 := 𝔸) x ⊆ supp (f x)) : α →ₗ[𝔸] β where
  toEquivariantMap := f
  supports_of_map_supports' x s hs := by
    apply (supp_supports x).mono
    apply (hf _).trans
    exact supp_subset (f x) hs

/-- An alternative way to construct linear maps: if {lean}`f` is equivariant and support-preserving,
it is linear. -/
@[expose]
def LinearMap.mkOfSuppEq [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β] (f : α →ₑ[𝔸] β)
    (hf : ∀ x, supp (𝔸 := 𝔸) x = supp (f x)) : α →ₗ[𝔸] β where
  toEquivariantMap := f
  supports_of_map_supports' x s hs := by
    apply (supp_supports x).mono
    rw [hf]
    exact supp_subset (f x) hs

@[simp]
theorem LinearMap.mkOfSuppEq_map [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    (f : α →ₑ[𝔸] β) (hf : ∀ x, supp (𝔸 := 𝔸) x = supp (f x)) (x : α) :
    (mkOfSuppEq f hf) x = f x :=
  rfl

theorem supp_apply_subset [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F) (x : α) :
    supp (𝔸 := 𝔸) (f x) ⊆ supp x :=
  (supp_subset (f x)) ((supp_supports (𝔸 := 𝔸) x).apply f)

/-- This is not a {attr}`@[simp]` lemma because this the RHS is not always actually simpler. -/
theorem supp_apply_eq [Infinite 𝔸] [Nominal 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F) (x : α) :
    supp (𝔸 := 𝔸) (f x) = supp x :=
  subset_antisymm
    (supp_apply_subset f x)
    (supp_subset x (supports_of_map_supports f x _ (supp_supports (f x))))

@[simp]
theorem supp_name_eq [Infinite 𝔸] (a : 𝔸) :
    supp (𝔸 := 𝔸) a = {a} :=
  rfl

@[simp]
protected theorem Finset.supp_eq {α : Type*} [Infinite 𝔸] [Nominal 𝔸 α] (s : Finset α) :
    supp (𝔸 := 𝔸) s = s.biUnion supp := by
  change s.attach.biUnion (λ (x : s) ↦ (Nominal.finsupp (x : α)).supp) = _
  aesop

@[simp]
theorem Finset.biUnion_supp_name [Infinite 𝔸] (s : Finset 𝔸) :
    s.biUnion supp = s :=
  by ext; simp

@[simp]
protected theorem Finset.supp_name_eq [Infinite 𝔸] :
    supp (𝔸 := 𝔸) = .refl (Finset 𝔸) := by
  ext s : 1
  simp

/-- {lean}`Finset 𝔸` is terminal in $`\mathbf{Nom}_=`. -/
theorem eq_supp {α : Type*} [Infinite 𝔸] [Nominal 𝔸 α] (f : α →ₗ[𝔸] Finset 𝔸) :
    f = supp := by
  ext x : 1
  rw [← supp_apply_eq (𝔸 := 𝔸) f x, Finset.supp_name_eq, LinearMap.refl_apply]

@[simp]
theorem supports_name_iff [Infinite 𝔸] (t : Finset 𝔸) (a : 𝔸) :
    Supports t a ↔ a ∈ t := by
  simp [supports_iff]

@[simp]
protected theorem Finset.supports_iff {α : Type*} [Infinite 𝔸] [Nominal 𝔸 α]
    (s : Finset α) (t : Finset 𝔸) :
    Supports t s ↔ ∀ x ∈ s, supp x ⊆ t := by
  simp [supports_iff]

/-!
## Moving supports along equivariant maps
-/

/-- Supports are preserved by equivariant maps. -/
@[expose, simps]
def Support.apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    {x : α} (s : Support 𝔸 x) :
    Support 𝔸 (f x) :=
  ⟨s.supp, s.supports.apply f⟩

@[simp]
theorem Support.mem_apply_iff [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    {x : α} (s : Support 𝔸 x) (a : 𝔸) :
    a ∈ s.apply f ↔ a ∈ s :=
  Iff.rfl

omit [DecidableEq 𝔸] in
theorem Supports.lift [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [LinearClass F 𝔸 α β] {f : F}
    {x : α} (s : Finset 𝔸) (hs : Supports s (f x)) :
    Supports s x :=
  supports_of_map_supports f x s hs

omit [DecidableEq 𝔸] in
/-- This isn't a {attr}`@[simp]` lemma because it's not always wanted. -/
theorem Supports.apply_iff [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [LinearClass F 𝔸 α β] {f : F}
    {x : α} (s : Finset 𝔸) :
    Supports s (f x) ↔ Supports s x :=
  ⟨Supports.lift _, Supports.apply _⟩

/-- Supports are reflected by linear maps. -/
@[expose]
def Support.lift [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [LinearClass F 𝔸 α β] {f : F}
    {x : α} (s : Support 𝔸 (f x)) :
    Support 𝔸 x where
  supp := s.supp
  supports := supports_of_map_supports f x s.supp s.supports

@[simp]
theorem Support.mem_lift [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [LinearClass F 𝔸 α β]
    {f : F} {x : α} (s : Support 𝔸 (f x)) (a : 𝔸) :
    a ∈ lift s ↔ a ∈ s :=
  Iff.rfl

/-- Minimum supports are preserved by linear maps. -/
@[expose]
def Finsupp.apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [LinearClass F 𝔸 α β] (f : F)
    {x : α} (s : Finsupp 𝔸 x) :
    Finsupp 𝔸 (f x) :=
  ⟨s.toSupport.apply f,
    λ t ↦ s.isBot ⟨t.supp, supports_of_map_supports (𝔸 := 𝔸) f x t.supp t.supports⟩⟩

/-- The _nominal lifting lemma:_ minimum supports are reflected by equivariant linear maps.
This is a useful lemma for building {lean}`Nominal` instances. -/
@[expose]
def Finsupp.lift [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [LinearClass F 𝔸 α β] {f : F}
    {x : α} (s : Finsupp 𝔸 (f x)) :
    Finsupp 𝔸 x :=
  ⟨s.toSupport.lift, λ t ↦ s.isBot (t.apply f)⟩

/-- The _nominal lifting lemma:_ minimum supports are reflected by equivariant linear maps.
This is a useful lemma for building {lean}`Nominal` instances. -/
@[expose]
def Finsupp.liftNominal [Infinite 𝔸] [HasPerm 𝔸 α] [Nominal 𝔸 β]
    {F : Type*} [LinearClass F 𝔸 α β] (f : F)
    {x : α} (t : Finset 𝔸) (h : supp (f x) = t) : Finsupp 𝔸 x :=
  Finsupp.lift ((Nominal.finsupp (f x)).change t h)

/-- The _nominal lifting lemma:_ if {lean}`f x` supports {lean}`x` for all {lean}`x`,
then {lean}`x` has minimum support {lean}`f x`.
This is a useful lemma for building {lean}`Nominal` instances. -/
@[expose]
def Finsupp.liftFinset [Infinite 𝔸] [HasPerm 𝔸 α]
    (f : α → Finset 𝔸)
    (hf₁ : ∀ (π : Finperm 𝔸), ∀ (x : α), f (π ⬝ x) = π ⬝ f x)
    (hf₂ : ∀ x, Supports (f x) x) (x : α) : Finsupp 𝔸 x :=
  Finsupp.lift
    (f := LinearMap.mk ⟨f, hf₁⟩ (by intro x s hs; apply (hf₂ x).mono; aesop))
    ((Nominal.finsupp (f x)).change (f x) (by change supp (f x) = f x; simp))

theorem Finsupp.transpositionAux {α : Type*} [MulPerm 𝔸 α]
    {F : Type*} (t : F) [EquivariantClass F 𝔸 α (Finset 𝔸)]
    (h : ∀ x : α, ∀ a ∉ t x, ∀ b ∉ t x, .swap a b ⬝ x = x) (x : α) :
    Supports (t x) x := by
  intro π hπ
  refine Finperm.swap_induction_outside (t x) (p := λ π ↦ π ⬝ x = x) ?_ ?_ π ?_
  · rw [one_perm]
  · intro π a ha b hb hπ
    rw [mul_perm, h x a ha b hb, hπ]
  · rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_ne]
    rintro a ha₁ _ ha₂ rfl
    rw [π.mem_support_iff] at ha₁
    exact ha₁ (hπ a ha₂)

/-- The _transposition lemma_: if {lean}`t : α → Finset 𝔸` is equivariant, and satisfies
{lit}`swap a b ⬝ x = x` for all `a, b ∉ t x`, then {lean}`α` is nominal and {lean}`t`
is the minimum support map. -/
@[expose]
def Finsupp.transposition [Infinite 𝔸] {α : Type*} [MulPerm 𝔸 α]
    {F : Type*} (t : F) [EquivariantClass F 𝔸 α (Finset 𝔸)]
    (h : ∀ x : α, ∀ a ∉ t x, ∀ b ∉ t x, .swap a b ⬝ x = x)
    (x : α) : Finsupp 𝔸 x where
  supp := t x
  supports := transpositionAux t h x
  isBot := by
    rintro ⟨s, hs⟩
    have := hs.apply t
    simp only [Finset.supports_iff (𝔸 := 𝔸), supp_name_eq, Finset.singleton_subset_iff] at this
    exact this
