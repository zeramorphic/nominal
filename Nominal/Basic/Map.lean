module

public import Nominal.Basic.Supports
import Aesop.Frontend.Attribute
import Aesop.Frontend.RuleExpr
import Mathlib.Tactic.TypeStar

public section

/-!
# Equivariant and linear maps

In this file, we define various kinds of map between nominal sets.

- {lit}`α →ₑ[𝔸] β`: equivariant maps, which satisfy {lit}`f (π ⬝ x) = π ⬝ f x`
- {lit}`α →ₗ[𝔸] β`: linear maps, which satisfy
    {lit}`f (π ⬝ x) = π ⬝ f x` and {lit}`supp (f x) = supp x`
- {lit}`α ↪[𝔸] β`: equivariant embeddings, which we show are automatically linear
- {lit}`α ≃[𝔸] β`: equivariant equivalences, which are also automatically linear
    and have a linear inverse

Many of these "bundled" types also have an associated typeclass. For example,
{lit}`EquivariantClass F 𝔸 α β` states that {lit}`F` is a type of maps from {lit}`α` to {lit}`β`
that are at least equivariant (so there is an instance of {lit}`EquivariantClass`
for each of the four function types above). We normally state lemmas in terms of
{lit}`EquivariantClass` and friends, so they apply uniformly to all kinds of map.
-/

variable {𝔸 : Type*} [DecidableEq 𝔸] {α β γ : Type*}

open Finperm

/-- Maps {lit}`f : α → β` that satisfy {lit}`f (π ⬝ x) = π ⬝ f x`. -/
structure EquivariantMap.{v, w} (𝔸 : Type*) (α : Type v) (β : Type w)
    [HasPerm 𝔸 α] [HasPerm 𝔸 β] : Type (max v w) where
  /-- The underlying function. -/
  protected toFun : α → β
  /-- The function commutes with permutation. -/
  protected map_perm' : ∀ (π : Finperm 𝔸), ∀ x, toFun (π ⬝ x) = π ⬝ toFun x

@[inherit_doc]
notation:25 (name := EquivariantMapNotation) α " →ₑ[" 𝔸:25 "] " β:0 => EquivariantMap 𝔸 α β

/-- Maps {lit}`f : α → β` that satisfy {lit}`f (π ⬝ x) = π ⬝ f x` and {lit}`supp (f x) = supp x`.
We state this in a slightly more general way so that the definition can be used even when
{lean}`α` and {lean}`β` are not nominal sets. -/
structure LinearMap (𝔸 : Type*) (α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends EquivariantMap 𝔸 α β where
  /-- The function reflects supports. -/
  protected supports_of_map_supports' : ∀ (x : α), ∀ (s : Finset 𝔸),
    Supports s (toFun x) → Supports s x

@[inherit_doc]
notation:25 (name := LinearMapNotation) α " →ₗ[" 𝔸:25 "] " β:0 => LinearMap 𝔸 α β

/-- Embeddings {lit}`f : α ↪ β` that satisfy {lit}`f (π ⬝ x) = π ⬝ f x`.
They are automatically linear (support-reflecting). -/
structure LinearEmbedding (𝔸 : Type*) (α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends α →ₑ[𝔸] β, α ↪ β

/-- Convert a linear embedding to an embedding. -/
add_decl_doc LinearEmbedding.toEmbedding

@[inherit_doc]
notation:25 (name := LinearEmbeddingNotation) α " ↪[" 𝔸:25 "] " β:0 => LinearEmbedding 𝔸 α β

/-- Equivalences {lit}`f : α ≃ β` that satisfy {lit}`f (π ⬝ x) = π ⬝ f x`.
They are automatically linear (support-reflecting), and their inverses are equivariant
and linear. -/
structure LinearEquiv (𝔸 : Type*) (α β : Type*) [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends α →ₑ[𝔸] β, α ≃ β

/-- Convert a linear equivalence to an equivalence. -/
add_decl_doc LinearEquiv.toEquiv

@[inherit_doc]
notation:25 (name := LinearEquivNotation) α " ≃[" 𝔸:25 "] " β:0 => LinearEquiv 𝔸 α β

/-- A class axiomatising the properties of maps {lean}`α →ₑ[𝔸] β`. -/
class EquivariantClass (F : Type*) (𝔸 : outParam Type*) (α β : outParam Type*)
    [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends FunLike F α β where
  map_perm : ∀ (f : F), ∀ (π : Finperm 𝔸), ∀ (x : α), f (π ⬝ x) = π ⬝ f x

export EquivariantClass (map_perm)

attribute [simp] map_perm

/-- A class axiomatising the properties of maps {lean}`α →ₗ[𝔸] β`. -/
class LinearClass (F : Type*) (𝔸 : outParam Type*) (α β : outParam Type*)
    [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    extends EquivariantClass F 𝔸 α β where
  supports_of_map_supports : ∀ (f : F), ∀ (x : α), ∀ (s : Finset 𝔸),
    Supports s (f x) → Supports s x

export LinearClass (supports_of_map_supports)

/-!
## Instances
-/

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : EquivariantClass (α →ₑ[𝔸] β) 𝔸 α β where
  coe := EquivariantMap.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl
  map_perm := EquivariantMap.map_perm'

omit [DecidableEq 𝔸] in
@[ext, aesop apply safe]
theorem EquivariantMap.ext [HasPerm 𝔸 α] [HasPerm 𝔸 β] {e₁ e₂ : α →ₑ[𝔸] β} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.coe_injective (funext h)

omit [DecidableEq 𝔸] in
@[simp]
theorem EquivariantMap.mk_map [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    (f : α → β) (hf : ∀ π, ∀ x, f (π ⬝ x) = π ⬝ f x) (x : α) :
    (⟨f, hf⟩ : α →ₑ[𝔸] β) x = f x :=
  rfl

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : LinearClass (α →ₗ[𝔸] β) 𝔸 α β where
  coe f := f.toFun
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    cases EquivariantMap.ext (congr_fun h)
    rfl
  map_perm f := EquivariantMap.map_perm' f.toEquivariantMap
  supports_of_map_supports f := f.supports_of_map_supports'

omit [DecidableEq 𝔸] in
@[ext, aesop apply safe]
theorem LinearMap.ext [HasPerm 𝔸 α] [HasPerm 𝔸 β] {e₁ e₂ : α →ₗ[𝔸] β} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.coe_injective (funext h)

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearMap.mk_map [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    (f : α →ₑ[𝔸] β) (hf : ∀ (x : α), ∀ (s : Finset 𝔸), Supports s (f x) → Supports s x) (x : α) :
    (⟨f, hf⟩ : α →ₗ[𝔸] β) x = f x :=
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearMap.toEquivariantMap_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] (f : α →ₗ[𝔸] β) (x : α) :
    f.toEquivariantMap x = f x :=
  rfl

/-- Equivariant embeddings are linear. -/
instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : LinearClass (α ↪[𝔸] β) 𝔸 α β where
  coe f := f.toFun
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    cases EquivariantMap.ext (congr_fun h)
    rfl
  map_perm f := EquivariantMap.map_perm' f.toEquivariantMap
  supports_of_map_supports f x s hs π hπ := by
    have := hs π hπ
    rwa [← f.map_perm', f.inj'.eq_iff] at this

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : EmbeddingLike (α ↪[𝔸] β) α β where
  injective' f := f.inj'

omit [DecidableEq 𝔸] in
@[ext, aesop apply safe]
theorem LinearEmbedding.ext [HasPerm 𝔸 α] [HasPerm 𝔸 β] {e₁ e₂ : α ↪[𝔸] β} (h : ∀ x, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.coe_injective (funext h)

omit [DecidableEq 𝔸] in
/-- Equivariant maps push supports forward: if {lean}`s` supports {lean}`x`
then also {lean}`s` supports {lean}`f x`. -/
theorem Supports.apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] {F : Type*} [EquivariantClass F 𝔸 α β] (f : F)
    {x : α} {s : Finset 𝔸} (h : Supports s x) :
    Supports s (f x) := by
  intro π hπ
  rw [← map_perm, h π hπ]

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : EquivLike (α ≃[𝔸] β) α β where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv'
  right_inv f := f.right_inv'
  coe_injective' := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h rfl
    cases EquivariantMap.ext (congr_fun h)
    rfl

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : EquivariantClass (α ≃[𝔸] β) 𝔸 α β where
  map_perm f := EquivariantMap.map_perm' f.toEquivariantMap

variable (α) in
/-- The identity linear equivalence. -/
@[expose]
def LinearEquiv.refl [HasPerm 𝔸 α] : α ≃[𝔸] α := {
    toFun := id
    invFun := id
    map_perm' π x := by simp
  }

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.refl_apply [HasPerm 𝔸 α] (x : α) :
    LinearEquiv.refl (𝔸 := 𝔸) α x = x :=
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.mk_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    (f : α →ₑ[𝔸] β) (g : β → α) (h₁ h₂) (x : α) :
    (⟨f, g, h₁, h₂⟩ : α ≃[𝔸] β) x = f x :=
  rfl

/-- The symmetry of a linear equivalence. -/
@[expose]
def LinearEquiv.symm [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) : β ≃[𝔸] α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_perm' π x := by
    rw [← EquivLike.apply_eq_iff_eq e, map_perm]
    erw [EquivLike.apply_inv_apply, EquivLike.apply_inv_apply]

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.refl_symm [HasPerm 𝔸 α] :
    (LinearEquiv.refl (𝔸 := 𝔸) α).symm = LinearEquiv.refl α :=
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.toFun_eq_coe [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) :
    e.toFun = e :=
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.invFun_eq_symm_coe [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) :
    e.invFun = e.symm := by
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.symm_apply_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) (x : α) :
    e.symm (e x) = x :=
  e.left_inv x

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.apply_symm_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) (y : β) :
    e (e.symm y) = y :=
  e.right_inv y

/-- The composition of linear equivalences. -/
@[expose]
def LinearEquiv.trans [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    (e : α ≃[𝔸] β) (f : β ≃[𝔸] γ) : α ≃[𝔸] γ where
  toFun := f ∘ e
  invFun := e.symm ∘ f.symm
  left_inv x := by simp
  right_inv x := by simp
  map_perm' π x := by simp

instance [HasPerm 𝔸 α] [HasPerm 𝔸 β] : LinearClass (α ≃[𝔸] β) 𝔸 α β where
  supports_of_map_supports e x s hs := by
    have := hs.apply e.symm
    rwa [LinearEquiv.symm_apply_apply] at this

/-- The forward direction of any linear equivalences is a linear map. -/
@[expose]
def LinearEquiv.toLinearMap [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) : α →ₗ[𝔸] β where
  toEquivariantMap := e.toEquivariantMap
  supports_of_map_supports' := supports_of_map_supports e

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.toEquivariantMap_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) (x : α) :
    e.toEquivariantMap x = e x :=
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEquiv.toLinearMap_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] (e : α ≃[𝔸] β) (x : α) :
    e.toLinearMap x = e x := by
  rfl

/-!
## Categorical structure
-/

/-- The identity morphism. -/
@[expose]
def EquivariantMap.refl (α : Type*) [HasPerm 𝔸 α] : α →ₑ[𝔸] α where
  toFun := id
  map_perm' _ _ := rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem EquivariantMap.refl_apply [HasPerm 𝔸 α] (x : α) :
    EquivariantMap.refl (𝔸 := 𝔸) α x = x := by
  rfl

/-- The composite of equivariant maps (using {lean}`EquivariantClass`). -/
@[expose]
def EquivariantClass.trans [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 β γ]
    (f : F) (g : G) : α →ₑ[𝔸] γ where
  toFun := g ∘ f
  map_perm' π x := by simp

omit [DecidableEq 𝔸] in
@[simp]
theorem EquivariantClass.trans_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EquivariantClass G 𝔸 β γ]
    (f : F) (g : G) (x : α) :
    EquivariantClass.trans f g x = g (f x) := by
  rfl

/-- The composite of equivariant maps. -/
@[expose]
def EquivariantMap.trans [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    (f : α →ₑ[𝔸] β) (g : β →ₑ[𝔸] γ) : α →ₑ[𝔸] γ :=
  EquivariantClass.trans f g

omit [DecidableEq 𝔸] in
@[simp]
theorem EquivariantMap.trans_def [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    (f : α →ₑ[𝔸] β) (g : β →ₑ[𝔸] γ) :
    f.trans g = EquivariantClass.trans f g := by
  rfl

/-- The identity morphism. -/
@[expose]
def LinearMap.refl (α : Type*) [HasPerm 𝔸 α] : α →ₗ[𝔸] α where
  supports_of_map_supports' _ _ := id
  __ := EquivariantMap.refl α

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearMap.refl_apply [HasPerm 𝔸 α] (x : α) :
    LinearMap.refl (𝔸 := 𝔸) α x = x := by
  rfl

/-- The composite of linear maps (using {lean}`LinearClass`). -/
@[expose]
def LinearClass.trans [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 β γ]
    (f : F) (g : G) : α →ₗ[𝔸] γ where
  supports_of_map_supports' x s hs :=
    supports_of_map_supports f x s (supports_of_map_supports g (f x) s hs)
  __ := EquivariantClass.trans f g

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearClass.trans_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    {F G : Type*} [LinearClass F 𝔸 α β] [LinearClass G 𝔸 β γ]
    (f : F) (g : G) (x : α) :
    LinearClass.trans f g x = g (f x) := by
  rfl

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearClass.trans_symm [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    (f : LinearEquiv 𝔸 α β) :
    LinearClass.trans f f.symm = LinearMap.refl α := by
  ext; simp

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearClass.symm_trans [HasPerm 𝔸 α] [HasPerm 𝔸 β]
    (f : LinearEquiv 𝔸 α β) :
    LinearClass.trans f.symm f = LinearMap.refl β := by
  ext; simp

/-- The composite of embeddings. -/
@[expose]
def LinearEmbedding.trans [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EmbeddingLike F α β]
    [EquivariantClass G 𝔸 β γ] [EmbeddingLike G β γ]
    (f : F) (g : G) : α ↪[𝔸] γ where
  toFun := g ∘ f
  map_perm' π x := by simp
  inj' x y h := EmbeddingLike.injective f (EmbeddingLike.injective g h)

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearEmbedding.trans_apply [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    {F G : Type*} [EquivariantClass F 𝔸 α β] [EmbeddingLike F α β]
    [EquivariantClass G 𝔸 β γ] [EmbeddingLike G β γ]
    (f : F) (g : G) (x : α) :
    LinearEmbedding.trans f g x = g (f x) := by
  rfl

/-- The composite of linear maps. -/
@[expose]
def LinearMap.trans [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    (f : α →ₗ[𝔸] β) (g : β →ₗ[𝔸] γ) : α →ₗ[𝔸] γ :=
  LinearClass.trans f g

omit [DecidableEq 𝔸] in
@[simp]
theorem LinearMap.trans_def [HasPerm 𝔸 α] [HasPerm 𝔸 β] [HasPerm 𝔸 γ]
    (f : α →ₗ[𝔸] β) (g : β →ₗ[𝔸] γ) :
    f.trans g = LinearClass.trans f g := by
  rfl
