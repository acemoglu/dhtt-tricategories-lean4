/-
  TriDHTT — Strict 2-Categories (`Strict2Cat`)
  Forms the hom-2-categories `Hom(a, b)` of a `GrayCategory`, equipped with
  homogeneous `eqToHom₂` boundary transport and middle-four interchange.
  100% constructive (zero `Classical.choice`, zero `sorry`).
-/
namespace TriDHTT

/-- Data and 1-morphism laws of a strict 2-category (prior to 2-morphism coherence
with `id_comp₁`, `comp₁_id`, `assoc₁`), allowing `eqToHom₂` to be defined cleanly. -/
structure Strict2CatCore where
  Obj : Type
  Hom : Obj → Obj → Type
  Hom2 : ∀ {f g : Obj}, Hom f g → Hom f g → Type
  id₁ : (f : Obj) → Hom f f
  comp₁ : ∀ {f g h : Obj}, Hom g h → Hom f g → Hom f h
  id_comp₁ : ∀ {f g : Obj} (α : Hom f g), comp₁ (id₁ g) α = α
  comp₁_id : ∀ {f g : Obj} (α : Hom f g), comp₁ α (id₁ f) = α
  assoc₁ : ∀ {f g h k : Obj} (γ : Hom h k) (β : Hom g h) (α : Hom f g),
    comp₁ (comp₁ γ β) α = comp₁ γ (comp₁ β α)
  id₂ : ∀ {f g : Obj} (α : Hom f g), Hom2 α α
  vcomp : ∀ {f g : Obj} {α β γ : Hom f g}, Hom2 β γ → Hom2 α β → Hom2 α γ
  id_vcomp : ∀ {f g : Obj} {α β : Hom f g} (Φ : Hom2 α β), vcomp (id₂ β) Φ = Φ
  vcomp_id : ∀ {f g : Obj} {α β : Hom f g} (Φ : Hom2 α β), vcomp Φ (id₂ α) = Φ
  vcomp_assoc : ∀ {f g : Obj} {α β γ δ : Hom f g}
    (Θ : Hom2 γ δ) (Ψ : Hom2 β γ) (Φ : Hom2 α β),
    vcomp (vcomp Θ Ψ) Φ = vcomp Θ (vcomp Ψ Φ)
  hcomp : ∀ {f g h : Obj} {β₁ β₂ : Hom g h} {α₁ α₂ : Hom f g},
    Hom2 β₁ β₂ → Hom2 α₁ α₂ → Hom2 (comp₁ β₁ α₁) (comp₁ β₂ α₂)
  hcomp_id : ∀ {f g h : Obj} (β : Hom g h) (α : Hom f g),
    hcomp (id₂ β) (id₂ α) = id₂ (comp₁ β α)
  interchange : ∀ {f g h : Obj} {β₁ β₂ β₃ : Hom g h} {α₁ α₂ α₃ : Hom f g}
    (Ψ₂ : Hom2 β₂ β₃) (Ψ₁ : Hom2 β₁ β₂) (Φ₂ : Hom2 α₂ α₃) (Φ₁ : Hom2 α₁ α₂),
    vcomp (hcomp Ψ₂ Φ₂) (hcomp Ψ₁ Φ₁) = hcomp (vcomp Ψ₂ Ψ₁) (vcomp Φ₂ Φ₁)

namespace Strict2CatCore

/-- Canonical identity 1-morphism transporting along propositional object equality. -/
def eqToHom₁ (K : Strict2CatCore) {f g : K.Obj} (h : f = g) : K.Hom f g :=
  match g, h with
  | _, rfl => K.id₁ f

@[simp] theorem eqToHom₁_refl (K : Strict2CatCore) (f : K.Obj) :
    K.eqToHom₁ (rfl : f = f) = K.id₁ f := rfl

theorem eqToHom₁_trans (K : Strict2CatCore) {f g h : K.Obj}
    (p₁ : f = g) (p₂ : g = h) :
    K.comp₁ (K.eqToHom₁ p₂) (K.eqToHom₁ p₁) = K.eqToHom₁ (p₁.trans p₂) := by
  cases p₁; cases p₂
  exact K.id_comp₁ (K.id₁ f)

/-- Canonical identity 2-morphism transporting along propositional 1-morphism equality. -/
def eqToHom₂ (K : Strict2CatCore) {f g : K.Obj} {α β : K.Hom f g} (h : α = β) :
    K.Hom2 α β :=
  match β, h with
  | _, rfl => K.id₂ α

@[simp] theorem eqToHom₂_refl (K : Strict2CatCore) {f g : K.Obj} (α : K.Hom f g) :
    K.eqToHom₂ (rfl : α = α) = K.id₂ α := rfl

theorem eqToHom₂_trans (K : Strict2CatCore) {f g : K.Obj} {α β γ : K.Hom f g}
    (h₁ : α = β) (h₂ : β = γ) :
    K.vcomp (K.eqToHom₂ h₂) (K.eqToHom₂ h₁) = K.eqToHom₂ (h₁.trans h₂) := by
  cases h₁; cases h₂
  exact K.id_vcomp (K.id₂ α)

theorem hcomp_eqToHom₂ (K : Strict2CatCore) {f g h : K.Obj}
    {β₁ β₂ : K.Hom g h} {α₁ α₂ : K.Hom f g} (hβ : β₁ = β₂) (hα : α₁ = α₂) :
    K.hcomp (K.eqToHom₂ hβ) (K.eqToHom₂ hα) =
      K.eqToHom₂ (by rw [hβ, hα]) := by
  cases hβ; cases hα
  exact K.hcomp_id β₁ α₁

/-- Conjugate a 2-morphism `Φ : α₁ ⇒ β₁` along boundary equalities `hα : α₁ = α₂`, `hβ : β₁ = β₂`. -/
def conjEq (K : Strict2CatCore) {f g : K.Obj} {α₁ α₂ β₁ β₂ : K.Hom f g}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (Φ : K.Hom2 α₁ β₁) : K.Hom2 α₂ β₂ :=
  K.vcomp (K.eqToHom₂ hβ) (K.vcomp Φ (K.eqToHom₂ hα.symm))

@[simp] theorem conjEq_refl (K : Strict2CatCore) {f g : K.Obj} {α β : K.Hom f g}
    (Φ : K.Hom2 α β) :
    K.conjEq (rfl : α = α) (rfl : β = β) Φ = Φ := by
  unfold conjEq
  rw [eqToHom₂_refl, eqToHom₂_refl, K.vcomp_id, K.id_vcomp]

theorem conjEq_vcomp (K : Strict2CatCore) {f g : K.Obj}
    {α₁ α₂ β₁ β₂ γ₁ γ₂ : K.Hom f g}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hγ : γ₁ = γ₂)
    (Ψ : K.Hom2 β₁ γ₁) (Φ : K.Hom2 α₁ β₁) :
    K.vcomp (K.conjEq hβ hγ Ψ) (K.conjEq hα hβ Φ) =
      K.conjEq hα hγ (K.vcomp Ψ Φ) := by
  cases hα; cases hβ; cases hγ
  simp only [conjEq_refl]

theorem conjEq_id (K : Strict2CatCore) {f g : K.Obj} {α₁ α₂ : K.Hom f g}
    (hα : α₁ = α₂) :
    K.conjEq hα hα (K.id₂ α₁) = K.id₂ α₂ := by
  cases hα
  exact K.conjEq_refl (K.id₂ α₁)

/-- Left 1-morphism whiskering of a 2-morphism inside `K`. -/
def whiskerL (K : Strict2CatCore) {f g h : K.Obj} (β : K.Hom g h)
    {α₁ α₂ : K.Hom f g} (Φ : K.Hom2 α₁ α₂) :
    K.Hom2 (K.comp₁ β α₁) (K.comp₁ β α₂) :=
  K.hcomp (K.id₂ β) Φ

/-- Right 1-morphism whiskering of a 2-morphism inside `K`. -/
def whiskerR (K : Strict2CatCore) {f g h : K.Obj}
    {β₁ β₂ : K.Hom g h} (Ψ : K.Hom2 β₁ β₂) (α : K.Hom f g) :
    K.Hom2 (K.comp₁ β₁ α) (K.comp₁ β₂ α) :=
  K.hcomp Ψ (K.id₂ α)

theorem whiskerL_id (K : Strict2CatCore) {f g h : K.Obj} (β : K.Hom g h) (α : K.Hom f g) :
    K.whiskerL β (K.id₂ α) = K.id₂ (K.comp₁ β α) :=
  K.hcomp_id β α

theorem whiskerR_id (K : Strict2CatCore) {f g h : K.Obj} (β : K.Hom g h) (α : K.Hom f g) :
    K.whiskerR (K.id₂ β) α = K.id₂ (K.comp₁ β α) :=
  K.hcomp_id β α

theorem whiskerL_vcomp (K : Strict2CatCore) {f g h : K.Obj} (β : K.Hom g h)
    {α₁ α₂ α₃ : K.Hom f g} (Φ₂ : K.Hom2 α₂ α₃) (Φ₁ : K.Hom2 α₁ α₂) :
    K.whiskerL β (K.vcomp Φ₂ Φ₁) = K.vcomp (K.whiskerL β Φ₂) (K.whiskerL β Φ₁) := by
  unfold whiskerL
  rw [K.interchange, K.id_vcomp]

theorem whiskerR_vcomp (K : Strict2CatCore) {f g h : K.Obj}
    {β₁ β₂ β₃ : K.Hom g h} (Ψ₂ : K.Hom2 β₂ β₃) (Ψ₁ : K.Hom2 β₁ β₂) (α : K.Hom f g) :
    K.whiskerR (K.vcomp Ψ₂ Ψ₁) α = K.vcomp (K.whiskerR Ψ₂ α) (K.whiskerR Ψ₁ α) := by
  unfold whiskerR
  rw [K.interchange, K.id_vcomp]

/-- Disjoint middle-four commutation: whiskering on the left and right commute. -/
theorem whisker_exchange (K : Strict2CatCore) {f g h : K.Obj}
    {β₁ β₂ : K.Hom g h} {α₁ α₂ : K.Hom f g}
    (Ψ : K.Hom2 β₁ β₂) (Φ : K.Hom2 α₁ α₂) :
    K.vcomp (K.whiskerR Ψ α₂) (K.whiskerL β₁ Φ) = K.hcomp Ψ Φ ∧
    K.vcomp (K.whiskerL β₂ Φ) (K.whiskerR Ψ α₁) = K.hcomp Ψ Φ := by
  constructor
  · unfold whiskerR whiskerL
    rw [K.interchange, K.vcomp_id, K.id_vcomp]
  · unfold whiskerR whiskerL
    rw [K.interchange, K.id_vcomp, K.vcomp_id]

end Strict2CatCore

/-- A full **Strict 2-Category**: `Strict2CatCore` together with compatibility of
horizontal 2-morphism composition `hcomp` with the propositional 1-morphism unit
and associativity laws `id_comp₁`, `comp₁_id`, `assoc₁`. -/
structure Strict2Cat extends Strict2CatCore where
  id_hcomp : ∀ {f g : Obj} {α₁ α₂ : Hom f g} (Φ : Hom2 α₁ α₂),
    vcomp (toStrict2CatCore.eqToHom₂ (id_comp₁ α₂)) (hcomp (id₂ (id₁ g)) Φ) =
      vcomp Φ (toStrict2CatCore.eqToHom₂ (id_comp₁ α₁))
  hcomp_id_right : ∀ {f g : Obj} {α₁ α₂ : Hom f g} (Φ : Hom2 α₁ α₂),
    vcomp (toStrict2CatCore.eqToHom₂ (comp₁_id α₂)) (hcomp Φ (id₂ (id₁ f))) =
      vcomp Φ (toStrict2CatCore.eqToHom₂ (comp₁_id α₁))
  hcomp_assoc : ∀ {f g h k : Obj}
    {γ₁ γ₂ : Hom h k} {β₁ β₂ : Hom g h} {α₁ α₂ : Hom f g}
    (Θ : Hom2 γ₁ γ₂) (Ψ : Hom2 β₁ β₂) (Φ : Hom2 α₁ α₂),
    vcomp (toStrict2CatCore.eqToHom₂ (assoc₁ γ₂ β₂ α₂)) (hcomp (hcomp Θ Ψ) Φ) =
      vcomp (hcomp Θ (hcomp Ψ Φ)) (toStrict2CatCore.eqToHom₂ (assoc₁ γ₁ β₁ α₁))

namespace Strict2Cat

/-- Inherit `eqToHom₁` directly on `Strict2Cat`. -/
abbrev eqToHom₁ (K : Strict2Cat) {f g : K.Obj} (h : f = g) : K.Hom f g :=
  K.toStrict2CatCore.eqToHom₁ h

/-- Inherit `eqToHom₂` directly on `Strict2Cat`. -/
abbrev eqToHom₂ (K : Strict2Cat) {f g : K.Obj} {α β : K.Hom f g} (h : α = β) :
    K.Hom2 α β :=
  K.toStrict2CatCore.eqToHom₂ h

/-- Inherit `conjEq` directly on `Strict2Cat`. -/
abbrev conjEq (K : Strict2Cat) {f g : K.Obj} {α₁ α₂ β₁ β₂ : K.Hom f g}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (Φ : K.Hom2 α₁ β₁) : K.Hom2 α₂ β₂ :=
  K.toStrict2CatCore.conjEq hα hβ Φ

/-- Inherit `whiskerL` directly on `Strict2Cat`. -/
abbrev whiskerL (K : Strict2Cat) {f g h : K.Obj} (β : K.Hom g h)
    {α₁ α₂ : K.Hom f g} (Φ : K.Hom2 α₁ α₂) :
    K.Hom2 (K.comp₁ β α₁) (K.comp₁ β α₂) :=
  K.toStrict2CatCore.whiskerL β Φ

/-- Inherit `whiskerR` directly on `Strict2Cat`. -/
abbrev whiskerR (K : Strict2Cat) {f g h : K.Obj}
    {β₁ β₂ : K.Hom g h} (Ψ : K.Hom2 β₁ β₂) (α : K.Hom f g) :
    K.Hom2 (K.comp₁ β₁ α) (K.comp₁ β₂ α) :=
  K.toStrict2CatCore.whiskerR Ψ α

/-- An invertible 2-morphism (3-cell isomorphism inside `Hom(a, b)`). -/
structure Iso2 (K : Strict2Cat) {f g : K.Obj} (α β : K.Hom f g) where
  hom : K.Hom2 α β
  inv : K.Hom2 β α
  inv_hom : K.vcomp inv hom = K.id₂ α
  hom_inv : K.vcomp hom inv = K.id₂ β

def eqToIso₂ (K : Strict2Cat) {f g : K.Obj} {α β : K.Hom f g} (h : α = β) :
    K.Iso2 α β where
  hom := K.eqToHom₂ h
  inv := K.eqToHom₂ h.symm
  inv_hom := K.toStrict2CatCore.eqToHom₂_trans h h.symm
  hom_inv := K.toStrict2CatCore.eqToHom₂_trans h.symm h

end Strict2Cat

end TriDHTT
