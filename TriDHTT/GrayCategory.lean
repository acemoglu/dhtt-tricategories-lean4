/-
  TriDHTT — Gray-Categories (`GrayCategory`) and Strict `GrayFunctor`s
  Complete semi-strict 3-category specification (Gordon–Power–Street 1995 §3,
  Crans 1999, Gurski 2013 Ch. 3) with all nine interchanger axioms (G1)–(G9)
  stated purely homogeneously via `eqToHom₁` / `eqToHom₂` (zero `Eq.rec`/`HEq`,
  zero `Classical.choice`, zero `sorry`).
-/
import TriDHTT.Strict2Cat

namespace TriDHTT

/-- Underlying 2-dimensional sesquicategory + 3-cell whiskering data and laws of
a Gray-category (prior to the nine interchanger axioms G1–G9). Separating `GrayCore`
lets us prove the 2-cell boundary equalities needed to state G3–G9 homogeneously. -/
structure GrayCore where
  Obj : Type
  hom : Obj → Obj → Strict2Cat
  id₁ : (a : Obj) → (hom a a).Obj
  comp₁ : ∀ {a b c : Obj}, (hom b c).Obj → (hom a b).Obj → (hom a c).Obj
  id_comp₁ : ∀ {a b : Obj} (f : (hom a b).Obj), comp₁ (id₁ b) f = f
  comp₁_id : ∀ {a b : Obj} (f : (hom a b).Obj), comp₁ f (id₁ a) = f
  assoc₁ : ∀ {a b c d : Obj}
    (h : (hom c d).Obj) (g : (hom b c).Obj) (f : (hom a b).Obj),
    comp₁ (comp₁ h g) f = comp₁ h (comp₁ g f)

  /-- Left whiskering of a 2-cell by a 1-cell `g : b → c`. -/
  whiskerL₂ : ∀ {a b c : Obj} (g : (hom b c).Obj) {f f' : (hom a b).Obj},
    (hom a b).Hom f f' → (hom a c).Hom (comp₁ g f) (comp₁ g f')
  /-- Right whiskering of a 2-cell by a 1-cell `f : a → b`. -/
  whiskerR₂ : ∀ {a b c : Obj} {g g' : (hom b c).Obj},
    (hom b c).Hom g g' → (f : (hom a b).Obj) → (hom a c).Hom (comp₁ g f) (comp₁ g' f)

  /-- Left whiskering of a 3-cell by a 1-cell `g : b → c`. -/
  whiskerL₃ : ∀ {a b c : Obj} (g : (hom b c).Obj) {f f' : (hom a b).Obj}
    {α α' : (hom a b).Hom f f'},
    (hom a b).Hom2 α α' → (hom a c).Hom2 (whiskerL₂ g α) (whiskerL₂ g α')
  /-- Right whiskering of a 3-cell by a 1-cell `f : a → b`. -/
  whiskerR₃ : ∀ {a b c : Obj} {g g' : (hom b c).Obj}
    {β β' : (hom b c).Hom g g'},
    (hom b c).Hom2 β β' → (f : (hom a b).Obj) →
    (hom a c).Hom2 (whiskerR₂ β f) (whiskerR₂ β' f)

  -- Strict 2-functoriality of `whiskerL`
  whiskerL₂_id : ∀ {a b c : Obj} (g : (hom b c).Obj) (f : (hom a b).Obj),
    whiskerL₂ g ((hom a b).id₁ f) = (hom a c).id₁ (comp₁ g f)
  whiskerL₂_comp : ∀ {a b c : Obj} (g : (hom b c).Obj) {f₁ f₂ f₃ : (hom a b).Obj}
    (α₂ : (hom a b).Hom f₂ f₃) (α₁ : (hom a b).Hom f₁ f₂),
    whiskerL₂ g ((hom a b).comp₁ α₂ α₁) =
      (hom a c).comp₁ (whiskerL₂ g α₂) (whiskerL₂ g α₁)
  whiskerL₃_id : ∀ {a b c : Obj} (g : (hom b c).Obj) {f f' : (hom a b).Obj}
    (α : (hom a b).Hom f f'),
    whiskerL₃ g ((hom a b).id₂ α) = (hom a c).id₂ (whiskerL₂ g α)
  whiskerL₃_vcomp : ∀ {a b c : Obj} (g : (hom b c).Obj) {f f' : (hom a b).Obj}
    {α₁ α₂ α₃ : (hom a b).Hom f f'}
    (Φ₂ : (hom a b).Hom2 α₂ α₃) (Φ₁ : (hom a b).Hom2 α₁ α₂),
    whiskerL₃ g ((hom a b).vcomp Φ₂ Φ₁) =
      (hom a c).vcomp (whiskerL₃ g Φ₂) (whiskerL₃ g Φ₁)
  whiskerL₃_hcomp : ∀ {a b c : Obj} (g : (hom b c).Obj) {f₁ f₂ f₃ : (hom a b).Obj}
    {β₁ β₂ : (hom a b).Hom f₂ f₃} {α₁ α₂ : (hom a b).Hom f₁ f₂}
    (Ψ : (hom a b).Hom2 β₁ β₂) (Φ : (hom a b).Hom2 α₁ α₂),
    (hom a c).vcomp ((hom a c).eqToHom₂ (whiskerL₂_comp g β₂ α₂))
      (whiskerL₃ g ((hom a b).hcomp Ψ Φ)) =
    (hom a c).vcomp ((hom a c).hcomp (whiskerL₃ g Ψ) (whiskerL₃ g Φ))
      ((hom a c).eqToHom₂ (whiskerL₂_comp g β₁ α₁))

  -- Strict 2-functoriality of `whiskerR`
  whiskerR₂_id : ∀ {a b c : Obj} (g : (hom b c).Obj) (f : (hom a b).Obj),
    whiskerR₂ ((hom b c).id₁ g) f = (hom a c).id₁ (comp₁ g f)
  whiskerR₂_comp : ∀ {a b c : Obj} {g₁ g₂ g₃ : (hom b c).Obj}
    (β₂ : (hom b c).Hom g₂ g₃) (β₁ : (hom b c).Hom g₁ g₂) (f : (hom a b).Obj),
    whiskerR₂ ((hom b c).comp₁ β₂ β₁) f =
      (hom a c).comp₁ (whiskerR₂ β₂ f) (whiskerR₂ β₁ f)
  whiskerR₃_id : ∀ {a b c : Obj} {g g' : (hom b c).Obj}
    (β : (hom b c).Hom g g') (f : (hom a b).Obj),
    whiskerR₃ ((hom b c).id₂ β) f = (hom a c).id₂ (whiskerR₂ β f)
  whiskerR₃_vcomp : ∀ {a b c : Obj} {g g' : (hom b c).Obj}
    {β₁ β₂ β₃ : (hom b c).Hom g g'}
    (Ψ₂ : (hom b c).Hom2 β₂ β₃) (Ψ₁ : (hom b c).Hom2 β₁ β₂) (f : (hom a b).Obj),
    whiskerR₃ ((hom b c).vcomp Ψ₂ Ψ₁) f =
      (hom a c).vcomp (whiskerR₃ Ψ₂ f) (whiskerR₃ Ψ₁ f)
  whiskerR₃_hcomp : ∀ {a b c : Obj} {g₁ g₂ g₃ : (hom b c).Obj}
    {β₁ β₂ : (hom b c).Hom g₂ g₃} {α₁ α₂ : (hom b c).Hom g₁ g₂}
    (Ψ : (hom b c).Hom2 β₁ β₂) (Φ : (hom b c).Hom2 α₁ α₂) (f : (hom a b).Obj),
    (hom a c).vcomp ((hom a c).eqToHom₂ (whiskerR₂_comp β₂ α₂ f))
      (whiskerR₃ ((hom b c).hcomp Ψ Φ) f) =
    (hom a c).vcomp ((hom a c).hcomp (whiskerR₃ Ψ f) (whiskerR₃ Φ f))
      ((hom a c).eqToHom₂ (whiskerR₂_comp β₁ α₁ f))

  -- Sesquicategory / cubical whiskering coherence on 2-cells (mediated by `eqToHom₁`)
  id_whiskerL₂ : ∀ {a b : Obj} {f f' : (hom a b).Obj} (α : (hom a b).Hom f f'),
    (hom a b).comp₁ ((hom a b).eqToHom₁ (id_comp₁ f')) (whiskerL₂ (id₁ b) α) =
      (hom a b).comp₁ α ((hom a b).eqToHom₁ (id_comp₁ f))
  whiskerR_id₂ : ∀ {a b : Obj} {g g' : (hom a b).Obj} (β : (hom a b).Hom g g'),
    (hom a b).comp₁ ((hom a b).eqToHom₁ (comp₁_id g')) (whiskerR₂ β (id₁ a)) =
      (hom a b).comp₁ β ((hom a b).eqToHom₁ (comp₁_id g))
  comp_whiskerL₂ : ∀ {a b c d : Obj}
    (h : (hom c d).Obj) (g : (hom b c).Obj) {f f' : (hom a b).Obj}
    (α : (hom a b).Hom f f'),
    (hom a d).comp₁ ((hom a d).eqToHom₁ (assoc₁ h g f')) (whiskerL₂ (comp₁ h g) α) =
      (hom a d).comp₁ (whiskerL₂ h (whiskerL₂ g α)) ((hom a d).eqToHom₁ (assoc₁ h g f))
  whiskerR_comp₂ : ∀ {a b c d : Obj}
    {h h' : (hom c d).Obj} (γ : (hom c d).Hom h h')
    (g : (hom b c).Obj) (f : (hom a b).Obj),
    (hom a d).comp₁ ((hom a d).eqToHom₁ (assoc₁ h' g f)) (whiskerR₂ (whiskerR₂ γ g) f) =
      (hom a d).comp₁ (whiskerR₂ γ (comp₁ g f)) ((hom a d).eqToHom₁ (assoc₁ h g f))
  whisker_mid₂ : ∀ {a b c d : Obj}
    (h : (hom c d).Obj) {g g' : (hom b c).Obj} (β : (hom b c).Hom g g')
    (f : (hom a b).Obj),
    (hom a d).comp₁ ((hom a d).eqToHom₁ (assoc₁ h g' f)) (whiskerR₂ (whiskerL₂ h β) f) =
      (hom a d).comp₁ (whiskerL₂ h (whiskerR₂ β f)) ((hom a d).eqToHom₁ (assoc₁ h g f))

  -- Sesquicategory / cubical whiskering coherence on 3-cells
  id_whiskerL₃ : ∀ {a b : Obj} {f f' : (hom a b).Obj}
    {α α' : (hom a b).Hom f f'} (Φ : (hom a b).Hom2 α α'),
    (hom a b).vcomp ((hom a b).eqToHom₂ (id_whiskerL₂ α'))
      ((hom a b).whiskerL ((hom a b).eqToHom₁ (id_comp₁ f')) (whiskerL₃ (id₁ b) Φ)) =
    (hom a b).vcomp ((hom a b).whiskerR Φ ((hom a b).eqToHom₁ (id_comp₁ f)))
      ((hom a b).eqToHom₂ (id_whiskerL₂ α))
  whiskerR_id₃ : ∀ {a b : Obj} {g g' : (hom a b).Obj}
    {β β' : (hom a b).Hom g g'} (Ψ : (hom a b).Hom2 β β'),
    (hom a b).vcomp ((hom a b).eqToHom₂ (whiskerR_id₂ β'))
      ((hom a b).whiskerL ((hom a b).eqToHom₁ (comp₁_id g')) (whiskerR₃ Ψ (id₁ a))) =
    (hom a b).vcomp ((hom a b).whiskerR Ψ ((hom a b).eqToHom₁ (comp₁_id g)))
      ((hom a b).eqToHom₂ (whiskerR_id₂ β))
  comp_whiskerL₃ : ∀ {a b c d : Obj}
    (h : (hom c d).Obj) (g : (hom b c).Obj) {f f' : (hom a b).Obj}
    {α α' : (hom a b).Hom f f'} (Φ : (hom a b).Hom2 α α'),
    (hom a d).vcomp ((hom a d).eqToHom₂ (comp_whiskerL₂ h g α'))
      ((hom a d).whiskerL ((hom a d).eqToHom₁ (assoc₁ h g f')) (whiskerL₃ (comp₁ h g) Φ)) =
    (hom a d).vcomp
      ((hom a d).whiskerR (whiskerL₃ h (whiskerL₃ g Φ)) ((hom a d).eqToHom₁ (assoc₁ h g f)))
      ((hom a d).eqToHom₂ (comp_whiskerL₂ h g α))
  whiskerR_comp₃ : ∀ {a b c d : Obj}
    {h h' : (hom c d).Obj} {γ γ' : (hom c d).Hom h h'} (Θ : (hom c d).Hom2 γ γ')
    (g : (hom b c).Obj) (f : (hom a b).Obj),
    (hom a d).vcomp ((hom a d).eqToHom₂ (whiskerR_comp₂ γ' g f))
      ((hom a d).whiskerL ((hom a d).eqToHom₁ (assoc₁ h' g f)) (whiskerR₃ (whiskerR₃ Θ g) f)) =
    (hom a d).vcomp
      ((hom a d).whiskerR (whiskerR₃ Θ (comp₁ g f)) ((hom a d).eqToHom₁ (assoc₁ h g f)))
      ((hom a d).eqToHom₂ (whiskerR_comp₂ γ g f))
  whisker_mid₃ : ∀ {a b c d : Obj}
    (h : (hom c d).Obj) {g g' : (hom b c).Obj}
    {β β' : (hom b c).Hom g g'} (Ψ : (hom b c).Hom2 β β')
    (f : (hom a b).Obj),
    (hom a d).vcomp ((hom a d).eqToHom₂ (whisker_mid₂ h β' f))
      ((hom a d).whiskerL ((hom a d).eqToHom₁ (assoc₁ h g' f)) (whiskerR₃ (whiskerL₃ h Ψ) f)) =
    (hom a d).vcomp
      ((hom a d).whiskerR (whiskerL₃ h (whiskerR₃ Ψ f)) ((hom a d).eqToHom₁ (assoc₁ h g f)))
      ((hom a d).eqToHom₂ (whisker_mid₂ h β f))

namespace GrayCore

/-- 1-cells `a → b`. -/
abbrev Hom₁ (G : GrayCore) (a b : G.Obj) : Type := (G.hom a b).Obj

/-- 2-cells `f ⇒ g`. -/
abbrev Hom₂ (G : GrayCore) {a b : G.Obj} (f g : G.Hom₁ a b) : Type := (G.hom a b).Hom f g

/-- 3-cells `α ⇛ β`. -/
abbrev Hom₃ (G : GrayCore) {a b : G.Obj} {f g : G.Hom₁ a b} (α β : G.Hom₂ f g) : Type :=
  (G.hom a b).Hom2 α β

/-- Identity 2-cell `eqToHom` induced by propositional equality of 1-cells. -/
abbrev eqToHom₂ (G : GrayCore) {a b : G.Obj} {f g : G.Hom₁ a b} (h : f = g) :
    G.Hom₂ f g :=
  (G.hom a b).eqToHom₁ h

@[simp] theorem eqToHom₂_refl (G : GrayCore) {a b : G.Obj} (f : G.Hom₁ a b) :
    G.eqToHom₂ (rfl : f = f) = (G.hom a b).id₁ f := rfl

theorem eqToHom₂_trans (G : GrayCore) {a b : G.Obj} {f g h : G.Hom₁ a b}
    (p₁ : f = g) (p₂ : g = h) :
    (G.hom a b).comp₁ (G.eqToHom₂ p₂) (G.eqToHom₂ p₁) = G.eqToHom₂ (p₁.trans p₂) :=
  (G.hom a b).toStrict2CatCore.eqToHom₁_trans p₁ p₂

theorem whiskerL₂_eqToHom₂ (G : GrayCore) {a b c : G.Obj} (g : G.Hom₁ b c)
    {f₁ f₂ : G.Hom₁ a b} (p : f₁ = f₂) :
    G.whiskerL₂ g (G.eqToHom₂ p) = G.eqToHom₂ (congrArg (G.comp₁ g) p) := by
  cases p
  exact G.whiskerL₂_id g f₁

theorem whiskerR₂_eqToHom₂ (G : GrayCore) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (q : g₁ = g₂) (f : G.Hom₁ a b) :
    G.whiskerR₂ (G.eqToHom₂ q) f = G.eqToHom₂ (congrArg (fun x => G.comp₁ x f) q) := by
  cases q
  exact G.whiskerR₂_id g₁ f

/-- Identity 3-cell `eqToHom` induced by propositional equality of 2-cells. -/
abbrev eqToHom₃ (G : GrayCore) {a b : G.Obj} {f g : G.Hom₁ a b}
    {α β : G.Hom₂ f g} (h : α = β) : G.Hom₃ α β :=
  (G.hom a b).eqToHom₂ h

/-- Source 2-cell of the Gray interchanger `Σ_{β, α}`: `(β ▷ f') •₂ (g ◁ α)`. -/
abbrev interSrc (G : GrayCore) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    G.Hom₂ (G.comp₁ g f) (G.comp₁ g' f') :=
  (G.hom a c).comp₁ (G.whiskerR₂ β f') (G.whiskerL₂ g α)

/-- Target 2-cell of the Gray interchanger `Σ_{β, α}`: `(g' ◁ α) •₂ (β ▷ f)`. -/
abbrev interTgt (G : GrayCore) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    G.Hom₂ (G.comp₁ g f) (G.comp₁ g' f') :=
  (G.hom a c).comp₁ (G.whiskerL₂ g' α) (G.whiskerR₂ β f)

-- Boundary lemmas for G3 and G4 (unit degeneracy)
theorem interSrc_id_left (G : GrayCore) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    G.interSrc ((G.hom b c).id₁ g) α = G.whiskerL₂ g α := by
  unfold interSrc
  rw [G.whiskerR₂_id, (G.hom a c).id_comp₁]

theorem interTgt_id_left (G : GrayCore) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    G.interTgt ((G.hom b c).id₁ g) α = G.whiskerL₂ g α := by
  unfold interTgt
  rw [G.whiskerR₂_id, (G.hom a c).comp₁_id]

theorem interSrc_id_right (G : GrayCore) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') (f : G.Hom₁ a b) :
    G.interSrc β ((G.hom a b).id₁ f) = G.whiskerR₂ β f := by
  unfold interSrc
  rw [G.whiskerL₂_id, (G.hom a c).comp₁_id]

theorem interTgt_id_right (G : GrayCore) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') (f : G.Hom₁ a b) :
    G.interTgt β ((G.hom a b).id₁ f) = G.whiskerR₂ β f := by
  unfold interTgt
  rw [G.whiskerL₂_id, (G.hom a c).id_comp₁]

-- Boundary lemmas for G5 (left vertical composite)
theorem interSrc_comp_left (G : GrayCore) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (α : G.Hom₂ f f') :
    G.interSrc ((G.hom b c).comp₁ β₂ β₁) α =
      (G.hom a c).comp₁ (G.whiskerR₂ β₂ f') (G.interSrc β₁ α) := by
  unfold interSrc
  rw [G.whiskerR₂_comp, (G.hom a c).assoc₁]

theorem interMid_comp_left (G : GrayCore) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (α : G.Hom₂ f f') :
    (G.hom a c).comp₁ (G.whiskerR₂ β₂ f') (G.interTgt β₁ α) =
      (G.hom a c).comp₁ (G.interSrc β₂ α) (G.whiskerR₂ β₁ f) := by
  unfold interTgt interSrc
  rw [← (G.hom a c).assoc₁]

theorem interTgt_comp_left (G : GrayCore) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (α : G.Hom₂ f f') :
    (G.hom a c).comp₁ (G.interTgt β₂ α) (G.whiskerR₂ β₁ f) =
      G.interTgt ((G.hom b c).comp₁ β₂ β₁) α := by
  unfold interTgt
  rw [(G.hom a c).assoc₁, ← G.whiskerR₂_comp]

-- Boundary lemmas for G6 (right vertical composite)
theorem interSrc_comp_right (G : GrayCore) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    G.interSrc β ((G.hom a b).comp₁ α₂ α₁) =
      (G.hom a c).comp₁ (G.interSrc β α₂) (G.whiskerL₂ g α₁) := by
  unfold interSrc
  rw [G.whiskerL₂_comp, ← (G.hom a c).assoc₁]

theorem interMid_comp_right (G : GrayCore) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    (G.hom a c).comp₁ (G.interTgt β α₂) (G.whiskerL₂ g α₁) =
      (G.hom a c).comp₁ (G.whiskerL₂ g' α₂) (G.interSrc β α₁) := by
  unfold interTgt interSrc
  rw [(G.hom a c).assoc₁]

theorem interTgt_comp_right (G : GrayCore) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    (G.hom a c).comp₁ (G.whiskerL₂ g' α₂) (G.interTgt β α₁) =
      G.interTgt β ((G.hom a b).comp₁ α₂ α₁) := by
  unfold interTgt
  rw [← (G.hom a c).assoc₁, ← G.whiskerL₂_comp]

-- Boundary lemmas for G7 (outer left whiskering `h ◁ β` vs `α`)
theorem interSrc_whiskerL (G : GrayCore) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    (G.hom a d).comp₁ (G.eqToHom₂ (G.assoc₁ h g' f'))
      (G.interSrc (G.whiskerL₂ h β) α) =
    (G.hom a d).comp₁ (G.whiskerL₂ h (G.interSrc β α))
      (G.eqToHom₂ (G.assoc₁ h g f)) := by
  unfold interSrc eqToHom₂
  calc
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f'))
        ((G.hom a d).comp₁ (G.whiskerR₂ (G.whiskerL₂ h β) f') (G.whiskerL₂ (G.comp₁ h g) α))
      = (G.hom a d).comp₁
          ((G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f'))
            (G.whiskerR₂ (G.whiskerL₂ h β) f'))
          (G.whiskerL₂ (G.comp₁ h g) α) := by
          rw [← (G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f'))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f')))
          (G.whiskerL₂ (G.comp₁ h g) α) := by
          rw [G.whisker_mid₂]
    _ = (G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f'))
          ((G.hom a d).comp₁
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))
            (G.whiskerL₂ (G.comp₁ h g) α)) := by
          rw [(G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f'))
          ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f))) := by
          rw [G.comp_whiskerL₂]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f')) (G.whiskerL₂ h (G.whiskerL₂ g α)))
          ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) := by
          rw [← (G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁
          (G.whiskerL₂ h ((G.hom a c).comp₁ (G.whiskerR₂ β f') (G.whiskerL₂ g α)))
          ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) := by
          rw [← G.whiskerL₂_comp]

theorem interTgt_whiskerL (G : GrayCore) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    (G.hom a d).comp₁ (G.eqToHom₂ (G.assoc₁ h g' f'))
      (G.interTgt (G.whiskerL₂ h β) α) =
    (G.hom a d).comp₁ (G.whiskerL₂ h (G.interTgt β α))
      (G.eqToHom₂ (G.assoc₁ h g f)) := by
  unfold interTgt eqToHom₂
  calc
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f'))
        ((G.hom a d).comp₁ (G.whiskerL₂ (G.comp₁ h g') α) (G.whiskerR₂ (G.whiskerL₂ h β) f))
      = (G.hom a d).comp₁
          ((G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f'))
            (G.whiskerL₂ (G.comp₁ h g') α))
          (G.whiskerR₂ (G.whiskerL₂ h β) f) := by
          rw [← (G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g' α))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f)))
          (G.whiskerR₂ (G.whiskerL₂ h β) f) := by
          rw [G.comp_whiskerL₂]
    _ = (G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g' α))
          ((G.hom a d).comp₁
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))
            (G.whiskerR₂ (G.whiskerL₂ h β) f)) := by
          rw [(G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g' α))
          ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ β f))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f))) := by
          rw [G.whisker_mid₂]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g' α)) (G.whiskerL₂ h (G.whiskerR₂ β f)))
          ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) := by
          rw [← (G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁
          (G.whiskerL₂ h ((G.hom a c).comp₁ (G.whiskerL₂ g' α) (G.whiskerR₂ β f)))
          ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) := by
          rw [← G.whiskerL₂_comp]

-- Boundary lemmas for G8 (outer right whiskering `β` vs `α ▷ e`)
theorem interSrc_whiskerR (G : GrayCore) {z a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') (e : G.Hom₁ z a) :
    (G.hom z c).comp₁ (G.eqToHom₂ (G.assoc₁ g' f' e))
      (G.whiskerR₂ (G.interSrc β α) e) =
    (G.hom z c).comp₁ (G.interSrc β (G.whiskerR₂ α e))
      (G.eqToHom₂ (G.assoc₁ g f e)) := by
  unfold interSrc eqToHom₂
  calc
    (G.hom z c).comp₁ ((G.hom z c).eqToHom₁ (G.assoc₁ g' f' e))
        (G.whiskerR₂ ((G.hom a c).comp₁ (G.whiskerR₂ β f') (G.whiskerL₂ g α)) e)
      = (G.hom z c).comp₁ ((G.hom z c).eqToHom₁ (G.assoc₁ g' f' e))
          ((G.hom z c).comp₁ (G.whiskerR₂ (G.whiskerR₂ β f') e)
            (G.whiskerR₂ (G.whiskerL₂ g α) e)) := by
          rw [G.whiskerR₂_comp]
    _ = (G.hom z c).comp₁
          ((G.hom z c).comp₁ ((G.hom z c).eqToHom₁ (G.assoc₁ g' f' e))
            (G.whiskerR₂ (G.whiskerR₂ β f') e))
          (G.whiskerR₂ (G.whiskerL₂ g α) e) := by
          rw [← (G.hom z c).assoc₁]
    _ = (G.hom z c).comp₁
          ((G.hom z c).comp₁ (G.whiskerR₂ β (G.comp₁ f' e))
            ((G.hom z c).eqToHom₁ (G.assoc₁ g f' e)))
          (G.whiskerR₂ (G.whiskerL₂ g α) e) := by
          rw [G.whiskerR_comp₂]
    _ = (G.hom z c).comp₁ (G.whiskerR₂ β (G.comp₁ f' e))
          ((G.hom z c).comp₁
            ((G.hom z c).eqToHom₁ (G.assoc₁ g f' e))
            (G.whiskerR₂ (G.whiskerL₂ g α) e)) := by
          rw [(G.hom z c).assoc₁]
    _ = (G.hom z c).comp₁ (G.whiskerR₂ β (G.comp₁ f' e))
          ((G.hom z c).comp₁ (G.whiskerL₂ g (G.whiskerR₂ α e))
            ((G.hom z c).eqToHom₁ (G.assoc₁ g f e))) := by
          rw [G.whisker_mid₂]
    _ = (G.hom z c).comp₁
          ((G.hom z c).comp₁ (G.whiskerR₂ β (G.comp₁ f' e)) (G.whiskerL₂ g (G.whiskerR₂ α e)))
          ((G.hom z c).eqToHom₁ (G.assoc₁ g f e)) := by
          rw [← (G.hom z c).assoc₁]

theorem interTgt_whiskerR (G : GrayCore) {z a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') (e : G.Hom₁ z a) :
    (G.hom z c).comp₁ (G.eqToHom₂ (G.assoc₁ g' f' e))
      (G.whiskerR₂ (G.interTgt β α) e) =
    (G.hom z c).comp₁ (G.interTgt β (G.whiskerR₂ α e))
      (G.eqToHom₂ (G.assoc₁ g f e)) := by
  unfold interTgt eqToHom₂
  calc
    (G.hom z c).comp₁ ((G.hom z c).eqToHom₁ (G.assoc₁ g' f' e))
        (G.whiskerR₂ ((G.hom a c).comp₁ (G.whiskerL₂ g' α) (G.whiskerR₂ β f)) e)
      = (G.hom z c).comp₁ ((G.hom z c).eqToHom₁ (G.assoc₁ g' f' e))
          ((G.hom z c).comp₁ (G.whiskerR₂ (G.whiskerL₂ g' α) e)
            (G.whiskerR₂ (G.whiskerR₂ β f) e)) := by
          rw [G.whiskerR₂_comp]
    _ = (G.hom z c).comp₁
          ((G.hom z c).comp₁ ((G.hom z c).eqToHom₁ (G.assoc₁ g' f' e))
            (G.whiskerR₂ (G.whiskerL₂ g' α) e))
          (G.whiskerR₂ (G.whiskerR₂ β f) e) := by
          rw [← (G.hom z c).assoc₁]
    _ = (G.hom z c).comp₁
          ((G.hom z c).comp₁ (G.whiskerL₂ g' (G.whiskerR₂ α e))
            ((G.hom z c).eqToHom₁ (G.assoc₁ g' f e)))
          (G.whiskerR₂ (G.whiskerR₂ β f) e) := by
          rw [G.whisker_mid₂]
    _ = (G.hom z c).comp₁ (G.whiskerL₂ g' (G.whiskerR₂ α e))
          ((G.hom z c).comp₁
            ((G.hom z c).eqToHom₁ (G.assoc₁ g' f e))
            (G.whiskerR₂ (G.whiskerR₂ β f) e)) := by
          rw [(G.hom z c).assoc₁]
    _ = (G.hom z c).comp₁ (G.whiskerL₂ g' (G.whiskerR₂ α e))
          ((G.hom z c).comp₁ (G.whiskerR₂ β (G.comp₁ f e))
            ((G.hom z c).eqToHom₁ (G.assoc₁ g f e))) := by
          rw [G.whiskerR_comp₂]
    _ = (G.hom z c).comp₁
          ((G.hom z c).comp₁ (G.whiskerL₂ g' (G.whiskerR₂ α e)) (G.whiskerR₂ β (G.comp₁ f e)))
          ((G.hom z c).eqToHom₁ (G.assoc₁ g f e)) := by
          rw [← (G.hom z c).assoc₁]

-- Boundary lemmas for G9 (inner middle whiskering `γ ▷ g` vs `g ◁ α`)
theorem interSrc_whiskerMid (G : GrayCore) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') (g : G.Hom₁ b c)
    {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    (G.hom a d).comp₁ (G.eqToHom₂ (G.assoc₁ h' g f'))
      (G.interSrc (G.whiskerR₂ γ g) α) =
    (G.hom a d).comp₁ (G.interSrc γ (G.whiskerL₂ g α))
      (G.eqToHom₂ (G.assoc₁ h g f)) := by
  unfold interSrc eqToHom₂
  calc
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f'))
        ((G.hom a d).comp₁ (G.whiskerR₂ (G.whiskerR₂ γ g) f') (G.whiskerL₂ (G.comp₁ h g) α))
      = (G.hom a d).comp₁
          ((G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f'))
            (G.whiskerR₂ (G.whiskerR₂ γ g) f'))
          (G.whiskerL₂ (G.comp₁ h g) α) := by
          rw [← (G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g f'))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f')))
          (G.whiskerL₂ (G.comp₁ h g) α) := by
          rw [G.whiskerR_comp₂]
    _ = (G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g f'))
          ((G.hom a d).comp₁
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))
            (G.whiskerL₂ (G.comp₁ h g) α)) := by
          rw [(G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g f'))
          ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g α))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f))) := by
          rw [G.comp_whiskerL₂]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g f')) (G.whiskerL₂ h (G.whiskerL₂ g α)))
          ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) := by
          rw [← (G.hom a d).assoc₁]

theorem interTgt_whiskerMid (G : GrayCore) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') (g : G.Hom₁ b c)
    {f f' : G.Hom₁ a b} (α : G.Hom₂ f f') :
    (G.hom a d).comp₁ (G.eqToHom₂ (G.assoc₁ h' g f'))
      (G.interTgt (G.whiskerR₂ γ g) α) =
    (G.hom a d).comp₁ (G.interTgt γ (G.whiskerL₂ g α))
      (G.eqToHom₂ (G.assoc₁ h g f)) := by
  unfold interTgt eqToHom₂
  calc
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f'))
        ((G.hom a d).comp₁ (G.whiskerL₂ (G.comp₁ h' g) α) (G.whiskerR₂ (G.whiskerR₂ γ g) f))
      = (G.hom a d).comp₁
          ((G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f'))
            (G.whiskerL₂ (G.comp₁ h' g) α))
          (G.whiskerR₂ (G.whiskerR₂ γ g) f) := by
          rw [← (G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerL₂ h' (G.whiskerL₂ g α))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f)))
          (G.whiskerR₂ (G.whiskerR₂ γ g) f) := by
          rw [G.comp_whiskerL₂]
    _ = (G.hom a d).comp₁ (G.whiskerL₂ h' (G.whiskerL₂ g α))
          ((G.hom a d).comp₁
            ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))
            (G.whiskerR₂ (G.whiskerR₂ γ g) f)) := by
          rw [(G.hom a d).assoc₁]
    _ = (G.hom a d).comp₁ (G.whiskerL₂ h' (G.whiskerL₂ g α))
          ((G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g f))
            ((G.hom a d).eqToHom₁ (G.assoc₁ h g f))) := by
          rw [G.whiskerR_comp₂]
    _ = (G.hom a d).comp₁
          ((G.hom a d).comp₁ (G.whiskerL₂ h' (G.whiskerL₂ g α)) (G.whiskerR₂ γ (G.comp₁ g f)))
          ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) := by
          rw [← (G.hom a d).assoc₁]

end GrayCore

/-- A full **Gray-Category** (category enriched over `(2-Cat, ⊗_Gray, 1)`):
`GrayCore` equipped with the invertible Gray interchanger `Σ_{β, α}` (`inter`,
`interInv`) satisfying all nine Gray-category coherence axioms **(G1)–(G9)**. -/
structure GrayCategory extends GrayCore where
  /-- Forward Gray interchanger `Σ_{β, α} : (β ▷ f') •₂ (g ◁ α) ⇛ (g' ◁ α) •₂ (β ▷ f)`. -/
  inter : ∀ {a b c : Obj} {g g' : (hom b c).Obj} {f f' : (hom a b).Obj}
    (β : (hom b c).Hom g g') (α : (hom a b).Hom f f'),
    (hom a c).Hom2 (toGrayCore.interSrc β α) (toGrayCore.interTgt β α)
  /-- Inverse Gray interchanger `Σ⁻¹_{β, α} : (g' ◁ α) •₂ (β ▷ f) ⇛ (β ▷ f') •₂ (g ◁ α)`. -/
  interInv : ∀ {a b c : Obj} {g g' : (hom b c).Obj} {f f' : (hom a b).Obj}
    (β : (hom b c).Hom g g') (α : (hom a b).Hom f f'),
    (hom a c).Hom2 (toGrayCore.interTgt β α) (toGrayCore.interSrc β α)

  /-- **(G1a)** Left inverse: `Σ⁻¹_{β, α} •₃ Σ_{β, α} = id₃`. -/
  inter_inv_comp : ∀ {a b c : Obj} {g g' : (hom b c).Obj} {f f' : (hom a b).Obj}
    (β : (hom b c).Hom g g') (α : (hom a b).Hom f f'),
    (hom a c).vcomp (interInv β α) (inter β α) =
      (hom a c).id₂ (toGrayCore.interSrc β α)
  /-- **(G1b)** Right inverse: `Σ_{β, α} •₃ Σ⁻¹_{β, α} = id₃`. -/
  inter_comp_inv : ∀ {a b c : Obj} {g g' : (hom b c).Obj} {f f' : (hom a b).Obj}
    (β : (hom b c).Hom g g') (α : (hom a b).Hom f f'),
    (hom a c).vcomp (inter β α) (interInv β α) =
      (hom a c).id₂ (toGrayCore.interTgt β α)

  /-- **(G2)** Naturality of `Σ` with respect to 3-cells `Ψ : β ⇛ β'`, `Φ : α ⇛ α'`. -/
  inter_natural : ∀ {a b c : Obj} {g g' : (hom b c).Obj} {f f' : (hom a b).Obj}
    {β β' : (hom b c).Hom g g'} {α α' : (hom a b).Hom f f'}
    (Ψ : (hom b c).Hom2 β β') (Φ : (hom a b).Hom2 α α'),
    (hom a c).vcomp ((hom a c).hcomp (whiskerL₃ g' Φ) (whiskerR₃ Ψ f)) (inter β α) =
      (hom a c).vcomp (inter β' α') ((hom a c).hcomp (whiskerR₃ Ψ f') (whiskerL₃ g Φ))

  /-- **(G3)** Left unit degeneracy: `Σ_{id₂ g, α} = id₃ (g ◁ α)`. -/
  inter_id_left : ∀ {a b c : Obj} (g : (hom b c).Obj) {f f' : (hom a b).Obj}
    (α : (hom a b).Hom f f'),
    (hom a c).vcomp ((hom a c).eqToHom₂ (toGrayCore.interTgt_id_left g α))
      (inter ((hom b c).id₁ g) α) =
    (hom a c).eqToHom₂ (toGrayCore.interSrc_id_left g α)

  /-- **(G4)** Right unit degeneracy: `Σ_{β, id₂ f} = id₃ (β ▷ f)`. -/
  inter_id_right : ∀ {a b c : Obj} {g g' : (hom b c).Obj}
    (β : (hom b c).Hom g g') (f : (hom a b).Obj),
    (hom a c).vcomp ((hom a c).eqToHom₂ (toGrayCore.interTgt_id_right β f))
      (inter β ((hom a b).id₁ f)) =
    (hom a c).eqToHom₂ (toGrayCore.interSrc_id_right β f)

  /-- **(G5)** Vertical composite in first argument: `Σ_{β₂ •₂ β₁, α}`. -/
  inter_comp_left : ∀ {a b c : Obj} {g₁ g₂ g₃ : (hom b c).Obj} {f f' : (hom a b).Obj}
    (β₂ : (hom b c).Hom g₂ g₃) (β₁ : (hom b c).Hom g₁ g₂) (α : (hom a b).Hom f f'),
    inter ((hom b c).comp₁ β₂ β₁) α =
      (hom a c).vcomp
        ((hom a c).eqToHom₂ (toGrayCore.interTgt_comp_left β₂ β₁ α))
        ((hom a c).vcomp
          ((hom a c).whiskerR (inter β₂ α) (whiskerR₂ β₁ f))
          ((hom a c).vcomp
            ((hom a c).eqToHom₂ (toGrayCore.interMid_comp_left β₂ β₁ α))
            ((hom a c).vcomp
              ((hom a c).whiskerL (whiskerR₂ β₂ f') (inter β₁ α))
              ((hom a c).eqToHom₂ (toGrayCore.interSrc_comp_left β₂ β₁ α)))))

  /-- **(G6)** Vertical composite in second argument: `Σ_{β, α₂ •₂ α₁}`. -/
  inter_comp_right : ∀ {a b c : Obj} {g g' : (hom b c).Obj} {f₁ f₂ f₃ : (hom a b).Obj}
    (β : (hom b c).Hom g g') (α₂ : (hom a b).Hom f₂ f₃) (α₁ : (hom a b).Hom f₁ f₂),
    inter β ((hom a b).comp₁ α₂ α₁) =
      (hom a c).vcomp
        ((hom a c).eqToHom₂ (toGrayCore.interTgt_comp_right β α₂ α₁))
        ((hom a c).vcomp
          ((hom a c).whiskerL (whiskerL₂ g' α₂) (inter β α₁))
          ((hom a c).vcomp
            ((hom a c).eqToHom₂ (toGrayCore.interMid_comp_right β α₂ α₁))
            ((hom a c).vcomp
              ((hom a c).whiskerR (inter β α₂) (whiskerL₂ g α₁))
              ((hom a c).eqToHom₂ (toGrayCore.interSrc_comp_right β α₂ α₁)))))

  /-- **(G7)** Outer left whiskering compatibility: `Σ_{h ◁ β, α} ≃ h ◁₃ Σ_{β, α}`. -/
  inter_whiskerL : ∀ {a b c d : Obj} (h : (hom c d).Obj)
    {g g' : (hom b c).Obj} {f f' : (hom a b).Obj}
    (β : (hom b c).Hom g g') (α : (hom a b).Hom f f'),
    (hom a d).vcomp
      ((hom a d).eqToHom₂ (toGrayCore.interTgt_whiskerL h β α))
      ((hom a d).whiskerL (toGrayCore.eqToHom₂ (assoc₁ h g' f'))
        (inter (whiskerL₂ h β) α)) =
    (hom a d).vcomp
      ((hom a d).whiskerR (whiskerL₃ h (inter β α))
        (toGrayCore.eqToHom₂ (assoc₁ h g f)))
      ((hom a d).eqToHom₂ (toGrayCore.interSrc_whiskerL h β α))

  /-- **(G8)** Outer right whiskering compatibility: `Σ_{β, α ▷ e} ≃ Σ_{β, α} ▷₃ e`. -/
  inter_whiskerR : ∀ {z a b c : Obj}
    {g g' : (hom b c).Obj} {f f' : (hom a b).Obj}
    (β : (hom b c).Hom g g') (α : (hom a b).Hom f f') (e : (hom z a).Obj),
    (hom z c).vcomp
      ((hom z c).eqToHom₂ (toGrayCore.interTgt_whiskerR β α e))
      ((hom z c).whiskerL (toGrayCore.eqToHom₂ (assoc₁ g' f' e))
        (whiskerR₃ (inter β α) e)) =
    (hom z c).vcomp
      ((hom z c).whiskerR (inter β (whiskerR₂ α e))
        (toGrayCore.eqToHom₂ (assoc₁ g f e)))
      ((hom z c).eqToHom₂ (toGrayCore.interSrc_whiskerR β α e))

  /-- **(G9)** Inner middle whiskering compatibility: `Σ_{γ ▷ g, α} ≃ Σ_{γ, g ◁ α}`. -/
  inter_whiskerMid : ∀ {a b c d : Obj}
    {h h' : (hom c d).Obj} (γ : (hom c d).Hom h h') (g : (hom b c).Obj)
    {f f' : (hom a b).Obj} (α : (hom a b).Hom f f'),
    (hom a d).vcomp
      ((hom a d).eqToHom₂ (toGrayCore.interTgt_whiskerMid γ g α))
      ((hom a d).whiskerL (toGrayCore.eqToHom₂ (assoc₁ h' g f'))
        (inter (whiskerR₂ γ g) α)) =
    (hom a d).vcomp
      ((hom a d).whiskerR (inter γ (whiskerL₂ g α))
        (toGrayCore.eqToHom₂ (assoc₁ h g f)))
      ((hom a d).eqToHom₂ (toGrayCore.interSrc_whiskerMid γ g α))

namespace GrayCategory

/-- Package `Σ_{β, α}` as a 3-cell isomorphism inside `(G.hom a c)`. -/
def interIso (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    (G.hom a c).Iso2 (G.interSrc β α) (G.interTgt β α) where
  hom := G.inter β α
  inv := G.interInv β α
  inv_hom := G.inter_inv_comp β α
  hom_inv := G.inter_comp_inv β α

/-- Naturality of `Σ⁻¹` derived from **(G1)** and **(G2)**. -/
theorem interInv_natural (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    {β β' : G.Hom₂ g g'} {α α' : G.Hom₂ f f'}
    (Ψ : G.Hom₃ β β') (Φ : G.Hom₃ α α') :
    (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ f') (G.whiskerL₃ g Φ))
      (G.interInv β α) =
    (G.hom a c).vcomp (G.interInv β' α')
      ((G.hom a c).hcomp (G.whiskerL₃ g' Φ) (G.whiskerR₃ Ψ f)) := by
  have hnat := G.inter_natural Ψ Φ
  have h1 :
      (G.hom a c).vcomp (G.interInv β' α')
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ g' Φ) (G.whiskerR₃ Ψ f))
          (G.inter β α)) =
      (G.hom a c).vcomp (G.interInv β' α')
        ((G.hom a c).vcomp (G.inter β' α')
          ((G.hom a c).hcomp (G.whiskerR₃ Ψ f') (G.whiskerL₃ g Φ))) :=
    congrArg ((G.hom a c).vcomp (G.interInv β' α')) hnat
  rw [← (G.hom a c).vcomp_assoc (G.interInv β' α') (G.inter β' α'),
      G.inter_inv_comp, (G.hom a c).id_vcomp] at h1
  have h2 := congrArg (fun x => (G.hom a c).vcomp x (G.interInv β α)) h1
  rw [(G.hom a c).vcomp_assoc, (G.hom a c).vcomp_assoc, G.inter_comp_inv,
      (G.hom a c).vcomp_id] at h2
  exact h2.symm

end GrayCategory

/-- Core **Gray-Functor** preserving objects, 1-cells, 2-cells, 3-cells, composition,
2-cell whiskering, and the interchanger `Σ` (full strict 2-functoriality on hom-2-categories
is carried by `StrictGrayFunctor` in `DisplayedGray.lean`). -/
structure GrayFunctor (G H : GrayCategory) where
  map₀ : G.Obj → H.Obj
  map₁ : ∀ {a b : G.Obj}, G.Hom₁ a b → H.Hom₁ (map₀ a) (map₀ b)
  map₂ : ∀ {a b : G.Obj} {f f' : G.Hom₁ a b},
    G.Hom₂ f f' → H.Hom₂ (map₁ f) (map₁ f')
  map₃ : ∀ {a b : G.Obj} {f f' : G.Hom₁ a b} {α α' : G.Hom₂ f f'},
    G.Hom₃ α α' → H.Hom₃ (map₂ α) (map₂ α')

  map_id₁ : ∀ (a : G.Obj), map₁ (G.id₁ a) = H.id₁ (map₀ a)
  map_comp₁ : ∀ {a b c : G.Obj} (g : G.Hom₁ b c) (f : G.Hom₁ a b),
    map₁ (G.comp₁ g f) = H.comp₁ (map₁ g) (map₁ f)

  map_id₂ : ∀ {a b : G.Obj} (f : G.Hom₁ a b),
    map₂ ((G.hom a b).id₁ f) = (H.hom (map₀ a) (map₀ b)).id₁ (map₁ f)
  map_vcomp₂ : ∀ {a b : G.Obj} {f₁ f₂ f₃ : G.Hom₁ a b}
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂),
    map₂ ((G.hom a b).comp₁ α₂ α₁) =
      (H.hom (map₀ a) (map₀ b)).comp₁ (map₂ α₂) (map₂ α₁)

  map_id₃ : ∀ {a b : G.Obj} {f f' : G.Hom₁ a b} (α : G.Hom₂ f f'),
    map₃ ((G.hom a b).id₂ α) = (H.hom (map₀ a) (map₀ b)).id₂ (map₂ α)
  map_vcomp₃ : ∀ {a b : G.Obj} {f f' : G.Hom₁ a b} {α₁ α₂ α₃ : G.Hom₂ f f'}
    (Φ₂ : G.Hom₃ α₂ α₃) (Φ₁ : G.Hom₃ α₁ α₂),
    map₃ ((G.hom a b).vcomp Φ₂ Φ₁) =
      (H.hom (map₀ a) (map₀ b)).vcomp (map₃ Φ₂) (map₃ Φ₁)

  map_whiskerL₂ : ∀ {a b c : G.Obj} (g : G.Hom₁ b c) {f f' : G.Hom₁ a b}
    (α : G.Hom₂ f f'),
    (H.hom (map₀ a) (map₀ c)).comp₁
      (H.eqToHom₂ (map_comp₁ g f')) (map₂ (G.whiskerL₂ g α)) =
    (H.hom (map₀ a) (map₀ c)).comp₁
      (H.whiskerL₂ (map₁ g) (map₂ α)) (H.eqToHom₂ (map_comp₁ g f))
  map_whiskerR₂ : ∀ {a b c : G.Obj} {g g' : G.Hom₁ b c}
    (β : G.Hom₂ g g') (f : G.Hom₁ a b),
    (H.hom (map₀ a) (map₀ c)).comp₁
      (H.eqToHom₂ (map_comp₁ g' f)) (map₂ (G.whiskerR₂ β f)) =
    (H.hom (map₀ a) (map₀ c)).comp₁
      (H.whiskerR₂ (map₂ β) (map₁ f)) (H.eqToHom₂ (map_comp₁ g f))

  map_inter : ∀ {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f')
    (hsrc : (H.hom (map₀ a) (map₀ c)).comp₁
        (H.eqToHom₂ (map_comp₁ g' f')) (map₂ (G.interSrc β α)) =
      (H.hom (map₀ a) (map₀ c)).comp₁
        (H.interSrc (map₂ β) (map₂ α)) (H.eqToHom₂ (map_comp₁ g f)))
    (htgt : (H.hom (map₀ a) (map₀ c)).comp₁
        (H.eqToHom₂ (map_comp₁ g' f')) (map₂ (G.interTgt β α)) =
      (H.hom (map₀ a) (map₀ c)).comp₁
        (H.interTgt (map₂ β) (map₂ α)) (H.eqToHom₂ (map_comp₁ g f))),
    (H.hom (map₀ a) (map₀ c)).vcomp
      ((H.hom (map₀ a) (map₀ c)).eqToHom₂ htgt)
      ((H.hom (map₀ a) (map₀ c)).whiskerL (H.eqToHom₂ (map_comp₁ g' f'))
        (map₃ (G.inter β α))) =
    (H.hom (map₀ a) (map₀ c)).vcomp
      ((H.hom (map₀ a) (map₀ c)).whiskerR (H.inter (map₂ β) (map₂ α))
        (H.eqToHom₂ (map_comp₁ g f)))
      ((H.hom (map₀ a) (map₀ c)).eqToHom₂ hsrc)

namespace GrayFunctor

theorem map_interSrc {G H : GrayCategory} (F : GrayFunctor G H)
    {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    (H.hom (F.map₀ a) (F.map₀ c)).comp₁
      (H.eqToHom₂ (F.map_comp₁ g' f')) (F.map₂ (G.interSrc β α)) =
    (H.hom (F.map₀ a) (F.map₀ c)).comp₁
      (H.interSrc (F.map₂ β) (F.map₂ α)) (H.eqToHom₂ (F.map_comp₁ g f)) := by
  unfold GrayCore.interSrc
  rw [F.map_vcomp₂, ← (H.hom (F.map₀ a) (F.map₀ c)).assoc₁, F.map_whiskerR₂,
      (H.hom (F.map₀ a) (F.map₀ c)).assoc₁, F.map_whiskerL₂,
      ← (H.hom (F.map₀ a) (F.map₀ c)).assoc₁]

theorem map_interTgt {G H : GrayCategory} (F : GrayFunctor G H)
    {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') :
    (H.hom (F.map₀ a) (F.map₀ c)).comp₁
      (H.eqToHom₂ (F.map_comp₁ g' f')) (F.map₂ (G.interTgt β α)) =
    (H.hom (F.map₀ a) (F.map₀ c)).comp₁
      (H.interTgt (F.map₂ β) (F.map₂ α)) (H.eqToHom₂ (F.map_comp₁ g f)) := by
  unfold GrayCore.interTgt
  rw [F.map_vcomp₂, ← (H.hom (F.map₀ a) (F.map₀ c)).assoc₁, F.map_whiskerL₂,
      (H.hom (F.map₀ a) (F.map₀ c)).assoc₁, F.map_whiskerR₂,
      ← (H.hom (F.map₀ a) (F.map₀ c)).assoc₁]

end GrayFunctor

end TriDHTT
