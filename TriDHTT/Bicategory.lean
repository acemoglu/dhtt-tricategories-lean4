/-
  TriDHTT — Weak Bicategories (`Bicategory`), Products, Terminal & Strict-to-Weak
  Complete textbook definition of a weak bicategory (Bénabou 1967, Gordon–Power–Street 1995)
  with invertible associator `assoc`, left/right unitors `leftUnitor`/`rightUnitor`,
  naturality, Mac Lane Pentagon, and Triangle coherence, plus `Bicategory.prod`,
  `Bicategory.terminal`, and `Bicategory.ofStrict2Cat` (embedding `Gray.hom a b` as a weak bicategory).
  100% constructive (zero `Classical.choice`, zero `sorry`).
-/
import TriDHTT.Strict2Cat

set_option autoImplicit false

namespace TriDHTT

/-- Weak 2-category (`Bicategory`): objects, 1-cells, 2-cells, strict vertical
composition, functorial horizontal composition, invertible associator and unitors
satisfying naturality, Mac Lane Pentagon, and Triangle identities. -/
structure Bicategory where
  Obj : Type
  Hom : Obj → Obj → Type
  Hom2 : ∀ {a b : Obj}, Hom a b → Hom a b → Type
  id₁ : (a : Obj) → Hom a a
  comp₁ : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  id₂ : ∀ {a b : Obj} (f : Hom a b), Hom2 f f
  vcomp : ∀ {a b : Obj} {f g h : Hom a b}, Hom2 g h → Hom2 f g → Hom2 f h
  id_vcomp : ∀ {a b : Obj} {f g : Hom a b} (α : Hom2 f g), vcomp (id₂ g) α = α
  vcomp_id : ∀ {a b : Obj} {f g : Hom a b} (α : Hom2 f g), vcomp α (id₂ f) = α
  vcomp_assoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : ∀ {a b c : Obj} {g₁ g₂ : Hom b c} {f₁ f₂ : Hom a b},
    Hom2 g₁ g₂ → Hom2 f₁ f₂ → Hom2 (comp₁ g₁ f₁) (comp₁ g₂ f₂)
  hcomp_id : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    hcomp (id₂ g) (id₂ f) = id₂ (comp₁ g f)
  interchange : ∀ {a b c : Obj} {g₁ g₂ g₃ : Hom b c} {f₁ f₂ f₃ : Hom a b}
    (β₂ : Hom2 g₂ g₃) (β₁ : Hom2 g₁ g₂) (α₂ : Hom2 f₂ f₃) (α₁ : Hom2 f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)

  -- Structural 2-isomorphisms
  assocHom : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    Hom2 (comp₁ (comp₁ h g) f) (comp₁ h (comp₁ g f))
  assocInv : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    Hom2 (comp₁ h (comp₁ g f)) (comp₁ (comp₁ h g) f)
  assoc_inv_hom : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    vcomp (assocInv h g f) (assocHom h g f) = id₂ (comp₁ (comp₁ h g) f)
  assoc_hom_inv : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    vcomp (assocHom h g f) (assocInv h g f) = id₂ (comp₁ h (comp₁ g f))
  assoc_natural : ∀ {a b c d : Obj}
    {h₁ h₂ : Hom c d} {g₁ g₂ : Hom b c} {f₁ f₂ : Hom a b}
    (γ : Hom2 h₁ h₂) (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    vcomp (hcomp γ (hcomp β α)) (assocHom h₁ g₁ f₁) =
      vcomp (assocHom h₂ g₂ f₂) (hcomp (hcomp γ β) α)

  leftUnitorHom : ∀ {a b : Obj} (f : Hom a b), Hom2 (comp₁ (id₁ b) f) f
  leftUnitorInv : ∀ {a b : Obj} (f : Hom a b), Hom2 f (comp₁ (id₁ b) f)
  leftUnitor_inv_hom : ∀ {a b : Obj} (f : Hom a b),
    vcomp (leftUnitorInv f) (leftUnitorHom f) = id₂ (comp₁ (id₁ b) f)
  leftUnitor_hom_inv : ∀ {a b : Obj} (f : Hom a b),
    vcomp (leftUnitorHom f) (leftUnitorInv f) = id₂ f
  leftUnitor_natural : ∀ {a b : Obj} {f₁ f₂ : Hom a b} (α : Hom2 f₁ f₂),
    vcomp α (leftUnitorHom f₁) = vcomp (leftUnitorHom f₂) (hcomp (id₂ (id₁ b)) α)

  rightUnitorHom : ∀ {a b : Obj} (f : Hom a b), Hom2 (comp₁ f (id₁ a)) f
  rightUnitorInv : ∀ {a b : Obj} (f : Hom a b), Hom2 f (comp₁ f (id₁ a))
  rightUnitor_inv_hom : ∀ {a b : Obj} (f : Hom a b),
    vcomp (rightUnitorInv f) (rightUnitorHom f) = id₂ (comp₁ f (id₁ a))
  rightUnitor_hom_inv : ∀ {a b : Obj} (f : Hom a b),
    vcomp (rightUnitorHom f) (rightUnitorInv f) = id₂ f
  rightUnitor_natural : ∀ {a b : Obj} {f₁ f₂ : Hom a b} (α : Hom2 f₁ f₂),
    vcomp α (rightUnitorHom f₁) = vcomp (rightUnitorHom f₂) (hcomp α (id₂ (id₁ a)))

  /-- Mac Lane Pentagon coherence for 1-cell associativity in `Bicategory`. -/
  pentagon : ∀ {a b c d e : Obj}
    (k : Hom d e) (h : Hom c d) (g : Hom b c) (f : Hom a b),
    vcomp (hcomp (id₂ k) (assocHom h g f))
      (vcomp (assocHom k (comp₁ h g) f) (hcomp (assocHom k h g) (id₂ f))) =
    vcomp (assocHom k h (comp₁ g f)) (assocHom (comp₁ k h) g f)

  /-- Triangle coherence for unitors in `Bicategory`. -/
  triangle : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    vcomp (hcomp (id₂ g) (leftUnitorHom f)) (assocHom g (id₁ b) f) =
      hcomp (rightUnitorHom g) (id₂ f)

namespace Bicategory

/-- Invertible 2-cell in a `Bicategory`. -/
structure Iso2 (B : Bicategory) {a b : B.Obj} (f g : B.Hom a b) where
  hom : B.Hom2 f g
  inv : B.Hom2 g f
  inv_hom : B.vcomp inv hom = B.id₂ f
  hom_inv : B.vcomp hom inv = B.id₂ g

/-- Left whiskering of a 2-cell in `B`. -/
abbrev whiskerL (B : Bicategory) {a b c : B.Obj} (g : B.Hom b c)
    {f₁ f₂ : B.Hom a b} (α : B.Hom2 f₁ f₂) :
    B.Hom2 (B.comp₁ g f₁) (B.comp₁ g f₂) :=
  B.hcomp (B.id₂ g) α

/-- Right whiskering of a 2-cell in `B`. -/
abbrev whiskerR (B : Bicategory) {a b c : B.Obj}
    {g₁ g₂ : B.Hom b c} (β : B.Hom2 g₁ g₂) (f : B.Hom a b) :
    B.Hom2 (B.comp₁ g₁ f) (B.comp₁ g₂ f) :=
  B.hcomp β (B.id₂ f)

/-- Associator 2-isomorphism `α_{h,g,f}`. -/
def assoc (B : Bicategory) {a b c d : B.Obj}
    (h : B.Hom c d) (g : B.Hom b c) (f : B.Hom a b) :
    B.Iso2 (B.comp₁ (B.comp₁ h g) f) (B.comp₁ h (B.comp₁ g f)) where
  hom := B.assocHom h g f
  inv := B.assocInv h g f
  inv_hom := B.assoc_inv_hom h g f
  hom_inv := B.assoc_hom_inv h g f

/-- Left unitor 2-isomorphism `λ_f`. -/
def leftUnitor (B : Bicategory) {a b : B.Obj} (f : B.Hom a b) :
    B.Iso2 (B.comp₁ (B.id₁ b) f) f where
  hom := B.leftUnitorHom f
  inv := B.leftUnitorInv f
  inv_hom := B.leftUnitor_inv_hom f
  hom_inv := B.leftUnitor_hom_inv f

/-- Right unitor 2-isomorphism `ρ_f`. -/
def rightUnitor (B : Bicategory) {a b : B.Obj} (f : B.Hom a b) :
    B.Iso2 (B.comp₁ f (B.id₁ a)) f where
  hom := B.rightUnitorHom f
  inv := B.rightUnitorInv f
  inv_hom := B.rightUnitor_inv_hom f
  hom_inv := B.rightUnitor_hom_inv f

/-- Naturality of `assocInv` derived from `assoc_natural` and invertibility. -/
theorem assocInv_natural (B : Bicategory) {a b c d : B.Obj}
    {h₁ h₂ : B.Hom c d} {g₁ g₂ : B.Hom b c} {f₁ f₂ : B.Hom a b}
    (γ : B.Hom2 h₁ h₂) (β : B.Hom2 g₁ g₂) (α : B.Hom2 f₁ f₂) :
    B.vcomp (B.hcomp (B.hcomp γ β) α) (B.assocInv h₁ g₁ f₁) =
      B.vcomp (B.assocInv h₂ g₂ f₂) (B.hcomp γ (B.hcomp β α)) := by
  have h0 := B.assoc_natural γ β α
  have h1 := congrArg (B.vcomp (B.assocInv h₂ g₂ f₂)) h0
  rw [← B.vcomp_assoc (B.assocInv h₂ g₂ f₂) (B.assocHom h₂ g₂ f₂),
      B.assoc_inv_hom, B.id_vcomp] at h1
  have h2 := congrArg (fun x => B.vcomp x (B.assocInv h₁ g₁ f₁)) h1
  rw [B.vcomp_assoc, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at h2
  exact h2.symm

/-- Naturality of `leftUnitorInv`. -/
theorem leftUnitorInv_natural (B : Bicategory) {a b : B.Obj}
    {f₁ f₂ : B.Hom a b} (α : B.Hom2 f₁ f₂) :
    B.vcomp (B.hcomp (B.id₂ (B.id₁ b)) α) (B.leftUnitorInv f₁) =
      B.vcomp (B.leftUnitorInv f₂) α := by
  have h0 := B.leftUnitor_natural α
  have h1 := congrArg (B.vcomp (B.leftUnitorInv f₂)) h0
  rw [← B.vcomp_assoc (B.leftUnitorInv f₂) (B.leftUnitorHom f₂),
      B.leftUnitor_inv_hom, B.id_vcomp] at h1
  have h2 := congrArg (fun x => B.vcomp x (B.leftUnitorInv f₁)) h1
  rw [B.vcomp_assoc, B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id] at h2
  exact h2.symm

/-- Naturality of `rightUnitorInv`. -/
theorem rightUnitorInv_natural (B : Bicategory) {a b : B.Obj}
    {f₁ f₂ : B.Hom a b} (α : B.Hom2 f₁ f₂) :
    B.vcomp (B.hcomp α (B.id₂ (B.id₁ a))) (B.rightUnitorInv f₁) =
      B.vcomp (B.rightUnitorInv f₂) α := by
  have h0 := B.rightUnitor_natural α
  have h1 := congrArg (B.vcomp (B.rightUnitorInv f₂)) h0
  rw [← B.vcomp_assoc (B.rightUnitorInv f₂) (B.rightUnitorHom f₂),
      B.rightUnitor_inv_hom, B.id_vcomp] at h1
  have h2 := congrArg (fun x => B.vcomp x (B.rightUnitorInv f₁)) h1
  rw [B.vcomp_assoc, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id] at h2
  exact h2.symm

/-- Every `Strict2Cat` embeds canonically as a `Bicategory` (`assocHom`, `leftUnitorHom`,
`rightUnitorHom` given by `eqToHom₂`). -/
abbrev ofStrict2Cat (K : Strict2Cat) : Bicategory where
  Obj := K.Obj
  Hom := K.Hom
  Hom2 := K.Hom2
  id₁ := K.id₁
  comp₁ := K.comp₁
  id₂ := K.id₂
  vcomp := K.vcomp
  id_vcomp := K.id_vcomp
  vcomp_id := K.vcomp_id
  vcomp_assoc := K.vcomp_assoc
  hcomp := K.hcomp
  hcomp_id := K.hcomp_id
  interchange := K.interchange
  assocHom h g f := K.eqToHom₂ (K.assoc₁ h g f)
  assocInv h g f := K.eqToHom₂ (K.assoc₁ h g f).symm
  assoc_inv_hom h g f := K.toStrict2CatCore.eqToHom₂_trans (K.assoc₁ h g f) (K.assoc₁ h g f).symm
  assoc_hom_inv h g f := K.toStrict2CatCore.eqToHom₂_trans (K.assoc₁ h g f).symm (K.assoc₁ h g f)
  assoc_natural γ β α := (K.hcomp_assoc γ β α).symm
  leftUnitorHom f := K.eqToHom₂ (K.id_comp₁ f)
  leftUnitorInv f := K.eqToHom₂ (K.id_comp₁ f).symm
  leftUnitor_inv_hom f := K.toStrict2CatCore.eqToHom₂_trans (K.id_comp₁ f) (K.id_comp₁ f).symm
  leftUnitor_hom_inv f := K.toStrict2CatCore.eqToHom₂_trans (K.id_comp₁ f).symm (K.id_comp₁ f)
  leftUnitor_natural α := (K.id_hcomp α).symm
  rightUnitorHom f := K.eqToHom₂ (K.comp₁_id f)
  rightUnitorInv f := K.eqToHom₂ (K.comp₁_id f).symm
  rightUnitor_inv_hom f := K.toStrict2CatCore.eqToHom₂_trans (K.comp₁_id f) (K.comp₁_id f).symm
  rightUnitor_hom_inv f := K.toStrict2CatCore.eqToHom₂_trans (K.comp₁_id f).symm (K.comp₁_id f)
  rightUnitor_natural α := (K.hcomp_id_right α).symm
  pentagon k h g f := by
    change K.vcomp (K.hcomp (K.id₂ k) (K.eqToHom₂ (K.assoc₁ h g f)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ k (K.comp₁ h g) f))
          (K.hcomp (K.eqToHom₂ (K.assoc₁ k h g)) (K.id₂ f))) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ k h (K.comp₁ g f)))
        (K.eqToHom₂ (K.assoc₁ (K.comp₁ k h) g f))
    have h1 : K.id₂ k = K.eqToHom₂ (rfl : k = k) := rfl
    have h2 : K.id₂ f = K.eqToHom₂ (rfl : f = f) := rfl
    rw [h1, h2, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
        K.toStrict2CatCore.eqToHom₂_trans, K.toStrict2CatCore.eqToHom₂_trans,
        K.toStrict2CatCore.eqToHom₂_trans]
  triangle g f := by
    change K.vcomp (K.hcomp (K.id₂ g) (K.eqToHom₂ (K.id_comp₁ f)))
        (K.eqToHom₂ (K.assoc₁ g (K.id₁ _) f)) =
      K.hcomp (K.eqToHom₂ (K.comp₁_id g)) (K.id₂ f)
    have h1 : K.id₂ g = K.eqToHom₂ (rfl : g = g) := rfl
    have h2 : K.id₂ f = K.eqToHom₂ (rfl : f = f) := rfl
    rw [h1, h2, K.toStrict2CatCore.hcomp_eqToHom₂, K.toStrict2CatCore.hcomp_eqToHom₂,
        K.toStrict2CatCore.eqToHom₂_trans]

/-- Terminal (one-object, discrete) bicategory `𝟏`. -/
abbrev terminal : Bicategory where
  Obj := Unit
  Hom _ _ := Unit
  Hom2 _ _ := Unit
  id₁ _ := ()
  comp₁ _ _ := ()
  id₂ _ := ()
  vcomp _ _ := ()
  id_vcomp _ := rfl
  vcomp_id _ := rfl
  vcomp_assoc _ _ _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  assocHom _ _ _ := ()
  assocInv _ _ _ := ()
  assoc_inv_hom _ _ _ := rfl
  assoc_hom_inv _ _ _ := rfl
  assoc_natural _ _ _ := rfl
  leftUnitorHom _ := ()
  leftUnitorInv _ := ()
  leftUnitor_inv_hom _ := rfl
  leftUnitor_hom_inv _ := rfl
  leftUnitor_natural _ := rfl
  rightUnitorHom _ := ()
  rightUnitorInv _ := ()
  rightUnitor_inv_hom _ := rfl
  rightUnitor_hom_inv _ := rfl
  rightUnitor_natural _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Cartesian product bicategory `B₁ × B₂`. -/
abbrev prod (B₁ B₂ : Bicategory) : Bicategory where
  Obj := B₁.Obj × B₂.Obj
  Hom a b := B₁.Hom a.1 b.1 × B₂.Hom a.2 b.2
  Hom2 f g := B₁.Hom2 f.1 g.1 × B₂.Hom2 f.2 g.2
  id₁ a := (B₁.id₁ a.1, B₂.id₁ a.2)
  comp₁ g f := (B₁.comp₁ g.1 f.1, B₂.comp₁ g.2 f.2)
  id₂ f := (B₁.id₂ f.1, B₂.id₂ f.2)
  vcomp β α := (B₁.vcomp β.1 α.1, B₂.vcomp β.2 α.2)
  id_vcomp α := Prod.ext (B₁.id_vcomp α.1) (B₂.id_vcomp α.2)
  vcomp_id α := Prod.ext (B₁.vcomp_id α.1) (B₂.vcomp_id α.2)
  vcomp_assoc γ β α := Prod.ext (B₁.vcomp_assoc γ.1 β.1 α.1) (B₂.vcomp_assoc γ.2 β.2 α.2)
  hcomp β α := (B₁.hcomp β.1 α.1, B₂.hcomp β.2 α.2)
  hcomp_id g f := Prod.ext (B₁.hcomp_id g.1 f.1) (B₂.hcomp_id g.2 f.2)
  interchange β₂ β₁ α₂ α₁ :=
    Prod.ext (B₁.interchange β₂.1 β₁.1 α₂.1 α₁.1) (B₂.interchange β₂.2 β₁.2 α₂.2 α₁.2)
  assocHom h g f := (B₁.assocHom h.1 g.1 f.1, B₂.assocHom h.2 g.2 f.2)
  assocInv h g f := (B₁.assocInv h.1 g.1 f.1, B₂.assocInv h.2 g.2 f.2)
  assoc_inv_hom h g f := Prod.ext (B₁.assoc_inv_hom h.1 g.1 f.1) (B₂.assoc_inv_hom h.2 g.2 f.2)
  assoc_hom_inv h g f := Prod.ext (B₁.assoc_hom_inv h.1 g.1 f.1) (B₂.assoc_hom_inv h.2 g.2 f.2)
  assoc_natural γ β α := Prod.ext (B₁.assoc_natural γ.1 β.1 α.1) (B₂.assoc_natural γ.2 β.2 α.2)
  leftUnitorHom f := (B₁.leftUnitorHom f.1, B₂.leftUnitorHom f.2)
  leftUnitorInv f := (B₁.leftUnitorInv f.1, B₂.leftUnitorInv f.2)
  leftUnitor_inv_hom f := Prod.ext (B₁.leftUnitor_inv_hom f.1) (B₂.leftUnitor_inv_hom f.2)
  leftUnitor_hom_inv f := Prod.ext (B₁.leftUnitor_hom_inv f.1) (B₂.leftUnitor_hom_inv f.2)
  leftUnitor_natural α := Prod.ext (B₁.leftUnitor_natural α.1) (B₂.leftUnitor_natural α.2)
  rightUnitorHom f := (B₁.rightUnitorHom f.1, B₂.rightUnitorHom f.2)
  rightUnitorInv f := (B₁.rightUnitorInv f.1, B₂.rightUnitorInv f.2)
  rightUnitor_inv_hom f := Prod.ext (B₁.rightUnitor_inv_hom f.1) (B₂.rightUnitor_inv_hom f.2)
  rightUnitor_hom_inv f := Prod.ext (B₁.rightUnitor_hom_inv f.1) (B₂.rightUnitor_hom_inv f.2)
  rightUnitor_natural α := Prod.ext (B₁.rightUnitor_natural α.1) (B₂.rightUnitor_natural α.2)
  pentagon k h g f := Prod.ext (B₁.pentagon k.1 h.1 g.1 f.1) (B₂.pentagon k.2 h.2 g.2 f.2)
  triangle g f := Prod.ext (B₁.triangle g.1 f.1) (B₂.triangle g.2 f.2)

end Bicategory

end TriDHTT
