/-
  TriDHTT — Authentic Weak Gordon–Power–Street (GPS) Tricategories
  Full textbook definition (Gordon–Power–Street 1995; Gurski 2013, Def. 4.1):
  - Objects `Obj` and weak hom-bicategories `hom a b : Bicategory`
  - Weak horizontal composition `comp` and unit `unit` pseudofunctors
  - Structural `PseudonaturalAdjointEquiv`s: `assoc`, `leftUnitor`, `rightUnitor`
  - Structural invertible 3-cell modifications: pentagonator `π`, middle unity `μ`,
    left unity `λ`, right unity `ρ`, together with their modification naturality
    axioms (`pent_nat`, `mu_nat`, `lam_nat`, `rho_nat`) along all 2-cells
  - Full boundary-exact 3-dimensional coherence axioms:
    * `ta1_K5`: Stasheff Associahedron `K₅` / Non-Abelian 4-Cocycle
    * `ta2_leftNorm`: Outer-Left Normalization `(I, h, g, f)` (`π`, `λ`, `leftUnitor`, `assoc`)
    * `ta3_midNorm`: Middle-Left Normalization `(h, I, g, f)` [Gurski TA2] (`π`, `μ`, `λ`, `assoc`)
    * `ta4_rightNorm`: Outer-Right Normalization `(h, g, f, I)` (`π`, `ρ`, `rightUnitor`, `assoc`)
    * `ta5_midRightNorm`: Middle-Right Normalization `(h, g, I, f)` [Gurski TA3] (`π`, `μ`, `ρ`, `assoc`)
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Pseudofunctor

set_option autoImplicit false

namespace TriDHTT

/-- Core data of a **weak GPS Tricategory**: objects, weak hom-bicategories,
composition and unit pseudofunctors, and the three structural pseudonatural
adjoint equivalences (`assoc`, `leftUnitor`, `rightUnitor`). -/
structure GPSTricategoryData where
  Obj : Type
  hom : Obj → Obj → Bicategory
  comp : ∀ (a b c : Obj), Pseudofunctor ((hom b c).prod (hom a b)) (hom a c)
  unit : ∀ (a : Obj), Pseudofunctor Bicategory.terminal (hom a a)

  /-- Associator pseudonatural adjoint equivalence `a : ((-) ⊗ (-)) ⊗ (-) ≃ (-) ⊗ ((-) ⊗ (-))`. -/
  assoc : ∀ (a b c d : Obj),
    PseudonaturalAdjointEquiv
      ((comp a b d).comp ((comp b c d).prod (Pseudofunctor.id (hom a b))))
      ((comp a c d).comp
        (((Pseudofunctor.id (hom c d)).prod (comp a b c)).comp
          (Pseudofunctor.prodAssoc (hom c d) (hom b c) (hom a b))))

  /-- Left unitor pseudonatural adjoint equivalence `l : I_b ⊗ (-) ≃ Id`. -/
  leftUnitor : ∀ (a b : Obj),
    PseudonaturalAdjointEquiv
      ((comp a b b).comp
        (((unit b).prod (Pseudofunctor.id (hom a b))).comp
          (Pseudofunctor.leftUnitInsert (hom a b))))
      (Pseudofunctor.id (hom a b))

  /-- Right unitor pseudonatural adjoint equivalence `r : (-) ⊗ I_a ≃ Id`. -/
  rightUnitor : ∀ (a b : Obj),
    PseudonaturalAdjointEquiv
      ((comp a a b).comp
        (((Pseudofunctor.id (hom a b)).prod (unit a)).comp
          (Pseudofunctor.rightUnitInsert (hom a b))))
      (Pseudofunctor.id (hom a b))

namespace GPSTricategoryData

abbrev Hom₁ (T : GPSTricategoryData) (a b : T.Obj) : Type := (T.hom a b).Obj

abbrev Hom₂ (T : GPSTricategoryData) {a b : T.Obj} (f g : T.Hom₁ a b) : Type :=
  (T.hom a b).Hom f g

abbrev Hom₃ (T : GPSTricategoryData) {a b : T.Obj} {f g : T.Hom₁ a b}
    (α β : T.Hom₂ f g) : Type :=
  (T.hom a b).Hom2 α β

abbrev comp₁ (T : GPSTricategoryData) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) : T.Hom₁ a c :=
  (T.comp a b c).mapObj (g, f)

abbrev id₁ (T : GPSTricategoryData) (a : T.Obj) : T.Hom₁ a a :=
  (T.unit a).mapObj ()

abbrev comp₂ (T : GPSTricategoryData) {a b c : T.Obj}
    {g g' : T.Hom₁ b c} {f f' : T.Hom₁ a b}
    (β : T.Hom₂ g g') (α : T.Hom₂ f f') :
    T.Hom₂ (T.comp₁ g f) (T.comp₁ g' f') :=
  (T.comp a b c).mapHom (β, α)

abbrev comp₃ (T : GPSTricategoryData) {a b c : T.Obj}
    {g g' : T.Hom₁ b c} {f f' : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g g'} {α₁ α₂ : T.Hom₂ f f'}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ α₁ α₂) :
    T.Hom₃ (T.comp₂ β₁ α₁) (T.comp₂ β₂ α₂) :=
  (T.comp a b c).mapHom2 (Ψ, Φ)

abbrev id₂ (T : GPSTricategoryData) {a b : T.Obj} (f : T.Hom₁ a b) : T.Hom₂ f f :=
  (T.hom a b).id₁ f

abbrev vcomp₂ (T : GPSTricategoryData) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) : T.Hom₂ f h :=
  (T.hom a b).comp₁ β α

abbrev id₃ (T : GPSTricategoryData) {a b : T.Obj} {f g : T.Hom₁ a b}
    (α : T.Hom₂ f g) : T.Hom₃ α α :=
  (T.hom a b).id₂ α

abbrev vcomp₃ (T : GPSTricategoryData) {a b : T.Obj} {f g : T.Hom₁ a b}
    {α β γ : T.Hom₂ f g} (Ψ : T.Hom₃ β γ) (Φ : T.Hom₃ α β) : T.Hom₃ α γ :=
  (T.hom a b).vcomp Ψ Φ

abbrev hcomp₃ (T : GPSTricategoryData) {a b : T.Obj} {f g h : T.Hom₁ a b}
    {β₁ β₂ : T.Hom₂ g h} {α₁ α₂ : T.Hom₂ f g}
    (Ψ : T.Hom₃ β₁ β₂) (Φ : T.Hom₃ α₁ α₂) :
    T.Hom₃ (T.vcomp₂ β₁ α₁) (T.vcomp₂ β₂ α₂) :=
  (T.hom a b).hcomp Ψ Φ

abbrev assoc₂ (T : GPSTricategoryData) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ h g) f) (T.comp₁ h (T.comp₁ g f)) :=
  (T.assoc a b c d).toFun.app ((h, g), f)

abbrev leftUnitor₂ (T : GPSTricategoryData) {a b : T.Obj} (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.id₁ b) f) f :=
  (T.leftUnitor a b).toFun.app f

abbrev rightUnitor₂ (T : GPSTricategoryData) {a b : T.Obj} (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ f (T.id₁ a)) f :=
  (T.rightUnitor a b).toFun.app f

abbrev pentSrc (T : GPSTricategoryData) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f)
           (T.comp₁ k (T.comp₁ h (T.comp₁ g f))) :=
  T.vcomp₂ (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
    (T.vcomp₂ (T.assoc₂ k (T.comp₁ h g) f)
              (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)))

abbrev pentTgt (T : GPSTricategoryData) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f)
           (T.comp₁ k (T.comp₁ h (T.comp₁ g f))) :=
  T.vcomp₂ (T.assoc₂ k h (T.comp₁ g f)) (T.assoc₂ (T.comp₁ k h) g f)

abbrev muSrc (T : GPSTricategoryData) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ g (T.id₁ b)) f) (T.comp₁ g f) :=
  T.vcomp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)

abbrev muTgt (T : GPSTricategoryData) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ g (T.id₁ b)) f) (T.comp₁ g f) :=
  T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)

abbrev lamSrc (T : GPSTricategoryData) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.id₁ c) g) f) (T.comp₁ g f) :=
  T.vcomp₂ (T.leftUnitor₂ (T.comp₁ g f)) (T.assoc₂ (T.id₁ c) g f)

abbrev lamTgt (T : GPSTricategoryData) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.id₁ c) g) f) (T.comp₁ g f) :=
  T.comp₂ (T.leftUnitor₂ g) (T.id₂ f)

abbrev rhoSrc (T : GPSTricategoryData) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ g f) (T.id₁ a)) (T.comp₁ g f) :=
  T.vcomp₂ (T.comp₂ (T.id₂ g) (T.rightUnitor₂ f)) (T.assoc₂ g f (T.id₁ a))

abbrev rhoTgt (T : GPSTricategoryData) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ g f) (T.id₁ a)) (T.comp₁ g f) :=
  T.rightUnitor₂ (T.comp₁ g f)

/-! ### Naturality 3-cells for Modification Naturality of `π`, `μ`, `λ`, `ρ` -/

/-- Normalized naturality of `leftUnitor` along a 2-cell `α : f₁ ⇒ f₂`. -/
def leftUnitorNat (T : GPSTricategoryData) {a b : T.Obj}
    {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α))
           (T.vcomp₂ α (T.leftUnitor₂ f₁)) :=
  T.vcomp₃
    ((T.leftUnitor a b).toFun.natHom α)
    (T.hcomp₃ (T.id₃ (T.leftUnitor₂ f₂))
      (T.comp₃ ((T.unit b).mapIdHom ()) (T.id₃ α)))

/-- Normalized naturality of `rightUnitor` along a 2-cell `α : f₁ ⇒ f₂`. -/
def rightUnitorNat (T : GPSTricategoryData) {a b : T.Obj}
    {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a))))
           (T.vcomp₂ α (T.rightUnitor₂ f₁)) :=
  T.vcomp₃
    ((T.rightUnitor a b).toFun.natHom α)
    (T.hcomp₃ (T.id₃ (T.rightUnitor₂ f₂))
      (T.comp₃ (T.id₃ α) ((T.unit a).mapIdHom ())))

/-- Slide a horizontal 2-cell `(β ⊗ α)` past `(θ ⊗ id₂ f)` using a naturality 3-cell
`nat : θ₂ •₂ β ⇛ β' •₂ θ₁`. -/
def comp2NatR (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ g₁' g₂' : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (θ₁ : T.Hom₂ g₁ g₁') (θ₂ : T.Hom₂ g₂ g₂')
    (β : T.Hom₂ g₁ g₂) (β' : T.Hom₂ g₁' g₂') (α : T.Hom₂ f₁ f₂)
    (nat : T.Hom₃ (T.vcomp₂ θ₂ β) (T.vcomp₂ β' θ₁)) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ θ₂ (T.id₂ f₂)) (T.comp₂ β α))
           (T.vcomp₂ (T.comp₂ β' α) (T.comp₂ θ₁ (T.id₂ f₁))) :=
  T.vcomp₃
    ((T.comp a b c).mapCompInv (a := (g₁, f₁)) (b := (g₁', f₁)) (c := (g₂', f₂))
      (β', α) (θ₁, T.id₂ f₁))
    (T.vcomp₃
      (T.comp₃ nat
        (T.vcomp₃ ((T.hom a b).rightUnitorInv α) ((T.hom a b).leftUnitorHom α)))
      ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂', f₂))
        (θ₂, T.id₂ f₂) (β, α)))

/-- Slide a horizontal 2-cell `(β ⊗ α)` past `(id₂ g ⊗ θ)` using a naturality 3-cell
`nat : θ₂ •₂ α ⇛ α' •₂ θ₁`. -/
def comp2NatL (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ f₁' f₂' : T.Hom₁ a b}
    (θ₁ : T.Hom₂ f₁ f₁') (θ₂ : T.Hom₂ f₂ f₂')
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (α' : T.Hom₂ f₁' f₂')
    (nat : T.Hom₃ (T.vcomp₂ θ₂ α) (T.vcomp₂ α' θ₁)) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ (T.id₂ g₂) θ₂) (T.comp₂ β α))
           (T.vcomp₂ (T.comp₂ β α') (T.comp₂ (T.id₂ g₁) θ₁)) :=
  T.vcomp₃
    ((T.comp a b c).mapCompInv (a := (g₁, f₁)) (b := (g₁, f₁')) (c := (g₂, f₂'))
      (β, α') (T.id₂ g₁, θ₁))
    (T.vcomp₃
      (T.comp₃
        (T.vcomp₃ ((T.hom b c).rightUnitorInv β) ((T.hom b c).leftUnitorHom β))
        nat)
      ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂'))
        (T.id₂ g₂, θ₂) (β, α)))

/-- Pseudonaturality of `muSrc` along `(β : g₁ ⇒ g₂, α : f₁ ⇒ f₂)`. -/
def muSrcNat (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.muSrc g₂ f₂) (T.comp₂ (T.comp₂ β (T.id₂ (T.id₁ b))) α))
           (T.vcomp₂ (T.comp₂ β α) (T.muSrc g₁ f₁)) :=
  let B := T.hom a c
  T.vcomp₃
    (B.assocHom (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.leftUnitor₂ f₁)) (T.assoc₂ g₁ (T.id₁ b) f₁))
    (T.vcomp₃
      (T.hcomp₃
        (T.comp2NatL (T.leftUnitor₂ f₁) (T.leftUnitor₂ f₂) β
          (T.comp₂ (T.id₂ (T.id₁ b)) α) α (T.leftUnitorNat α))
        (T.id₃ (T.assoc₂ g₁ (T.id₁ b) f₁)))
      (T.vcomp₃
        (B.assocInv (T.comp₂ (T.id₂ g₂) (T.leftUnitor₂ f₂))
          (T.comp₂ β (T.comp₂ (T.id₂ (T.id₁ b)) α)) (T.assoc₂ g₁ (T.id₁ b) f₁))
        (T.vcomp₃
          (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ g₂) (T.leftUnitor₂ f₂)))
            ((T.assoc a b b c).toFun.natHom (a := ((g₁, T.id₁ b), f₁)) (b := ((g₂, T.id₁ b), f₂))
              ((β, T.id₂ (T.id₁ b)), α)))
          (B.assocHom (T.comp₂ (T.id₂ g₂) (T.leftUnitor₂ f₂))
            (T.assoc₂ g₂ (T.id₁ b) f₂) (T.comp₂ (T.comp₂ β (T.id₂ (T.id₁ b))) α)))))

/-- Pseudonaturality of `muTgt` along `(β : g₁ ⇒ g₂, α : f₁ ⇒ f₂)`. -/
def muTgtNat (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.muTgt g₂ f₂) (T.comp₂ (T.comp₂ β (T.id₂ (T.id₁ b))) α))
           (T.vcomp₂ (T.comp₂ β α) (T.muTgt g₁ f₁)) :=
  T.comp2NatR (T.rightUnitor₂ g₁) (T.rightUnitor₂ g₂)
    (T.comp₂ β (T.id₂ (T.id₁ b))) β α (T.rightUnitorNat β)

/-- Pseudonaturality of `lamSrc` along `(β : g₁ ⇒ g₂, α : f₁ ⇒ f₂)`. -/
def lamSrcNat (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.lamSrc g₂ f₂) (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ c)) β) α))
           (T.vcomp₂ (T.comp₂ β α) (T.lamSrc g₁ f₁)) :=
  let B := T.hom a c
  T.vcomp₃
    (B.assocHom (T.comp₂ β α) (T.leftUnitor₂ (T.comp₁ g₁ f₁)) (T.assoc₂ (T.id₁ c) g₁ f₁))
    (T.vcomp₃
      (T.hcomp₃ (T.leftUnitorNat (T.comp₂ β α)) (T.id₃ (T.assoc₂ (T.id₁ c) g₁ f₁)))
      (T.vcomp₃
        (B.assocInv (T.leftUnitor₂ (T.comp₁ g₂ f₂))
          (T.comp₂ (T.id₂ (T.id₁ c)) (T.comp₂ β α)) (T.assoc₂ (T.id₁ c) g₁ f₁))
        (T.vcomp₃
          (T.hcomp₃ (T.id₃ (T.leftUnitor₂ (T.comp₁ g₂ f₂)))
            ((T.assoc a b c c).toFun.natHom (a := ((T.id₁ c, g₁), f₁)) (b := ((T.id₁ c, g₂), f₂))
              ((T.id₂ (T.id₁ c), β), α)))
          (B.assocHom (T.leftUnitor₂ (T.comp₁ g₂ f₂))
            (T.assoc₂ (T.id₁ c) g₂ f₂) (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ c)) β) α)))))

/-- Pseudonaturality of `lamTgt` along `(β : g₁ ⇒ g₂, α : f₁ ⇒ f₂)`. -/
def lamTgtNat (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.lamTgt g₂ f₂) (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ c)) β) α))
           (T.vcomp₂ (T.comp₂ β α) (T.lamTgt g₁ f₁)) :=
  T.comp2NatR (T.leftUnitor₂ g₁) (T.leftUnitor₂ g₂)
    (T.comp₂ (T.id₂ (T.id₁ c)) β) β α (T.leftUnitorNat β)

/-- Pseudonaturality of `rhoSrc` along `(β : g₁ ⇒ g₂, α : f₁ ⇒ f₂)`. -/
def rhoSrcNat (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.rhoSrc g₂ f₂) (T.comp₂ (T.comp₂ β α) (T.id₂ (T.id₁ a))))
           (T.vcomp₂ (T.comp₂ β α) (T.rhoSrc g₁ f₁)) :=
  let B := T.hom a c
  T.vcomp₃
    (B.assocHom (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.rightUnitor₂ f₁)) (T.assoc₂ g₁ f₁ (T.id₁ a)))
    (T.vcomp₃
      (T.hcomp₃
        (T.comp2NatL (T.rightUnitor₂ f₁) (T.rightUnitor₂ f₂) β
          (T.comp₂ α (T.id₂ (T.id₁ a))) α (T.rightUnitorNat α))
        (T.id₃ (T.assoc₂ g₁ f₁ (T.id₁ a))))
      (T.vcomp₃
        (B.assocInv (T.comp₂ (T.id₂ g₂) (T.rightUnitor₂ f₂))
          (T.comp₂ β (T.comp₂ α (T.id₂ (T.id₁ a)))) (T.assoc₂ g₁ f₁ (T.id₁ a)))
        (T.vcomp₃
          (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ g₂) (T.rightUnitor₂ f₂)))
            ((T.assoc a a b c).toFun.natHom (a := ((g₁, f₁), T.id₁ a)) (b := ((g₂, f₂), T.id₁ a))
              ((β, α), T.id₂ (T.id₁ a))))
          (B.assocHom (T.comp₂ (T.id₂ g₂) (T.rightUnitor₂ f₂))
            (T.assoc₂ g₂ f₂ (T.id₁ a)) (T.comp₂ (T.comp₂ β α) (T.id₂ (T.id₁ a)))))))

/-- Pseudonaturality of `rhoTgt` along `(β : g₁ ⇒ g₂, α : f₁ ⇒ f₂)`. -/
def rhoTgtNat (T : GPSTricategoryData) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.rhoTgt g₂ f₂) (T.comp₂ (T.comp₂ β α) (T.id₂ (T.id₁ a))))
           (T.vcomp₂ (T.comp₂ β α) (T.rhoTgt g₁ f₁)) :=
  T.rightUnitorNat (T.comp₂ β α)

/-- Pseudonaturality of `pentSrc` along `(δ, γ, β, α)`. -/
def pentSrcNat (T : GPSTricategoryData) {a b c d e : T.Obj}
    {k₁ k₂ : T.Hom₁ d e} {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (δ : T.Hom₂ k₁ k₂) (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.pentSrc k₂ h₂ g₂ f₂) (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))
           (T.vcomp₂ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α))) (T.pentSrc k₁ h₁ g₁ f₁)) :=
  let B := T.hom a e
  let a1L := T.comp₂ (T.assoc₂ k₁ h₁ g₁) (T.id₂ f₁)
  let a2L := T.assoc₂ k₁ (T.comp₁ h₁ g₁) f₁
  let a3L := T.comp₂ (T.id₂ k₁) (T.assoc₂ h₁ g₁ f₁)
  let a1R := T.comp₂ (T.assoc₂ k₂ h₂ g₂) (T.id₂ f₂)
  let a2R := T.assoc₂ k₂ (T.comp₁ h₂ g₂) f₂
  let a3R := T.comp₂ (T.id₂ k₂) (T.assoc₂ h₂ g₂ f₂)
  let u0 := T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α
  let u1 := T.comp₂ (T.comp₂ δ (T.comp₂ γ β)) α
  let u2 := T.comp₂ δ (T.comp₂ (T.comp₂ γ β) α)
  let u3 := T.comp₂ δ (T.comp₂ γ (T.comp₂ β α))
  let s1 := T.vcomp₃
    (T.hcomp₃ (T.id₃ a3R)
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ a2R)
          (T.comp2NatR (T.assoc₂ k₁ h₁ g₁) (T.assoc₂ k₂ h₂ g₂)
            (T.comp₂ (T.comp₂ δ γ) β) (T.comp₂ δ (T.comp₂ γ β)) α
            ((T.assoc b c d e).toFun.natHom (a := ((k₁, h₁), g₁)) (b := ((k₂, h₂), g₂)) ((δ, γ), β))))
        (B.assocHom a2R a1R u0)))
    (B.assocHom a3R (T.vcomp₂ a2R a1R) u0)
  let s2 := T.vcomp₃
    (B.assocInv a3R u2 (T.vcomp₂ a2L a1L))
    (T.vcomp₃
      (T.hcomp₃ (T.id₃ a3R)
        (T.vcomp₃
          (B.assocHom u2 a2L a1L)
          (T.vcomp₃
            (T.hcomp₃
              ((T.assoc a b d e).toFun.natHom (a := ((k₁, T.comp₁ h₁ g₁), f₁)) (b := ((k₂, T.comp₁ h₂ g₂), f₂))
                ((δ, T.comp₂ γ β), α))
              (T.id₃ a1L))
            (B.assocInv a2R u1 a1L))))
      s1)
  T.vcomp₃
    (B.assocHom u3 a3L (T.vcomp₂ a2L a1L))
    (T.vcomp₃
      (T.hcomp₃
        (T.comp2NatL (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂) δ
          (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α))
          ((T.assoc a b c d).toFun.natHom (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α)))
        (T.id₃ (T.vcomp₂ a2L a1L)))
      s2)

/-- Pseudonaturality of `pentTgt` along `(δ, γ, β, α)`. -/
def pentTgtNat (T : GPSTricategoryData) {a b c d e : T.Obj}
    {k₁ k₂ : T.Hom₁ d e} {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (δ : T.Hom₂ k₁ k₂) (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.pentTgt k₂ h₂ g₂ f₂) (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))
           (T.vcomp₂ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α))) (T.pentTgt k₁ h₁ g₁ f₁)) :=
  let B := T.hom a e
  T.vcomp₃
    (B.assocHom (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α)))
      (T.assoc₂ k₁ h₁ (T.comp₁ g₁ f₁)) (T.assoc₂ (T.comp₁ k₁ h₁) g₁ f₁))
    (T.vcomp₃
      (T.hcomp₃
        ((T.assoc a c d e).toFun.natHom (a := ((k₁, h₁), T.comp₁ g₁ f₁)) (b := ((k₂, h₂), T.comp₁ g₂ f₂))
          ((δ, γ), T.comp₂ β α))
        (T.id₃ (T.assoc₂ (T.comp₁ k₁ h₁) g₁ f₁)))
      (T.vcomp₃
        (B.assocInv (T.assoc₂ k₂ h₂ (T.comp₁ g₂ f₂))
          (T.comp₂ (T.comp₂ δ γ) (T.comp₂ β α)) (T.assoc₂ (T.comp₁ k₁ h₁) g₁ f₁))
        (T.vcomp₃
          (T.hcomp₃ (T.id₃ (T.assoc₂ k₂ h₂ (T.comp₁ g₂ f₂)))
            ((T.assoc a b c e).toFun.natHom (a := ((T.comp₁ k₁ h₁, g₁), f₁)) (b := ((T.comp₁ k₂ h₂, g₂), f₂))
              ((T.comp₂ δ γ, β), α)))
          (B.assocHom (T.assoc₂ k₂ h₂ (T.comp₁ g₂ f₂))
            (T.assoc₂ (T.comp₁ k₂ h₂) g₂ f₂) (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α)))))

end GPSTricategoryData

/-- Pre-tricategory: `GPSTricategoryData` equipped with the four invertible
3-cell modifications `π` (pentagonator), `μ` (middle unity), `λ` (left unity),
and `ρ` (right unity). -/
structure GPSTricategoryPre extends GPSTricategoryData where
  pentHom : ∀ {a b c d e : Obj}
    (k : toGPSTricategoryData.Hom₁ d e) (h : toGPSTricategoryData.Hom₁ c d)
    (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.pentSrc k h g f) (toGPSTricategoryData.pentTgt k h g f)
  pentInv : ∀ {a b c d e : Obj}
    (k : toGPSTricategoryData.Hom₁ d e) (h : toGPSTricategoryData.Hom₁ c d)
    (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.pentTgt k h g f) (toGPSTricategoryData.pentSrc k h g f)
  pent_inv_hom : ∀ {a b c d e : Obj}
    (k : toGPSTricategoryData.Hom₁ d e) (h : toGPSTricategoryData.Hom₁ c d)
    (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (pentInv k h g f) (pentHom k h g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.pentSrc k h g f)
  pent_hom_inv : ∀ {a b c d e : Obj}
    (k : toGPSTricategoryData.Hom₁ d e) (h : toGPSTricategoryData.Hom₁ c d)
    (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (pentHom k h g f) (pentInv k h g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.pentTgt k h g f)
  /-- Modification naturality of `π` along all 2-cells `(δ, γ, β, α)`. -/
  pent_nat : ∀ {a b c d e : Obj}
    {k₁ k₂ : toGPSTricategoryData.Hom₁ d e} {h₁ h₂ : toGPSTricategoryData.Hom₁ c d}
    {g₁ g₂ : toGPSTricategoryData.Hom₁ b c} {f₁ f₂ : toGPSTricategoryData.Hom₁ a b}
    (δ : toGPSTricategoryData.Hom₂ k₁ k₂) (γ : toGPSTricategoryData.Hom₂ h₁ h₂)
    (β : toGPSTricategoryData.Hom₂ g₁ g₂) (α : toGPSTricategoryData.Hom₂ f₁ f₂),
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.hcomp₃
        (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ δ (toGPSTricategoryData.comp₂ γ (toGPSTricategoryData.comp₂ β α))))
        (pentHom k₁ h₁ g₁ f₁))
      (toGPSTricategoryData.pentSrcNat δ γ β α) =
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.pentTgtNat δ γ β α)
      (toGPSTricategoryData.hcomp₃
        (pentHom k₂ h₂ g₂ f₂)
        (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ (toGPSTricategoryData.comp₂ (toGPSTricategoryData.comp₂ δ γ) β) α)))

  muHom : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.muSrc g f) (toGPSTricategoryData.muTgt g f)
  muInv : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.muTgt g f) (toGPSTricategoryData.muSrc g f)
  mu_inv_hom : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (muInv g f) (muHom g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.muSrc g f)
  mu_hom_inv : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (muHom g f) (muInv g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.muTgt g f)
  /-- Modification naturality of `μ` along all 2-cells `(β, α)`. -/
  mu_nat : ∀ {a b c : Obj}
    {g₁ g₂ : toGPSTricategoryData.Hom₁ b c} {f₁ f₂ : toGPSTricategoryData.Hom₁ a b}
    (β : toGPSTricategoryData.Hom₂ g₁ g₂) (α : toGPSTricategoryData.Hom₂ f₁ f₂),
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.hcomp₃ (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ β α)) (muHom g₁ f₁))
      (toGPSTricategoryData.muSrcNat β α) =
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.muTgtNat β α)
      (toGPSTricategoryData.hcomp₃ (muHom g₂ f₂)
        (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ (toGPSTricategoryData.comp₂ β (toGPSTricategoryData.id₂ (toGPSTricategoryData.id₁ b))) α)))

  lamHom : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.lamSrc g f) (toGPSTricategoryData.lamTgt g f)
  lamInv : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.lamTgt g f) (toGPSTricategoryData.lamSrc g f)
  lam_inv_hom : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (lamInv g f) (lamHom g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.lamSrc g f)
  lam_hom_inv : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (lamHom g f) (lamInv g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.lamTgt g f)
  /-- Modification naturality of `λ` along all 2-cells `(β, α)`. -/
  lam_nat : ∀ {a b c : Obj}
    {g₁ g₂ : toGPSTricategoryData.Hom₁ b c} {f₁ f₂ : toGPSTricategoryData.Hom₁ a b}
    (β : toGPSTricategoryData.Hom₂ g₁ g₂) (α : toGPSTricategoryData.Hom₂ f₁ f₂),
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.hcomp₃ (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ β α)) (lamHom g₁ f₁))
      (toGPSTricategoryData.lamSrcNat β α) =
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.lamTgtNat β α)
      (toGPSTricategoryData.hcomp₃ (lamHom g₂ f₂)
        (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ (toGPSTricategoryData.comp₂ (toGPSTricategoryData.id₂ (toGPSTricategoryData.id₁ c)) β) α)))

  rhoHom : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.rhoSrc g f) (toGPSTricategoryData.rhoTgt g f)
  rhoInv : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.Hom₃ (toGPSTricategoryData.rhoTgt g f) (toGPSTricategoryData.rhoSrc g f)
  rho_inv_hom : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (rhoInv g f) (rhoHom g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.rhoSrc g f)
  rho_hom_inv : ∀ {a b c : Obj} (g : toGPSTricategoryData.Hom₁ b c) (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryData.vcomp₃ (rhoHom g f) (rhoInv g f) =
      toGPSTricategoryData.id₃ (toGPSTricategoryData.rhoTgt g f)
  /-- Modification naturality of `ρ` along all 2-cells `(β, α)`. -/
  rho_nat : ∀ {a b c : Obj}
    {g₁ g₂ : toGPSTricategoryData.Hom₁ b c} {f₁ f₂ : toGPSTricategoryData.Hom₁ a b}
    (β : toGPSTricategoryData.Hom₂ g₁ g₂) (α : toGPSTricategoryData.Hom₂ f₁ f₂),
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.hcomp₃ (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ β α)) (rhoHom g₁ f₁))
      (toGPSTricategoryData.rhoSrcNat β α) =
    toGPSTricategoryData.vcomp₃
      (toGPSTricategoryData.rhoTgtNat β α)
      (toGPSTricategoryData.hcomp₃ (rhoHom g₂ f₂)
        (toGPSTricategoryData.id₃ (toGPSTricategoryData.comp₂ (toGPSTricategoryData.comp₂ β α) (toGPSTricategoryData.id₂ (toGPSTricategoryData.id₁ a)))))

namespace GPSTricategoryPre

/-! ### Helper 3-cell constructors for `comp₂` factoring and associator naturality -/

/-- Pull `(_ ⊗ id_f)` over a vertical composite `(β •₂ α) ⊗ id_f`:
`(β ⊗ id_f) •₂ (α ⊗ id_f) ⇛ (β •₂ α) ⊗ id_f`. -/
def comp2R_merge (T : GPSTricategoryPre) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} (β : T.Hom₂ g₂ g₃) (α : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ β (T.id₂ f)) (T.comp₂ α (T.id₂ f)))
           (T.comp₂ (T.vcomp₂ β α) (T.id₂ f)) :=
  T.vcomp₃
    (T.comp₃ (T.id₃ (T.vcomp₂ β α)) ((T.hom a b).leftUnitorHom (T.id₂ f)))
    ((T.comp a b c).mapCompHom (a := (g₁, f)) (b := (g₂, f)) (c := (g₃, f)) (β, T.id₂ f) (α, T.id₂ f))

/-- Split `(β •₂ α) ⊗ id_f ⇛ (β ⊗ id_f) •₂ (α ⊗ id_f)`. -/
def comp2R_split (T : GPSTricategoryPre) {a b c : T.Obj}
    {g₁ g₂ g₃ : T.Hom₁ b c} (β : T.Hom₂ g₂ g₃) (α : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) :
    T.Hom₃ (T.comp₂ (T.vcomp₂ β α) (T.id₂ f))
           (T.vcomp₂ (T.comp₂ β (T.id₂ f)) (T.comp₂ α (T.id₂ f))) :=
  T.vcomp₃
    ((T.comp a b c).mapCompInv (a := (g₁, f)) (b := (g₂, f)) (c := (g₃, f)) (β, T.id₂ f) (α, T.id₂ f))
    (T.comp₃ (T.id₃ (T.vcomp₂ β α)) ((T.hom a b).leftUnitorInv (T.id₂ f)))

/-- Merge `(id_g ⊗ β) •₂ (id_g ⊗ α) ⇛ id_g ⊗ (β •₂ α)`. -/
def comp2L_merge (T : GPSTricategoryPre) {a b c : T.Obj}
    (g : T.Hom₁ b c) {f₁ f₂ f₃ : T.Hom₁ a b} (β : T.Hom₂ f₂ f₃) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ (T.id₂ g) β) (T.comp₂ (T.id₂ g) α))
           (T.comp₂ (T.id₂ g) (T.vcomp₂ β α)) :=
  T.vcomp₃
    (T.comp₃ ((T.hom b c).leftUnitorHom (T.id₂ g)) (T.id₃ (T.vcomp₂ β α)))
    ((T.comp a b c).mapCompHom (a := (g, f₁)) (b := (g, f₂)) (c := (g, f₃)) (T.id₂ g, β) (T.id₂ g, α))

/-- Split `id_g ⊗ (β •₂ α) ⇛ (id_g ⊗ β) •₂ (id_g ⊗ α)`. -/
def comp2L_split (T : GPSTricategoryPre) {a b c : T.Obj}
    (g : T.Hom₁ b c) {f₁ f₂ f₃ : T.Hom₁ a b} (β : T.Hom₂ f₂ f₃) (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.comp₂ (T.id₂ g) (T.vcomp₂ β α))
           (T.vcomp₂ (T.comp₂ (T.id₂ g) β) (T.comp₂ (T.id₂ g) α)) :=
  T.vcomp₃
    ((T.comp a b c).mapCompInv (a := (g, f₁)) (b := (g, f₂)) (c := (g, f₃)) (T.id₂ g, β) (T.id₂ g, α))
    (T.comp₃ ((T.hom b c).leftUnitorInv (T.id₂ g)) (T.id₃ (T.vcomp₂ β α)))

/-- Associator naturality on `(γ, id_g, id_f)` with `id_g ⊗ id_f` normalized to `id_{g⊗f}`:
`(γ ⊗ id_{g⊗f}) •₂ a_{h₁,g,f} ⇛ a_{h₂,g,f} •₂ ((γ ⊗ id_g) ⊗ id_f)`. -/
def assocNatL (T : GPSTricategoryPre) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} (γ : T.Hom₂ h₁ h₂) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ γ (T.id₂ (T.comp₁ g f))) (T.assoc₂ h₁ g f))
           (T.vcomp₂ (T.assoc₂ h₂ g f) (T.comp₂ (T.comp₂ γ (T.id₂ g)) (T.id₂ f))) :=
  T.vcomp₃
    ((T.assoc a b c d).toFun.natInv (a := ((h₁, g), f)) (b := ((h₂, g), f)) ((γ, T.id₂ g), T.id₂ f))
    (T.hcomp₃ (T.comp₃ (T.id₃ γ) ((T.comp a b c).mapIdHom (g, f))) (T.id₃ (T.assoc₂ h₁ g f)))

/-- Associator naturality on `(id_h, id_g, α)` with `id_h ⊗ id_g` normalized to `id_{h⊗g}`:
`(id_h ⊗ (id_g ⊗ α)) •₂ a_{h,g,f₁} ⇛ a_{h,g,f₂} •₂ (id_{h⊗g} ⊗ α)`. -/
def assocNatR (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) α)) (T.assoc₂ h g f₁))
           (T.vcomp₂ (T.assoc₂ h g f₂) (T.comp₂ (T.id₂ (T.comp₁ h g)) α)) :=
  T.vcomp₃
    (T.hcomp₃ (T.id₃ (T.assoc₂ h g f₂)) (T.comp₃ ((T.comp b c d).mapIdInv (h, g)) (T.id₃ α)))
    ((T.assoc a b c d).toFun.natInv (a := ((h, g), f₁)) (b := ((h, g), f₂)) ((T.id₂ h, T.id₂ g), α))

/-- Associator naturality on `(id_h, β, id_f)`:
`(id_h ⊗ (β ⊗ id_f)) •₂ a_{h,g₁,f} ⇛ a_{h,g₂,f} •₂ ((id_h ⊗ β) ⊗ id_f)`. -/
def assocNatM (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) {g₁ g₂ : T.Hom₁ b c} (β : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) :
    T.Hom₃ (T.vcomp₂ (T.comp₂ (T.id₂ h) (T.comp₂ β (T.id₂ f))) (T.assoc₂ h g₁ f))
           (T.vcomp₂ (T.assoc₂ h g₂ f) (T.comp₂ (T.comp₂ (T.id₂ h) β) (T.id₂ f))) :=
  (T.assoc a b c d).toFun.natInv (a := ((h, g₁), f)) (b := ((h, g₂), f)) ((T.id₂ h, β), T.id₂ f)

/-! ### TA1: Stasheff Associahedron `K₅` (Non-Abelian 4-Cocycle) -/

/-- Outer 6-step 2-cell spine of the Stasheff `K₅` polytope:
`e6 •₂ (e5 •₂ (e4 •₂ (e3 •₂ (e2 •₂ e1))))`. -/
abbrev ta1Src (T : GPSTricategoryPre) {z a b c d e : T.Obj}
    (m : T.Hom₁ d e) (k : T.Hom₁ c d) (h : T.Hom₁ b c) (g : T.Hom₁ a b) (f : T.Hom₁ z a) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ (T.comp₁ m k) h) g) f)
           (T.comp₁ m (T.comp₁ k (T.comp₁ h (T.comp₁ g f)))) :=
  let e1 := T.comp₂ (T.comp₂ (T.assoc₂ m k h) (T.id₂ g)) (T.id₂ f)
  let e2 := T.comp₂ (T.assoc₂ m (T.comp₁ k h) g) (T.id₂ f)
  let e3 := T.comp₂ (T.comp₂ (T.id₂ m) (T.assoc₂ k h g)) (T.id₂ f)
  let e4 := T.assoc₂ m (T.comp₁ k (T.comp₁ h g)) f
  let e5 := T.comp₂ (T.id₂ m) (T.assoc₂ k (T.comp₁ h g) f)
  let e6 := T.comp₂ (T.id₂ m) (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
  T.vcomp₂ e6 (T.vcomp₂ e5 (T.vcomp₂ e4 (T.vcomp₂ e3 (T.vcomp₂ e2 e1))))

/-- Inner 3-step 2-cell spine of the Stasheff `K₅` polytope:
`a_{m,k,h⊗(g⊗f)} •₂ (a_{m⊗k,h,g⊗f} •₂ a_{(m⊗k)⊗h,g,f})`. -/
abbrev ta1Tgt (T : GPSTricategoryPre) {z a b c d e : T.Obj}
    (m : T.Hom₁ d e) (k : T.Hom₁ c d) (h : T.Hom₁ b c) (g : T.Hom₁ a b) (f : T.Hom₁ z a) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ (T.comp₁ m k) h) g) f)
           (T.comp₁ m (T.comp₁ k (T.comp₁ h (T.comp₁ g f)))) :=
  T.vcomp₂ (T.assoc₂ m k (T.comp₁ h (T.comp₁ g f)))
    (T.vcomp₂ (T.assoc₂ (T.comp₁ m k) h (T.comp₁ g f))
              (T.assoc₂ (T.comp₁ (T.comp₁ m k) h) g f))

/-- **TA1 Face 1 (`ta1LHS`):** pastes `π_{m,k,h,g} ⊗ id_f`, `π_{m,k,h⊗g,f}`,
`assocNatR m k a_{h,g,f}`, and `π_{m⊗k,h,g,f}`. -/
def ta1LHS (T : GPSTricategoryPre) {z a b c d e : T.Obj}
    (m : T.Hom₁ d e) (k : T.Hom₁ c d) (h : T.Hom₁ b c) (g : T.Hom₁ a b) (f : T.Hom₁ z a) :
    T.Hom₃ (T.ta1Src m k h g f) (T.ta1Tgt m k h g f) :=
  let B := T.hom z e
  let e1 := T.comp₂ (T.comp₂ (T.assoc₂ m k h) (T.id₂ g)) (T.id₂ f)
  let e2 := T.comp₂ (T.assoc₂ m (T.comp₁ k h) g) (T.id₂ f)
  let e3 := T.comp₂ (T.comp₂ (T.id₂ m) (T.assoc₂ k h g)) (T.id₂ f)
  let e4 := T.assoc₂ m (T.comp₁ k (T.comp₁ h g)) f
  let e5 := T.comp₂ (T.id₂ m) (T.assoc₂ k (T.comp₁ h g) f)
  let e6 := T.comp₂ (T.id₂ m) (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
  let q1 := T.comp₂ (T.assoc₂ (T.comp₁ m k) h g) (T.id₂ f)
  let q2 := T.comp₂ (T.assoc₂ m k (T.comp₁ h g)) (T.id₂ f)
  -- Step 1: `e3 • (e2 • e1) ⇛ q2 • q1` via `pentHom m k h g ⊗ id_f`
  let s1 : T.Hom₃ (T.vcomp₂ e3 (T.vcomp₂ e2 e1)) (T.vcomp₂ q2 q1) :=
    T.vcomp₃ (T.comp2R_split (T.assoc₂ m k (T.comp₁ h g)) (T.assoc₂ (T.comp₁ m k) h g) f)
      (T.vcomp₃ (T.comp₃ (T.pentHom m k h g) (T.id₃ (T.id₂ f)))
        (T.vcomp₃ (T.comp2R_merge (T.comp₂ (T.id₂ m) (T.assoc₂ k h g))
                    (T.vcomp₂ (T.assoc₂ m (T.comp₁ k h) g) (T.comp₂ (T.assoc₂ m k h) (T.id₂ g))) f)
          (T.hcomp₃ (T.id₃ e3)
            (T.comp2R_merge (T.assoc₂ m (T.comp₁ k h) g) (T.comp₂ (T.assoc₂ m k h) (T.id₂ g)) f))))
  -- Lift s1 under `e6 • (e5 • (e4 • _))` and reassociate to `e6 • ((e5 • (e4 • q2)) • q1)`
  let p1 :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ e6)
        (T.vcomp₃ (B.assocInv e5 (T.vcomp₂ e4 q2) q1)
          (T.hcomp₃ (T.id₃ e5) (B.assocInv e4 q2 q1))))
      (T.hcomp₃ (T.id₃ e6) (T.hcomp₃ (T.id₃ e5) (T.hcomp₃ (T.id₃ e4) s1)))
  -- Step 2: `e5 • (e4 • q2) ⇛ a_{m,k,(h⊗g)⊗f} • a_{m⊗k,h⊗g,f}` via `pentHom m k (h⊗g) f`
  let p2 :=
    T.vcomp₃
      (T.vcomp₃ (B.assocInv e6 (T.assoc₂ m k (T.comp₁ (T.comp₁ h g) f))
                  (T.vcomp₂ (T.assoc₂ (T.comp₁ m k) (T.comp₁ h g) f) q1))
        (T.hcomp₃ (T.id₃ e6) (B.assocHom (T.assoc₂ m k (T.comp₁ (T.comp₁ h g) f))
          (T.assoc₂ (T.comp₁ m k) (T.comp₁ h g) f) q1)))
      (T.hcomp₃ (T.id₃ e6) (T.hcomp₃ (T.pentHom m k (T.comp₁ h g) f) (T.id₃ q1)))
  -- Step 3: `e6 • a_{m,k,(h⊗g)⊗f} ⇛ t3 • (id_{m⊗k} ⊗ a_{h,g,f})` via `assocNatR m k a_{h,g,f}`
  let p3 :=
    T.vcomp₃
      (B.assocHom (T.assoc₂ m k (T.comp₁ h (T.comp₁ g f)))
        (T.comp₂ (T.id₂ (T.comp₁ m k)) (T.assoc₂ h g f))
        (T.vcomp₂ (T.assoc₂ (T.comp₁ m k) (T.comp₁ h g) f) q1))
      (T.hcomp₃ (T.assocNatR m k (T.assoc₂ h g f))
        (T.id₃ (T.vcomp₂ (T.assoc₂ (T.comp₁ m k) (T.comp₁ h g) f) q1)))
  -- Step 4: `(id_{m⊗k} ⊗ a_{h,g,f}) • (a_{m⊗k,h⊗g,f} • q1) ⇛ t2 • t1` via `pentHom (m⊗k) h g f`
  let p4 := T.hcomp₃ (T.id₃ (T.assoc₂ m k (T.comp₁ h (T.comp₁ g f))))
              (T.pentHom (T.comp₁ m k) h g f)
  T.vcomp₃ p4 (T.vcomp₃ p3 (T.vcomp₃ p2 p1))

/-- **TA1 Face 2 (`ta1RHS`):** pastes `assocNatM`, `id_m ⊗ π_{k,h,g,f}`,
`π_{m,k⊗h,g,f}`, `assocNatL`, and `π_{m,k,h,g⊗f}`. -/
def ta1RHS (T : GPSTricategoryPre) {z a b c d e : T.Obj}
    (m : T.Hom₁ d e) (k : T.Hom₁ c d) (h : T.Hom₁ b c) (g : T.Hom₁ a b) (f : T.Hom₁ z a) :
    T.Hom₃ (T.ta1Src m k h g f) (T.ta1Tgt m k h g f) :=
  let B := T.hom z e
  let e1 := T.comp₂ (T.comp₂ (T.assoc₂ m k h) (T.id₂ g)) (T.id₂ f)
  let e2 := T.comp₂ (T.assoc₂ m (T.comp₁ k h) g) (T.id₂ f)
  let e3 := T.comp₂ (T.comp₂ (T.id₂ m) (T.assoc₂ k h g)) (T.id₂ f)
  let e4 := T.assoc₂ m (T.comp₁ k (T.comp₁ h g)) f
  let e5 := T.comp₂ (T.id₂ m) (T.assoc₂ k (T.comp₁ h g) f)
  let e6 := T.comp₂ (T.id₂ m) (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
  let s_mid := T.comp₂ (T.id₂ m) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))
  let a_mid := T.assoc₂ m (T.comp₁ (T.comp₁ k h) g) f
  -- Step 1: `e4 • e3 ⇛ s_mid • a_mid` via `(assocNatM m a_{k,h,g} f)⁻¹` (i.e. `assoc.toFun.natHom`)
  let natM : T.Hom₃ (T.vcomp₂ e4 e3) (T.vcomp₂ s_mid a_mid) :=
    (T.assoc z a d e).toFun.natHom
      (a := ((m, T.comp₁ (T.comp₁ k h) g), f))
      (b := ((m, T.comp₁ k (T.comp₁ h g)), f))
      ((T.id₂ m, T.assoc₂ k h g), T.id₂ f)
  let r1 :=
    T.vcomp₃
      (T.vcomp₃ (B.assocInv e6 (T.vcomp₂ e5 s_mid) (T.vcomp₂ a_mid (T.vcomp₂ e2 e1)))
        (T.hcomp₃ (T.id₃ e6)
          (T.vcomp₃ (B.assocInv e5 s_mid (T.vcomp₂ a_mid (T.vcomp₂ e2 e1)))
            (T.hcomp₃ (T.id₃ e5)
              (T.vcomp₃ (B.assocHom s_mid a_mid (T.vcomp₂ e2 e1))
                (T.vcomp₃ (T.hcomp₃ natM (T.id₃ (T.vcomp₂ e2 e1)))
                  (B.assocInv e4 e3 (T.vcomp₂ e2 e1))))))))
      (T.id₃ (T.ta1Src m k h g f))
  -- Step 2: `e6 • (e5 • s_mid) ⇛ (id_m ⊗ a_{k,h,g⊗f}) • (id_m ⊗ a_{k⊗h,g,f})` via `id_m ⊗ pentHom k h g f`
  let s2 : T.Hom₃ (T.vcomp₂ e6 (T.vcomp₂ e5 s_mid))
      (T.vcomp₂ (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f)))
                (T.comp₂ (T.id₂ m) (T.assoc₂ (T.comp₁ k h) g f))) :=
    T.vcomp₃ (T.comp2L_split m (T.assoc₂ k h (T.comp₁ g f)) (T.assoc₂ (T.comp₁ k h) g f))
      (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ m)) (T.pentHom k h g f))
        (T.vcomp₃ (T.comp2L_merge m (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
                    (T.vcomp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))
          (T.hcomp₃ (T.id₃ e6)
            (T.comp2L_merge m (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))
  let r2 :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f))))
        (T.vcomp₃ (B.assocInv (T.comp₂ (T.id₂ m) (T.assoc₂ (T.comp₁ k h) g f)) (T.vcomp₂ a_mid e2) e1)
          (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ m) (T.assoc₂ (T.comp₁ k h) g f)))
            (B.assocInv a_mid e2 e1))))
      (T.vcomp₃
        (B.assocHom (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f)))
          (T.comp₂ (T.id₂ m) (T.assoc₂ (T.comp₁ k h) g f))
          (T.vcomp₂ a_mid (T.vcomp₂ e2 e1)))
        (T.hcomp₃ s2 (T.id₃ (T.vcomp₂ a_mid (T.vcomp₂ e2 e1)))))
  -- Step 3: `(id_m ⊗ a_{k⊗h,g,f}) • (a_mid • e2) ⇛ a_{m,k⊗h,g⊗f} • a_{m⊗(k⊗h),g,f}` via `pentHom m (k⊗h) g f`
  let r3 :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f))))
        (B.assocHom (T.assoc₂ m (T.comp₁ k h) (T.comp₁ g f))
          (T.assoc₂ (T.comp₁ m (T.comp₁ k h)) g f) e1))
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f))))
        (T.hcomp₃ (T.pentHom m (T.comp₁ k h) g f) (T.id₃ e1)))
  -- Step 4: `a_{m⊗(k⊗h),g,f} • e1 ⇛ (a_{m,k,h} ⊗ id_{g⊗f}) • t1` via `(assocNatL a_{m,k,h} g f)⁻¹`
  let natL_fwd : T.Hom₃ (T.vcomp₂ (T.assoc₂ (T.comp₁ m (T.comp₁ k h)) g f) e1)
      (T.vcomp₂ (T.comp₂ (T.assoc₂ m k h) (T.id₂ (T.comp₁ g f)))
                (T.assoc₂ (T.comp₁ (T.comp₁ m k) h) g f)) :=
    T.vcomp₃
      (T.hcomp₃ (T.comp₃ (T.id₃ (T.assoc₂ m k h)) ((T.comp z a b).mapIdInv (g, f)))
        (T.id₃ (T.assoc₂ (T.comp₁ (T.comp₁ m k) h) g f)))
      ((T.assoc z a b e).toFun.natHom
        (a := ((T.comp₁ (T.comp₁ m k) h, g), f))
        (b := ((T.comp₁ m (T.comp₁ k h), g), f))
        ((T.assoc₂ m k h, T.id₂ g), T.id₂ f))
  let r4 :=
    T.vcomp₃
      (T.vcomp₃ (B.assocInv (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f)))
                  (T.vcomp₂ (T.assoc₂ m (T.comp₁ k h) (T.comp₁ g f))
                    (T.comp₂ (T.assoc₂ m k h) (T.id₂ (T.comp₁ g f))))
                  (T.assoc₂ (T.comp₁ (T.comp₁ m k) h) g f))
        (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f))))
          (B.assocInv (T.assoc₂ m (T.comp₁ k h) (T.comp₁ g f))
            (T.comp₂ (T.assoc₂ m k h) (T.id₂ (T.comp₁ g f)))
            (T.assoc₂ (T.comp₁ (T.comp₁ m k) h) g f))))
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ m) (T.assoc₂ k h (T.comp₁ g f))))
        (T.hcomp₃ (T.id₃ (T.assoc₂ m (T.comp₁ k h) (T.comp₁ g f))) natL_fwd))
  -- Step 5: `(id_m ⊗ a_{k,h,g⊗f}) • (a_{m,k⊗h,g⊗f} • (a_{m,k,h} ⊗ id_{g⊗f})) ⇛ t3 • t2` via `pentHom m k h (g⊗f)`
  let r5 :=
    T.vcomp₃
      (B.assocHom (T.assoc₂ m k (T.comp₁ h (T.comp₁ g f)))
        (T.assoc₂ (T.comp₁ m k) h (T.comp₁ g f))
        (T.assoc₂ (T.comp₁ (T.comp₁ m k) h) g f))
      (T.hcomp₃ (T.pentHom m k h (T.comp₁ g f))
        (T.id₃ (T.assoc₂ (T.comp₁ (T.comp₁ m k) h) g f)))
  T.vcomp₃ r5 (T.vcomp₃ r4 (T.vcomp₃ r3 (T.vcomp₃ r2 r1)))

/-! ### TA2: Left Normalization Axiom (`π`, `λ`, `leftUnitor`, `assoc`) -/

abbrev ta2Src (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ (T.id₁ d) h) g) f)
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.leftUnitor₂ (T.comp₁ h (T.comp₁ g f)))
    (T.pentSrc (T.id₁ d) h g f)

abbrev ta2Tgt (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ (T.id₁ d) h) g) f)
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.assoc₂ h g f)
    (T.comp₂ (T.comp₂ (T.leftUnitor₂ h) (T.id₂ g)) (T.id₂ f))

/-- **TA2 LHS:** pastes `π_{I,h,g,f}`, `λ_{h, g⊗f}`, and `assocNatL l_h g f`. -/
def ta2LHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta2Src h g f) (T.ta2Tgt h g f) :=
  let B := T.hom a d
  let p1 := T.hcomp₃ (T.id₃ (T.leftUnitor₂ (T.comp₁ h (T.comp₁ g f))))
              (T.pentHom (T.id₁ d) h g f)
  let p2 := T.vcomp₃
              (T.hcomp₃ (T.lamHom h (T.comp₁ g f)) (T.id₃ (T.assoc₂ (T.comp₁ (T.id₁ d) h) g f)))
              (B.assocInv (T.leftUnitor₂ (T.comp₁ h (T.comp₁ g f)))
                (T.assoc₂ (T.id₁ d) h (T.comp₁ g f)) (T.assoc₂ (T.comp₁ (T.id₁ d) h) g f))
  let p3 := T.assocNatL (T.leftUnitor₂ h) g f
  T.vcomp₃ p3 (T.vcomp₃ p2 p1)

/-- **TA2 RHS:** pastes `leftUnitor.natInv a_{h,g,f}`, `λ_{h⊗g, f}`, and `λ_{h,g} ⊗ id_f`. -/
def ta2RHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta2Src h g f) (T.ta2Tgt h g f) :=
  let B := T.hom a d
  let lNat : T.Hom₃ (T.vcomp₂ (T.leftUnitor₂ (T.comp₁ h (T.comp₁ g f)))
                      (T.comp₂ (T.id₂ (T.id₁ d)) (T.assoc₂ h g f)))
                    (T.vcomp₂ (T.assoc₂ h g f) (T.leftUnitor₂ (T.comp₁ (T.comp₁ h g) f))) :=
    T.vcomp₃
      ((T.leftUnitor a d).toFun.natHom (T.assoc₂ h g f))
      (T.hcomp₃ (T.id₃ (T.leftUnitor₂ (T.comp₁ h (T.comp₁ g f))))
        (T.comp₃ ((T.unit d).mapIdHom ()) (T.id₃ (T.assoc₂ h g f))))
  let r1 :=
    T.vcomp₃
      (B.assocHom (T.assoc₂ h g f) (T.leftUnitor₂ (T.comp₁ (T.comp₁ h g) f))
        (T.vcomp₂ (T.assoc₂ (T.id₁ d) (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ (T.id₁ d) h g) (T.id₂ f))))
      (T.vcomp₃
        (T.hcomp₃ lNat (T.id₃ (T.vcomp₂ (T.assoc₂ (T.id₁ d) (T.comp₁ h g) f)
          (T.comp₂ (T.assoc₂ (T.id₁ d) h g) (T.id₂ f)))))
        (B.assocInv (T.leftUnitor₂ (T.comp₁ h (T.comp₁ g f)))
          (T.comp₂ (T.id₂ (T.id₁ d)) (T.assoc₂ h g f))
          (T.vcomp₂ (T.assoc₂ (T.id₁ d) (T.comp₁ h g) f)
            (T.comp₂ (T.assoc₂ (T.id₁ d) h g) (T.id₂ f)))))
  let r2 :=
    T.hcomp₃ (T.id₃ (T.assoc₂ h g f))
      (T.vcomp₃
        (T.hcomp₃ (T.lamHom (T.comp₁ h g) f) (T.id₃ (T.comp₂ (T.assoc₂ (T.id₁ d) h g) (T.id₂ f))))
        (B.assocInv (T.leftUnitor₂ (T.comp₁ (T.comp₁ h g) f))
          (T.assoc₂ (T.id₁ d) (T.comp₁ h g) f)
          (T.comp₂ (T.assoc₂ (T.id₁ d) h g) (T.id₂ f))))
  let r3 :=
    T.hcomp₃ (T.id₃ (T.assoc₂ h g f))
      (T.vcomp₃
        (T.comp₃ (T.lamHom h g) (T.id₃ (T.id₂ f)))
        (T.comp2R_merge (T.leftUnitor₂ (T.comp₁ h g)) (T.assoc₂ (T.id₁ d) h g) f))
  T.vcomp₃ r3 (T.vcomp₃ r2 r1)

/-! ### TA3: Middle Normalization Axiom (`π`, `μ`, `λ`, `assoc`) -/

abbrev ta3Src (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ h (T.id₁ c)) g) f)
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.comp₂ (T.id₂ h) (T.leftUnitor₂ (T.comp₁ g f)))
    (T.pentSrc h (T.id₁ c) g f)

abbrev ta3Tgt (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ h (T.id₁ c)) g) f)
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.assoc₂ h g f)
    (T.comp₂ (T.comp₂ (T.rightUnitor₂ h) (T.id₂ g)) (T.id₂ f))

/-- **TA3 LHS:** pastes `π_{h,I,g,f}`, `μ_{h, g⊗f}`, and `assocNatL r_h g f`. -/
def ta3LHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta3Src h g f) (T.ta3Tgt h g f) :=
  let B := T.hom a d
  let p1 := T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ h) (T.leftUnitor₂ (T.comp₁ g f))))
              (T.pentHom h (T.id₁ c) g f)
  let p2 := T.vcomp₃
              (T.hcomp₃ (T.muHom h (T.comp₁ g f)) (T.id₃ (T.assoc₂ (T.comp₁ h (T.id₁ c)) g f)))
              (B.assocInv (T.comp₂ (T.id₂ h) (T.leftUnitor₂ (T.comp₁ g f)))
                (T.assoc₂ h (T.id₁ c) (T.comp₁ g f)) (T.assoc₂ (T.comp₁ h (T.id₁ c)) g f))
  let p3 := T.assocNatL (T.rightUnitor₂ h) g f
  T.vcomp₃ p3 (T.vcomp₃ p2 p1)

/-- **TA3 RHS:** pastes `id_h ⊗ λ_{g,f}`, `assocNatM h l_g f`, and `μ_{h,g} ⊗ id_f`. -/
def ta3RHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta3Src h g f) (T.ta3Tgt h g f) :=
  let B := T.hom a d
  let r1 :=
    T.vcomp₃
      (T.hcomp₃
        (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ h)) (T.lamHom g f))
          (T.comp2L_merge h (T.leftUnitor₂ (T.comp₁ g f)) (T.assoc₂ (T.id₁ c) g f)))
        (T.id₃ (T.vcomp₂ (T.assoc₂ h (T.comp₁ (T.id₁ c) g) f)
          (T.comp₂ (T.assoc₂ h (T.id₁ c) g) (T.id₂ f)))))
      (B.assocInv (T.comp₂ (T.id₂ h) (T.leftUnitor₂ (T.comp₁ g f)))
        (T.comp₂ (T.id₂ h) (T.assoc₂ (T.id₁ c) g f))
        (T.vcomp₂ (T.assoc₂ h (T.comp₁ (T.id₁ c) g) f)
          (T.comp₂ (T.assoc₂ h (T.id₁ c) g) (T.id₂ f))))
  let r2 :=
    T.vcomp₃
      (B.assocHom (T.assoc₂ h g f)
        (T.comp₂ (T.comp₂ (T.id₂ h) (T.leftUnitor₂ g)) (T.id₂ f))
        (T.comp₂ (T.assoc₂ h (T.id₁ c) g) (T.id₂ f)))
      (T.vcomp₃
        (T.hcomp₃ (T.assocNatM h (T.leftUnitor₂ g) f)
          (T.id₃ (T.comp₂ (T.assoc₂ h (T.id₁ c) g) (T.id₂ f))))
        (B.assocInv (T.comp₂ (T.id₂ h) (T.comp₂ (T.leftUnitor₂ g) (T.id₂ f)))
          (T.assoc₂ h (T.comp₁ (T.id₁ c) g) f)
          (T.comp₂ (T.assoc₂ h (T.id₁ c) g) (T.id₂ f))))
  let r3 :=
    T.hcomp₃ (T.id₃ (T.assoc₂ h g f))
      (T.vcomp₃
        (T.comp₃ (T.muHom h g) (T.id₃ (T.id₂ f)))
        (T.comp2R_merge (T.comp₂ (T.id₂ h) (T.leftUnitor₂ g)) (T.assoc₂ h (T.id₁ c) g) f))
  T.vcomp₃ r3 (T.vcomp₃ r2 r1)

/-! ### TA4: Right Normalization Axiom (`π`, `ρ`, `assoc`, `rightUnitor`) -/

abbrev ta4Src (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ h g) f) (T.id₁ a))
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.rightUnitor₂ f)))
    (T.pentSrc h g f (T.id₁ a))

abbrev ta4Tgt (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ h g) f) (T.id₁ a))
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.assoc₂ h g f) (T.rightUnitor₂ (T.comp₁ (T.comp₁ h g) f))

/-- **TA4 LHS:** pastes `π_{h,g,f,I}`, `assocNatR h g r_f`, and `ρ_{h⊗g, f}`. -/
def ta4LHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta4Src h g f) (T.ta4Tgt h g f) :=
  let B := T.hom a d
  let p1 := T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.rightUnitor₂ f))))
              (T.pentHom h g f (T.id₁ a))
  let p2 := T.vcomp₃
              (T.hcomp₃ (T.assocNatR h g (T.rightUnitor₂ f))
                (T.id₃ (T.assoc₂ (T.comp₁ h g) f (T.id₁ a))))
              (B.assocInv (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.rightUnitor₂ f)))
                (T.assoc₂ h g (T.comp₁ f (T.id₁ a))) (T.assoc₂ (T.comp₁ h g) f (T.id₁ a)))
  let p3 := T.vcomp₃
              (T.hcomp₃ (T.id₃ (T.assoc₂ h g f)) (T.rhoHom (T.comp₁ h g) f))
              (B.assocHom (T.assoc₂ h g f)
                (T.comp₂ (T.id₂ (T.comp₁ h g)) (T.rightUnitor₂ f))
                (T.assoc₂ (T.comp₁ h g) f (T.id₁ a)))
  T.vcomp₃ p3 (T.vcomp₃ p2 p1)

/-- **TA4 RHS:** pastes `id_h ⊗ ρ_{g,f}`, `ρ_{h, g⊗f}`, and `rightUnitor.natHom a_{h,g,f}`. -/
def ta4RHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta4Src h g f) (T.ta4Tgt h g f) :=
  let B := T.hom a d
  let r1 :=
    T.vcomp₃
      (T.hcomp₃
        (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ h)) (T.rhoHom g f))
          (T.comp2L_merge h (T.comp₂ (T.id₂ g) (T.rightUnitor₂ f)) (T.assoc₂ g f (T.id₁ a))))
        (T.id₃ (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) (T.id₁ a))
          (T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.id₁ a))))))
      (B.assocInv (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.rightUnitor₂ f)))
        (T.comp₂ (T.id₂ h) (T.assoc₂ g f (T.id₁ a)))
        (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) (T.id₁ a))
          (T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.id₁ a)))))
  let r2 :=
    T.vcomp₃
      (T.hcomp₃ (T.rhoHom h (T.comp₁ g f))
        (T.id₃ (T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.id₁ a)))))
      (B.assocInv (T.comp₂ (T.id₂ h) (T.rightUnitor₂ (T.comp₁ g f)))
        (T.assoc₂ h (T.comp₁ g f) (T.id₁ a))
        (T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.id₁ a))))
  let r3 : T.Hom₃
      (T.vcomp₂ (T.rightUnitor₂ (T.comp₁ h (T.comp₁ g f)))
        (T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.id₁ a))))
      (T.vcomp₂ (T.assoc₂ h g f) (T.rightUnitor₂ (T.comp₁ (T.comp₁ h g) f))) :=
    T.vcomp₃
      ((T.rightUnitor a d).toFun.natHom (T.assoc₂ h g f))
      (T.hcomp₃ (T.id₃ (T.rightUnitor₂ (T.comp₁ h (T.comp₁ g f))))
        (T.comp₃ (T.id₃ (T.assoc₂ h g f)) ((T.unit a).mapIdHom ())))
  T.vcomp₃ r3 (T.vcomp₃ r2 r1)

/-! ### TA5: Middle-Right Normalization Axiom (Gurski Def. 4.1 TA3: `(h, g, I, f)` relating `π`, `μ`, `ρ`) -/

abbrev ta5Src (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ h g) (T.id₁ b)) f)
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)))
    (T.pentSrc h g (T.id₁ b) f)

abbrev ta5Tgt (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ h g) (T.id₁ b)) f)
           (T.comp₁ h (T.comp₁ g f)) :=
  T.vcomp₂ (T.assoc₂ h g f)
    (T.comp₂ (T.rightUnitor₂ (T.comp₁ h g)) (T.id₂ f))

/-- **TA5 LHS:** pastes `π_{h,g,I,f}`, `assocNatR h g l_f`, and `μ_{h⊗g, f}`. -/
def ta5LHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta5Src h g f) (T.ta5Tgt h g f) :=
  let B := T.hom a d
  let p1 := T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))))
              (T.pentHom h g (T.id₁ b) f)
  let p2 := T.vcomp₃
              (T.hcomp₃ (T.assocNatR h g (T.leftUnitor₂ f))
                (T.id₃ (T.assoc₂ (T.comp₁ h g) (T.id₁ b) f)))
              (B.assocInv (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)))
                (T.assoc₂ h g (T.comp₁ (T.id₁ b) f)) (T.assoc₂ (T.comp₁ h g) (T.id₁ b) f))
  let p3 := T.vcomp₃
              (T.hcomp₃ (T.id₃ (T.assoc₂ h g f)) (T.muHom (T.comp₁ h g) f))
              (B.assocHom (T.assoc₂ h g f)
                (T.comp₂ (T.id₂ (T.comp₁ h g)) (T.leftUnitor₂ f))
                (T.assoc₂ (T.comp₁ h g) (T.id₁ b) f))
  T.vcomp₃ p3 (T.vcomp₃ p2 p1)

/-- **TA5 RHS:** pastes `id_h ⊗ μ_{g,f}`, `assocNatM h r_g f`, and `ρ_{h,g} ⊗ id_f`. -/
def ta5RHS (T : GPSTricategoryPre) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.ta5Src h g f) (T.ta5Tgt h g f) :=
  let B := T.hom a d
  let r1 :=
    T.vcomp₃
      (T.hcomp₃
        (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ h)) (T.muHom g f))
          (T.comp2L_merge h (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)))
        (T.id₃ (T.vcomp₂ (T.assoc₂ h (T.comp₁ g (T.id₁ b)) f)
          (T.comp₂ (T.assoc₂ h g (T.id₁ b)) (T.id₂ f)))))
      (B.assocInv (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)))
        (T.comp₂ (T.id₂ h) (T.assoc₂ g (T.id₁ b) f))
        (T.vcomp₂ (T.assoc₂ h (T.comp₁ g (T.id₁ b)) f)
          (T.comp₂ (T.assoc₂ h g (T.id₁ b)) (T.id₂ f))))
  let r2 :=
    T.vcomp₃
      (B.assocHom (T.assoc₂ h g f)
        (T.comp₂ (T.comp₂ (T.id₂ h) (T.rightUnitor₂ g)) (T.id₂ f))
        (T.comp₂ (T.assoc₂ h g (T.id₁ b)) (T.id₂ f)))
      (T.vcomp₃
        (T.hcomp₃ (T.assocNatM h (T.rightUnitor₂ g) f)
          (T.id₃ (T.comp₂ (T.assoc₂ h g (T.id₁ b)) (T.id₂ f))))
        (B.assocInv (T.comp₂ (T.id₂ h) (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)))
          (T.assoc₂ h (T.comp₁ g (T.id₁ b)) f)
          (T.comp₂ (T.assoc₂ h g (T.id₁ b)) (T.id₂ f))))
  let r3 :=
    T.hcomp₃ (T.id₃ (T.assoc₂ h g f))
      (T.vcomp₃
        (T.comp₃ (T.rhoHom h g) (T.id₃ (T.id₂ f)))
        (T.comp2R_merge (T.comp₂ (T.id₂ h) (T.rightUnitor₂ g)) (T.assoc₂ h g (T.id₁ b)) f))
  T.vcomp₃ r3 (T.vcomp₃ r2 r1)

end GPSTricategoryPre

/-- **Authentic Weak Gordon–Power–Street (GPS) Tricategory** (GPS 1995; Gurski 2013, Def. 4.1). -/
structure GPSTricategory extends GPSTricategoryPre where
  /-- **TA1 (Stasheff `K₅` / Non-Abelian 4-Cocycle).** -/
  ta1_K5 : ∀ {z a b c d e : Obj}
    (m : toGPSTricategoryData.Hom₁ d e) (k : toGPSTricategoryData.Hom₁ c d)
    (h : toGPSTricategoryData.Hom₁ b c) (g : toGPSTricategoryData.Hom₁ a b)
    (f : toGPSTricategoryData.Hom₁ z a),
    toGPSTricategoryPre.ta1LHS m k h g f = toGPSTricategoryPre.ta1RHS m k h g f
  /-- **TA2 (Outer-Left Normalization Axiom `(I, h, g, f)`).** -/
  ta2_leftNorm : ∀ {a b c d : Obj}
    (h : toGPSTricategoryData.Hom₁ c d) (g : toGPSTricategoryData.Hom₁ b c)
    (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryPre.ta2LHS h g f = toGPSTricategoryPre.ta2RHS h g f
  /-- **TA3 (Middle-Left Normalization Axiom `(h, I, g, f)`, Gurski Def. 4.1 TA2).** -/
  ta3_midNorm : ∀ {a b c d : Obj}
    (h : toGPSTricategoryData.Hom₁ c d) (g : toGPSTricategoryData.Hom₁ b c)
    (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryPre.ta3LHS h g f = toGPSTricategoryPre.ta3RHS h g f
  /-- **TA4 (Outer-Right Normalization Axiom `(h, g, f, I)`).** -/
  ta4_rightNorm : ∀ {a b c d : Obj}
    (h : toGPSTricategoryData.Hom₁ c d) (g : toGPSTricategoryData.Hom₁ b c)
    (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryPre.ta4LHS h g f = toGPSTricategoryPre.ta4RHS h g f
  /-- **TA5 (Middle-Right Normalization Axiom `(h, g, I, f)`, Gurski Def. 4.1 TA3 relating `π`, `μ`, `ρ`).** -/
  ta5_midRightNorm : ∀ {a b c d : Obj}
    (h : toGPSTricategoryData.Hom₁ c d) (g : toGPSTricategoryData.Hom₁ b c)
    (f : toGPSTricategoryData.Hom₁ a b),
    toGPSTricategoryPre.ta5LHS h g f = toGPSTricategoryPre.ta5RHS h g f

end TriDHTT
