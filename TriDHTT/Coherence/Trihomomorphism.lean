/-
  TriDHTT — Weak Trihomomorphisms & Constructive Triequivalences
  Full textbook definition (Gordon–Power–Street 1995; Gurski 2013, Def. 4.10 & Ch. 4):
  - `TrihomomorphismData S T`: `mapObj`, `mapHom`, compositor `χ`, unitor `ι`
  - `TrihomomorphismPre S T`: invertible 3-cell modifications `ω`, `γ`, `δ` with
    modification naturality (`ω_nat`, `γ_nat`, `δ_nat`)
  - `Trihomomorphism S T`: 3-dimensional associativity & middle-unit coherence axioms
    (`trihom_assoc_coh` and `trihom_unit_coh`)
  - `InternalBiequiv T x y` & `Triequivalence S T`: constructive local biequivalence +
    constructive biessential surjectivity (zero `Classical.choice`)
  - `Trihomomorphism.id T` and `Triequivalence.id T` as non-vacuity sanity checks.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.GPSTricategory
import TriDHTT.Coherence.Biequivalence

set_option autoImplicit false

namespace TriDHTT

/-! ## 1. Core Data of a Weak Trihomomorphism -/

/-- Core data of a **weak trihomomorphism** `F : S → T` between weak GPS tricategories
(Gurski 2013, Def. 4.10):
- `mapObj : S.Obj → T.Obj`
- `mapHom : Pseudofunctor (S.hom a b) (T.hom (mapObj a) (mapObj b))`
- `χ : (T.comp ∘ (F × F)) ≃ (F ∘ S.comp)` (forward direction: `F(g) ⊗_T F(f) ⇒ F(g ⊗_S f)`)
- `ι : T.unit (F a) ≃ (F ∘ S.unit a)` (forward direction: `I^T_{F a} ⇒ F(I^S_a)`). -/
structure TrihomomorphismData (S T : GPSTricategory) where
  mapObj : S.Obj → T.Obj
  mapHom : ∀ {a b : S.Obj}, Pseudofunctor (S.hom a b) (T.hom (mapObj a) (mapObj b))
  /-- Compositor pseudonatural adjoint equivalence `χ : T.comp ∘ (F × F) ≃ F ∘ S.comp`. -/
  χ : ∀ (a b c : S.Obj),
    PseudonaturalAdjointEquiv
      ((T.comp (mapObj a) (mapObj b) (mapObj c)).comp (mapHom.prod mapHom))
      (mapHom.comp (S.comp a b c))
  /-- Unitor pseudonatural adjoint equivalence `ι : T.unit (F a) ≃ F ∘ S.unit a`. -/
  ι : ∀ (a : S.Obj),
    PseudonaturalAdjointEquiv
      (T.unit (mapObj a))
      (mapHom.comp (S.unit a))

namespace TrihomomorphismData

abbrev F₁ {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    (f : S.Hom₁ a b) : T.Hom₁ (F.mapObj a) (F.mapObj b) :=
  F.mapHom.mapObj f

abbrev F₂ {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    {f g : S.Hom₁ a b} (α : S.Hom₂ f g) : T.Hom₂ (F.F₁ f) (F.F₁ g) :=
  F.mapHom.mapHom α

abbrev F₃ {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    {f g : S.Hom₁ a b} {α β : S.Hom₂ f g} (Φ : S.Hom₃ α β) : T.Hom₃ (F.F₂ α) (F.F₂ β) :=
  F.mapHom.mapHom2 Φ

/-- Component 2-cell of `χ`: `F(g) ⊗_T F(f) ⇒ F(g ⊗_S f)`. -/
abbrev χ₂ {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c : S.Obj}
    (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (F.F₁ g) (F.F₁ f)) (F.F₁ (S.comp₁ g f)) :=
  (F.χ a b c).toFun.app (g, f)

/-- Component 2-cell of `ι`: `I^T_{F a} ⇒ F(I^S_a)`. -/
abbrev ι₂ {S T : GPSTricategory} (F : TrihomomorphismData S T) (a : S.Obj) :
    T.Hom₂ (T.id₁ (F.mapObj a)) (F.F₁ (S.id₁ a)) :=
  (F.ι a).toFun.app ()

/-- Pseudonaturality 3-cell of `χ` along `(β : g₁ ⇒ g₂, α : f₁ ⇒ f₂)`:
`χ₂ g₂ f₂ •₂ (F₂ β ⊗ F₂ α) ⇛ F₂ (β ⊗ α) •₂ χ₂ g₁ f₁`. -/
abbrev χNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c : S.Obj}
    {g₁ g₂ : S.Hom₁ b c} {f₁ f₂ : S.Hom₁ a b}
    (β : S.Hom₂ g₁ g₂) (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.χ₂ g₂ f₂) (T.comp₂ (F.F₂ β) (F.F₂ α)))
           (T.vcomp₂ (F.F₂ (S.comp₂ β α)) (F.χ₂ g₁ f₁)) :=
  (F.χ a b c).toFun.natHom (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)

/-- Normalized pseudonaturality of `χ` on `(β, id₂ f)` with `F₂ (id₂ f)` replaced by `id₂ (F₁ f)`. -/
def χNatR {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c : S.Obj}
    {g₁ g₂ : S.Hom₁ b c} (β : S.Hom₂ g₁ g₂) (f : S.Hom₁ a b) :
    T.Hom₃ (T.vcomp₂ (F.χ₂ g₂ f) (T.comp₂ (F.F₂ β) (T.id₂ (F.F₁ f))))
           (T.vcomp₂ (F.F₂ (S.comp₂ β (S.id₂ f))) (F.χ₂ g₁ f)) :=
  T.vcomp₃ (F.χNat β (S.id₂ f))
    (T.hcomp₃ (T.id₃ (F.χ₂ g₂ f)) (T.comp₃ (T.id₃ (F.F₂ β)) (F.mapHom.mapIdHom f)))

/-- Normalized pseudonaturality of `χ` on `(id₂ g, α)` with `F₂ (id₂ g)` replaced by `id₂ (F₁ g)`. -/
def χNatL {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c : S.Obj}
    (g : S.Hom₁ b c) {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.χ₂ g f₂) (T.comp₂ (T.id₂ (F.F₁ g)) (F.F₂ α)))
           (T.vcomp₂ (F.F₂ (S.comp₂ (S.id₂ g) α)) (F.χ₂ g f₁)) :=
  T.vcomp₃ (F.χNat (S.id₂ g) α)
    (T.hcomp₃ (T.id₃ (F.χ₂ g f₂)) (T.comp₃ (F.mapHom.mapIdHom g) (T.id₃ (F.F₂ α))))

/-! ### Boundaries for `ω`, `γ`, `δ` -/

/-- Source 2-cell of the associativity witness `ω_{h,g,f}`:
`F(a^S_{h,g,f}) •₂ (χ₂ (h⊗g) f •₂ (χ₂ h g ⊗ id_{F f}))`. -/
abbrev ωSrc {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c d : S.Obj}
    (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
           (F.F₁ (S.comp₁ h (S.comp₁ g f))) :=
  T.vcomp₂ (F.F₂ (S.assoc₂ h g f))
    (T.vcomp₂ (F.χ₂ (S.comp₁ h g) f) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f))))

/-- Target 2-cell of the associativity witness `ω_{h,g,f}`:
`χ₂ h (g⊗f) •₂ ((id_{F h} ⊗ χ₂ g f) •₂ a^T_{Fh, Fg, Ff})`. -/
abbrev ωTgt {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c d : S.Obj}
    (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
           (F.F₁ (S.comp₁ h (S.comp₁ g f))) :=
  T.vcomp₂ (F.χ₂ h (S.comp₁ g f))
    (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f))
              (T.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f)))

/-- Source 2-cell of the left unitor witness `γ_f`:
`F(l^S_f) •₂ (χ₂ I_b f •₂ (ι₂ b ⊗ id_{F f}))`. -/
abbrev γSrc {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.id₁ (F.mapObj b)) (F.F₁ f)) (F.F₁ f) :=
  T.vcomp₂ (F.F₂ (S.leftUnitor₂ f))
    (T.vcomp₂ (F.χ₂ (S.id₁ b) f) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f))))

/-- Target 2-cell of the left unitor witness `γ_f`: `l^T_{F f}`. -/
abbrev γTgt {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.id₁ (F.mapObj b)) (F.F₁ f)) (F.F₁ f) :=
  T.leftUnitor₂ (F.F₁ f)

/-- Source 2-cell of the right unitor witness `δ_f`:
`F(r^S_f) •₂ (χ₂ f I_a •₂ (id_{F f} ⊗ ι₂ a))`. -/
abbrev δSrc {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (F.F₁ f) (T.id₁ (F.mapObj a))) (F.F₁ f) :=
  T.vcomp₂ (F.F₂ (S.rightUnitor₂ f))
    (T.vcomp₂ (F.χ₂ f (S.id₁ a)) (T.comp₂ (T.id₂ (F.F₁ f)) (F.ι₂ a)))

/-- Target 2-cell of the right unitor witness `δ_f`: `r^T_{F f}`. -/
abbrev δTgt {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (F.F₁ f) (T.id₁ (F.mapObj a))) (F.F₁ f) :=
  T.rightUnitor₂ (F.F₁ f)

/-! ### Naturality 3-Cells for Modification Naturality of `ω`, `γ`, `δ` -/

/-- Naturality of `F₂ (S.assoc₂ _ _ _)` along `(γ, β, α)` inside `T.hom (F a) (F d)`. -/
def assocSFNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c d : S.Obj}
    {h₁ h₂ : S.Hom₁ c d} {g₁ g₂ : S.Hom₁ b c} {f₁ f₂ : S.Hom₁ a b}
    (γ : S.Hom₂ h₁ h₂) (β : S.Hom₂ g₁ g₂) (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.F₂ (S.assoc₂ h₂ g₂ f₂)) (F.F₂ (S.comp₂ (S.comp₂ γ β) α)))
           (T.vcomp₂ (F.F₂ (S.comp₂ γ (S.comp₂ β α))) (F.F₂ (S.assoc₂ h₁ g₁ f₁))) :=
  T.vcomp₃
    (F.mapHom.mapCompInv (S.comp₂ γ (S.comp₂ β α)) (S.assoc₂ h₁ g₁ f₁))
    (T.vcomp₃
      (F.F₃ ((S.assoc a b c d).toFun.natHom (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α)))
      (F.mapHom.mapCompHom (S.assoc₂ h₂ g₂ f₂) (S.comp₂ (S.comp₂ γ β) α)))

/-- Pseudonaturality of `ωSrc` along `(γ, β, α)`. -/
def ωSrcNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c d : S.Obj}
    {h₁ h₂ : S.Hom₁ c d} {g₁ g₂ : S.Hom₁ b c} {f₁ f₂ : S.Hom₁ a b}
    (γ : S.Hom₂ h₁ h₂) (β : S.Hom₂ g₁ g₂) (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.ωSrc h₂ g₂ f₂) (T.comp₂ (T.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)))
           (T.vcomp₂ (F.F₂ (S.comp₂ γ (S.comp₂ β α))) (F.ωSrc h₁ g₁ f₁)) :=
  let B := T.hom (F.mapObj a) (F.mapObj d)
  let s1 := T.vcomp₃
    (T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ h₂ g₂ f₂)))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (F.χ₂ (S.comp₁ h₂ g₂) f₂))
          (T.comp2NatR (F.χ₂ h₁ g₁) (F.χ₂ h₂ g₂)
            (T.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ (S.comp₂ γ β)) (F.F₂ α) (F.χNat γ β)))
        (B.assocHom (F.χ₂ (S.comp₁ h₂ g₂) f₂) (T.comp₂ (F.χ₂ h₂ g₂) (T.id₂ (F.F₁ f₂)))
          (T.comp₂ (T.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)))))
    (B.assocHom (F.F₂ (S.assoc₂ h₂ g₂ f₂))
      (T.vcomp₂ (F.χ₂ (S.comp₁ h₂ g₂) f₂) (T.comp₂ (F.χ₂ h₂ g₂) (T.id₂ (F.F₁ f₂))))
      (T.comp₂ (T.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)))
  let s2 := T.vcomp₃
    (B.assocInv (F.F₂ (S.assoc₂ h₂ g₂ f₂)) (F.F₂ (S.comp₂ (S.comp₂ γ β) α))
      (T.vcomp₂ (F.χ₂ (S.comp₁ h₁ g₁) f₁) (T.comp₂ (F.χ₂ h₁ g₁) (T.id₂ (F.F₁ f₁)))))
    (T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ h₂ g₂ f₂)))
        (T.vcomp₃
          (B.assocHom (F.F₂ (S.comp₂ (S.comp₂ γ β) α))
            (F.χ₂ (S.comp₁ h₁ g₁) f₁) (T.comp₂ (F.χ₂ h₁ g₁) (T.id₂ (F.F₁ f₁))))
          (T.vcomp₃
            (T.hcomp₃ (F.χNat (S.comp₂ γ β) α) (T.id₃ (T.comp₂ (F.χ₂ h₁ g₁) (T.id₂ (F.F₁ f₁)))))
            (B.assocInv (F.χ₂ (S.comp₁ h₂ g₂) f₂)
              (T.comp₂ (F.F₂ (S.comp₂ γ β)) (F.F₂ α))
              (T.comp₂ (F.χ₂ h₁ g₁) (T.id₂ (F.F₁ f₁)))))))
      s1)
  T.vcomp₃
    (B.assocHom (F.F₂ (S.comp₂ γ (S.comp₂ β α))) (F.F₂ (S.assoc₂ h₁ g₁ f₁))
      (T.vcomp₂ (F.χ₂ (S.comp₁ h₁ g₁) f₁) (T.comp₂ (F.χ₂ h₁ g₁) (T.id₂ (F.F₁ f₁)))))
    (T.vcomp₃
      (T.hcomp₃ (F.assocSFNat γ β α)
        (T.id₃ (T.vcomp₂ (F.χ₂ (S.comp₁ h₁ g₁) f₁) (T.comp₂ (F.χ₂ h₁ g₁) (T.id₂ (F.F₁ f₁))))))
      s2)

/-- Pseudonaturality of `ωTgt` along `(γ, β, α)`. -/
def ωTgtNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b c d : S.Obj}
    {h₁ h₂ : S.Hom₁ c d} {g₁ g₂ : S.Hom₁ b c} {f₁ f₂ : S.Hom₁ a b}
    (γ : S.Hom₂ h₁ h₂) (β : S.Hom₂ g₁ g₂) (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.ωTgt h₂ g₂ f₂) (T.comp₂ (T.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)))
           (T.vcomp₂ (F.F₂ (S.comp₂ γ (S.comp₂ β α))) (F.ωTgt h₁ g₁ f₁)) :=
  let B := T.hom (F.mapObj a) (F.mapObj d)
  let s1 := T.vcomp₃
    (T.hcomp₃ (T.id₃ (F.χ₂ h₂ (S.comp₁ g₂ f₂)))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂)))
          ((T.assoc (F.mapObj a) (F.mapObj b) (F.mapObj c) (F.mapObj d)).toFun.natHom
            (a := ((F.F₁ h₁, F.F₁ g₁), F.F₁ f₁)) (b := ((F.F₁ h₂, F.F₁ g₂), F.F₁ f₂))
            ((F.F₂ γ, F.F₂ β), F.F₂ α)))
        (B.assocHom (T.comp₂ (T.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂))
          (T.assoc₂ (F.F₁ h₂) (F.F₁ g₂) (F.F₁ f₂))
          (T.comp₂ (T.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)))))
    (B.assocHom (F.χ₂ h₂ (S.comp₁ g₂ f₂))
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂)) (T.assoc₂ (F.F₁ h₂) (F.F₁ g₂) (F.F₁ f₂)))
      (T.comp₂ (T.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)))
  let s2 := T.vcomp₃
    (B.assocInv (F.χ₂ h₂ (S.comp₁ g₂ f₂)) (T.comp₂ (F.F₂ γ) (F.F₂ (S.comp₂ β α)))
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) (T.assoc₂ (F.F₁ h₁) (F.F₁ g₁) (F.F₁ f₁))))
    (T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.χ₂ h₂ (S.comp₁ g₂ f₂)))
        (T.vcomp₃
          (B.assocHom (T.comp₂ (F.F₂ γ) (F.F₂ (S.comp₂ β α)))
            (T.comp₂ (T.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) (T.assoc₂ (F.F₁ h₁) (F.F₁ g₁) (F.F₁ f₁)))
          (T.vcomp₃
            (T.hcomp₃
              (T.comp2NatL (F.χ₂ g₁ f₁) (F.χ₂ g₂ f₂) (F.F₂ γ)
                (T.comp₂ (F.F₂ β) (F.F₂ α)) (F.F₂ (S.comp₂ β α)) (F.χNat β α))
              (T.id₃ (T.assoc₂ (F.F₁ h₁) (F.F₁ g₁) (F.F₁ f₁))))
            (B.assocInv (T.comp₂ (T.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂))
              (T.comp₂ (F.F₂ γ) (T.comp₂ (F.F₂ β) (F.F₂ α)))
              (T.assoc₂ (F.F₁ h₁) (F.F₁ g₁) (F.F₁ f₁))))))
      s1)
  T.vcomp₃
    (B.assocHom (F.F₂ (S.comp₂ γ (S.comp₂ β α))) (F.χ₂ h₁ (S.comp₁ g₁ f₁))
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) (T.assoc₂ (F.F₁ h₁) (F.F₁ g₁) (F.F₁ f₁))))
    (T.vcomp₃
      (T.hcomp₃ (F.χNat γ (S.comp₂ β α))
        (T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) (T.assoc₂ (F.F₁ h₁) (F.F₁ g₁) (F.F₁ f₁)))))
      s2)

/-- Naturality of `ι₂ a` along `() : id₁ () ⇒ id₁ ()` with `T.unit.mapIdHom` and `F.mapHom.mapIdHom` normalized. -/
def ιNat {S T : GPSTricategory} (F : TrihomomorphismData S T) (a : S.Obj) :
    T.Hom₃ (T.vcomp₂ (F.ι₂ a) (T.id₂ (T.id₁ (F.mapObj a))))
           (T.vcomp₂ (F.F₂ (S.id₂ (S.id₁ a))) (F.ι₂ a)) :=
  T.vcomp₃
    (T.hcomp₃ (F.F₃ ((S.unit a).mapIdInv ())) (T.id₃ (F.ι₂ a)))
    (T.vcomp₃
      ((F.ι a).toFun.natHom (a := ()) (b := ()) ())
      (T.hcomp₃ (T.id₃ (F.ι₂ a)) ((T.unit (F.mapObj a)).mapIdHom ())))

/-- Pseudonaturality of `γSrc` along `α : f₁ ⇒ f₂`. -/
def γSrcNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.γSrc f₂) (T.comp₂ (T.id₂ (T.id₁ (F.mapObj b))) (F.F₂ α)))
           (T.vcomp₂ (F.F₂ α) (F.γSrc f₁)) :=
  let B := T.hom (F.mapObj a) (F.mapObj b)
  let s1 := T.vcomp₃
    (T.hcomp₃ (T.id₃ (F.F₂ (S.leftUnitor₂ f₂)))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (F.χ₂ (S.id₁ b) f₂))
          (T.comp2NatR (F.ι₂ b) (F.ι₂ b)
            (T.id₂ (T.id₁ (F.mapObj b))) (F.F₂ (S.id₂ (S.id₁ b))) (F.F₂ α) (F.ιNat b)))
        (B.assocHom (F.χ₂ (S.id₁ b) f₂) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₂)))
          (T.comp₂ (T.id₂ (T.id₁ (F.mapObj b))) (F.F₂ α)))))
    (B.assocHom (F.F₂ (S.leftUnitor₂ f₂))
      (T.vcomp₂ (F.χ₂ (S.id₁ b) f₂) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₂))))
      (T.comp₂ (T.id₂ (T.id₁ (F.mapObj b))) (F.F₂ α)))
  let s2 := T.vcomp₃
    (B.assocInv (F.F₂ (S.leftUnitor₂ f₂)) (F.F₂ (S.comp₂ (S.id₂ (S.id₁ b)) α))
      (T.vcomp₂ (F.χ₂ (S.id₁ b) f₁) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₁)))))
    (T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.F₂ (S.leftUnitor₂ f₂)))
        (T.vcomp₃
          (B.assocHom (F.F₂ (S.comp₂ (S.id₂ (S.id₁ b)) α))
            (F.χ₂ (S.id₁ b) f₁) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₁))))
          (T.vcomp₃
            (T.hcomp₃ (F.χNat (S.id₂ (S.id₁ b)) α)
              (T.id₃ (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₁)))))
            (B.assocInv (F.χ₂ (S.id₁ b) f₂)
              (T.comp₂ (F.F₂ (S.id₂ (S.id₁ b))) (F.F₂ α))
              (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₁)))))))
      s1)
  let lNat : T.Hom₃ (T.vcomp₂ (F.F₂ (S.leftUnitor₂ f₂)) (F.F₂ (S.comp₂ (S.id₂ (S.id₁ b)) α)))
                    (T.vcomp₂ (F.F₂ α) (F.F₂ (S.leftUnitor₂ f₁))) :=
    T.vcomp₃ (F.mapHom.mapCompInv α (S.leftUnitor₂ f₁))
      (T.vcomp₃ (F.F₃ (S.leftUnitorNat α))
        (F.mapHom.mapCompHom (S.leftUnitor₂ f₂) (S.comp₂ (S.id₂ (S.id₁ b)) α)))
  T.vcomp₃
    (B.assocHom (F.F₂ α) (F.F₂ (S.leftUnitor₂ f₁))
      (T.vcomp₂ (F.χ₂ (S.id₁ b) f₁) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₁)))))
    (T.vcomp₃
      (T.hcomp₃ lNat (T.id₃ (T.vcomp₂ (F.χ₂ (S.id₁ b) f₁) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f₁))))))
      s2)

/-- Pseudonaturality of `γTgt` along `α : f₁ ⇒ f₂`. -/
abbrev γTgtNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.γTgt f₂) (T.comp₂ (T.id₂ (T.id₁ (F.mapObj b))) (F.F₂ α)))
           (T.vcomp₂ (F.F₂ α) (F.γTgt f₁)) :=
  T.leftUnitorNat (F.F₂ α)

/-- Pseudonaturality of `δSrc` along `α : f₁ ⇒ f₂`. -/
def δSrcNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.δSrc f₂) (T.comp₂ (F.F₂ α) (T.id₂ (T.id₁ (F.mapObj a)))))
           (T.vcomp₂ (F.F₂ α) (F.δSrc f₁)) :=
  let B := T.hom (F.mapObj a) (F.mapObj b)
  let s1 := T.vcomp₃
    (T.hcomp₃ (T.id₃ (F.F₂ (S.rightUnitor₂ f₂)))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (F.χ₂ f₂ (S.id₁ a)))
          (T.comp2NatL (F.ι₂ a) (F.ι₂ a) (F.F₂ α)
            (T.id₂ (T.id₁ (F.mapObj a))) (F.F₂ (S.id₂ (S.id₁ a))) (F.ιNat a)))
        (B.assocHom (F.χ₂ f₂ (S.id₁ a)) (T.comp₂ (T.id₂ (F.F₁ f₂)) (F.ι₂ a))
          (T.comp₂ (F.F₂ α) (T.id₂ (T.id₁ (F.mapObj a)))))))
    (B.assocHom (F.F₂ (S.rightUnitor₂ f₂))
      (T.vcomp₂ (F.χ₂ f₂ (S.id₁ a)) (T.comp₂ (T.id₂ (F.F₁ f₂)) (F.ι₂ a)))
      (T.comp₂ (F.F₂ α) (T.id₂ (T.id₁ (F.mapObj a)))))
  let s2 := T.vcomp₃
    (B.assocInv (F.F₂ (S.rightUnitor₂ f₂)) (F.F₂ (S.comp₂ α (S.id₂ (S.id₁ a))))
      (T.vcomp₂ (F.χ₂ f₁ (S.id₁ a)) (T.comp₂ (T.id₂ (F.F₁ f₁)) (F.ι₂ a))))
    (T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.F₂ (S.rightUnitor₂ f₂)))
        (T.vcomp₃
          (B.assocHom (F.F₂ (S.comp₂ α (S.id₂ (S.id₁ a))))
            (F.χ₂ f₁ (S.id₁ a)) (T.comp₂ (T.id₂ (F.F₁ f₁)) (F.ι₂ a)))
          (T.vcomp₃
            (T.hcomp₃ (F.χNat α (S.id₂ (S.id₁ a)))
              (T.id₃ (T.comp₂ (T.id₂ (F.F₁ f₁)) (F.ι₂ a))))
            (B.assocInv (F.χ₂ f₂ (S.id₁ a))
              (T.comp₂ (F.F₂ α) (F.F₂ (S.id₂ (S.id₁ a))))
              (T.comp₂ (T.id₂ (F.F₁ f₁)) (F.ι₂ a))))))
      s1)
  let rNat : T.Hom₃ (T.vcomp₂ (F.F₂ (S.rightUnitor₂ f₂)) (F.F₂ (S.comp₂ α (S.id₂ (S.id₁ a)))))
                    (T.vcomp₂ (F.F₂ α) (F.F₂ (S.rightUnitor₂ f₁))) :=
    T.vcomp₃ (F.mapHom.mapCompInv α (S.rightUnitor₂ f₁))
      (T.vcomp₃ (F.F₃ (S.rightUnitorNat α))
        (F.mapHom.mapCompHom (S.rightUnitor₂ f₂) (S.comp₂ α (S.id₂ (S.id₁ a)))))
  T.vcomp₃
    (B.assocHom (F.F₂ α) (F.F₂ (S.rightUnitor₂ f₁))
      (T.vcomp₂ (F.χ₂ f₁ (S.id₁ a)) (T.comp₂ (T.id₂ (F.F₁ f₁)) (F.ι₂ a))))
    (T.vcomp₃
      (T.hcomp₃ rNat (T.id₃ (T.vcomp₂ (F.χ₂ f₁ (S.id₁ a)) (T.comp₂ (T.id₂ (F.F₁ f₁)) (F.ι₂ a)))))
      s2)

/-- Pseudonaturality of `δTgt` along `α : f₁ ⇒ f₂`. -/
abbrev δTgtNat {S T : GPSTricategory} (F : TrihomomorphismData S T) {a b : S.Obj}
    {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ (F.δTgt f₂) (T.comp₂ (F.F₂ α) (T.id₂ (T.id₁ (F.mapObj a)))))
           (T.vcomp₂ (F.F₂ α) (F.δTgt f₁)) :=
  T.rightUnitorNat (F.F₂ α)

end TrihomomorphismData

/-! ## 2. Pre-Trihomomorphism (`ω`, `γ`, `δ` Invertible Modifications) -/

/-- `TrihomomorphismData` equipped with the three invertible 3-cell modifications
`ω` (associativity witness), `γ` (left unit witness), and `δ` (right unit witness),
together with their modification naturality axioms. -/
structure TrihomomorphismPre (S T : GPSTricategory) extends TrihomomorphismData S T where
  ωHom : ∀ {a b c d : S.Obj}
    (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b),
    T.Hom₃ (toTrihomomorphismData.ωSrc h g f) (toTrihomomorphismData.ωTgt h g f)
  ωInv : ∀ {a b c d : S.Obj}
    (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b),
    T.Hom₃ (toTrihomomorphismData.ωTgt h g f) (toTrihomomorphismData.ωSrc h g f)
  ω_inv_hom : ∀ {a b c d : S.Obj}
    (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b),
    T.vcomp₃ (ωInv h g f) (ωHom h g f) = T.id₃ (toTrihomomorphismData.ωSrc h g f)
  ω_hom_inv : ∀ {a b c d : S.Obj}
    (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b),
    T.vcomp₃ (ωHom h g f) (ωInv h g f) = T.id₃ (toTrihomomorphismData.ωTgt h g f)
  ω_nat : ∀ {a b c d : S.Obj}
    {h₁ h₂ : S.Hom₁ c d} {g₁ g₂ : S.Hom₁ b c} {f₁ f₂ : S.Hom₁ a b}
    (γ : S.Hom₂ h₁ h₂) (β : S.Hom₂ g₁ g₂) (α : S.Hom₂ f₁ f₂),
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (toTrihomomorphismData.F₂ (S.comp₂ γ (S.comp₂ β α)))) (ωHom h₁ g₁ f₁))
      (toTrihomomorphismData.ωSrcNat γ β α) =
    T.vcomp₃
      (toTrihomomorphismData.ωTgtNat γ β α)
      (T.hcomp₃ (ωHom h₂ g₂ f₂)
        (T.id₃ (T.comp₂ (T.comp₂ (toTrihomomorphismData.F₂ γ) (toTrihomomorphismData.F₂ β))
          (toTrihomomorphismData.F₂ α))))

  γHom : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.Hom₃ (toTrihomomorphismData.γSrc f) (toTrihomomorphismData.γTgt f)
  γInv : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.Hom₃ (toTrihomomorphismData.γTgt f) (toTrihomomorphismData.γSrc f)
  γ_inv_hom : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.vcomp₃ (γInv f) (γHom f) = T.id₃ (toTrihomomorphismData.γSrc f)
  γ_hom_inv : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.vcomp₃ (γHom f) (γInv f) = T.id₃ (toTrihomomorphismData.γTgt f)
  γ_nat : ∀ {a b : S.Obj} {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂),
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (toTrihomomorphismData.F₂ α)) (γHom f₁))
      (toTrihomomorphismData.γSrcNat α) =
    T.vcomp₃
      (toTrihomomorphismData.γTgtNat α)
      (T.hcomp₃ (γHom f₂) (T.id₃ (T.comp₂ (T.id₂ (T.id₁ (mapObj b))) (toTrihomomorphismData.F₂ α))))

  δHom : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.Hom₃ (toTrihomomorphismData.δSrc f) (toTrihomomorphismData.δTgt f)
  δInv : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.Hom₃ (toTrihomomorphismData.δTgt f) (toTrihomomorphismData.δSrc f)
  δ_inv_hom : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.vcomp₃ (δInv f) (δHom f) = T.id₃ (toTrihomomorphismData.δSrc f)
  δ_hom_inv : ∀ {a b : S.Obj} (f : S.Hom₁ a b),
    T.vcomp₃ (δHom f) (δInv f) = T.id₃ (toTrihomomorphismData.δTgt f)
  δ_nat : ∀ {a b : S.Obj} {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂),
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (toTrihomomorphismData.F₂ α)) (δHom f₁))
      (toTrihomomorphismData.δSrcNat α) =
    T.vcomp₃
      (toTrihomomorphismData.δTgtNat α)
      (T.hcomp₃ (δHom f₂) (T.id₃ (T.comp₂ (toTrihomomorphismData.F₂ α) (T.id₂ (T.id₁ (mapObj a))))))

namespace TrihomomorphismPre

/-! ### 3-Dimensional Trihomomorphism Coherence Boundaries (Gurski Def. 4.10) -/

/-- Source 2-cell of the trihomomorphism associativity coherence axiom (`K₄` prism). -/
abbrev assocCohSrc {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g)) (F.F₁ f))
           (F.F₁ (S.comp₁ k (S.comp₁ h (S.comp₁ g f)))) :=
  T.vcomp₂ (F.F₂ (S.pentSrc k h g f))
    (T.vcomp₂ (F.χ₂ (S.comp₁ (S.comp₁ k h) g) f)
      (T.vcomp₂ (T.comp₂ (F.χ₂ (S.comp₁ k h) g) (T.id₂ (F.F₁ f)))
                (T.comp₂ (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ g))) (T.id₂ (F.F₁ f)))))

/-- Target 2-cell of the trihomomorphism associativity coherence axiom (`K₄` prism). -/
abbrev assocCohTgt {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g)) (F.F₁ f))
           (F.F₁ (S.comp₁ k (S.comp₁ h (S.comp₁ g f)))) :=
  T.vcomp₂ (F.χ₂ k (S.comp₁ h (S.comp₁ g f)))
    (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f)))
                (T.pentTgt (F.F₁ k) (F.F₁ h) (F.F₁ g) (F.F₁ f))))

/-- **Trihomomorphism Associativity Axiom LHS:**
pastes `F(π^S_{k,h,g,f})`, `ω_{k⊗h, g, f}`, `χNat`, and `ω_{k, h, g⊗f}`. -/
def assocCohLHS {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₃ (F.assocCohSrc k h g f) (F.assocCohTgt k h g f) :=
  let B := T.hom (F.mapObj a) (F.mapObj e)
  let c1 := T.comp₂ (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ g))) (T.id₂ (F.F₁ f))
  let c2 := T.comp₂ (F.χ₂ (S.comp₁ k h) g) (T.id₂ (F.F₁ f))
  let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
  -- Step 1: `F(pentSrc) ⇛ F(a^S_{k,h,g⊗f}) •₂ F(a^S_{k⊗h,g,f})` via `F₃ (S.pentHom k h g f)` + `mapCompInv`
  let p1 :=
    T.vcomp₃
      (B.assocHom (F.F₂ (S.assoc₂ k h (S.comp₁ g f))) (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))
        (T.vcomp₂ c3 (T.vcomp₂ c2 c1)))
      (T.hcomp₃
        (T.vcomp₃
          (F.mapHom.mapCompInv (S.assoc₂ k h (S.comp₁ g f)) (S.assoc₂ (S.comp₁ k h) g f))
          (F.F₃ (S.pentHom k h g f)))
        (T.id₃ (T.vcomp₂ c3 (T.vcomp₂ c2 c1))))
  -- Step 2: `F(a^S_{k⊗h,g,f}) •₂ (c3 •₂ c2) ⇛ ωTgt (k⊗h) g f` via `ωHom (k⊗h) g f`
  let p2 :=
    T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ k h (S.comp₁ g f))))
      (T.vcomp₃
        (B.assocHom (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))
          (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
            (T.assoc₂ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f))) c1)
        (T.vcomp₃
          (T.hcomp₃ (F.ωHom (S.comp₁ k h) g f) (T.id₃ c1))
          (T.vcomp₃
            (B.assocInv (F.F₂ (S.assoc₂ (S.comp₁ k h) g f)) (T.vcomp₂ c3 c2) c1)
            (T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))) (B.assocInv c3 c2 c1)))))
  -- Step 3: slide `c1 = (χ₂ k h ⊗ id) ⊗ id` past `a^T_{F(k⊗h), Fg, Ff}` and `id ⊗ χ₂ g f`
  let slide1 :=
    T.vcomp₃
      (B.assocInv (T.comp₂ (T.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
        (T.comp₂ (F.χ₂ k h) (T.id₂ (T.comp₁ (F.F₁ g) (F.F₁ f))))
        (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f)))
          (T.vcomp₃
            (T.hcomp₃ (T.comp₃ (T.id₃ (F.χ₂ k h)) ((T.comp _ _ _).mapIdInv (F.F₁ g, F.F₁ f)))
              (T.id₃ (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
            ((T.assoc (F.mapObj a) (F.mapObj b) (F.mapObj c) (F.mapObj e)).toFun.natHom
              (a := ((T.comp₁ (F.F₁ k) (F.F₁ h), F.F₁ g), F.F₁ f))
              (b := ((F.F₁ (S.comp₁ k h), F.F₁ g), F.F₁ f))
              ((F.χ₂ k h, T.id₂ (F.F₁ g)), T.id₂ (F.F₁ f)))))
        (B.assocHom (T.comp₂ (T.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
          (T.assoc₂ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f)) c1))
  let slide2 :=
    T.vcomp₃
      (B.assocHom (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ (S.comp₁ g f))))
        (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
        (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
      (T.vcomp₃
        (T.hcomp₃
          (T.comp2NatL (F.χ₂ g f) (F.χ₂ g f) (F.χ₂ k h)
            (T.id₂ (T.comp₁ (F.F₁ g) (F.F₁ f))) (T.id₂ (F.F₁ (S.comp₁ g f)))
            (T.vcomp₃ ((T.hom (F.mapObj a) (F.mapObj c)).leftUnitorInv (F.χ₂ g f))
              ((T.hom (F.mapObj a) (F.mapObj c)).rightUnitorHom (F.χ₂ g f))))
          (T.id₃ (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
        slide1)
  let p3 :=
    T.vcomp₃
      (B.assocInv (F.F₂ (S.assoc₂ k h (S.comp₁ g f)))
        (T.vcomp₂ (F.χ₂ (S.comp₁ k h) (S.comp₁ g f)) (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ (S.comp₁ g f)))))
        (T.vcomp₂ (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
          (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
      (T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ k h (S.comp₁ g f))))
        (T.vcomp₃
          (B.assocInv (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))
            (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ (S.comp₁ g f))))
            (T.vcomp₂ (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
              (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
          (T.hcomp₃ (T.id₃ (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))) slide2)))
  -- Step 4: apply `ωHom k h (S.comp₁ g f)`
  let p4 :=
    T.vcomp₃
      (B.assocHom (F.χ₂ k (S.comp₁ h (S.comp₁ g f)))
        (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
          (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (T.vcomp₂ (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
          (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
      (T.hcomp₃ (F.ωHom k h (S.comp₁ g f))
        (T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
          (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))))
  -- Step 5: slide `id_{Fk⊗Fh} ⊗ χ₂ g f` past `a^T_{Fk, Fh, F(g⊗f)}` via `(T.assocNatR (Fk) (Fh) (χ₂ g f))⁻¹`
  let natR_fwd : T.Hom₃
      (T.vcomp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
        (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f)))
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f)))
        (T.assoc₂ (F.F₁ k) (F.F₁ h) (T.comp₁ (F.F₁ g) (F.F₁ f)))) :=
    T.vcomp₃
      ((T.assoc (F.mapObj a) (F.mapObj c) (F.mapObj d) (F.mapObj e)).toFun.natHom
        (a := ((F.F₁ k, F.F₁ h), T.comp₁ (F.F₁ g) (F.F₁ f)))
        (b := ((F.F₁ k, F.F₁ h), F.F₁ (S.comp₁ g f)))
        ((T.id₂ (F.F₁ k), T.id₂ (F.F₁ h)), F.χ₂ g f))
      (T.hcomp₃ (T.id₃ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (T.comp₃ ((T.comp _ _ _).mapIdHom (F.F₁ k, F.F₁ h)) (T.id₃ (F.χ₂ g f))))
  let p5 :=
    T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
          (T.vcomp₃
            (B.assocHom (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f)))
              (T.assoc₂ (F.F₁ k) (F.F₁ h) (T.comp₁ (F.F₁ g) (F.F₁ f)))
              (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
            (T.vcomp₃
              (T.hcomp₃ natR_fwd (T.id₃ (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
              (B.assocInv (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
                (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
                (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))))
        (B.assocHom (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
          (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
          (T.vcomp₂ (T.comp₂ (T.id₂ (T.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
            (T.assoc₂ (T.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))))
  T.vcomp₃ p5 (T.vcomp₃ p4 (T.vcomp₃ p3 (T.vcomp₃ p2 p1)))

/-- **Trihomomorphism Associativity Axiom RHS:**
pastes `ω_{k, h, g} ⊗ id`, `ω_{k, h⊗g, f}`, `id ⊗ ω_{h, g, f}`, and `π^T_{Fk, Fh, Fg, Ff}`. -/
def assocCohRHS {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₃ (F.assocCohSrc k h g f) (F.assocCohTgt k h g f) :=
  let B := T.hom (F.mapObj a) (F.mapObj e)
  let c1 := T.comp₂ (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ g))) (T.id₂ (F.F₁ f))
  let c2 := T.comp₂ (F.χ₂ (S.comp₁ k h) g) (T.id₂ (F.F₁ f))
  let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
  -- Split `F(pentSrc)` into `F(id_k ⊗ a^S_{h,g,f}) •₂ (F(a^S_{k, h⊗g, f}) •₂ F(a^S_{k,h,g} ⊗ id_f))`
  let splitPent : T.Hom₃ (F.F₂ (S.pentSrc k h g f))
      (T.vcomp₂ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f)))
        (T.vcomp₂ (F.F₂ (S.assoc₂ k (S.comp₁ h g) f))
                  (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))))) :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))))
        (F.mapHom.mapCompInv (S.assoc₂ k (S.comp₁ h g) f) (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))))
      (F.mapHom.mapCompInv (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
        (S.vcomp₂ (S.assoc₂ k (S.comp₁ h g) f) (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))))
  let r0 :=
    T.vcomp₃
      (B.assocHom (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f)))
        (T.vcomp₂ (F.F₂ (S.assoc₂ k (S.comp₁ h g) f)) (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))))
        (T.vcomp₂ c3 (T.vcomp₂ c2 c1)))
      (T.hcomp₃ splitPent (T.id₃ (T.vcomp₂ c3 (T.vcomp₂ c2 c1))))
  -- Step 1: slide `F(a^S_{k,h,g} ⊗ id_f)` past `c3` via `(χNatR a^S_{k,h,g} f)⁻¹`, then apply `ωHom k h g ⊗ id_{Ff}`
  let χNatR_inv : T.Hom₃
      (T.vcomp₂ (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))) c3)
      (T.vcomp₂ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)
        (T.comp₂ (F.F₂ (S.assoc₂ k h g)) (T.id₂ (F.F₁ f)))) :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f))
        (T.comp₃ (T.id₃ (F.F₂ (S.assoc₂ k h g))) (F.mapHom.mapIdInv f)))
      ((F.χ a b e).toFun.natInv
        (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f))
        (S.assoc₂ k h g, S.id₂ f))
  let ω1_R : T.Hom₃
      (T.vcomp₂ (T.comp₂ (F.F₂ (S.assoc₂ k h g)) (T.id₂ (F.F₁ f))) (T.vcomp₂ c2 c1))
      (T.vcomp₂ (T.comp₂ (F.χ₂ k (S.comp₁ h g)) (T.id₂ (F.F₁ f)))
        (T.vcomp₂ (T.comp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h g)) (T.id₂ (F.F₁ f)))
                  (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f))))) :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ (F.χ₂ k (S.comp₁ h g)) (T.id₂ (F.F₁ f))))
        (T.comp2R_split (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h g)) (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (F.F₁ f)))
      (T.vcomp₃
        (T.comp2R_split (F.χ₂ k (S.comp₁ h g))
          (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h g)) (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f))
        (T.vcomp₃ (T.comp₃ (F.ωHom k h g) (T.id₃ (T.id₂ (F.F₁ f))))
          (T.vcomp₃
            (T.comp2R_merge (F.F₂ (S.assoc₂ k h g))
              (T.vcomp₂ (F.χ₂ (S.comp₁ k h) g) (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ g)))) (F.F₁ f))
            (T.hcomp₃ (T.id₃ (T.comp₂ (F.F₂ (S.assoc₂ k h g)) (T.id₂ (F.F₁ f))))
              (T.comp2R_merge (F.χ₂ (S.comp₁ k h) g) (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ g))) (F.F₁ f))))))
  let r1 :=
    T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ k (S.comp₁ h g) f)))
          (T.vcomp₃
            (T.hcomp₃ (T.id₃ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)) ω1_R)
            (T.vcomp₃
              (B.assocHom (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)
                (T.comp₂ (F.F₂ (S.assoc₂ k h g)) (T.id₂ (F.F₁ f))) (T.vcomp₂ c2 c1))
              (T.vcomp₃
                (T.hcomp₃ χNatR_inv (T.id₃ (T.vcomp₂ c2 c1)))
                (B.assocInv (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))) c3 (T.vcomp₂ c2 c1))))))
        (B.assocHom (F.F₂ (S.assoc₂ k (S.comp₁ h g) f))
          (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))) (T.vcomp₂ c3 (T.vcomp₂ c2 c1))))
  -- Step 2: apply `ωHom k (S.comp₁ h g) f`
  let tail1 :=
    T.vcomp₂ (T.comp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h g)) (T.id₂ (F.F₁ f)))
             (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f)))
  let r2 :=
    T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))))
      (T.vcomp₃
        (B.assocHom (F.χ₂ k (S.comp₁ (S.comp₁ h g) f))
          (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
            (T.assoc₂ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f))) tail1)
        (T.vcomp₃
          (T.hcomp₃ (F.ωHom k (S.comp₁ h g) f) (T.id₃ tail1))
          (T.vcomp₃
            (B.assocInv (F.F₂ (S.assoc₂ k (S.comp₁ h g) f))
              (T.vcomp₂ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)
                (T.comp₂ (F.χ₂ k (S.comp₁ h g)) (T.id₂ (F.F₁ f)))) tail1)
            (T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ k (S.comp₁ h g) f)))
              (B.assocInv (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)
                (T.comp₂ (F.χ₂ k (S.comp₁ h g)) (T.id₂ (F.F₁ f))) tail1)))))
  -- Step 3: slide `F(id_k ⊗ a^S_{h,g,f})` past `χ₂ k ((h⊗g)⊗f)` via `(χNatL k a^S_{h,g,f})⁻¹`,
  -- and slide `(id_Fk ⊗ χ₂ h g) ⊗ id_Ff` past `a^T_{Fk, F(h⊗g), Ff}` via `assoc.natHom`
  let χNatL_inv : T.Hom₃
      (T.vcomp₂ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))) (F.χ₂ k (S.comp₁ (S.comp₁ h g) f)))
      (T.vcomp₂ (F.χ₂ k (S.comp₁ h (S.comp₁ g f)))
        (T.comp₂ (T.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f)))) :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
        (T.comp₃ (F.mapHom.mapIdInv k) (T.id₃ (F.F₂ (S.assoc₂ h g f)))))
      ((F.χ a d e).toFun.natInv
        (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f)))
        (S.id₂ k, S.assoc₂ h g f))
  let natM_fwd : T.Hom₃
      (T.vcomp₂ (T.assoc₂ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f))
        (T.comp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h g)) (T.id₂ (F.F₁ f))))
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f))))
        (T.assoc₂ (F.F₁ k) (T.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))) :=
    (T.assoc (F.mapObj a) (F.mapObj b) (F.mapObj d) (F.mapObj e)).toFun.natHom
      (a := ((F.F₁ k, T.comp₁ (F.F₁ h) (F.F₁ g)), F.F₁ f))
      (b := ((F.F₁ k, F.F₁ (S.comp₁ h g)), F.F₁ f))
      ((T.id₂ (F.F₁ k), F.χ₂ h g), T.id₂ (F.F₁ f))
  let tail2 :=
    T.vcomp₂ (T.assoc₂ (F.F₁ k) (T.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
             (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f)))
  let r3 :=
    T.vcomp₃
      (B.assocHom (F.χ₂ k (S.comp₁ h (S.comp₁ g f)))
        (T.comp₂ (T.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f)))
        (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
          (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f)))) tail2)))
      (T.vcomp₃
        (T.hcomp₃ χNatL_inv
          (T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
            (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f)))) tail2))))
        (T.vcomp₃
          (B.assocInv (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f)))
            (F.χ₂ k (S.comp₁ (S.comp₁ h g) f))
            (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
              (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f)))) tail2)))
          (T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))))
            (T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ (S.comp₁ h g) f)))
              (T.vcomp₃
                (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f)))
                  (T.vcomp₃
                    (B.assocHom (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f))))
                      (T.assoc₂ (F.F₁ k) (T.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
                      (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f))))
                    (T.vcomp₃
                      (T.hcomp₃ natM_fwd
                        (T.id₃ (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f)))))
                      (B.assocInv (T.assoc₂ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f))
                        (T.comp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h g)) (T.id₂ (F.F₁ f)))
                        (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f)))))))
                (B.assocHom (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                  (T.assoc₂ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f)) tail1))))))
  -- Step 4: apply `id_{Fk} ⊗ ωHom h g f`
  let ω2_L : T.Hom₃
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f)))
        (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                  (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f))))))
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
        (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f)))
                  (T.comp₂ (T.id₂ (F.F₁ k)) (T.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))))) :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
        (T.comp2L_split (F.F₁ k) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f))
          (T.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))))
      (T.vcomp₃
        (T.comp2L_split (F.F₁ k) (F.χ₂ h (S.comp₁ g f))
          (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f)) (T.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))))
        (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ (F.F₁ k))) (F.ωHom h g f))
          (T.vcomp₃
            (T.comp2L_merge (F.F₁ k) (F.F₂ (S.assoc₂ h g f))
              (T.vcomp₂ (F.χ₂ (S.comp₁ h g) f) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f)))))
            (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f))))
              (T.comp2L_merge (F.F₁ k) (F.χ₂ (S.comp₁ h g) f)
                (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f))))))))
  let r4 :=
    T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
          (B.assocHom (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f)))
            (T.comp₂ (T.id₂ (F.F₁ k)) (T.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))) tail2))
        (T.vcomp₃
          (B.assocHom (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
            (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f)))
              (T.comp₂ (T.id₂ (F.F₁ k)) (T.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f)))) tail2)
          (T.vcomp₃
            (T.hcomp₃ ω2_L (T.id₃ tail2))
            (T.vcomp₃
              (B.assocInv (T.comp₂ (T.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f)))
                (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                  (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f))))) tail2)
              (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f))))
                (B.assocInv (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                  (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (F.χ₂ h g) (T.id₂ (F.F₁ f)))) tail2))))))
  -- Step 5: apply `T.pentHom (Fk) (Fh) (Fg) (Ff)`
  let r5 :=
    T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
        (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f))))
          (T.pentHom (F.F₁ k) (F.F₁ h) (F.F₁ g) (F.F₁ f))))
  T.vcomp₃ r5 (T.vcomp₃ r4 (T.vcomp₃ r3 (T.vcomp₃ r2 (T.vcomp₃ r1 r0))))

/-- Source 2-cell of the trihomomorphism middle-unit coherence axiom (`(g, f)`). -/
abbrev unitCohSrc {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (F.F₁ g) (T.id₁ (F.mapObj b))) (F.F₁ f))
           (F.F₁ (S.comp₁ g f)) :=
  T.vcomp₂ (F.F₂ (S.muSrc g f))
    (T.vcomp₂ (F.χ₂ (S.comp₁ g (S.id₁ b)) f)
      (T.vcomp₂ (T.comp₂ (F.χ₂ g (S.id₁ b)) (T.id₂ (F.F₁ f)))
                (T.comp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.ι₂ b)) (T.id₂ (F.F₁ f)))))

/-- Target 2-cell of the trihomomorphism middle-unit coherence axiom (`(g, f)`). -/
abbrev unitCohTgt {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₂ (T.comp₁ (T.comp₁ (F.F₁ g) (T.id₁ (F.mapObj b))) (F.F₁ f))
           (F.F₁ (S.comp₁ g f)) :=
  T.vcomp₂ (F.χ₂ g f) (T.comp₂ (T.rightUnitor₂ (F.F₁ g)) (T.id₂ (F.F₁ f)))

/-- **Trihomomorphism Unit Axiom LHS:** pastes `F(μ^S_{g,f})`, `χNatR`, and `δ_g ⊗ id_{F f}`. -/
def unitCohLHS {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₃ (F.unitCohSrc g f) (F.unitCohTgt g f) :=
  let B := T.hom (F.mapObj a) (F.mapObj c)
  let u1 := T.comp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.ι₂ b)) (T.id₂ (F.F₁ f))
  let u2 := T.comp₂ (F.χ₂ g (S.id₁ b)) (T.id₂ (F.F₁ f))
  let u3 := F.χ₂ (S.comp₁ g (S.id₁ b)) f
  let χNatR_inv : T.Hom₃
      (T.vcomp₂ (F.F₂ (S.comp₂ (S.rightUnitor₂ g) (S.id₂ f))) u3)
      (T.vcomp₂ (F.χ₂ g f) (T.comp₂ (F.F₂ (S.rightUnitor₂ g)) (T.id₂ (F.F₁ f)))) :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.χ₂ g f))
        (T.comp₃ (T.id₃ (F.F₂ (S.rightUnitor₂ g))) (F.mapHom.mapIdInv f)))
      ((F.χ a b c).toFun.natInv
        (a := (S.comp₁ g (S.id₁ b), f)) (b := (g, f))
        (S.rightUnitor₂ g, S.id₂ f))
  let p1 := T.hcomp₃ (F.F₃ (S.muHom g f)) (T.id₃ (T.vcomp₂ u3 (T.vcomp₂ u2 u1)))
  let p2 :=
    T.vcomp₃
      (B.assocHom (F.χ₂ g f) (T.comp₂ (F.F₂ (S.rightUnitor₂ g)) (T.id₂ (F.F₁ f))) (T.vcomp₂ u2 u1))
      (T.vcomp₃
        (T.hcomp₃ χNatR_inv (T.id₃ (T.vcomp₂ u2 u1)))
        (B.assocInv (F.F₂ (S.comp₂ (S.rightUnitor₂ g) (S.id₂ f))) u3 (T.vcomp₂ u2 u1)))
  let p3 :=
    T.hcomp₃ (T.id₃ (F.χ₂ g f))
      (T.vcomp₃ (T.comp₃ (F.δHom g) (T.id₃ (T.id₂ (F.F₁ f))))
        (T.vcomp₃
          (T.comp2R_merge (F.F₂ (S.rightUnitor₂ g))
            (T.vcomp₂ (F.χ₂ g (S.id₁ b)) (T.comp₂ (T.id₂ (F.F₁ g)) (F.ι₂ b))) (F.F₁ f))
          (T.hcomp₃ (T.id₃ (T.comp₂ (F.F₂ (S.rightUnitor₂ g)) (T.id₂ (F.F₁ f))))
            (T.comp2R_merge (F.χ₂ g (S.id₁ b)) (T.comp₂ (T.id₂ (F.F₁ g)) (F.ι₂ b)) (F.F₁ f)))))
  T.vcomp₃ p3 (T.vcomp₃ p2 p1)

/-- **Trihomomorphism Unit Axiom RHS:** pastes `ω_{g, I^S, f}`, `id_{F g} ⊗ γ_f`, and `μ^T_{Fg, Ff}`. -/
def unitCohRHS {S T : GPSTricategory} (F : TrihomomorphismPre S T)
    {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    T.Hom₃ (F.unitCohSrc g f) (F.unitCohTgt g f) :=
  let B := T.hom (F.mapObj a) (F.mapObj c)
  let u1 := T.comp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.ι₂ b)) (T.id₂ (F.F₁ f))
  let u2 := T.comp₂ (F.χ₂ g (S.id₁ b)) (T.id₂ (F.F₁ f))
  let u3 := F.χ₂ (S.comp₁ g (S.id₁ b)) f
  let r0 :=
    T.vcomp₃
      (B.assocHom (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f))) (F.F₂ (S.assoc₂ g (S.id₁ b) f))
        (T.vcomp₂ u3 (T.vcomp₂ u2 u1)))
      (T.hcomp₃
        (F.mapHom.mapCompInv (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f)) (S.assoc₂ g (S.id₁ b) f))
        (T.id₃ (T.vcomp₂ u3 (T.vcomp₂ u2 u1))))
  let r1 :=
    T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f))))
      (T.vcomp₃
        (B.assocHom (F.χ₂ g (S.comp₁ (S.id₁ b) f))
          (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
            (T.assoc₂ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f))) u1)
        (T.vcomp₃
          (T.hcomp₃ (F.ωHom g (S.id₁ b) f) (T.id₃ u1))
          (T.vcomp₃
            (B.assocInv (F.F₂ (S.assoc₂ g (S.id₁ b) f)) (T.vcomp₂ u3 u2) u1)
            (T.hcomp₃ (T.id₃ (F.F₂ (S.assoc₂ g (S.id₁ b) f))) (B.assocInv u3 u2 u1)))))
  let χNatL_inv : T.Hom₃
      (T.vcomp₂ (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f))) (F.χ₂ g (S.comp₁ (S.id₁ b) f)))
      (T.vcomp₂ (F.χ₂ g f) (T.comp₂ (T.id₂ (F.F₁ g)) (F.F₂ (S.leftUnitor₂ f)))) :=
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (F.χ₂ g f))
        (T.comp₃ (F.mapHom.mapIdInv g) (T.id₃ (F.F₂ (S.leftUnitor₂ f)))))
      ((F.χ a b c).toFun.natInv
        (a := (g, S.comp₁ (S.id₁ b) f)) (b := (g, f))
        (S.id₂ g, S.leftUnitor₂ f))
  let natM_fwd : T.Hom₃
      (T.vcomp₂ (T.assoc₂ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f)) u1)
      (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f))))
        (T.assoc₂ (F.F₁ g) (T.id₁ (F.mapObj b)) (F.F₁ f))) :=
    (T.assoc (F.mapObj a) (F.mapObj b) (F.mapObj b) (F.mapObj c)).toFun.natHom
      (a := ((F.F₁ g, T.id₁ (F.mapObj b)), F.F₁ f))
      (b := ((F.F₁ g, F.F₁ (S.id₁ b)), F.F₁ f))
      ((T.id₂ (F.F₁ g), F.ι₂ b), T.id₂ (F.F₁ f))
  let r2 :=
    T.vcomp₃
      (B.assocHom (F.χ₂ g f) (T.comp₂ (T.id₂ (F.F₁ g)) (F.F₂ (S.leftUnitor₂ f)))
        (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
          (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f))))
            (T.assoc₂ (F.F₁ g) (T.id₁ (F.mapObj b)) (F.F₁ f)))))
      (T.vcomp₃
        (T.hcomp₃ χNatL_inv
          (T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
            (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f))))
              (T.assoc₂ (F.F₁ g) (T.id₁ (F.mapObj b)) (F.F₁ f))))))
        (T.vcomp₃
          (B.assocInv (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f)))
            (F.χ₂ g (S.comp₁ (S.id₁ b) f))
            (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
              (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f))))
                (T.assoc₂ (F.F₁ g) (T.id₁ (F.mapObj b)) (F.F₁ f)))))
          (T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f))))
            (T.hcomp₃ (T.id₃ (F.χ₂ g (S.comp₁ (S.id₁ b) f)))
              (T.vcomp₃
                (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))) natM_fwd)
                (B.assocHom (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
                  (T.assoc₂ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f)) u1))))))
  let r3 :=
    T.hcomp₃ (T.id₃ (F.χ₂ g f))
      (T.vcomp₃ (T.muHom (F.F₁ g) (F.F₁ f))
        (T.vcomp₃
          (T.hcomp₃
            (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ (F.F₁ g))) (F.γHom f))
              (T.vcomp₃
                (T.comp2L_merge (F.F₁ g) (F.F₂ (S.leftUnitor₂ f))
                  (T.vcomp₂ (F.χ₂ (S.id₁ b) f) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f)))))
                (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ g)) (F.F₂ (S.leftUnitor₂ f))))
                  (T.comp2L_merge (F.F₁ g) (F.χ₂ (S.id₁ b) f)
                    (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f)))))))
            (T.id₃ (T.assoc₂ (F.F₁ g) (T.id₁ (F.mapObj b)) (F.F₁ f))))
          (T.vcomp₃
            (B.assocInv (T.comp₂ (T.id₂ (F.F₁ g)) (F.F₂ (S.leftUnitor₂ f)))
              (T.vcomp₂ (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
                (T.comp₂ (T.id₂ (F.F₁ g)) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f)))))
              (T.assoc₂ (F.F₁ g) (T.id₁ (F.mapObj b)) (F.F₁ f)))
            (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ g)) (F.F₂ (S.leftUnitor₂ f))))
              (B.assocInv (T.comp₂ (T.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
                (T.comp₂ (T.id₂ (F.F₁ g)) (T.comp₂ (F.ι₂ b) (T.id₂ (F.F₁ f))))
                (T.assoc₂ (F.F₁ g) (T.id₁ (F.mapObj b)) (F.F₁ f)))))))
  T.vcomp₃ r3 (T.vcomp₃ r2 (T.vcomp₃ r1 r0))

end TrihomomorphismPre

/-! ## 3. Full Weak Trihomomorphism (Gurski Def. 4.10) -/

/-- A **weak trihomomorphism** `F : S → T` between weak GPS tricategories
(Gordon–Power–Street 1995; Gurski 2013, Def. 4.10). -/
structure Trihomomorphism (S T : GPSTricategory) extends TrihomomorphismPre S T where
  /-- **Trihomomorphism Associativity Coherence** (Gurski Def. 4.10 Axiom 1). -/
  trihom_assoc_coh : ∀ {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b),
    toTrihomomorphismPre.assocCohLHS k h g f = toTrihomomorphismPre.assocCohRHS k h g f
  /-- **Trihomomorphism Middle-Unit Coherence** (Gurski Def. 4.10 Axiom 2). -/
  trihom_unit_coh : ∀ {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b),
    toTrihomomorphismPre.unitCohLHS g f = toTrihomomorphismPre.unitCohRHS g f

/-! ## 4. Constructive Internal Biequivalence & Triequivalence -/

/-- A **constructive internal biequivalence** between two objects `x, y : T.Obj`
in a weak GPS tricategory `T`: 1-cells `f : x → y`, `g : y → x` with internal
2-cell equivalences `I_x ≃ g ⊗ f` and `f ⊗ g ≃ I_y` (zero `Classical.choice`). -/
structure InternalBiequiv (T : GPSTricategory) (x y : T.Obj) where
  toHom : T.Hom₁ x y
  invHom : T.Hom₁ y x
  unitTo : T.Hom₂ (T.id₁ x) (T.comp₁ invHom toHom)
  unitInv : T.Hom₂ (T.comp₁ invHom toHom) (T.id₁ x)
  unit_inv_hom : T.Hom₃ (T.vcomp₂ unitInv unitTo) (T.id₂ (T.id₁ x))
  unit_inv_hom_inv : T.Hom₃ (T.id₂ (T.id₁ x)) (T.vcomp₂ unitInv unitTo)
  unit_inv_hom_left : T.vcomp₃ unit_inv_hom_inv unit_inv_hom = T.id₃ (T.vcomp₂ unitInv unitTo)
  unit_inv_hom_right : T.vcomp₃ unit_inv_hom unit_inv_hom_inv = T.id₃ (T.id₂ (T.id₁ x))
  unit_hom_inv : T.Hom₃ (T.vcomp₂ unitTo unitInv) (T.id₂ (T.comp₁ invHom toHom))
  unit_hom_inv_inv : T.Hom₃ (T.id₂ (T.comp₁ invHom toHom)) (T.vcomp₂ unitTo unitInv)
  unit_hom_inv_left : T.vcomp₃ unit_hom_inv_inv unit_hom_inv = T.id₃ (T.vcomp₂ unitTo unitInv)
  unit_hom_inv_right : T.vcomp₃ unit_hom_inv unit_hom_inv_inv = T.id₃ (T.id₂ (T.comp₁ invHom toHom))
  counitTo : T.Hom₂ (T.comp₁ toHom invHom) (T.id₁ y)
  counitInv : T.Hom₂ (T.id₁ y) (T.comp₁ toHom invHom)
  counit_inv_hom : T.Hom₃ (T.vcomp₂ counitInv counitTo) (T.id₂ (T.comp₁ toHom invHom))
  counit_inv_hom_inv : T.Hom₃ (T.id₂ (T.comp₁ toHom invHom)) (T.vcomp₂ counitInv counitTo)
  counit_inv_hom_left : T.vcomp₃ counit_inv_hom_inv counit_inv_hom = T.id₃ (T.vcomp₂ counitInv counitTo)
  counit_inv_hom_right : T.vcomp₃ counit_inv_hom counit_inv_hom_inv = T.id₃ (T.id₂ (T.comp₁ toHom invHom))
  counit_hom_inv : T.Hom₃ (T.vcomp₂ counitTo counitInv) (T.id₂ (T.id₁ y))
  counit_hom_inv_inv : T.Hom₃ (T.id₂ (T.id₁ y)) (T.vcomp₂ counitTo counitInv)
  counit_hom_inv_left : T.vcomp₃ counit_hom_inv_inv counit_hom_inv = T.id₃ (T.vcomp₂ counitTo counitInv)
  counit_hom_inv_right : T.vcomp₃ counit_hom_inv counit_hom_inv_inv = T.id₃ (T.id₂ (T.id₁ y))

/-- Reflexivity: canonical internal biequivalence `x ≃ x` via `id₁ x` and `leftUnitor`. -/
def InternalBiequiv.refl (T : GPSTricategory) (x : T.Obj) : InternalBiequiv T x x where
  toHom := T.id₁ x
  invHom := T.id₁ x
  unitTo := (T.leftUnitor x x).invFun.app (T.id₁ x)
  unitInv := (T.leftUnitor x x).toFun.app (T.id₁ x)
  unit_inv_hom := (T.leftUnitor x x).counit.hom.app (T.id₁ x)
  unit_inv_hom_inv := (T.leftUnitor x x).counit.inv.app (T.id₁ x)
  unit_inv_hom_left := (T.leftUnitor x x).counit.inv_hom (T.id₁ x)
  unit_inv_hom_right := (T.leftUnitor x x).counit.hom_inv (T.id₁ x)
  unit_hom_inv := (T.leftUnitor x x).unit.inv.app (T.id₁ x)
  unit_hom_inv_inv := (T.leftUnitor x x).unit.hom.app (T.id₁ x)
  unit_hom_inv_left := (T.leftUnitor x x).unit.hom_inv (T.id₁ x)
  unit_hom_inv_right := (T.leftUnitor x x).unit.inv_hom (T.id₁ x)
  counitTo := (T.leftUnitor x x).toFun.app (T.id₁ x)
  counitInv := (T.leftUnitor x x).invFun.app (T.id₁ x)
  counit_inv_hom := (T.leftUnitor x x).unit.inv.app (T.id₁ x)
  counit_inv_hom_inv := (T.leftUnitor x x).unit.hom.app (T.id₁ x)
  counit_inv_hom_left := (T.leftUnitor x x).unit.hom_inv (T.id₁ x)
  counit_inv_hom_right := (T.leftUnitor x x).unit.inv_hom (T.id₁ x)
  counit_hom_inv := (T.leftUnitor x x).counit.hom.app (T.id₁ x)
  counit_hom_inv_inv := (T.leftUnitor x x).counit.inv.app (T.id₁ x)
  counit_hom_inv_left := (T.leftUnitor x x).counit.inv_hom (T.id₁ x)
  counit_hom_inv_right := (T.leftUnitor x x).counit.hom_inv (T.id₁ x)

/-- A **constructive triequivalence** `S ≃ T` between weak GPS tricategories
(Gurski 2013, Def. 4.19): a weak trihomomorphism that is locally a `Biequivalence`
on every hom-bicategory and constructively biessentially surjective on objects. -/
structure Triequivalence (S T : GPSTricategory) where
  toFun : Trihomomorphism S T
  localBiequiv : ∀ (a b : S.Obj),
    Biequivalence (S.hom a b) (T.hom (toFun.mapObj a) (toFun.mapObj b))
  localBiequiv_eq : ∀ (a b : S.Obj), (localBiequiv a b).toFun = toFun.mapHom
  invObj : T.Obj → S.Obj
  biessSurj : ∀ (y : T.Obj), InternalBiequiv T (toFun.mapObj (invObj y)) y

/-! ## 5. Sanity Check: `Trihomomorphism.id T` and `Triequivalence.id T` -/

private def compProdIdEquiv {A B C : Bicategory} (F : Pseudofunctor (A.prod B) C) :
    PseudonaturalAdjointEquiv
      (F.comp ((Pseudofunctor.id A).prod (Pseudofunctor.id B)))
      ((Pseudofunctor.id C).comp F) where
  toFun := {
    app := fun x => C.id₁ (F.mapObj x)
    natHom := fun f => (PseudonaturalTrans.id F).natHom f
    natInv := fun f => (PseudonaturalTrans.id F).natInv f
    nat_inv_hom := fun f => (PseudonaturalTrans.id F).nat_inv_hom f
    nat_hom_inv := fun f => (PseudonaturalTrans.id F).nat_hom_inv f
    nat_naturality := fun α => (PseudonaturalTrans.id F).nat_naturality α
    nat_id := fun x => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
      rw [C.vcomp_id, F.map_id₂, C.id_vcomp]
      exact (PseudonaturalTrans.id F).nat_id x
    nat_comp := fun g f => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
      rw [C.vcomp_id, F.map_id₂, C.id_vcomp]
      exact (PseudonaturalTrans.id F).nat_comp g f
  }
  invFun := {
    app := fun x => C.id₁ (F.mapObj x)
    natHom := fun f => (PseudonaturalTrans.id F).natHom f
    natInv := fun f => (PseudonaturalTrans.id F).natInv f
    nat_inv_hom := fun f => (PseudonaturalTrans.id F).nat_inv_hom f
    nat_hom_inv := fun f => (PseudonaturalTrans.id F).nat_hom_inv f
    nat_naturality := fun α => (PseudonaturalTrans.id F).nat_naturality α
    nat_id := fun x => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
      rw [C.vcomp_id, F.map_id₂, C.id_vcomp]
      exact (PseudonaturalTrans.id F).nat_id x
    nat_comp := fun g f => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
      rw [C.vcomp_id, F.map_id₂, C.id_vcomp]
      exact (PseudonaturalTrans.id F).nat_comp g f
  }
  unit := {
    hom := {
      app := fun x => C.leftUnitorInv (C.id₁ (F.mapObj x))
      naturality := fun f => by
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
        exact (PseudonaturalAdjointEquiv.refl F).unit.hom.naturality f
    }
    inv := {
      app := fun x => C.leftUnitorHom (C.id₁ (F.mapObj x))
      naturality := fun f => by
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
        exact (PseudonaturalAdjointEquiv.refl F).unit.inv.naturality f
    }
    inv_hom := fun x => C.leftUnitor_hom_inv (C.id₁ (F.mapObj x))
    hom_inv := fun x => C.leftUnitor_inv_hom (C.id₁ (F.mapObj x))
  }
  counit := {
    hom := {
      app := fun x => C.leftUnitorHom (C.id₁ (F.mapObj x))
      naturality := fun f => by
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
        exact (PseudonaturalAdjointEquiv.refl F).counit.hom.naturality f
    }
    inv := {
      app := fun x => C.leftUnitorInv (C.id₁ (F.mapObj x))
      naturality := fun f => by
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, Pseudofunctor.comp, Pseudofunctor.id, Pseudofunctor.prod]
        exact (PseudonaturalAdjointEquiv.refl F).counit.inv.naturality f
    }
    inv_hom := fun x => C.leftUnitor_inv_hom (C.id₁ (F.mapObj x))
    hom_inv := fun x => C.leftUnitor_hom_inv (C.id₁ (F.mapObj x))
  }
  triangle_left := fun x => (PseudonaturalAdjointEquiv.refl F).triangle_left x
  triangle_right := fun x => (PseudonaturalAdjointEquiv.refl F).triangle_right x

private def unitToIdCompEquiv {C : Bicategory} (U : Pseudofunctor Bicategory.terminal C) :
    PseudonaturalAdjointEquiv U ((Pseudofunctor.id C).comp U) where
  toFun := {
    app := fun x => C.id₁ (U.mapObj x)
    natHom := fun f => (PseudonaturalTrans.id U).natHom f
    natInv := fun f => (PseudonaturalTrans.id U).natInv f
    nat_inv_hom := fun f => (PseudonaturalTrans.id U).nat_inv_hom f
    nat_hom_inv := fun f => (PseudonaturalTrans.id U).nat_hom_inv f
    nat_naturality := fun α => (PseudonaturalTrans.id U).nat_naturality α
    nat_id := fun x => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
      rw [C.vcomp_id]
      exact (PseudonaturalTrans.id U).nat_id x
    nat_comp := fun g f => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
      rw [C.vcomp_id]
      exact (PseudonaturalTrans.id U).nat_comp g f
  }
  invFun := {
    app := fun x => C.id₁ (U.mapObj x)
    natHom := fun f => (PseudonaturalTrans.id U).natHom f
    natInv := fun f => (PseudonaturalTrans.id U).natInv f
    nat_inv_hom := fun f => (PseudonaturalTrans.id U).nat_inv_hom f
    nat_hom_inv := fun f => (PseudonaturalTrans.id U).nat_hom_inv f
    nat_naturality := fun α => (PseudonaturalTrans.id U).nat_naturality α
    nat_id := fun x => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
      rw [C.vcomp_id]
      exact (PseudonaturalTrans.id U).nat_id x
    nat_comp := fun g f => by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.id]
      rw [C.vcomp_id]
      exact (PseudonaturalTrans.id U).nat_comp g f
  }
  unit := {
    hom := {
      app := fun x => C.leftUnitorInv (C.id₁ (U.mapObj x))
      naturality := fun f => (PseudonaturalAdjointEquiv.refl U).unit.hom.naturality f
    }
    inv := {
      app := fun x => C.leftUnitorHom (C.id₁ (U.mapObj x))
      naturality := fun f => (PseudonaturalAdjointEquiv.refl U).unit.inv.naturality f
    }
    inv_hom := fun x => C.leftUnitor_hom_inv (C.id₁ (U.mapObj x))
    hom_inv := fun x => C.leftUnitor_inv_hom (C.id₁ (U.mapObj x))
  }
  counit := {
    hom := {
      app := fun x => C.leftUnitorHom (C.id₁ (U.mapObj x))
      naturality := fun f => (PseudonaturalAdjointEquiv.refl U).counit.hom.naturality f
    }
    inv := {
      app := fun x => C.leftUnitorInv (C.id₁ (U.mapObj x))
      naturality := fun f => (PseudonaturalAdjointEquiv.refl U).counit.inv.naturality f
    }
    inv_hom := fun x => C.leftUnitor_inv_hom (C.id₁ (U.mapObj x))
    hom_inv := fun x => C.leftUnitor_hom_inv (C.id₁ (U.mapObj x))
  }
  triangle_left := fun x => (PseudonaturalAdjointEquiv.refl U).triangle_left x
  triangle_right := fun x => (PseudonaturalAdjointEquiv.refl U).triangle_right x

/-- Identity trihomomorphism data `Id_T : T → T`. -/
def TrihomomorphismData.id (T : GPSTricategory) : TrihomomorphismData T T where
  mapObj a := a
  mapHom := Pseudofunctor.id (T.hom _ _)
  χ a b c := compProdIdEquiv (T.comp a b c)
  ι a := unitToIdCompEquiv (T.unit a)

/-! ### Helper 3-cell cancellation for `Trihomomorphism.id` -/

private def idTrimR (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ (T.comp₁ g₁ f₁) k) :
    T.Hom₃ (T.vcomp₂ θ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)))) θ :=
  T.vcomp₃ ((T.hom a c).rightUnitorHom θ)
    (T.hcomp₃ (T.id₃ θ)
      (T.vcomp₃ ((T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ g₁ f₁)))
        (T.hcomp₃ (T.id₃ (T.id₂ (T.comp₁ g₁ f₁))) ((T.comp a b c).mapIdInv (g₁, f₁)))))

private def idTrimRInv (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ (T.comp₁ g₁ f₁) k) :
    T.Hom₃ θ (T.vcomp₂ θ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)))) :=
  T.vcomp₃
    (T.hcomp₃ (T.id₃ θ)
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (T.id₂ (T.comp₁ g₁ f₁))) ((T.comp a b c).mapIdHom (g₁, f₁)))
        ((T.hom a c).leftUnitorInv (T.id₂ (T.comp₁ g₁ f₁)))))
    ((T.hom a c).rightUnitorInv θ)

private def idTrimL (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ k (T.comp₁ g₁ f₁)) :
    T.Hom₃ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ)) θ :=
  T.vcomp₃ ((T.hom a c).leftUnitorHom θ)
    (T.vcomp₃ (T.hcomp₃ ((T.comp a b c).mapIdInv (g₁, f₁)) (T.id₃ θ))
      ((T.hom a c).leftUnitorHom (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ)))

private def idTrimLInv (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ k (T.comp₁ g₁ f₁)) :
    T.Hom₃ θ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ)) :=
  T.vcomp₃ ((T.hom a c).leftUnitorInv (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ))
    (T.vcomp₃ (T.hcomp₃ ((T.comp a b c).mapIdHom (g₁, f₁)) (T.id₃ θ))
      ((T.hom a c).leftUnitorInv θ))

private theorem idTrimR_inv_hom (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ (T.comp₁ g₁ f₁) k) :
    T.vcomp₃ (idTrimRInv T θ) (idTrimR T θ) =
      T.id₃ (T.vcomp₂ θ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)))) := by
  dsimp only [idTrimRInv, idTrimR, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorInv θ), (T.hom a c).rightUnitor_inv_hom, (T.hom a c).id_vcomp,
      (T.hom a c).interchange, (T.hom a c).id_vcomp,
      (T.hom a c).vcomp_assoc, ← (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorInv _), (T.hom a c).leftUnitor_inv_hom, (T.hom a c).id_vcomp,
      (T.hom a c).interchange, (T.hom a c).id_vcomp, (T.comp a b c).mapId_hom_inv, (T.hom a c).hcomp_id, (T.hom a c).hcomp_id]

private theorem idTrimR_hom_inv (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ (T.comp₁ g₁ f₁) k) :
    T.vcomp₃ (idTrimR T θ) (idTrimRInv T θ) = T.id₃ θ := by
  dsimp only [idTrimRInv, idTrimR, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ θ) _), (T.hom a c).interchange, (T.hom a c).id_vcomp,
      (T.hom a c).vcomp_assoc, ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) _),
      (T.hom a c).interchange, (T.hom a c).id_vcomp, (T.comp a b c).mapId_inv_hom, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp,
      (T.hom a c).leftUnitor_hom_inv, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp, (T.hom a c).rightUnitor_hom_inv]

private theorem idTrimL_inv_hom (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ k (T.comp₁ g₁ f₁)) :
    T.vcomp₃ (idTrimLInv T θ) (idTrimL T θ) =
      T.id₃ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ)) := by
  dsimp only [idTrimLInv, idTrimL, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorInv θ), (T.hom a c).leftUnitor_inv_hom, (T.hom a c).id_vcomp,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.comp a b c).mapIdHom _) _), (T.hom a c).interchange,
      (T.comp a b c).mapId_hom_inv, (T.hom a c).id_vcomp, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp, (T.hom a c).leftUnitor_inv_hom]

private theorem idTrimL_hom_inv (T : GPSTricategory) {a b c : T.Obj}
    {g₁ : T.Hom₁ b c} {f₁ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ k (T.comp₁ g₁ f₁)) :
    T.vcomp₃ (idTrimL T θ) (idTrimLInv T θ) = T.id₃ θ := by
  dsimp only [idTrimLInv, idTrimL, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorHom ((T.hom a c).comp₁ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ)),
      (T.hom a c).leftUnitor_hom_inv, (T.hom a c).id_vcomp,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.comp a b c).mapIdInv _) _), (T.hom a c).interchange,
      (T.comp a b c).mapId_inv_hom, (T.hom a c).id_vcomp, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp, (T.hom a c).leftUnitor_hom_inv]

/-- Pure bicategory coherence: sliding `x` past `id • id` via two copies of `ρ⁻¹ ∘ λ`. -/
private theorem bicat_slide_id_id (B : Bicategory) {u v : B.Obj} (x : B.Hom u v) :
    B.vcomp (B.rightUnitorHom x)
      (B.vcomp (B.hcomp (B.id₂ x) (B.leftUnitorHom (B.id₁ u)))
        (B.vcomp (B.assocHom x (B.id₁ u) (B.id₁ u))
          (B.vcomp (B.hcomp (B.vcomp (B.rightUnitorInv x) (B.leftUnitorHom x)) (B.id₂ (B.id₁ u)))
            (B.vcomp (B.assocInv (B.id₁ v) x (B.id₁ u))
              (B.vcomp (B.hcomp (B.id₂ (B.id₁ v)) (B.vcomp (B.rightUnitorInv x) (B.leftUnitorHom x)))
                (B.assocHom (B.id₁ v) (B.id₁ v) x)))))) =
    B.vcomp (B.leftUnitorHom x) (B.hcomp (B.leftUnitorHom (B.id₁ v)) (B.id₂ x)) := by
  have hRsplit : B.hcomp (B.vcomp (B.rightUnitorInv x) (B.leftUnitorHom x)) (B.id₂ (B.id₁ u)) =
      B.vcomp (B.hcomp (B.rightUnitorInv x) (B.id₂ (B.id₁ u)))
        (B.hcomp (B.leftUnitorHom x) (B.id₂ (B.id₁ u))) := by
    rw [B.interchange, B.id_vcomp]
  have hLsplit : B.hcomp (B.id₂ (B.id₁ v)) (B.vcomp (B.rightUnitorInv x) (B.leftUnitorHom x)) =
      B.vcomp (B.hcomp (B.id₂ (B.id₁ v)) (B.rightUnitorInv x))
        (B.hcomp (B.id₂ (B.id₁ v)) (B.leftUnitorHom x)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hRsplit, hLsplit]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ x) (B.leftUnitorHom (B.id₁ u))),
      B.triangle x (B.id₁ u),
      ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom x) (B.id₂ (B.id₁ u))),
      B.interchange, B.rightUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom x) (B.id₂ (B.id₁ u))),
      ← B.leftUnitor_comp x (B.id₁ u),
      ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ x (B.id₁ u))),
      ← B.leftUnitor_natural (B.rightUnitorInv x),
      B.vcomp_assoc, ← B.vcomp_assoc (B.rightUnitorHom x),
      B.rightUnitor_hom_inv, B.id_vcomp,
      B.triangle (B.id₁ v) x, B.leftUnitor_id_eq_rightUnitor_id v]

/-- Pure bicategory coherence: sliding `x` past `id • id` on the left via two copies of `λ⁻¹ ∘ ρ`. -/
private theorem bicat_slide_id_id_L (B : Bicategory) {u v : B.Obj} (x : B.Hom u v) :
    B.vcomp (B.leftUnitorHom x)
      (B.vcomp (B.hcomp (B.leftUnitorHom (B.id₁ v)) (B.id₂ x))
        (B.vcomp (B.assocInv (B.id₁ v) (B.id₁ v) x)
          (B.vcomp (B.hcomp (B.id₂ (B.id₁ v)) (B.vcomp (B.leftUnitorInv x) (B.rightUnitorHom x)))
            (B.vcomp (B.assocHom (B.id₁ v) x (B.id₁ u))
              (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv x) (B.rightUnitorHom x)) (B.id₂ (B.id₁ u)))
                (B.assocInv x (B.id₁ u) (B.id₁ u))))))) =
    B.vcomp (B.rightUnitorHom x) (B.hcomp (B.id₂ x) (B.leftUnitorHom (B.id₁ u))) := by
  have h := congrArg (fun z =>
    B.vcomp z (B.vcomp (B.assocInv (B.id₁ v) (B.id₁ v) x)
      (B.vcomp (B.hcomp (B.id₂ (B.id₁ v)) (B.vcomp (B.leftUnitorInv x) (B.rightUnitorHom x)))
        (B.vcomp (B.assocHom (B.id₁ v) x (B.id₁ u))
          (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv x) (B.rightUnitorHom x)) (B.id₂ (B.id₁ u)))
            (B.assocInv x (B.id₁ u) (B.id₁ u))))))) (bicat_slide_id_id B x)
  simp only [B.vcomp_assoc] at h
  rw [← B.vcomp_assoc (B.assocHom (B.id₁ v) (B.id₁ v) x), B.assoc_hom_inv, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ v)) _), B.interchange, B.id_vcomp,
      B.vcomp_assoc, ← B.vcomp_assoc (B.leftUnitorHom x), B.leftUnitor_hom_inv, B.id_vcomp,
      B.rightUnitor_inv_hom, B.hcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.assocInv (B.id₁ v) x (B.id₁ u)), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp _ (B.id₂ (B.id₁ u))), B.interchange, B.id_vcomp,
      B.vcomp_assoc, ← B.vcomp_assoc (B.leftUnitorHom x), B.leftUnitor_hom_inv, B.id_vcomp,
      B.rightUnitor_inv_hom, B.hcomp_id, B.id_vcomp,
      B.assoc_hom_inv, B.vcomp_id] at h
  exact h.symm

/-- Cancellation of `(T.comp a b c).mapIdInv` with `comp2NatR` on identity components. -/
private theorem comp2NatR_id_cancel (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁)))
      (T.comp2NatR (T.id₂ g₁) (T.id₂ g₂) β β α
        (T.vcomp₃ ((T.hom b c).rightUnitorInv β) ((T.hom b c).leftUnitorHom β))) =
    T.vcomp₃
      (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
      (T.hcomp₃ ((T.comp a b c).mapIdInv (g₂, f₂)) (T.id₃ (T.comp₂ β α))) := by
  have hL := (T.comp a b c).map_leftUnitor (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
  have hR := (T.comp a b c).map_rightUnitor (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
  dsimp only [GPSTricategoryData.comp2NatR, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  have hR' : (T.hom a c).vcomp
      ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁)))
      ((T.comp a b c).mapCompInv (a := (g₁, f₁)) (b := (g₁, f₁)) (c := (g₂, f₂))
        (β, α) (T.id₂ g₁, T.id₂ f₁)) =
      (T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α))
        ((T.comp a b c).mapHom2 ((T.hom b c).rightUnitorHom β, (T.hom a b).rightUnitorHom α)) := by
    have h1 := congrArg (fun z => (T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α))
      ((T.hom a c).vcomp z ((T.hom a c).vcomp
        ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁)))
        ((T.comp a b c).mapCompInv (a := (g₁, f₁)) (b := (g₁, f₁)) (c := (g₂, f₂))
          (β, α) (T.id₂ g₁, T.id₂ f₁))))) hR
    simp only [Bicategory.vcomp_assoc] at h1
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorInv _) ((T.hom a c).rightUnitorHom _),
        (T.hom a c).rightUnitor_inv_hom, (T.hom a c).id_vcomp] at h1
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) _),
        (T.hom a c).interchange, (T.hom a c).id_vcomp,
        (T.comp a b c).mapId_hom_inv, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp,
        (T.comp a b c).mapComp_hom_inv, (T.hom a c).vcomp_id] at h1
    exact h1.symm
  have hL' : (T.hom a c).vcomp
      ((T.comp a b c).mapHom2 ((T.hom b c).leftUnitorHom β, (T.hom a b).leftUnitorHom α))
      ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂))
        (T.id₂ g₂, T.id₂ f₂) (β, α)) =
      (T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α))
        ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α))) := by
    have h1 := congrArg (fun z => (T.hom a c).vcomp z
      ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)))) hL
    simp only [Bicategory.vcomp_assoc] at h1
    rw [(T.hom a c).interchange, (T.comp a b c).mapId_hom_inv, (T.hom a c).id_vcomp,
        (T.hom a c).hcomp_id, (T.hom a c).vcomp_id] at h1
    exact h1
  rw [← (T.hom a c).vcomp_assoc, hR', (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.comp a b c).mapHom2 _), ← (T.comp a b c).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [← (T.hom b c).vcomp_assoc, (T.hom b c).rightUnitor_hom_inv, (T.hom b c).id_vcomp,
      ← (T.hom a b).vcomp_assoc, (T.hom a b).rightUnitor_hom_inv, (T.hom a b).id_vcomp,
      hL', (T.hom a c).vcomp_assoc]

/-- Cancellation of `(T.comp a b c).mapIdInv` with `comp2NatL` on identity components. -/
private theorem comp2NatL_id_cancel (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁)))
      (T.comp2NatL (T.id₂ f₁) (T.id₂ f₂) β α α
        (T.vcomp₃ ((T.hom a b).rightUnitorInv α) ((T.hom a b).leftUnitorHom α))) =
    T.vcomp₃
      (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
      (T.hcomp₃ ((T.comp a b c).mapIdInv (g₂, f₂)) (T.id₃ (T.comp₂ β α))) := by
  have hL := (T.comp a b c).map_leftUnitor (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
  have hR := (T.comp a b c).map_rightUnitor (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)
  dsimp only [GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  have hR' : (T.hom a c).vcomp
      ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁)))
      ((T.comp a b c).mapCompInv (a := (g₁, f₁)) (b := (g₁, f₁)) (c := (g₂, f₂))
        (β, α) (T.id₂ g₁, T.id₂ f₁)) =
      (T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α))
        ((T.comp a b c).mapHom2 ((T.hom b c).rightUnitorHom β, (T.hom a b).rightUnitorHom α)) := by
    have h1 := congrArg (fun z => (T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α))
      ((T.hom a c).vcomp z ((T.hom a c).vcomp
        ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁)))
        ((T.comp a b c).mapCompInv (a := (g₁, f₁)) (b := (g₁, f₁)) (c := (g₂, f₂))
          (β, α) (T.id₂ g₁, T.id₂ f₁))))) hR
    simp only [Bicategory.vcomp_assoc] at h1
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorInv _) ((T.hom a c).rightUnitorHom _),
        (T.hom a c).rightUnitor_inv_hom, (T.hom a c).id_vcomp] at h1
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) _),
        (T.hom a c).interchange, (T.hom a c).id_vcomp,
        (T.comp a b c).mapId_hom_inv, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp,
        (T.comp a b c).mapComp_hom_inv, (T.hom a c).vcomp_id] at h1
    exact h1.symm
  have hL' : (T.hom a c).vcomp
      ((T.comp a b c).mapHom2 ((T.hom b c).leftUnitorHom β, (T.hom a b).leftUnitorHom α))
      ((T.comp a b c).mapCompHom (a := (g₁, f₁)) (b := (g₂, f₂)) (c := (g₂, f₂))
        (T.id₂ g₂, T.id₂ f₂) (β, α)) =
      (T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α))
        ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α))) := by
    have h1 := congrArg (fun z => (T.hom a c).vcomp z
      ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)))) hL
    simp only [Bicategory.vcomp_assoc] at h1
    rw [(T.hom a c).interchange, (T.comp a b c).mapId_hom_inv, (T.hom a c).id_vcomp,
        (T.hom a c).hcomp_id, (T.hom a c).vcomp_id] at h1
    exact h1
  rw [← (T.hom a c).vcomp_assoc, hR', (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.comp a b c).mapHom2 _), ← (T.comp a b c).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [← (T.hom a b).vcomp_assoc, (T.hom a b).rightUnitor_hom_inv, (T.hom a b).id_vcomp,
      ← (T.hom b c).vcomp_assoc, (T.hom b c).rightUnitor_hom_inv, (T.hom b c).id_vcomp,
      hL', (T.hom a c).vcomp_assoc]

/-- For `TrihomomorphismData.id T`, `ιNat b` collapses to `ρ⁻¹ ∘ λ` on `id₂ (id₁ b)`. -/
private theorem id_ιNat_eq (T : GPSTricategory) (b : T.Obj) :
    (TrihomomorphismData.id T).ιNat b =
      T.vcomp₃ ((T.hom b b).rightUnitorInv (T.id₂ (T.id₁ b)))
               ((T.hom b b).leftUnitorHom (T.id₂ (T.id₁ b))) := by
  dsimp only [TrihomomorphismData.ιNat, TrihomomorphismData.ι₂, TrihomomorphismData.F₃,
    TrihomomorphismData.id, unitToIdCompEquiv, PseudonaturalTrans.id, Pseudofunctor.id,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom b b).vcomp_assoc ((T.hom b b).hcomp ((T.unit b).mapIdInv ()) _),
      (T.hom b b).rightUnitorInv_natural ((T.unit b).mapIdInv ()),
      (T.hom b b).vcomp_assoc,
      ← (T.hom b b).vcomp_assoc ((T.unit b).mapIdInv ()),
      (T.hom b b).vcomp_assoc ((T.unit b).mapIdInv ()),
      ← (T.hom b b).leftUnitor_natural ((T.unit b).mapIdHom ()),
      ← (T.hom b b).vcomp_assoc ((T.unit b).mapIdInv ()),
      (T.unit b).mapId_inv_hom, (T.hom b b).id_vcomp]

/-- Naturality of `idTrimR` along any 3-cell `hnat : θ₂ •₂ (β ⊗ α) ⇛ γ •₂ θ₁`
and any middle 3-cell `mid` satisfying the `comp2NatR`/`comp2NatL` cancellation identity. -/
private theorem idTrimR_nat_core (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b} {k₁ k₂ : T.Hom₁ a c}
    (θ₁ : T.Hom₂ (T.comp₁ g₁ f₁) k₁) (θ₂ : T.Hom₂ (T.comp₁ g₂ f₂) k₂)
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (γ : T.Hom₂ k₁ k₂)
    (hnat : T.Hom₃ (T.vcomp₂ θ₂ (T.comp₂ β α)) (T.vcomp₂ γ θ₁))
    (mid : T.Hom₃ (T.vcomp₂ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) (T.comp₂ β α))
                  (T.vcomp₂ (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))
    (hmid : T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁))) mid =
            T.vcomp₃ (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
                     (T.hcomp₃ ((T.comp a b c).mapIdInv (g₂, f₂)) (T.id₃ (T.comp₂ β α)))) :
    let s1 := T.vcomp₃
      (T.hcomp₃ (T.id₃ θ₂)
        (T.vcomp₃
          (T.hcomp₃ (T.id₃ (T.id₂ (T.comp₁ g₂ f₂))) mid)
          ((T.hom a c).assocHom (T.id₂ (T.comp₁ g₂ f₂)) (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) (T.comp₂ β α))))
      ((T.hom a c).assocHom θ₂ (T.vcomp₂ (T.id₂ (T.comp₁ g₂ f₂)) (T.comp₂ (T.id₂ g₂) (T.id₂ f₂))) (T.comp₂ β α))
    let s2 := T.vcomp₃
      ((T.hom a c).assocInv θ₂ (T.comp₂ β α) (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ θ₂)
          (T.vcomp₃
            ((T.hom a c).assocHom (T.comp₂ β α) (T.id₂ (T.comp₁ g₁ f₁)) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)))
            (T.vcomp₃
              (T.hcomp₃ (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
                (T.id₃ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))
              ((T.hom a c).assocInv (T.id₂ (T.comp₁ g₂ f₂)) (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))))
        s1)
    let srcNat := T.vcomp₃
      ((T.hom a c).assocHom γ θ₁ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))
      (T.vcomp₃
        (T.hcomp₃ hnat (T.id₃ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ f₁)) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)))))
        s2)
    T.vcomp₃ (T.hcomp₃ (T.id₃ γ) (idTrimR T θ₁)) srcNat =
      T.vcomp₃ hnat (T.hcomp₃ (idTrimR T θ₂) (T.id₃ (T.comp₂ β α))) := by
  intro s1 s2 srcNat
  dsimp only [srcNat, s2, s1, idTrimR, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃] at hmid ⊢
  have hswap : ∀ {u₁ v₁ w₁ : (T.hom a c).Obj}
      {p₁ p₂ : (T.hom a c).Hom v₁ w₁} {q₁ q₂ : (T.hom a c).Hom u₁ v₁}
      (η : (T.hom a c).Hom2 p₁ p₂) (ξ : (T.hom a c).Hom2 q₁ q₂),
      (T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ p₂) ξ) ((T.hom a c).hcomp η ((T.hom a c).id₂ q₁)) =
      (T.hom a c).vcomp ((T.hom a c).hcomp η ((T.hom a c).id₂ q₂)) ((T.hom a c).hcomp ((T.hom a c).id₂ p₁) ξ) := by
    intro _ _ _ _ _ _ _ η ξ
    rw [(T.hom a c).interchange, (T.hom a c).id_vcomp, (T.hom a c).vcomp_id,
        (T.hom a c).interchange, (T.hom a c).vcomp_id, (T.hom a c).id_vcomp]
  have h1 : (T.hom a c).hcomp ((T.hom a c).id₂ γ)
      ((T.hom a c).vcomp ((T.hom a c).rightUnitorHom θ₁)
        ((T.hom a c).hcomp ((T.hom a c).id₂ θ₁) ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _))
          ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₁, f₁)))))) =
      (T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ γ) ((T.hom a c).rightUnitorHom θ₁))
        ((T.hom a c).hcomp ((T.hom a c).id₂ γ) ((T.hom a c).hcomp ((T.hom a c).id₂ θ₁)
          ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _))
            ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₁, f₁)))))) := by
    rw [(T.hom a c).interchange, (T.hom a c).id_vcomp]
  rw [h1, (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ γ) ((T.hom a c).hcomp ((T.hom a c).id₂ θ₁) _)),
      (T.hom a c).assoc_natural ((T.hom a c).id₂ γ) ((T.hom a c).id₂ θ₁) _,
      (T.hom a c).hcomp_id γ θ₁, (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).comp₁ γ θ₁)) _),
      hswap hnat ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _)) _)]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ γ) ((T.hom a c).rightUnitorHom θ₁)),
      (T.hom a c).rightUnitor_comp γ θ₁]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorHom ((T.hom a c).comp₁ γ θ₁)),
      ← (T.hom a c).rightUnitor_natural hnat]
  simp only [Bicategory.vcomp_assoc]
  congr 1
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).comp₁ θ₂ (T.comp₂ β α))) _),
      ← (T.hom a c).hcomp_id θ₂ (T.comp₂ β α),
      (T.hom a c).assocInv_natural ((T.hom a c).id₂ θ₂) ((T.hom a c).id₂ (T.comp₂ β α)) _,
      (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorHom ((T.hom a c).comp₁ θ₂ (T.comp₂ β α))),
      ← (T.hom a c).rightUnitor_comp θ₂ (T.comp₂ β α),
      (T.hom a c).vcomp_assoc, (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).assocHom θ₂ (T.comp₂ β α) _),
      (T.hom a c).assoc_hom_inv, (T.hom a c).id_vcomp]
  have hinner :
      (T.hom a c).vcomp ((T.hom a c).rightUnitorHom (T.comp₂ β α))
        ((T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α))
            ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _))
              ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₁, f₁)))))
          ((T.hom a c).vcomp ((T.hom a c).assocHom (T.comp₂ β α) ((T.hom a c).id₁ _) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)))
            ((T.hom a c).vcomp ((T.hom a c).hcomp
                ((T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
                ((T.hom a c).id₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))
              ((T.hom a c).vcomp ((T.hom a c).assocInv ((T.hom a c).id₁ _) (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)))
                ((T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) mid)
                  ((T.hom a c).assocHom ((T.hom a c).id₁ _) (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) (T.comp₂ β α))))))) =
      (T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α))
        ((T.hom a c).hcomp ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _))
          ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₂, f₂))))
          ((T.hom a c).id₂ (T.comp₂ β α))) := by
    have hs1 : (T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α))
        ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _))
          ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₁, f₁)))) =
        (T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _)))
          ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α))
            ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₁, f₁)))) := by
      rw [(T.hom a c).interchange, (T.hom a c).id_vcomp]
    rw [hs1]
    simp only [Bicategory.vcomp_assoc]
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) _)),
        (T.hom a c).assoc_natural ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₁, f₁)),
        (T.hom a c).hcomp_id]
    simp only [Bicategory.vcomp_assoc]
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).comp₁ (T.comp₂ β α) ((T.hom a c).id₁ _))) _),
        hswap ((T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
          ((T.comp a b c).mapIdInv (g₁, f₁))]
    simp only [Bicategory.vcomp_assoc]
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).comp₁ ((T.hom a c).id₁ _) (T.comp₂ β α))) _),
        ← (T.hom a c).hcomp_id ((T.hom a c).id₁ _) (T.comp₂ β α),
        (T.hom a c).assocInv_natural ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁))]
    simp only [Bicategory.vcomp_assoc]
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) _)),
        (T.hom a c).interchange, (T.hom a c).id_vcomp, hmid]
    have hs2 : (T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _))
        ((T.hom a c).vcomp ((T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
          ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)))) =
        (T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _))
            ((T.hom a c).vcomp ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α))))
          ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _))
            ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)))) := by
      rw [(T.hom a c).interchange, (T.hom a c).id_vcomp]
    rw [hs2]
    simp only [Bicategory.vcomp_assoc]
    rw [(T.hom a c).assoc_natural ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α))]
    have hslide := congrArg (fun z => (T.hom a c).vcomp z
      ((T.hom a c).hcomp ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ (T.comp₁ g₂ f₂)))
        ((T.comp a b c).mapIdInv (g₂, f₂))) ((T.hom a c).id₂ (T.comp₂ β α))))
      (bicat_slide_id_id (T.hom a c) (T.comp₂ β α))
    simp only [Bicategory.vcomp_assoc] at hslide ⊢
    rw [hslide, (T.hom a c).interchange, (T.hom a c).id_vcomp]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ θ₂) _),
      (T.hom a c).interchange, (T.hom a c).id_vcomp,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ θ₂) _),
      (T.hom a c).interchange, (T.hom a c).id_vcomp,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ θ₂) _),
      (T.hom a c).interchange, (T.hom a c).id_vcomp]
  simp only [Bicategory.vcomp_assoc]
  rw [hinner]
  have hsplit3 : (T.hom a c).hcomp ((T.hom a c).id₂ θ₂)
      ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α))
        ((T.hom a c).hcomp ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _))
          ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₂, f₂)))) ((T.hom a c).id₂ (T.comp₂ β α)))) =
      (T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ θ₂) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
        ((T.hom a c).hcomp ((T.hom a c).id₂ θ₂) ((T.hom a c).hcomp ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _))
          ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ _)) ((T.comp a b c).mapIdInv (g₂, f₂)))) ((T.hom a c).id₂ (T.comp₂ β α)))) := by
    rw [(T.hom a c).interchange, (T.hom a c).id_vcomp]
  rw [hsplit3, (T.hom a c).vcomp_assoc,
      (T.hom a c).assoc_natural ((T.hom a c).id₂ θ₂) ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).id₁ _)) _) ((T.hom a c).id₂ (T.comp₂ β α)),
      ← (T.hom a c).vcomp_assoc, (T.hom a c).triangle θ₂ (T.comp₂ β α),
      (T.hom a c).interchange, (T.hom a c).id_vcomp]

/-- Naturality of `idTrimL` along any 3-cell `hnat : θ₂ •₂ α_in ⇛ (β ⊗ α) •₂ θ₁`
and any middle 3-cell `mid` satisfying the `comp2NatL` cancellation identity. -/
private theorem idTrimL_nat_core (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b} {k₁ k₂ : T.Hom₁ a c}
    (θ₁ : T.Hom₂ k₁ (T.comp₁ g₁ f₁)) (θ₂ : T.Hom₂ k₂ (T.comp₁ g₂ f₂))
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (α_in : T.Hom₂ k₁ k₂)
    (hnat : T.Hom₃ (T.vcomp₂ θ₂ α_in) (T.vcomp₂ (T.comp₂ β α) θ₁))
    (mid : T.Hom₃ (T.vcomp₂ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) (T.comp₂ β α))
                  (T.vcomp₂ (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))
    (hmid : T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁))) mid =
            T.vcomp₃ (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
                     (T.hcomp₃ ((T.comp a b c).mapIdInv (g₂, f₂)) (T.id₃ (T.comp₂ β α)))) :
    let s1 := T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.id₂ (T.comp₁ g₂ f₂)))
        (T.vcomp₃
          (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂))) hnat)
          ((T.hom a c).assocHom (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) θ₂ α_in)))
      ((T.hom a c).assocHom (T.id₂ (T.comp₁ g₂ f₂)) (T.vcomp₂ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) θ₂) α_in)
    let s2 := T.vcomp₃
      ((T.hom a c).assocInv (T.id₂ (T.comp₁ g₂ f₂)) (T.comp₂ β α) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (T.id₂ (T.comp₁ g₂ f₂)))
          (T.vcomp₃
            ((T.hom a c).assocHom (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁)
            (T.vcomp₃
              (T.hcomp₃ mid (T.id₃ θ₁))
              ((T.hom a c).assocInv (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) (T.comp₂ β α) θ₁))))
        s1)
    let tgtNat := T.vcomp₃
      ((T.hom a c).assocHom (T.comp₂ β α) (T.id₂ (T.comp₁ g₁ f₁)) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁))
      (T.vcomp₃
        (T.hcomp₃ (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
          (T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁)))
        s2)
    T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) (idTrimL T θ₁)) tgtNat =
      T.vcomp₃ hnat (T.hcomp₃ (idTrimL T θ₂) (T.id₃ α_in)) := by
  intro s1 s2 tgtNat
  dsimp only [tgtNat, s2, s1, idTrimL, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃] at hmid ⊢
  have h1 : (T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α))
      ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom θ₁)
        ((T.hom a c).vcomp ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₁, f₁)) ((T.hom a c).id₂ θ₁))
          ((T.hom a c).leftUnitorHom ((T.hom a c).comp₁ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁)))) =
      (T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).leftUnitorHom θ₁))
        ((T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α))
            ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₁, f₁)) ((T.hom a c).id₂ θ₁)))
          ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α))
            ((T.hom a c).leftUnitorHom ((T.hom a c).comp₁ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁)))) := by
    rw [(T.hom a c).interchange, (T.hom a c).id_vcomp, (T.hom a c).interchange, (T.hom a c).id_vcomp]
  rw [h1]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).leftUnitorHom ((T.hom a c).comp₁ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁))),
      (T.hom a c).triangle (T.comp₂ β α) ((T.hom a c).comp₁ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁),
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).rightUnitorHom (T.comp₂ β α)) _),
      (T.hom a c).interchange, (T.hom a c).id_vcomp,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorHom (T.comp₂ β α)),
      (T.hom a c).rightUnitor_hom_inv, (T.hom a c).id_vcomp,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α)) _),
      ← (T.hom a c).leftUnitor_comp (T.comp₂ β α) ((T.hom a c).comp₁ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁)]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorHom _),
      ← (T.hom a c).leftUnitor_natural,
      (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorHom _),
      ← (T.hom a c).leftUnitor_natural,
      (T.hom a c).vcomp_assoc,
      (T.hom a c).leftUnitor_comp ((T.hom a c).comp₁ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) θ₂) α_in]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₁, f₁)) _)),
      (T.hom a c).assoc_natural ((T.hom a c).id₂ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁)) ((T.hom a c).id₂ θ₁),
      (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).leftUnitorHom θ₁)),
      (T.hom a c).triangle (T.comp₂ β α) θ₁]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) _) _),
      (T.hom a c).interchange, (T.hom a c).id_vcomp, hmid,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).rightUnitorHom (T.comp₂ β α)) _),
      (T.hom a c).interchange, (T.hom a c).id_vcomp,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorHom (T.comp₂ β α)),
      ← (T.hom a c).vcomp_assoc ((T.hom a c).rightUnitorHom (T.comp₂ β α)),
      (T.hom a c).rightUnitor_hom_inv, (T.hom a c).id_vcomp]
  have hsplit : (T.hom a c).hcomp
      ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α))
        ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α))))
      ((T.hom a c).id₂ θ₁) =
      (T.hom a c).vcomp ((T.hom a c).hcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α)) ((T.hom a c).id₂ θ₁))
        ((T.hom a c).hcomp ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)))
          ((T.hom a c).id₂ θ₁)) := by
    rw [(T.hom a c).interchange, (T.hom a c).id_vcomp]
  rw [hsplit]
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) _) _),
      (T.hom a c).assocInv_natural ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ (T.comp₂ β α)) ((T.hom a c).id₂ θ₁),
      (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).leftUnitorHom (T.comp₂ β α)) _),
      ← (T.hom a c).leftUnitor_comp (T.comp₂ β α) θ₁]
  have hswapM : (T.hom a c).vcomp
      ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ ((T.hom a c).comp₁ (T.comp₂ β α) θ₁)))
      ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂))) hnat) =
      (T.hom a c).vcomp
        ((T.hom a c).hcomp ((T.hom a c).id₂ ((T.hom a c).id₁ (T.comp₁ g₂ f₂))) hnat)
        ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ ((T.hom a c).comp₁ θ₂ α_in))) := by
    rw [(T.hom a c).interchange, (T.hom a c).vcomp_id, (T.hom a c).id_vcomp,
        (T.hom a c).interchange, (T.hom a c).id_vcomp, (T.hom a c).vcomp_id]
  rw [(T.hom a c).hcomp_id (T.comp₂ β α) θ₁,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ _)),
      hswapM, (T.hom a c).vcomp_assoc,
      ← (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorHom _),
      ← (T.hom a c).leftUnitor_natural hnat,
      (T.hom a c).vcomp_assoc]
  congr 1
  rw [(T.hom a c).assoc_inv_hom, (T.hom a c).vcomp_id]
  have h2 : (T.hom a c).vcomp ((T.hom a c).leftUnitorHom ((T.hom a c).comp₁ θ₂ α_in))
      ((T.hom a c).vcomp ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ ((T.hom a c).comp₁ θ₂ α_in)))
        ((T.hom a c).assocHom (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) θ₂ α_in)) =
      (T.hom a c).hcomp
        ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom θ₂)
          ((T.hom a c).hcomp ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ θ₂)))
        ((T.hom a c).id₂ α_in) := by
    rw [← (T.hom a c).hcomp_id θ₂ α_in,
        (T.hom a c).assoc_natural ((T.comp a b c).mapIdInv (g₂, f₂)) ((T.hom a c).id₂ θ₂) ((T.hom a c).id₂ α_in),
        ← (T.hom a c).vcomp_assoc,
        (T.hom a c).leftUnitor_comp_assoc θ₂ α_in,
        (T.hom a c).interchange, (T.hom a c).id_vcomp]
  rw [← (T.hom a c).vcomp_assoc, ← (T.hom a c).vcomp_assoc,
      (T.hom a c).vcomp_assoc ((T.hom a c).leftUnitorHom _), h2,
      (T.hom a c).interchange, (T.hom a c).id_vcomp, (T.hom a c).vcomp_assoc]

/-- Conjugate `idTrimL_nat_core` to get naturality for `idTrimLInv`. -/
private theorem idTrimLInv_nat_core (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b} {k₁ k₂ : T.Hom₁ a c}
    (θ₁ : T.Hom₂ k₁ (T.comp₁ g₁ f₁)) (θ₂ : T.Hom₂ k₂ (T.comp₁ g₂ f₂))
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (α_in : T.Hom₂ k₁ k₂)
    (hnat : T.Hom₃ (T.vcomp₂ θ₂ α_in) (T.vcomp₂ (T.comp₂ β α) θ₁))
    (mid : T.Hom₃ (T.vcomp₂ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) (T.comp₂ β α))
                  (T.vcomp₂ (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁))))
    (hmid : T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) ((T.comp a b c).mapIdInv (g₁, f₁))) mid =
            T.vcomp₃ (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
                     (T.hcomp₃ ((T.comp a b c).mapIdInv (g₂, f₂)) (T.id₃ (T.comp₂ β α)))) :
    let s1 := T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.id₂ (T.comp₁ g₂ f₂)))
        (T.vcomp₃
          (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂))) hnat)
          ((T.hom a c).assocHom (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) θ₂ α_in)))
      ((T.hom a c).assocHom (T.id₂ (T.comp₁ g₂ f₂)) (T.vcomp₂ (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) θ₂) α_in)
    let s2 := T.vcomp₃
      ((T.hom a c).assocInv (T.id₂ (T.comp₁ g₂ f₂)) (T.comp₂ β α) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁))
      (T.vcomp₃
        (T.hcomp₃ (T.id₃ (T.id₂ (T.comp₁ g₂ f₂)))
          (T.vcomp₃
            ((T.hom a c).assocHom (T.comp₂ β α) (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁)
            (T.vcomp₃
              (T.hcomp₃ mid (T.id₃ θ₁))
              ((T.hom a c).assocInv (T.comp₂ (T.id₂ g₂) (T.id₂ f₂)) (T.comp₂ β α) θ₁))))
        s1)
    let tgtNat := T.vcomp₃
      ((T.hom a c).assocHom (T.comp₂ β α) (T.id₂ (T.comp₁ g₁ f₁)) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁))
      (T.vcomp₃
        (T.hcomp₃ (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α)))
          (T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ f₁)) θ₁)))
        s2)
    T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) (idTrimLInv T θ₁)) hnat =
      T.vcomp₃ tgtNat (T.hcomp₃ (idTrimLInv T θ₂) (T.id₃ α_in)) := by
  intro s1 s2 tgtNat
  have h := idTrimL_nat_core T θ₁ θ₂ β α α_in hnat mid hmid
  have h' := congrArg (fun z =>
    T.vcomp₃ (T.hcomp₃ (T.id₃ (T.comp₂ β α)) (idTrimLInv T θ₁))
      (T.vcomp₃ z (T.hcomp₃ (idTrimLInv T θ₂) (T.id₃ α_in)))) h
  have hinv := idTrimL_inv_hom T θ₁
  have hhom := idTrimL_hom_inv T θ₂
  dsimp only [tgtNat, s2, s1, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃] at h' hinv hhom ⊢
  simp only [Bicategory.vcomp_assoc] at h' ⊢
  rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp ((T.hom a c).id₂ (T.comp₂ β α)) (idTrimLInv T θ₁)),
      (T.hom a c).interchange, (T.hom a c).id_vcomp, hinv,
      (T.hom a c).hcomp_id, (T.hom a c).id_vcomp] at h'
  rw [(T.hom a c).interchange, (T.hom a c).id_vcomp, hhom,
      (T.hom a c).hcomp_id, (T.hom a c).vcomp_id] at h'
  exact h'.symm

/-- Pre-trihomomorphism structure for the identity `Id_T : T → T`. -/
def TrihomomorphismPre.id (T : GPSTricategory) : TrihomomorphismPre T T where
  toTrihomomorphismData := TrihomomorphismData.id T
  ωHom h g f := T.vcomp₃ (idTrimLInv T (T.assoc₂ h g f)) (idTrimR T (T.assoc₂ h g f))
  ωInv h g f := T.vcomp₃ (idTrimRInv T (T.assoc₂ h g f)) (idTrimL T (T.assoc₂ h g f))
  ω_inv_hom h g f := by
    have h1 := idTrimL_hom_inv T (T.assoc₂ h g f)
    have h2 := idTrimR_inv_hom T (T.assoc₂ h g f)
    dsimp only [TrihomomorphismData.ωSrc, TrihomomorphismData.χ₂, TrihomomorphismData.F₁,
      TrihomomorphismData.F₂, TrihomomorphismData.id, compProdIdEquiv, Pseudofunctor.id,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃] at h1 h2 ⊢
    rw [(T.hom _ _).vcomp_assoc, ← (T.hom _ _).vcomp_assoc (idTrimL T _),
        h1, (T.hom _ _).id_vcomp, h2]
  ω_hom_inv h g f := by
    have h1 := idTrimR_hom_inv T (T.assoc₂ h g f)
    have h2 := idTrimL_inv_hom T (T.assoc₂ h g f)
    dsimp only [TrihomomorphismData.ωTgt, TrihomomorphismData.χ₂, TrihomomorphismData.F₁,
      TrihomomorphismData.F₂, TrihomomorphismData.id, compProdIdEquiv, Pseudofunctor.id,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃] at h1 h2 ⊢
    rw [(T.hom _ _).vcomp_assoc, ← (T.hom _ _).vcomp_assoc (idTrimR T _),
        h1, (T.hom _ _).id_vcomp, h2]
  ω_nat := by
    intro a b c d h₁ h₂ g₁ g₂ f₁ f₂ γ β α
    dsimp only [TrihomomorphismData.ωSrcNat, TrihomomorphismData.ωTgtNat,
      TrihomomorphismData.assocSFNat, TrihomomorphismData.χNat, TrihomomorphismData.χ₂,
      TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
      TrihomomorphismData.id, compProdIdEquiv, PseudonaturalTrans.id, Pseudofunctor.id,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
    rw [(T.hom a d).id_vcomp, (T.hom a d).vcomp_id]
    have hspL : (T.hom a d).hcomp ((T.hom a d).id₂ (T.comp₂ γ (T.comp₂ β α)))
        ((T.hom a d).vcomp (idTrimLInv T (T.assoc₂ h₁ g₁ f₁)) (idTrimR T (T.assoc₂ h₁ g₁ f₁))) =
        (T.hom a d).vcomp ((T.hom a d).hcomp ((T.hom a d).id₂ (T.comp₂ γ (T.comp₂ β α))) (idTrimLInv T (T.assoc₂ h₁ g₁ f₁)))
          ((T.hom a d).hcomp ((T.hom a d).id₂ (T.comp₂ γ (T.comp₂ β α))) (idTrimR T (T.assoc₂ h₁ g₁ f₁))) := by
      rw [(T.hom a d).interchange, (T.hom a d).id_vcomp]
    have hspR : (T.hom a d).hcomp
        ((T.hom a d).vcomp (idTrimLInv T (T.assoc₂ h₂ g₂ f₂)) (idTrimR T (T.assoc₂ h₂ g₂ f₂)))
        ((T.hom a d).id₂ (T.comp₂ (T.comp₂ γ β) α)) =
        (T.hom a d).vcomp ((T.hom a d).hcomp (idTrimLInv T (T.assoc₂ h₂ g₂ f₂)) ((T.hom a d).id₂ (T.comp₂ (T.comp₂ γ β) α)))
          ((T.hom a d).hcomp (idTrimR T (T.assoc₂ h₂ g₂ f₂)) ((T.hom a d).id₂ (T.comp₂ (T.comp₂ γ β) α))) := by
      rw [(T.hom a d).interchange, (T.hom a d).id_vcomp]
    rw [hspL, hspR, (T.hom a d).vcomp_assoc]
    have hR := idTrimR_nat_core T (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
      (T.comp₂ γ β) α (T.comp₂ γ (T.comp₂ β α))
      ((T.assoc a b c d).toFun.natHom (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α))
      (T.comp2NatR (T.id₂ (T.comp₁ h₁ g₁)) (T.id₂ (T.comp₁ h₂ g₂)) (T.comp₂ γ β) (T.comp₂ γ β) α
        (T.vcomp₃ ((T.hom b d).rightUnitorInv (T.comp₂ γ β)) ((T.hom b d).leftUnitorHom (T.comp₂ γ β))))
      (comp2NatR_id_cancel T (T.comp₂ γ β) α)
    have hL := idTrimLInv_nat_core T (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
      γ (T.comp₂ β α) (T.comp₂ (T.comp₂ γ β) α)
      ((T.assoc a b c d).toFun.natHom (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α))
      (T.comp2NatL (T.id₂ (T.comp₁ g₁ f₁)) (T.id₂ (T.comp₁ g₂ f₂)) γ (T.comp₂ β α) (T.comp₂ β α)
        (T.vcomp₃ ((T.hom a c).rightUnitorInv (T.comp₂ β α)) ((T.hom a c).leftUnitorHom (T.comp₂ β α))))
      (comp2NatL_id_cancel T γ (T.comp₂ β α))
    dsimp only [GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃] at hR hL
    rw [hR, ← (T.hom a d).vcomp_assoc, hL, (T.hom a d).vcomp_assoc]
  γHom f := idTrimR T (T.leftUnitor₂ f)
  γInv f := idTrimRInv T (T.leftUnitor₂ f)
  γ_inv_hom f := idTrimR_inv_hom T (T.leftUnitor₂ f)
  γ_hom_inv f := idTrimR_hom_inv T (T.leftUnitor₂ f)
  γ_nat α := by
    dsimp only [TrihomomorphismData.γSrcNat, TrihomomorphismData.γTgtNat]
    rw [id_ιNat_eq]
    dsimp only [TrihomomorphismData.χNat, TrihomomorphismData.χ₂, TrihomomorphismData.ι₂,
      TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
      TrihomomorphismData.id, compProdIdEquiv, unitToIdCompEquiv,
      PseudonaturalTrans.id, Pseudofunctor.id,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
    rw [(T.hom _ _).id_vcomp, (T.hom _ _).vcomp_id]
    exact idTrimR_nat_core T (T.leftUnitor₂ _) (T.leftUnitor₂ _)
      (T.id₂ (T.id₁ _)) α α (T.leftUnitorNat α)
      (T.comp2NatR (T.id₂ _) (T.id₂ _) (T.id₂ (T.id₁ _)) (T.id₂ (T.id₁ _)) α
        (T.vcomp₃ ((T.hom _ _).rightUnitorInv (T.id₂ (T.id₁ _)))
                  ((T.hom _ _).leftUnitorHom (T.id₂ (T.id₁ _)))))
      (comp2NatR_id_cancel T (T.id₂ (T.id₁ _)) α)
  δHom f := idTrimR T (T.rightUnitor₂ f)
  δInv f := idTrimRInv T (T.rightUnitor₂ f)
  δ_inv_hom f := idTrimR_inv_hom T (T.rightUnitor₂ f)
  δ_hom_inv f := idTrimR_hom_inv T (T.rightUnitor₂ f)
  δ_nat α := by
    dsimp only [TrihomomorphismData.δSrcNat, TrihomomorphismData.δTgtNat]
    rw [id_ιNat_eq]
    dsimp only [TrihomomorphismData.χNat, TrihomomorphismData.χ₂, TrihomomorphismData.ι₂,
      TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
      TrihomomorphismData.id, compProdIdEquiv, unitToIdCompEquiv,
      PseudonaturalTrans.id, Pseudofunctor.id,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
    rw [(T.hom _ _).id_vcomp, (T.hom _ _).vcomp_id]
    exact idTrimR_nat_core T (T.rightUnitor₂ _) (T.rightUnitor₂ _)
      α (T.id₂ (T.id₁ _)) α (T.rightUnitorNat α)
      (T.comp2NatL (T.id₂ _) (T.id₂ _) α (T.id₂ (T.id₁ _)) (T.id₂ (T.id₁ _))
        (T.vcomp₃ ((T.hom _ _).rightUnitorInv (T.id₂ (T.id₁ _)))
                  ((T.hom _ _).leftUnitorHom (T.id₂ (T.id₁ _)))))
      (comp2NatL_id_cancel T α (T.id₂ (T.id₁ _)))

/-! ### 3-Dimensional Coherence Proofs for `Trihomomorphism.id T` -/

private theorem pf_map_leftUnitor_inv {B C : Bicategory} (F : Pseudofunctor B C)
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (F.mapHom2 (B.leftUnitorHom f)) (F.mapCompHom (B.id₁ b) f) =
    C.vcomp (C.leftUnitorHom (F.mapHom f)) (C.hcomp (F.mapIdInv b) (C.id₂ (F.mapHom f))) := by
  have h := congrArg (fun z => C.vcomp z (C.hcomp (F.mapIdInv b) (C.id₂ (F.mapHom f)))) (F.map_leftUnitor f)
  simp only [C.vcomp_assoc] at h
  rw [C.interchange, F.mapId_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h
  exact h

private theorem pf_map_rightUnitor_inv {B C : Bicategory} (F : Pseudofunctor B C)
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (F.mapHom2 (B.rightUnitorHom f)) (F.mapCompHom f (B.id₁ a)) =
    C.vcomp (C.rightUnitorHom (F.mapHom f)) (C.hcomp (C.id₂ (F.mapHom f)) (F.mapIdInv a)) := by
  have h := congrArg (fun z => C.vcomp z (C.hcomp (C.id₂ (F.mapHom f)) (F.mapIdInv a))) (F.map_rightUnitor f)
  simp only [C.vcomp_assoc] at h
  rw [C.interchange, F.mapId_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h
  exact h

private theorem pf_map_leftUnitorInv_inv {B C : Bicategory} (F : Pseudofunctor B C)
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (F.mapCompInv (B.id₁ b) f) (F.mapHom2 (B.leftUnitorInv f)) =
    C.vcomp (C.hcomp (F.mapIdHom b) (C.id₂ (F.mapHom f))) (C.leftUnitorInv (F.mapHom f)) := by
  have h := congrArg (fun z =>
    C.vcomp (F.mapCompInv (B.id₁ b) f) (C.vcomp (F.mapHom2 (B.leftUnitorInv f))
      (C.vcomp z (C.leftUnitorInv (F.mapHom f))))) (F.map_leftUnitor f)
  simp only [C.vcomp_assoc] at h
  rw [C.leftUnitor_hom_inv, C.vcomp_id,
      ← C.vcomp_assoc (F.mapHom2 (B.leftUnitorInv f)) (F.mapHom2 (B.leftUnitorHom f)),
      ← F.map_vcomp, B.leftUnitor_inv_hom, F.map_id₂, C.id_vcomp,
      ← C.vcomp_assoc (F.mapCompInv (B.id₁ b) f) (F.mapCompHom (B.id₁ b) f),
      F.mapComp_inv_hom, C.id_vcomp] at h
  exact h.symm

/-- `PseudonaturalTrans.nat_id` specialized to `T.assoc`. -/
private theorem assoc_natHom_id (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (T.assoc a b c d).toFun.natHom
      (a := ((h, g), f)) (b := ((h, g), f)) ((T.id₂ h, T.id₂ g), T.id₂ f) =
    T.vcomp₃
      (T.hcomp₃
        (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ h)) ((T.comp a b c).mapIdHom (g, f)))
                  ((T.comp a c d).mapIdHom (h, T.comp₁ g f)))
        (T.id₃ (T.assoc₂ h g f)))
      (T.vcomp₃
        (T.vcomp₃ ((T.hom a d).leftUnitorInv (T.assoc₂ h g f))
                  ((T.hom a d).rightUnitorHom (T.assoc₂ h g f)))
        (T.hcomp₃ (T.id₃ (T.assoc₂ h g f))
          (T.vcomp₃ ((T.comp a b d).mapIdInv (T.comp₁ h g, f))
                    (T.comp₃ ((T.comp b c d).mapIdInv (h, g)) (T.id₃ (T.id₂ f)))))) := by
  let F := (T.comp a b d).comp ((T.comp b c d).prod (Pseudofunctor.id (T.hom a b)))
  let G := (T.comp a c d).comp (((Pseudofunctor.id (T.hom c d)).prod (T.comp a b c)).comp
    (Pseudofunctor.prodAssoc (T.hom c d) (T.hom b c) (T.hom a b)))
  have hG : G.mapIdHom ((h, g), f) =
      (T.hom a d).vcomp ((T.comp a c d).mapHom2 ((T.hom c d).id₂ (T.id₂ h), (T.comp a b c).mapIdHom (g, f)))
        ((T.comp a c d).mapIdHom (h, T.comp₁ g f)) := by
    dsimp only [G, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc, Bicategory.prod]
    rw [(T.hom c d).id_vcomp, (T.comp a b c).map_id₂, (T.hom a c).id_vcomp]
  have hnat := (T.assoc a b c d).toFun.nat_id ((h, g), f)
  have hcancel := congrArg (fun z => (T.hom a d).vcomp z
    ((T.hom a d).hcomp ((T.hom a d).id₂ (T.assoc₂ h g f)) (F.mapIdInv ((h, g), f)))) hnat
  simp only [Bicategory.vcomp_assoc] at hcancel
  rw [(T.hom a d).interchange, (T.hom a d).id_vcomp,
      F.mapId_hom_inv ((h, g), f), (T.hom a d).hcomp_id, (T.hom a d).vcomp_id] at hcancel
  change (T.hom a d).vcomp ((T.hom a d).hcomp (G.mapIdHom ((h, g), f)) _) _ = _ at hcancel
  rw [hG] at hcancel
  dsimp only [GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  simp only [Bicategory.vcomp_assoc]
  exact hcancel.symm

/-- Right-whiskered `idTrimR` collapses directly via `rightUnitorHom` and two `mapIdInv`s. -/
private theorem comp2R_merge_idTrimR (T : GPSTricategory) {a b c d : T.Obj}
    {g₁ : T.Hom₁ c d} {g₂ : T.Hom₁ b c} {k : T.Hom₁ b d}
    (θ : T.Hom₂ (T.comp₁ g₁ g₂) k) (f : T.Hom₁ a b) :
    T.vcomp₃ (T.comp₃ (idTrimR T θ) (T.id₃ (T.id₂ f)))
      (T.vcomp₃ (T.comp2R_merge θ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ g₂)) (T.comp₂ (T.id₂ g₁) (T.id₂ g₂))) f)
        (T.hcomp₃ (T.id₃ (T.comp₂ θ (T.id₂ f)))
          (T.comp2R_merge (T.id₂ (T.comp₁ g₁ g₂)) (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) f))) =
    T.vcomp₃ ((T.hom a d).rightUnitorHom (T.comp₂ θ (T.id₂ f)))
      (T.hcomp₃ (T.id₃ (T.comp₂ θ (T.id₂ f)))
        (T.vcomp₃ ((T.hom a d).leftUnitorHom (T.id₂ (T.comp₁ (T.comp₁ g₁ g₂) f)))
          (T.hcomp₃ ((T.comp a b d).mapIdInv (T.comp₁ g₁ g₂, f))
            (T.vcomp₃ ((T.comp a b d).mapIdInv (T.comp₁ g₁ g₂, f))
              (T.comp₃ ((T.comp b c d).mapIdInv (g₁, g₂)) (T.id₃ (T.id₂ f))))))) := by
  dsimp only [idTrimR, GPSTricategoryPre.comp2R_merge, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  have hL_id : (T.hom a b).leftUnitorHom (T.id₂ f) = (T.hom a b).rightUnitorHom (T.id₂ f) :=
    (T.hom a b).leftUnitor_id_eq_rightUnitor_id f
  have hR' := pf_map_rightUnitor_inv (T.comp a b d) (a := (T.comp₁ g₁ g₂, f)) (b := (k, f)) (θ, T.id₂ f)
  have hL' := pf_map_leftUnitor_inv (T.comp a b d) (a := (T.comp₁ g₁ g₂, f)) (b := (T.comp₁ g₁ g₂, f))
    (T.id₂ (T.comp₁ g₁ g₂), T.id₂ f)
  dsimp only [Bicategory.prod] at hR' hL'
  rw [← (T.hom a d).vcomp_assoc ((T.comp a b d).mapHom2 _),
      ← (T.hom a d).vcomp_assoc ((T.comp a b d).mapHom2 _),
      ← (T.comp a b d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom b d).vcomp_id, (T.hom a b).id_vcomp]
  have hfactor :
      (T.comp a b d).mapHom2
        ((T.hom b d).vcomp ((T.hom b d).rightUnitorHom θ)
          ((T.hom b d).hcomp ((T.hom b d).id₂ θ)
            ((T.hom b d).vcomp ((T.hom b d).leftUnitorHom (T.id₂ (T.comp₁ g₁ g₂)))
              ((T.hom b d).hcomp ((T.hom b d).id₂ (T.id₂ (T.comp₁ g₁ g₂))) ((T.comp b c d).mapIdInv (g₁, g₂))))),
         (T.hom a b).leftUnitorHom (T.id₂ f)) =
      (T.hom a d).vcomp
        ((T.comp a b d).mapHom2 (a := (T.comp₁ g₁ g₂, f)) (b := (k, f))
          (f := ((T.hom b d).comp₁ θ (T.id₂ (T.comp₁ g₁ g₂)), (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          (g := (θ, T.id₂ f))
          ((T.hom b d).rightUnitorHom θ, (T.hom a b).rightUnitorHom (T.id₂ f)))
        ((T.comp a b d).mapHom2 (a := (T.comp₁ g₁ g₂, f)) (b := (k, f))
          (f := ((T.hom b d).comp₁ θ (T.vcomp₂ (T.id₂ (T.comp₁ g₁ g₂)) (T.comp₂ (T.id₂ g₁) (T.id₂ g₂))),
                 (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          (g := ((T.hom b d).comp₁ θ (T.id₂ (T.comp₁ g₁ g₂)), (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          ((T.hom b d).hcomp ((T.hom b d).id₂ θ)
            ((T.hom b d).vcomp ((T.hom b d).leftUnitorHom (T.id₂ (T.comp₁ g₁ g₂)))
              ((T.hom b d).hcomp ((T.hom b d).id₂ (T.id₂ (T.comp₁ g₁ g₂))) ((T.comp b c d).mapIdInv (g₁, g₂)))),
           (T.hom a b).hcomp ((T.hom a b).id₂ (T.id₂ f)) ((T.hom a b).id₂ (T.id₂ f)))) := by
    rw [← (T.comp a b d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom a b).hcomp_id, (T.hom a b).vcomp_id, hL_id]
  rw [hfactor]
  simp only [Bicategory.vcomp_assoc]
  conv => lhs; rhs; rw [← (T.hom a d).vcomp_assoc]
  rw [
      (T.comp a b d).mapComp_natural
        (a := (T.comp₁ g₁ g₂, f)) (b := (T.comp₁ g₁ g₂, f)) (c := (k, f))
        (g₁ := (θ, T.id₂ f)) (g₂ := (θ, T.id₂ f))
        (f₁ := (T.vcomp₂ (T.id₂ (T.comp₁ g₁ g₂)) (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)), T.id₂ f))
        (f₂ := (T.id₂ (T.comp₁ g₁ g₂), T.id₂ f))
        ((T.hom b d).id₂ θ, (T.hom a b).id₂ (T.id₂ f))
        ((T.hom b d).vcomp ((T.hom b d).leftUnitorHom (T.id₂ (T.comp₁ g₁ g₂)))
          ((T.hom b d).hcomp ((T.hom b d).id₂ (T.id₂ (T.comp₁ g₁ g₂))) ((T.comp b c d).mapIdInv (g₁, g₂))),
         (T.hom a b).id₂ (T.id₂ f)),
      (T.comp a b d).map_id₂]
  simp only [Bicategory.vcomp_assoc]
  conv => lhs; rw [← (T.hom a d).vcomp_assoc]
  rw [hR', (T.hom a d).vcomp_assoc]
  congr 1
  rw [← (T.hom a d).vcomp_assoc, (T.hom a d).interchange, (T.hom a d).id_vcomp,
      (T.hom a d).interchange, (T.hom a d).id_vcomp]
  congr 1
  simp only [Bicategory.vcomp_assoc]
  conv => lhs; rhs; rw [← (T.hom a d).vcomp_assoc, ← (T.comp a b d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom b d).vcomp_id, (T.hom a b).id_vcomp]
  have hfactor2 :
      (T.comp a b d).mapHom2
        ((T.hom b d).vcomp ((T.hom b d).leftUnitorHom (T.id₂ (T.comp₁ g₁ g₂)))
          ((T.hom b d).hcomp ((T.hom b d).id₂ (T.id₂ (T.comp₁ g₁ g₂))) ((T.comp b c d).mapIdInv (g₁, g₂))),
         (T.hom a b).leftUnitorHom (T.id₂ f)) =
      (T.hom a d).vcomp
        ((T.comp a b d).mapHom2 (a := (T.comp₁ g₁ g₂, f)) (b := (T.comp₁ g₁ g₂, f))
          (f := ((T.hom b d).comp₁ (T.id₂ (T.comp₁ g₁ g₂)) (T.id₂ (T.comp₁ g₁ g₂)), (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          (g := (T.id₂ (T.comp₁ g₁ g₂), T.id₂ f))
          ((T.hom b d).leftUnitorHom (T.id₂ (T.comp₁ g₁ g₂)), (T.hom a b).leftUnitorHom (T.id₂ f)))
        ((T.comp a b d).mapHom2 (a := (T.comp₁ g₁ g₂, f)) (b := (T.comp₁ g₁ g₂, f))
          (f := ((T.hom b d).comp₁ (T.id₂ (T.comp₁ g₁ g₂)) (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)), (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          (g := ((T.hom b d).comp₁ (T.id₂ (T.comp₁ g₁ g₂)) (T.id₂ (T.comp₁ g₁ g₂)), (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          ((T.hom b d).hcomp ((T.hom b d).id₂ (T.id₂ (T.comp₁ g₁ g₂))) ((T.comp b c d).mapIdInv (g₁, g₂)),
           (T.hom a b).hcomp ((T.hom a b).id₂ (T.id₂ f)) ((T.hom a b).id₂ (T.id₂ f)))) := by
    rw [← (T.comp a b d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom a b).hcomp_id, (T.hom a b).vcomp_id]
  rw [hfactor2]
  simp only [Bicategory.vcomp_assoc]
  rw [(T.comp a b d).mapComp_natural
        (a := (T.comp₁ g₁ g₂, f)) (b := (T.comp₁ g₁ g₂, f)) (c := (T.comp₁ g₁ g₂, f))
        (g₁ := (T.id₂ (T.comp₁ g₁ g₂), T.id₂ f)) (g₂ := (T.id₂ (T.comp₁ g₁ g₂), T.id₂ f))
        (f₁ := (T.comp₂ (T.id₂ g₁) (T.id₂ g₂), T.id₂ f))
        (f₂ := (T.id₂ (T.comp₁ g₁ g₂), T.id₂ f))
        ((T.hom b d).id₂ (T.id₂ (T.comp₁ g₁ g₂)), (T.hom a b).id₂ (T.id₂ f))
        ((T.comp b c d).mapIdInv (g₁, g₂), (T.hom a b).id₂ (T.id₂ f)),
      (T.comp a b d).map_id₂]
  conv => lhs; rhs; rw [← (T.hom a d).vcomp_assoc]
  rw [hL']
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a d).vcomp_assoc ((T.comp a b d).mapIdInv (T.comp₁ g₁ g₂, f)),
      (T.hom a d).leftUnitor_natural ((T.comp a b d).mapIdInv (T.comp₁ g₁ g₂, f)),
      (T.hom a d).vcomp_assoc]
  congr 1
  rw [← (T.hom a d).vcomp_assoc, (T.hom a d).interchange, (T.hom a d).id_vcomp, (T.hom a d).vcomp_id,
      (T.hom a d).interchange, (T.hom a d).vcomp_id]

/-- Left-whiskered `idTrimR` collapses directly via `rightUnitorHom` and two `mapIdInv`s. -/
private theorem comp2L_merge_idTrimR (T : GPSTricategory) {a b c d : T.Obj}
    (g : T.Hom₁ c d) {f₁ : T.Hom₁ b c} {f₂ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ (T.comp₁ f₁ f₂) k) :
    T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ g)) (idTrimR T θ))
      (T.vcomp₃ (T.comp2L_merge g θ (T.vcomp₂ (T.id₂ (T.comp₁ f₁ f₂)) (T.comp₂ (T.id₂ f₁) (T.id₂ f₂))))
        (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ g) θ))
          (T.comp2L_merge g (T.id₂ (T.comp₁ f₁ f₂)) (T.comp₂ (T.id₂ f₁) (T.id₂ f₂))))) =
    T.vcomp₃ ((T.hom a d).rightUnitorHom (T.comp₂ (T.id₂ g) θ))
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ g) θ))
        (T.vcomp₃ ((T.hom a d).leftUnitorHom (T.id₂ (T.comp₁ g (T.comp₁ f₁ f₂))))
          (T.hcomp₃ ((T.comp a c d).mapIdInv (g, T.comp₁ f₁ f₂))
            (T.vcomp₃ ((T.comp a c d).mapIdInv (g, T.comp₁ f₁ f₂))
              (T.comp₃ (T.id₃ (T.id₂ g)) ((T.comp a b c).mapIdInv (f₁, f₂))))))) := by
  dsimp only [idTrimR, GPSTricategoryPre.comp2L_merge, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  have hL_id : (T.hom c d).leftUnitorHom (T.id₂ g) = (T.hom c d).rightUnitorHom (T.id₂ g) :=
    (T.hom c d).leftUnitor_id_eq_rightUnitor_id g
  have hR' := pf_map_rightUnitor_inv (T.comp a c d) (a := (g, T.comp₁ f₁ f₂)) (b := (g, k)) (T.id₂ g, θ)
  have hL' := pf_map_leftUnitor_inv (T.comp a c d) (a := (g, T.comp₁ f₁ f₂)) (b := (g, T.comp₁ f₁ f₂))
    (T.id₂ g, T.id₂ (T.comp₁ f₁ f₂))
  dsimp only [Bicategory.prod] at hR' hL'
  rw [← (T.hom a d).vcomp_assoc ((T.comp a c d).mapHom2 _),
      ← (T.hom a d).vcomp_assoc ((T.comp a c d).mapHom2 _),
      ← (T.comp a c d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom a c).vcomp_id, (T.hom c d).id_vcomp]
  have hfactor :
      (T.comp a c d).mapHom2
        ((T.hom c d).leftUnitorHom (T.id₂ g),
         (T.hom a c).vcomp ((T.hom a c).rightUnitorHom θ)
          ((T.hom a c).hcomp ((T.hom a c).id₂ θ)
            ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ f₁ f₂)))
              ((T.hom a c).hcomp ((T.hom a c).id₂ (T.id₂ (T.comp₁ f₁ f₂))) ((T.comp a b c).mapIdInv (f₁, f₂)))))) =
      (T.hom a d).vcomp
        ((T.comp a c d).mapHom2 (a := (g, T.comp₁ f₁ f₂)) (b := (g, k))
          (f := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ θ (T.id₂ (T.comp₁ f₁ f₂))))
          (g := (T.id₂ g, θ))
          ((T.hom c d).rightUnitorHom (T.id₂ g), (T.hom a c).rightUnitorHom θ))
        ((T.comp a c d).mapHom2 (a := (g, T.comp₁ f₁ f₂)) (b := (g, k))
          (f := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g),
                 (T.hom a c).comp₁ θ (T.vcomp₂ (T.id₂ (T.comp₁ f₁ f₂)) (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)))))
          (g := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ θ (T.id₂ (T.comp₁ f₁ f₂))))
          ((T.hom c d).hcomp ((T.hom c d).id₂ (T.id₂ g)) ((T.hom c d).id₂ (T.id₂ g)),
           (T.hom a c).hcomp ((T.hom a c).id₂ θ)
            ((T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ f₁ f₂)))
              ((T.hom a c).hcomp ((T.hom a c).id₂ (T.id₂ (T.comp₁ f₁ f₂))) ((T.comp a b c).mapIdInv (f₁, f₂)))))) := by
    rw [← (T.comp a c d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom c d).hcomp_id, (T.hom c d).vcomp_id, hL_id]
  rw [hfactor]
  simp only [Bicategory.vcomp_assoc]
  conv => lhs; rhs; rw [← (T.hom a d).vcomp_assoc]
  rw [
      (T.comp a c d).mapComp_natural
        (a := (g, T.comp₁ f₁ f₂)) (b := (g, T.comp₁ f₁ f₂)) (c := (g, k))
        (g₁ := (T.id₂ g, θ)) (g₂ := (T.id₂ g, θ))
        (f₁ := (T.id₂ g, T.vcomp₂ (T.id₂ (T.comp₁ f₁ f₂)) (T.comp₂ (T.id₂ f₁) (T.id₂ f₂))))
        (f₂ := (T.id₂ g, T.id₂ (T.comp₁ f₁ f₂)))
        ((T.hom c d).id₂ (T.id₂ g), (T.hom a c).id₂ θ)
        ((T.hom c d).id₂ (T.id₂ g),
         (T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ f₁ f₂)))
          ((T.hom a c).hcomp ((T.hom a c).id₂ (T.id₂ (T.comp₁ f₁ f₂))) ((T.comp a b c).mapIdInv (f₁, f₂)))),
      (T.comp a c d).map_id₂]
  simp only [Bicategory.vcomp_assoc]
  conv => lhs; rw [← (T.hom a d).vcomp_assoc]
  rw [hR', (T.hom a d).vcomp_assoc]
  congr 1
  rw [← (T.hom a d).vcomp_assoc, (T.hom a d).interchange, (T.hom a d).id_vcomp,
      (T.hom a d).interchange, (T.hom a d).id_vcomp]
  congr 1
  simp only [Bicategory.vcomp_assoc]
  conv => lhs; rhs; rw [← (T.hom a d).vcomp_assoc, ← (T.comp a c d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom a c).vcomp_id, (T.hom c d).id_vcomp]
  have hfactor2 :
      (T.comp a c d).mapHom2
        ((T.hom c d).leftUnitorHom (T.id₂ g),
         (T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ f₁ f₂)))
          ((T.hom a c).hcomp ((T.hom a c).id₂ (T.id₂ (T.comp₁ f₁ f₂))) ((T.comp a b c).mapIdInv (f₁, f₂)))) =
      (T.hom a d).vcomp
        ((T.comp a c d).mapHom2 (a := (g, T.comp₁ f₁ f₂)) (b := (g, T.comp₁ f₁ f₂))
          (f := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ (T.id₂ (T.comp₁ f₁ f₂)) (T.id₂ (T.comp₁ f₁ f₂))))
          (g := (T.id₂ g, T.id₂ (T.comp₁ f₁ f₂)))
          ((T.hom c d).leftUnitorHom (T.id₂ g), (T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ f₁ f₂))))
        ((T.comp a c d).mapHom2 (a := (g, T.comp₁ f₁ f₂)) (b := (g, T.comp₁ f₁ f₂))
          (f := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ (T.id₂ (T.comp₁ f₁ f₂)) (T.comp₂ (T.id₂ f₁) (T.id₂ f₂))))
          (g := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ (T.id₂ (T.comp₁ f₁ f₂)) (T.id₂ (T.comp₁ f₁ f₂))))
          ((T.hom c d).hcomp ((T.hom c d).id₂ (T.id₂ g)) ((T.hom c d).id₂ (T.id₂ g)),
           (T.hom a c).hcomp ((T.hom a c).id₂ (T.id₂ (T.comp₁ f₁ f₂))) ((T.comp a b c).mapIdInv (f₁, f₂)))) := by
    rw [← (T.comp a c d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom c d).hcomp_id, (T.hom c d).vcomp_id]
  rw [hfactor2]
  simp only [Bicategory.vcomp_assoc]
  rw [(T.comp a c d).mapComp_natural
        (a := (g, T.comp₁ f₁ f₂)) (b := (g, T.comp₁ f₁ f₂)) (c := (g, T.comp₁ f₁ f₂))
        (g₁ := (T.id₂ g, T.id₂ (T.comp₁ f₁ f₂))) (g₂ := (T.id₂ g, T.id₂ (T.comp₁ f₁ f₂)))
        (f₁ := (T.id₂ g, T.comp₂ (T.id₂ f₁) (T.id₂ f₂)))
        (f₂ := (T.id₂ g, T.id₂ (T.comp₁ f₁ f₂)))
        ((T.hom c d).id₂ (T.id₂ g), (T.hom a c).id₂ (T.id₂ (T.comp₁ f₁ f₂)))
        ((T.hom c d).id₂ (T.id₂ g), (T.comp a b c).mapIdInv (f₁, f₂)),
      (T.comp a c d).map_id₂]
  conv => lhs; rhs; rw [← (T.hom a d).vcomp_assoc]
  rw [hL']
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.hom a d).vcomp_assoc ((T.comp a c d).mapIdInv (g, T.comp₁ f₁ f₂)),
      (T.hom a d).leftUnitor_natural ((T.comp a c d).mapIdInv (g, T.comp₁ f₁ f₂)),
      (T.hom a d).vcomp_assoc]
  congr 1
  rw [← (T.hom a d).vcomp_assoc, (T.hom a d).interchange, (T.hom a d).id_vcomp, (T.hom a d).vcomp_id,
      (T.hom a d).interchange, (T.hom a d).vcomp_id]

/-- Pure bicategory coherence: collapsing `id • (ρ_α ∘ (id_α • φ))` past `λ⁻¹ ∘ ρ`. -/
private theorem bicat_unit_tail_collapse (B : Bicategory) {x y : B.Obj}
    (α : B.Hom x y) (u : B.Hom x x) (φ : B.Hom2 u (B.id₁ x)) :
    B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) (B.vcomp (B.rightUnitorHom α) (B.hcomp (B.id₂ α) φ)))
      (B.vcomp (B.assocHom (B.id₁ y) α u)
        (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) (B.id₂ u))
          (B.assocInv α (B.id₁ x) u))) =
    B.vcomp (B.leftUnitorInv α)
      (B.vcomp (B.rightUnitorHom α)
        (B.hcomp (B.id₂ α)
          (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) φ)))) := by
  have h1 : B.hcomp (B.id₂ (B.id₁ y)) (B.vcomp (B.rightUnitorHom α) (B.hcomp (B.id₂ α) φ)) =
      B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) (B.rightUnitorHom α))
        (B.hcomp (B.id₂ (B.id₁ y)) (B.hcomp (B.id₂ α) φ)) := by
    rw [B.interchange, B.id_vcomp]
  rw [h1]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ y)) (B.hcomp (B.id₂ α) φ)),
      B.assoc_natural (B.id₂ (B.id₁ y)) (B.id₂ α) φ,
      B.hcomp_id (B.id₁ y) α]
  have hswap : B.vcomp
      (B.hcomp (B.id₂ (B.comp₁ (B.id₁ y) α)) φ)
      (B.hcomp (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) (B.id₂ u)) =
      B.vcomp
        (B.hcomp (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) (B.id₂ (B.id₁ x)))
        (B.hcomp (B.id₂ (B.comp₁ α (B.id₁ x))) φ) := by
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ (B.id₁ y) α)) φ), hswap]
  simp only [B.vcomp_assoc]
  rw [← B.hcomp_id α (B.id₁ x),
      B.assocInv_natural (B.id₂ α) (B.id₂ (B.id₁ x)) φ]
  have hsplit : B.hcomp (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) (B.id₂ (B.id₁ x)) =
      B.vcomp (B.hcomp (B.leftUnitorInv α) (B.id₂ (B.id₁ x)))
        (B.hcomp (B.rightUnitorHom α) (B.id₂ (B.id₁ x))) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsplit]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ y)) (B.rightUnitorHom α)),
      B.rightUnitor_comp (B.id₁ y) α,
      ← B.vcomp_assoc (B.rightUnitorHom (B.comp₁ (B.id₁ y) α)),
      ← B.rightUnitor_natural (B.leftUnitorInv α),
      B.vcomp_assoc]
  have htri : B.vcomp (B.hcomp (B.rightUnitorHom α) (B.id₂ (B.id₁ x))) (B.assocInv α (B.id₁ x) (B.id₁ x)) =
      B.hcomp (B.id₂ α) (B.leftUnitorHom (B.id₁ x)) := by
    have ht := congrArg (fun z => B.vcomp z (B.assocInv α (B.id₁ x) (B.id₁ x))) (B.triangle α (B.id₁ x))
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    exact ht.symm
  rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom α) (B.id₂ (B.id₁ x))), htri,
      B.interchange, B.id_vcomp]

/-- Pure bicategory coherence: cancelling left-inserted `nL_inv, mL_inv` against `nL, mL` on `β`. -/
private theorem bicat_unit_mid_cancel (B : Bicategory) {x y : B.Obj}
    (β : B.Hom x y) (u₁ u₂ : B.Hom x x) (v₁ v₂ : B.Hom y y)
    (nL : B.Hom2 v₁ (B.id₁ y)) (nL_inv : B.Hom2 (B.id₁ y) v₁)
    (hnL : B.vcomp nL nL_inv = B.id₂ (B.id₁ y))
    (mL : B.Hom2 v₂ (B.id₁ y)) (mL_inv : B.Hom2 (B.id₁ y) v₂)
    (hmL : B.vcomp mL mL_inv = B.id₂ (B.id₁ y))
    (nR : B.Hom2 u₂ (B.id₁ x)) (mR : B.Hom2 u₁ (B.id₁ x)) :
    let kL := B.vcomp (B.leftUnitorHom β)
      (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)) (B.id₂ β))
        (B.assocInv v₁ v₂ β))
    let r2β := B.vcomp (B.hcomp (B.id₂ v₁)
      (B.vcomp (B.hcomp mL_inv (B.id₂ β))
        (B.vcomp (B.vcomp (B.leftUnitorInv β) (B.rightUnitorHom β)) (B.hcomp (B.id₂ β) mR))))
      (B.assocHom v₁ β u₁)
    let r1β := B.vcomp (B.assocHom (B.id₁ y) (B.comp₁ v₁ β) u₁)
      (B.vcomp (B.hcomp (B.vcomp
        (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ β)) (B.vcomp (B.hcomp nL_inv (B.id₂ β)) (B.leftUnitorInv β)))
        (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) nR)))))
        (B.id₂ u₁))
        (B.vcomp (B.assocInv β (B.comp₁ (B.id₁ x) u₂) u₁) (B.hcomp (B.id₂ β) (B.assocInv (B.id₁ x) u₂ u₁))))
    B.vcomp kL (B.vcomp (B.leftUnitorHom (B.comp₁ v₁ (B.comp₁ v₂ β)))
      (B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) r2β) r1β)) =
    B.vcomp (B.rightUnitorHom β)
      (B.hcomp (B.id₂ β)
        (B.vcomp (B.leftUnitorHom (B.id₁ x))
          (B.hcomp (B.id₂ (B.id₁ x))
            (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR))))) := by
  intro kL r2β r1β
  have h1 : B.vcomp (B.leftUnitorHom (B.comp₁ v₁ (B.comp₁ v₂ β))) (B.hcomp (B.id₂ (B.id₁ y)) r2β) =
      B.vcomp r2β (B.leftUnitorHom (B.comp₁ (B.comp₁ v₁ β) u₁)) := by
    exact (B.leftUnitor_natural r2β).symm
  rw [← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ v₁ (B.comp₁ v₂ β))), h1]
  dsimp only [kL, r2β, r1β]
  simp only [B.vcomp_assoc]
  -- Cancel `leftUnitorHom` with `leftUnitorInv` on `comp₁ v₁ β`
  rw [← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ (B.comp₁ v₁ β) u₁)),
      B.leftUnitor_comp_assoc (B.comp₁ v₁ β) u₁,
      ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom (B.comp₁ v₁ β)) (B.id₂ u₁)),
      B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ v₁ β)),
      B.leftUnitor_hom_inv, B.id_vcomp]
  -- Cancel `mL` with `mL_inv` via `assocInv_natural`
  have hsplit2 : B.hcomp (B.id₂ v₁)
      (B.vcomp (B.hcomp mL_inv (B.id₂ β))
        (B.vcomp (B.leftUnitorInv β) (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) mR)))) =
      B.vcomp (B.hcomp (B.id₂ v₁) (B.hcomp mL_inv (B.id₂ β)))
        (B.hcomp (B.id₂ v₁) (B.vcomp (B.leftUnitorInv β) (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) mR)))) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsplit2]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv v₁ v₂ β),
      ← B.assocInv_natural (B.id₂ v₁) mL_inv (B.id₂ β)]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)) (B.id₂ β)),
      B.interchange, B.id_vcomp,
      B.vcomp_assoc (B.leftUnitorHom (B.id₁ y)),
      B.interchange, B.vcomp_id, hmL,
      B.leftUnitor_id_eq_rightUnitor_id y,
      ← B.rightUnitor_natural nL]
  have hsplitL : B.hcomp (B.vcomp nL (B.rightUnitorHom v₁)) (B.id₂ β) =
      B.vcomp (B.hcomp nL (B.id₂ β)) (B.hcomp (B.rightUnitorHom v₁) (B.id₂ β)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsplitL]
  simp only [B.vcomp_assoc]
  have htriL : B.vcomp (B.hcomp (B.rightUnitorHom v₁) (B.id₂ β)) (B.assocInv v₁ (B.id₁ y) β) =
      B.hcomp (B.id₂ v₁) (B.leftUnitorHom β) := by
    have ht := congrArg (fun z => B.vcomp z (B.assocInv v₁ (B.id₁ y) β)) (B.triangle v₁ β)
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    exact ht.symm
  rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom v₁) (B.id₂ β)), htriL,
      ← B.vcomp_assoc (B.hcomp (B.id₂ v₁) (B.leftUnitorHom β)),
      B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.leftUnitorHom β) (B.leftUnitorInv β), B.leftUnitor_hom_inv, B.id_vcomp]
  -- Push `nL` past `rightUnitorHom β`, `mR`, `assocHom` to cancel `nL_inv`
  have hswap1 : B.vcomp (B.hcomp nL (B.id₂ β)) (B.hcomp (B.id₂ v₁) (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) mR))) =
      B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) mR))) (B.hcomp nL (B.id₂ (B.comp₁ β u₁))) := by
    rw [B.interchange, B.vcomp_id, B.id_vcomp, B.interchange, B.id_vcomp, B.vcomp_id]
  rw [← B.vcomp_assoc (B.hcomp nL (B.id₂ β)), hswap1]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp nL (B.id₂ (B.comp₁ β u₁))),
      ← B.hcomp_id β u₁,
      B.assoc_natural nL (B.id₂ β) (B.id₂ u₁)]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp nL (B.id₂ β)) (B.id₂ u₁)),
      B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp nL (B.id₂ β)),
      B.interchange, hnL, B.id_vcomp, B.hcomp_id, B.id_vcomp]
  -- Now `leftUnitorHom β` cancels `leftUnitorInv β`!
  rw [← B.vcomp_assoc (B.leftUnitorHom β),
      ← B.leftUnitor_natural (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) mR)),
      B.vcomp_assoc,
      ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ β u₁)),
      B.leftUnitor_comp_assoc β u₁,
      ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom β) (B.id₂ u₁)),
      B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.leftUnitorHom β), B.leftUnitor_hom_inv, B.id_vcomp]
  -- Collapse remaining `rightUnitorHom`, `mR`, `nR` via `triangle` & `leftUnitor_natural`
  have hsplitR : B.hcomp (B.vcomp (B.rightUnitorHom β)
      (B.hcomp (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) nR)))) (B.id₂ u₁) =
      B.vcomp (B.hcomp (B.rightUnitorHom β) (B.id₂ u₁))
        (B.hcomp (B.hcomp (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) nR))) (B.id₂ u₁)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsplitR]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ β) _) (B.id₂ u₁)),
      B.assocInv_natural (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) nR)) (B.id₂ u₁)]
  simp only [B.vcomp_assoc]
  have htriR : B.vcomp (B.hcomp (B.rightUnitorHom β) (B.id₂ u₁)) (B.assocInv β (B.id₁ x) u₁) =
      B.hcomp (B.id₂ β) (B.leftUnitorHom u₁) := by
    have ht := congrArg (fun z => B.vcomp z (B.assocInv β (B.id₁ x) u₁)) (B.triangle β u₁)
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    exact ht.symm
  rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom β) (B.id₂ u₁)), htriR]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ β) mR),
      B.interchange, B.id_vcomp,
      B.interchange, B.id_vcomp,
      B.interchange, B.id_vcomp]
  congr 1
  congr 1
  rw [B.leftUnitor_natural mR, B.vcomp_assoc,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ x)) mR),
      B.interchange, B.id_vcomp, B.vcomp_id]
  have hsplitN : B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) nR)) mR =
      B.vcomp (B.hcomp (B.leftUnitorHom (B.id₁ x)) (B.id₂ (B.id₁ x)))
        (B.hcomp (B.hcomp (B.id₂ (B.id₁ x)) nR) mR) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsplitN, B.vcomp_assoc,
      B.assocInv_natural (B.id₂ (B.id₁ x)) nR mR,
      ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom (B.id₁ x)) (B.id₂ (B.id₁ x)))]
  have htriId : B.vcomp (B.hcomp (B.leftUnitorHom (B.id₁ x)) (B.id₂ (B.id₁ x))) (B.assocInv (B.id₁ x) (B.id₁ x) (B.id₁ x)) =
      B.hcomp (B.id₂ (B.id₁ x)) (B.leftUnitorHom (B.id₁ x)) := by
    have ht := congrArg (fun z => B.vcomp z (B.assocInv (B.id₁ x) (B.id₁ x) (B.id₁ x))) (B.triangle (B.id₁ x) (B.id₁ x))
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id, ← B.leftUnitor_id_eq_rightUnitor_id x] at ht
    exact ht.symm
  rw [htriId, B.interchange, B.id_vcomp]

/-- Pure bicategory assembly for `unitCohRHS`: reduces `r3 • r2 • r1 • r0` to `λ⁻¹ ∘ ρ ∘ (id • φ_full)`. -/
private theorem bicat_unit_rhs_collapse (B : Bicategory) {x y z : B.Obj}
    (α : B.Hom y z) (β : B.Hom x y)
    (u₁ u₂ : B.Hom x x) (v₁ v₂ : B.Hom y y)
    (nL : B.Hom2 v₁ (B.id₁ y)) (nL_inv : B.Hom2 (B.id₁ y) v₁)
    (hnL : B.vcomp nL nL_inv = B.id₂ (B.id₁ y))
    (mL : B.Hom2 v₂ (B.id₁ y)) (mL_inv : B.Hom2 (B.id₁ y) v₂)
    (hmL : B.vcomp mL mL_inv = B.id₂ (B.id₁ y))
    (nR : B.Hom2 u₂ (B.id₁ x)) (mR : B.Hom2 u₁ (B.id₁ x)) :
    let r0_b := B.assocHom α β (B.comp₁ (B.id₁ x) (B.comp₁ u₂ u₁))
    let r1_b := B.hcomp (B.id₂ α)
      (B.vcomp (B.assocHom (B.id₁ y) (B.comp₁ v₁ β) u₁)
        (B.vcomp (B.hcomp (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ β)) (B.vcomp (B.hcomp nL_inv (B.id₂ β)) (B.leftUnitorInv β)))
          (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) nR)))))
          (B.id₂ u₁))
          (B.vcomp (B.assocInv β (B.comp₁ (B.id₁ x) u₂) u₁) (B.hcomp (B.id₂ β) (B.assocInv (B.id₁ x) u₂ u₁)))))
    let r2_b := B.vcomp (B.assocHom (B.id₁ z) α (B.comp₁ v₁ (B.comp₁ v₂ β)))
      (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) (B.id₂ (B.comp₁ v₁ (B.comp₁ v₂ β))))
        (B.vcomp (B.assocInv α (B.id₁ y) (B.comp₁ v₁ (B.comp₁ v₂ β)))
          (B.hcomp (B.id₂ α) (B.hcomp (B.id₂ (B.id₁ y))
            (B.vcomp (B.hcomp (B.id₂ v₁)
              (B.vcomp (B.hcomp mL_inv (B.id₂ β))
                (B.vcomp (B.vcomp (B.leftUnitorInv β) (B.rightUnitorHom β)) (B.hcomp (B.id₂ β) mR))))
              (B.assocHom v₁ β u₁))))))
    let r3_b := B.hcomp (B.id₂ (B.id₁ z))
      (B.vcomp (B.hcomp (B.vcomp (B.rightUnitorHom α)
          (B.hcomp (B.id₂ α) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)))) (B.id₂ β))
        (B.vcomp (B.assocInv α (B.comp₁ v₁ v₂) β) (B.hcomp (B.id₂ α) (B.assocInv v₁ v₂ β))))
    B.vcomp r3_b (B.vcomp r2_b (B.vcomp r1_b r0_b)) =
    B.vcomp (B.leftUnitorInv (B.comp₁ α β))
      (B.vcomp (B.rightUnitorHom (B.comp₁ α β))
        (B.hcomp (B.id₂ (B.comp₁ α β))
          (B.vcomp (B.leftUnitorHom (B.id₁ x))
            (B.hcomp (B.id₂ (B.id₁ x))
              (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR)))))) := by
  intro r0_b r1_b r2_b r3_b
  -- Step 1: rewrite inner part of `r3_b` as `hcomp (id₂ α) kL`
  have hkα :
      B.vcomp (B.hcomp (B.vcomp (B.rightUnitorHom α)
          (B.hcomp (B.id₂ α) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)))) (B.id₂ β))
        (B.vcomp (B.assocInv α (B.comp₁ v₁ v₂) β) (B.hcomp (B.id₂ α) (B.assocInv v₁ v₂ β))) =
      B.hcomp (B.id₂ α)
        (B.vcomp (B.leftUnitorHom β)
          (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)) (B.id₂ β))
            (B.assocInv v₁ v₂ β))) := by
    have hsp : B.hcomp (B.vcomp (B.rightUnitorHom α)
        (B.hcomp (B.id₂ α) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)))) (B.id₂ β) =
        B.vcomp (B.hcomp (B.rightUnitorHom α) (B.id₂ β))
          (B.hcomp (B.hcomp (B.id₂ α) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL))) (B.id₂ β)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ α) _) (B.id₂ β)),
        B.assocInv_natural (B.id₂ α) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)) (B.id₂ β)]
    simp only [B.vcomp_assoc]
    have htri : B.vcomp (B.hcomp (B.rightUnitorHom α) (B.id₂ β)) (B.assocInv α (B.id₁ y) β) =
        B.hcomp (B.id₂ α) (B.leftUnitorHom β) := by
      have ht := congrArg (fun t => B.vcomp t (B.assocInv α (B.id₁ y) β)) (B.triangle α β)
      rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
      exact ht.symm
    rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom α) (B.id₂ β)), htri,
        B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  dsimp only [r3_b, r2_b, r1_b, r0_b]
  rw [hkα]
  simp only [B.vcomp_assoc]
  -- Step 2: push `kL` past `assocHom`, `leftUnitorInv α ∘ rightUnitorHom α`, `assocInv`
  have hkL := B.vcomp (B.leftUnitorHom β)
    (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp nL mL)) (B.id₂ β))
      (B.assocInv v₁ v₂ β))
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ α) _)),
      B.assoc_natural (B.id₂ (B.id₁ z)) (B.id₂ α) _,
      B.hcomp_id (B.id₁ z) α]
  have hswap : ∀ {w₂ : B.Obj} {p₁ p₂ : B.Hom w₂ z} {q₁ q₂ : B.Hom x w₂}
      (η : B.Hom2 p₁ p₂) (ξ : B.Hom2 q₁ q₂),
      B.vcomp (B.hcomp (B.id₂ p₂) ξ) (B.hcomp η (B.id₂ q₁)) =
      B.vcomp (B.hcomp η (B.id₂ q₂)) (B.hcomp (B.id₂ p₁) ξ) := by
    intro _ _ _ _ _ η ξ
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ (B.id₁ z) α)) _),
      hswap (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) _]
  simp only [B.vcomp_assoc]
  -- Convert `assocHom ∘ (leftUnitorInv α • id)` to `leftUnitorInv (α • β)`
  have hLcomp : B.vcomp (B.assocHom (B.id₁ z) α β) (B.hcomp (B.leftUnitorInv α) (B.id₂ β)) =
      B.leftUnitorInv (B.comp₁ α β) := by
    have hl := congrArg (fun t =>
      B.vcomp (B.assocHom (B.id₁ z) α β) (B.vcomp (B.hcomp (B.leftUnitorInv α) (B.id₂ β))
        (B.vcomp t (B.leftUnitorInv (B.comp₁ α β))))) (B.leftUnitor_comp α β)
    simp only [B.vcomp_assoc] at hl
    rw [B.leftUnitor_hom_inv, B.vcomp_id,
        ← B.vcomp_assoc (B.hcomp (B.leftUnitorInv α) (B.id₂ β)) (B.hcomp (B.leftUnitorHom α) (B.id₂ β)),
        B.interchange, B.leftUnitor_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom (B.id₁ z) α β), B.assoc_hom_inv, B.id_vcomp] at hl
    exact hl
  have hspLR : B.hcomp (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) (B.id₂ β) =
      B.vcomp (B.hcomp (B.leftUnitorInv α) (B.id₂ β)) (B.hcomp (B.rightUnitorHom α) (B.id₂ β)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hspLR]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocHom (B.id₁ z) α β), hLcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ α (B.id₁ y))) _),
      ← B.hcomp_id α (B.id₁ y),
      B.assocInv_natural (B.id₂ α) (B.id₂ (B.id₁ y)) _]
  simp only [B.vcomp_assoc]
  have htri2 : B.vcomp (B.hcomp (B.rightUnitorHom α) (B.id₂ β)) (B.assocInv α (B.id₁ y) β) =
      B.hcomp (B.id₂ α) (B.leftUnitorHom β) := by
    have ht := congrArg (fun t => B.vcomp t (B.assocInv α (B.id₁ y) β)) (B.triangle α β)
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    exact ht.symm
  rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom α) (B.id₂ β)), htri2]
  -- Move `leftUnitorHom β` past `kL`? No, `kL` is right after `leftUnitorHom β`? Wait:
  -- Let's combine all `hcomp (id₂ α) _` factors!
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ α) (B.leftUnitorHom β)),
      ← B.vcomp_assoc (B.vcomp (B.hcomp (B.id₂ α) (B.leftUnitorHom β)) _),
      ← B.vcomp_assoc (B.vcomp (B.vcomp (B.hcomp (B.id₂ α) (B.leftUnitorHom β)) _) _),
      B.interchange, B.id_vcomp,
      B.interchange, B.id_vcomp,
      B.interchange, B.id_vcomp]
  -- Wait: `leftUnitorHom β` is on the outside of `hcomp (id₂ (id₁ y)) kL`!
  -- By `leftUnitor_natural kL`, `vcomp (leftUnitorHom β) (hcomp (id₂ (id₁ y)) kL) = vcomp kL (leftUnitorHom (v₁ • (v₂ • β)))`!
  have hmid := bicat_unit_mid_cancel B β u₁ u₂ v₁ v₂ nL nL_inv hnL mL mL_inv hmL nR mR
  simp only [B.vcomp_assoc] at hmid
  rw [← B.vcomp_assoc (B.leftUnitorHom β), ← B.leftUnitor_natural]
  simp only [B.vcomp_assoc]
  rw [hmid]
  -- Now collapse `vcomp (hcomp (id₂ α) (vcomp (rightUnitorHom β) (hcomp (id₂ β) φ))) (assocHom α β _)`
  have hsp3 : B.hcomp (B.id₂ α) (B.vcomp (B.rightUnitorHom β)
      (B.hcomp (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ x))
        (B.hcomp (B.id₂ (B.id₁ x)) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR)))))) =
      B.vcomp (B.hcomp (B.id₂ α) (B.rightUnitorHom β))
        (B.hcomp (B.id₂ α) (B.hcomp (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ x))
          (B.hcomp (B.id₂ (B.id₁ x)) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR)))))) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsp3, B.vcomp_assoc,
      B.assoc_natural (B.id₂ α) (B.id₂ β) _,
      B.hcomp_id α β,
      ← B.vcomp_assoc (B.hcomp (B.id₂ α) (B.rightUnitorHom β)),
      B.rightUnitor_comp α β]

private theorem compProdIdEquiv_natInv {A B C : Bicategory} (F : Pseudofunctor (A.prod B) C)
    {x y : (A.prod B).Obj} (f : (A.prod B).Hom x y) :
    (compProdIdEquiv F).toFun.natInv f =
      C.vcomp (C.leftUnitorInv (F.mapHom f)) (C.rightUnitorHom (F.mapHom f)) := rfl

/-- Middle-unit coherence LHS for `TrihomomorphismPre.id T`. -/
private theorem id_unit_coh_lhs (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a c
    let u3 := T.id₂ (T.comp₁ (T.comp₁ g (T.id₁ b)) f)
    let nR := (T.comp a b c).mapIdInv (T.comp₁ g (T.id₁ b), f)
    let mR := T.vcomp₃ ((T.comp a b c).mapIdInv (T.comp₁ g (T.id₁ b), f))
      (T.comp₃ ((T.comp b b c).mapIdInv (g, T.id₁ b)) (T.id₃ (T.id₂ f)))
    let φ_unit := T.vcomp₃ (B.leftUnitorHom u3) (T.hcomp₃ nR mR)
    (TrihomomorphismPre.id T).unitCohLHS g f =
      B.vcomp (B.leftUnitorInv (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)))
        (B.vcomp (T.muHom g f)
          (B.vcomp (B.rightUnitorHom (T.muSrc g f))
            (B.hcomp (B.id₂ (T.muSrc g f))
              (B.vcomp (B.leftUnitorHom u3) (B.hcomp (B.id₂ u3) φ_unit))))) := by
  intro B u3 nR mR φ_unit
  let u1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ (T.id₁ b))) (T.id₂ f)
  let u2 := T.comp₂ (T.id₂ (T.comp₁ g (T.id₁ b))) (T.id₂ f)
  dsimp only [TrihomomorphismPre.unitCohLHS, TrihomomorphismPre.id, TrihomomorphismData.id,
    TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
    TrihomomorphismData.χ₂, TrihomomorphismData.ι₂, unitToIdCompEquiv]
  rw [compProdIdEquiv_natInv (T.comp a b c)]
  dsimp only [compProdIdEquiv, Pseudofunctor.id]
  rw [comp2R_merge_idTrimR T (T.rightUnitor₂ g) f]
  dsimp only [GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  rw [(T.comp a b c).map_id₂, B.hcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (T.id₂ (T.comp₁ g f))) _),
      bicat_unit_tail_collapse B (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)) (T.vcomp₂ u2 u1) φ_unit]
  simp only [B.vcomp_assoc]
  have hsw : B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)))
        (B.vcomp (B.leftUnitorHom u3) (B.hcomp (B.id₂ u3) φ_unit)))
      (B.hcomp (T.muHom g f) (B.id₂ (T.vcomp₂ u3 (T.vcomp₂ u2 u1)))) =
    B.vcomp (B.hcomp (T.muHom g f) (B.id₂ u3))
      (B.hcomp (B.id₂ (T.muSrc g f))
        (B.vcomp (B.leftUnitorHom u3) (B.hcomp (B.id₂ u3) φ_unit))) := by
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  rw [hsw, ← B.vcomp_assoc (B.rightUnitorHom (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f))),
      ← B.rightUnitor_natural (T.muHom g f), B.vcomp_assoc]

/-- Middle-unit coherence RHS reduction step for `TrihomomorphismPre.id T`. -/
private theorem id_unit_coh_rhs_step (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a c
    let u1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ (T.id₁ b))) (T.id₂ f)
    let u2 := T.comp₂ (T.id₂ (T.comp₁ g (T.id₁ b))) (T.id₂ f)
    let nR := (T.comp a b c).mapIdInv (T.comp₁ g (T.id₁ b), f)
    let mR := T.vcomp₃ ((T.comp a b c).mapIdInv (T.comp₁ g (T.id₁ b), f))
      (T.comp₃ ((T.comp b b c).mapIdInv (g, T.id₁ b)) (T.id₃ (T.id₂ f)))
    let α := T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)
    let β := T.assoc₂ g (T.id₁ b) f
    let v1 := T.comp₂ (T.id₂ g) (T.id₂ (T.comp₁ (T.id₁ b) f))
    let v2 := T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ f))
    let nL := (T.comp a b c).mapIdInv (g, T.comp₁ (T.id₁ b) f)
    let nL_inv := (T.comp a b c).mapIdHom (g, T.comp₁ (T.id₁ b) f)
    let mL := B.vcomp ((T.comp a b c).mapIdInv (g, T.comp₁ (T.id₁ b) f))
      (T.comp₃ (T.id₃ (T.id₂ g)) ((T.comp a b b).mapIdInv (T.id₁ b, f)))
    let mL_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ g)) ((T.comp a b b).mapIdHom (T.id₁ b, f)))
      ((T.comp a b c).mapIdHom (g, T.comp₁ (T.id₁ b) f))
    let r0_b := B.assocHom α β (B.comp₁ (B.id₁ _) (B.comp₁ u2 u1))
    let r1_b := B.hcomp (B.id₂ α)
      (B.vcomp (B.assocHom (B.id₁ _) (B.comp₁ v1 β) u1)
        (B.vcomp (B.hcomp (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ v1 β)) (B.vcomp (B.hcomp nL_inv (B.id₂ β)) (B.leftUnitorInv β)))
          (B.vcomp (B.rightUnitorHom β) (B.hcomp (B.id₂ β) (B.vcomp (B.leftUnitorHom (B.id₁ _)) (B.hcomp (B.id₂ (B.id₁ _)) nR)))))
          (B.id₂ u1))
          (B.vcomp (B.assocInv β (B.comp₁ (B.id₁ _) u2) u1) (B.hcomp (B.id₂ β) (B.assocInv (B.id₁ _) u2 u1)))))
    let r2_b := B.vcomp (B.assocHom (B.id₁ _) α (B.comp₁ v1 (B.comp₁ v2 β)))
      (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv α) (B.rightUnitorHom α)) (B.id₂ (B.comp₁ v1 (B.comp₁ v2 β))))
        (B.vcomp (B.assocInv α (B.id₁ _) (B.comp₁ v1 (B.comp₁ v2 β)))
          (B.hcomp (B.id₂ α) (B.hcomp (B.id₂ (B.id₁ _))
            (B.vcomp (B.hcomp (B.id₂ v1)
              (B.vcomp (B.hcomp mL_inv (B.id₂ β))
                (B.vcomp (B.vcomp (B.leftUnitorInv β) (B.rightUnitorHom β)) (B.hcomp (B.id₂ β) mR))))
              (B.assocHom v1 β u1))))))
    let r3_b := B.hcomp (B.id₂ (B.id₁ _))
      (B.vcomp (B.hcomp (B.vcomp (B.rightUnitorHom α)
          (B.hcomp (B.id₂ α) (B.vcomp (B.leftUnitorHom (B.id₁ _)) (B.hcomp nL mL)))) (B.id₂ β))
        (B.vcomp (B.assocInv α (B.comp₁ v1 v2) β) (B.hcomp (B.id₂ α) (B.assocInv v1 v2 β))))
    (TrihomomorphismPre.id T).unitCohRHS g f =
      B.vcomp (B.hcomp (B.id₂ (T.id₂ (T.comp₁ g f))) (T.muHom g f))
        (B.vcomp r3_b (B.vcomp r2_b (B.vcomp r1_b r0_b))) := by
  intro B u1 u2 nR mR α β v1 v2 nL nL_inv mL mL_inv r0_b r1_b r2_b r3_b
  dsimp only [TrihomomorphismPre.unitCohRHS, TrihomomorphismPre.id, TrihomomorphismData.id,
    TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
    TrihomomorphismData.χ₂, TrihomomorphismData.ι₂, unitToIdCompEquiv, compProdIdEquiv,
    Pseudofunctor.id, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (T.id₂ (T.comp₁ g f))) (T.muHom g f))]
  congr 1
  · dsimp only [r3_b]
    rw [B.interchange, B.id_vcomp]
    congr 1; congr 1; congr 1; congr 1
    exact comp2L_merge_idTrimR T g (T.leftUnitor₂ f)
  · congr 1
    · dsimp only [r2_b]
      congr 1; congr 1
      · congr 1
        have hcid : T.comp₃ (T.id₃ (T.id₂ g)) (T.id₃ (T.leftUnitor₂ f)) =
            T.id₃ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) :=
          (T.comp a b c).map_id₂ (a := (g, T.comp₁ (T.id₁ b) f)) (b := (g, f)) (T.id₂ g, T.leftUnitor₂ f)
        change B.vcomp (B.hcomp (B.id₂ (T.id₂ (T.comp₁ g f))) (T.comp₃ (T.id₃ (T.id₂ g)) (T.id₃ (T.leftUnitor₂ f)))) _ = _
        rw [hcid]
        dsimp only [GPSTricategoryData.id₃, PseudonaturalTrans.id]
        rw [B.hcomp_id, B.id_vcomp]
      · congr 1; congr 1; congr 1; congr 1; congr 1
        exact assoc_natHom_id T g (T.id₁ b) f
    · congr 1
      dsimp only [r0_b]
      rw [B.hcomp_id, B.vcomp_id]

/-- Middle-unit coherence RHS for `TrihomomorphismPre.id T`. -/
private theorem id_unit_coh_rhs (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a c
    let u3 := T.id₂ (T.comp₁ (T.comp₁ g (T.id₁ b)) f)
    let nR := (T.comp a b c).mapIdInv (T.comp₁ g (T.id₁ b), f)
    let mR := T.vcomp₃ ((T.comp a b c).mapIdInv (T.comp₁ g (T.id₁ b), f))
      (T.comp₃ ((T.comp b b c).mapIdInv (g, T.id₁ b)) (T.id₃ (T.id₂ f)))
    let φ_unit := T.vcomp₃ (B.leftUnitorHom u3) (T.hcomp₃ nR mR)
    (TrihomomorphismPre.id T).unitCohRHS g f =
      B.vcomp (B.leftUnitorInv (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)))
        (B.vcomp (T.muHom g f)
          (B.vcomp (B.rightUnitorHom (T.muSrc g f))
            (B.hcomp (B.id₂ (T.muSrc g f))
              (B.vcomp (B.leftUnitorHom u3) (B.hcomp (B.id₂ u3) φ_unit))))) := by
  intro B u3 nR mR φ_unit
  let u1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ (T.id₁ b))) (T.id₂ f)
  let u2 := T.comp₂ (T.id₂ (T.comp₁ g (T.id₁ b))) (T.id₂ f)
  let α := T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)
  let β := T.assoc₂ g (T.id₁ b) f
  let v1 := T.comp₂ (T.id₂ g) (T.id₂ (T.comp₁ (T.id₁ b) f))
  let v2 := T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ f))
  let nL := (T.comp a b c).mapIdInv (g, T.comp₁ (T.id₁ b) f)
  let nL_inv := (T.comp a b c).mapIdHom (g, T.comp₁ (T.id₁ b) f)
  let mL := B.vcomp ((T.comp a b c).mapIdInv (g, T.comp₁ (T.id₁ b) f))
    (T.comp₃ (T.id₃ (T.id₂ g)) ((T.comp a b b).mapIdInv (T.id₁ b, f)))
  let mL_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ g)) ((T.comp a b b).mapIdHom (T.id₁ b, f)))
    ((T.comp a b c).mapIdHom (g, T.comp₁ (T.id₁ b) f))
  have hnL : B.vcomp nL nL_inv = B.id₂ (T.id₂ (T.comp₁ g (T.comp₁ (T.id₁ b) f))) :=
    (T.comp a b c).mapId_inv_hom (g, T.comp₁ (T.id₁ b) f)
  have hmL : B.vcomp mL mL_inv = B.id₂ (T.id₂ (T.comp₁ g (T.comp₁ (T.id₁ b) f))) := by
    dsimp only [mL, mL_inv, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp a b c).mapHom2 _), ← (T.comp a b c).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom b c).id_vcomp, (T.comp a b b).mapId_inv_hom, (T.comp a b c).map_id₂,
        B.id_vcomp, (T.comp a b c).mapId_inv_hom]
  have hstep := id_unit_coh_rhs_step T g f
  have hcol := bicat_unit_rhs_collapse B α β u1 u2 v1 v2 nL nL_inv hnL mL mL_inv hmL nR mR
  have hnat : B.vcomp (B.hcomp (B.id₂ (T.id₂ (T.comp₁ g f))) (T.muHom g f)) (B.leftUnitorInv (B.comp₁ α β)) =
      B.vcomp (B.leftUnitorInv (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f))) (T.muHom g f) :=
    B.leftUnitorInv_natural (T.muHom g f)
  rw [hstep, hcol, ← B.vcomp_assoc, hnat, B.vcomp_assoc]

/-- Middle-unit coherence for `TrihomomorphismPre.id T`. -/
private theorem id_unit_coh (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (TrihomomorphismPre.id T).unitCohLHS g f = (TrihomomorphismPre.id T).unitCohRHS g f :=
  (id_unit_coh_lhs T g f).trans (id_unit_coh_rhs T g f).symm

/-! ### Associativity Coherence for `Trihomomorphism.id T` -/

/-- `comp2NatL` on identity 2-cells with `λ⁻¹ ∘ ρ` collapses to the identity 3-cell. -/
private theorem comp2NatL_id_id_eq_id (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.comp2NatL (T.id₂ f) (T.id₂ f) (T.id₂ g) (T.id₂ f) (T.id₂ f)
      (T.vcomp₃ ((T.hom a b).leftUnitorInv (T.id₂ f)) ((T.hom a b).rightUnitorHom (T.id₂ f))) =
    T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.id₂ f)) (T.comp₂ (T.id₂ g) (T.id₂ f))) := by
  dsimp only [GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  rw [(T.hom b c).leftUnitor_id_eq_rightUnitor_id g, (T.hom b c).rightUnitor_inv_hom,
      ← (T.hom a b).leftUnitor_id_eq_rightUnitor_id f, (T.hom a b).leftUnitor_inv_hom,
      (T.comp a b c).map_id₂, (T.hom a c).id_vcomp, (T.comp a b c).mapComp_inv_hom]

/-- Right-whiskered `idTrimLInv` collapses directly via `leftUnitorInv` and two `mapIdHom`s. -/
private theorem comp2R_split_idTrimLInv (T : GPSTricategory) {a b c d : T.Obj}
    {g₁ : T.Hom₁ c d} {g₂ : T.Hom₁ b c} {k : T.Hom₁ b d}
    (θ : T.Hom₂ k (T.comp₁ g₁ g₂)) (f : T.Hom₁ a b) :
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (T.comp₁ g₁ g₂)) (T.id₂ f)))
        (T.comp2R_split (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ f))
      (T.vcomp₃
        (T.comp2R_split (T.id₂ (T.comp₁ g₁ g₂)) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ) f)
        (T.comp₃ (idTrimLInv T θ) (T.id₃ (T.id₂ f)))) =
    T.vcomp₃
      (T.hcomp₃ ((T.comp a b d).mapIdHom (T.comp₁ g₁ g₂, f))
        (T.id₃ (T.vcomp₂ (T.comp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) (T.id₂ f)) (T.comp₂ θ (T.id₂ f)))))
      (T.vcomp₃
        ((T.hom a d).leftUnitorInv
          (T.vcomp₂ (T.comp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) (T.id₂ f)) (T.comp₂ θ (T.id₂ f))))
        (T.vcomp₃
          (T.hcomp₃
            (T.vcomp₃ (T.comp₃ ((T.comp b c d).mapIdHom (g₁, g₂)) (T.id₃ (T.id₂ f)))
              ((T.comp a b d).mapIdHom (T.comp₁ g₁ g₂, f)))
            (T.id₃ (T.comp₂ θ (T.id₂ f))))
          ((T.hom a d).leftUnitorInv (T.comp₂ θ (T.id₂ f))))) := by
  dsimp only [idTrimLInv, GPSTricategoryPre.comp2R_split, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  have hL1 := pf_map_leftUnitorInv_inv (T.comp a b d)
    (a := (k, f)) (b := (T.comp₁ g₁ g₂, f))
    (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ, T.id₂ f)
  have hL2 := pf_map_leftUnitorInv_inv (T.comp a b d)
    (a := (k, f)) (b := (T.comp₁ g₁ g₂, f)) (θ, T.id₂ f)
  dsimp only [Bicategory.prod] at hL1 hL2
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.comp a b d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom b d).id_vcomp, (T.hom a b).vcomp_id]
  have hfactor1 :
      (T.comp a b d).mapHom2
        ((T.hom b d).vcomp ((T.hom b d).leftUnitorInv (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ))
          ((T.hom b d).vcomp ((T.hom b d).hcomp ((T.comp b c d).mapIdHom (g₁, g₂)) ((T.hom b d).id₂ θ))
            ((T.hom b d).leftUnitorInv θ)),
         (T.hom a b).leftUnitorInv (T.id₂ f)) =
      (T.hom a d).vcomp
        ((T.comp a b d).mapHom2 (a := (k, f)) (b := (T.comp₁ g₁ g₂, f))
          (f := (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ, T.id₂ f))
          (g := ((T.hom b d).comp₁ (T.id₂ (T.comp₁ g₁ g₂)) (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ),
                 (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          ((T.hom b d).leftUnitorInv (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ),
           (T.hom a b).leftUnitorInv (T.id₂ f)))
        ((T.comp a b d).mapHom2 (a := (k, f)) (b := (T.comp₁ g₁ g₂, f))
          (f := (θ, T.id₂ f))
          (g := (T.vcomp₂ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ, T.id₂ f))
          ((T.hom b d).vcomp ((T.hom b d).hcomp ((T.comp b c d).mapIdHom (g₁, g₂)) ((T.hom b d).id₂ θ))
            ((T.hom b d).leftUnitorInv θ),
           (T.hom a b).id₂ (T.id₂ f))) := by
    rw [← (T.comp a b d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom a b).vcomp_id]
  rw [hfactor1, ← (T.hom a d).vcomp_assoc ((T.comp a b d).mapCompInv _ _), hL1]
  simp only [Bicategory.vcomp_assoc]
  have hswap : ∀ {u₁ v₁ w₁ : (T.hom a d).Obj}
      {p₁ p₂ : (T.hom a d).Hom v₁ w₁} {q₁ q₂ : (T.hom a d).Hom u₁ v₁}
      (η : (T.hom a d).Hom2 p₁ p₂) (ξ : (T.hom a d).Hom2 q₁ q₂),
      (T.hom a d).vcomp ((T.hom a d).hcomp ((T.hom a d).id₂ p₂) ξ) ((T.hom a d).hcomp η ((T.hom a d).id₂ q₁)) =
      (T.hom a d).vcomp ((T.hom a d).hcomp η ((T.hom a d).id₂ q₂)) ((T.hom a d).hcomp ((T.hom a d).id₂ p₁) ξ) := by
    intro _ _ _ _ _ _ _ η ξ
    rw [(T.hom a d).interchange, (T.hom a d).id_vcomp, (T.hom a d).vcomp_id,
        (T.hom a d).interchange, (T.hom a d).vcomp_id, (T.hom a d).id_vcomp]
  rw [← (T.hom a d).vcomp_assoc ((T.hom a d).hcomp ((T.hom a d).id₂ _) _),
      hswap ((T.comp a b d).mapIdHom (T.comp₁ g₁ g₂, f)) _, (T.hom a d).vcomp_assoc]
  congr 1
  rw [← (T.hom a d).vcomp_assoc ((T.hom a d).hcomp ((T.hom a d).id₂ ((T.hom a d).id₁ _)) _),
      (T.hom a d).leftUnitorInv_natural, (T.hom a d).vcomp_assoc]
  congr 1
  rw [(T.hom a d).vcomp_assoc, ← (T.comp a b d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom b d).id_vcomp, (T.hom a b).vcomp_id]
  have hfactor2 :
      (T.comp a b d).mapHom2
        ((T.hom b d).vcomp ((T.hom b d).hcomp ((T.comp b c d).mapIdHom (g₁, g₂)) ((T.hom b d).id₂ θ))
          ((T.hom b d).leftUnitorInv θ),
         (T.hom a b).leftUnitorInv (T.id₂ f)) =
      (T.hom a d).vcomp
        ((T.comp a b d).mapHom2 (a := (k, f)) (b := (T.comp₁ g₁ g₂, f))
          (f := ((T.hom b d).comp₁ (T.id₂ (T.comp₁ g₁ g₂)) θ, (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          (g := ((T.hom b d).comp₁ (T.comp₂ (T.id₂ g₁) (T.id₂ g₂)) θ, (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          ((T.hom b d).hcomp ((T.comp b c d).mapIdHom (g₁, g₂)) ((T.hom b d).id₂ θ),
           (T.hom a b).hcomp ((T.hom a b).id₂ (T.id₂ f)) ((T.hom a b).id₂ (T.id₂ f))))
        ((T.comp a b d).mapHom2 (a := (k, f)) (b := (T.comp₁ g₁ g₂, f))
          (f := (θ, T.id₂ f))
          (g := ((T.hom b d).comp₁ (T.id₂ (T.comp₁ g₁ g₂)) θ, (T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)))
          ((T.hom b d).leftUnitorInv θ, (T.hom a b).leftUnitorInv (T.id₂ f))) := by
    rw [← (T.comp a b d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom a b).hcomp_id, (T.hom a b).id_vcomp]
  rw [hfactor2, ← (T.hom a d).vcomp_assoc,
      ← (T.comp a b d).mapCompInv_natural
        (a := (k, f)) (b := (T.comp₁ g₁ g₂, f)) (c := (T.comp₁ g₁ g₂, f))
        (g₁ := (T.id₂ (T.comp₁ g₁ g₂), T.id₂ f)) (g₂ := (T.comp₂ (T.id₂ g₁) (T.id₂ g₂), T.id₂ f))
        (f₁ := (θ, T.id₂ f)) (f₂ := (θ, T.id₂ f))
        ((T.comp b c d).mapIdHom (g₁, g₂), (T.hom a b).id₂ (T.id₂ f))
        ((T.hom b d).id₂ θ, (T.hom a b).id₂ (T.id₂ f)),
      (T.comp a b d).map_id₂, (T.hom a d).vcomp_assoc, hL2,
      ← (T.hom a d).vcomp_assoc, (T.hom a d).interchange, (T.hom a d).id_vcomp]

/-- Left-whiskered `idTrimLInv` collapses directly via `leftUnitorInv` and two `mapIdHom`s. -/
private theorem comp2L_split_idTrimLInv (T : GPSTricategory) {a b c d : T.Obj}
    (g : T.Hom₁ c d) {f₁ : T.Hom₁ b c} {f₂ : T.Hom₁ a b} {k : T.Hom₁ a c}
    (θ : T.Hom₂ k (T.comp₁ f₁ f₂)) :
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ g) (T.id₂ (T.comp₁ f₁ f₂))))
        (T.comp2L_split g (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ))
      (T.vcomp₃
        (T.comp2L_split g (T.id₂ (T.comp₁ f₁ f₂)) (T.vcomp₂ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ))
        (T.comp₃ (T.id₃ (T.id₂ g)) (idTrimLInv T θ))) =
    T.vcomp₃
      (T.hcomp₃ ((T.comp a c d).mapIdHom (g, T.comp₁ f₁ f₂))
        (T.id₃ (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f₁) (T.id₂ f₂))) (T.comp₂ (T.id₂ g) θ))))
      (T.vcomp₃
        ((T.hom a d).leftUnitorInv
          (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f₁) (T.id₂ f₂))) (T.comp₂ (T.id₂ g) θ)))
        (T.vcomp₃
          (T.hcomp₃
            (T.vcomp₃ (T.comp₃ (T.id₃ (T.id₂ g)) ((T.comp a b c).mapIdHom (f₁, f₂)))
              ((T.comp a c d).mapIdHom (g, T.comp₁ f₁ f₂)))
            (T.id₃ (T.comp₂ (T.id₂ g) θ)))
          ((T.hom a d).leftUnitorInv (T.comp₂ (T.id₂ g) θ)))) := by
  dsimp only [idTrimLInv, GPSTricategoryPre.comp2L_split, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  have hL1 := pf_map_leftUnitorInv_inv (T.comp a c d)
    (a := (g, k)) (b := (g, T.comp₁ f₁ f₂))
    (T.id₂ g, T.vcomp₂ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ)
  have hL2 := pf_map_leftUnitorInv_inv (T.comp a c d)
    (a := (g, k)) (b := (g, T.comp₁ f₁ f₂)) (T.id₂ g, θ)
  dsimp only [Bicategory.prod] at hL1 hL2
  simp only [Bicategory.vcomp_assoc]
  rw [← (T.comp a c d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom a c).id_vcomp, (T.hom c d).vcomp_id]
  have hfactor1 :
      (T.comp a c d).mapHom2
        ((T.hom c d).leftUnitorInv (T.id₂ g),
         (T.hom a c).vcomp ((T.hom a c).leftUnitorInv (T.vcomp₂ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ))
          ((T.hom a c).vcomp ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (f₁, f₂)) ((T.hom a c).id₂ θ))
            ((T.hom a c).leftUnitorInv θ))) =
      (T.hom a d).vcomp
        ((T.comp a c d).mapHom2 (a := (g, k)) (b := (g, T.comp₁ f₁ f₂))
          (f := (T.id₂ g, T.vcomp₂ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ))
          (g := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g),
                 (T.hom a c).comp₁ (T.id₂ (T.comp₁ f₁ f₂)) (T.vcomp₂ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ)))
          ((T.hom c d).leftUnitorInv (T.id₂ g),
           (T.hom a c).leftUnitorInv (T.vcomp₂ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ)))
        ((T.comp a c d).mapHom2 (a := (g, k)) (b := (g, T.comp₁ f₁ f₂))
          (f := (T.id₂ g, θ))
          (g := (T.id₂ g, T.vcomp₂ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ))
          ((T.hom c d).id₂ (T.id₂ g),
           (T.hom a c).vcomp ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (f₁, f₂)) ((T.hom a c).id₂ θ))
            ((T.hom a c).leftUnitorInv θ))) := by
    rw [← (T.comp a c d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom c d).vcomp_id]
  rw [hfactor1, ← (T.hom a d).vcomp_assoc ((T.comp a c d).mapCompInv _ _), hL1]
  simp only [Bicategory.vcomp_assoc]
  have hswap : ∀ {u₁ v₁ w₁ : (T.hom a d).Obj}
      {p₁ p₂ : (T.hom a d).Hom v₁ w₁} {q₁ q₂ : (T.hom a d).Hom u₁ v₁}
      (η : (T.hom a d).Hom2 p₁ p₂) (ξ : (T.hom a d).Hom2 q₁ q₂),
      (T.hom a d).vcomp ((T.hom a d).hcomp ((T.hom a d).id₂ p₂) ξ) ((T.hom a d).hcomp η ((T.hom a d).id₂ q₁)) =
      (T.hom a d).vcomp ((T.hom a d).hcomp η ((T.hom a d).id₂ q₂)) ((T.hom a d).hcomp ((T.hom a d).id₂ p₁) ξ) := by
    intro _ _ _ _ _ _ _ η ξ
    rw [(T.hom a d).interchange, (T.hom a d).id_vcomp, (T.hom a d).vcomp_id,
        (T.hom a d).interchange, (T.hom a d).vcomp_id, (T.hom a d).id_vcomp]
  rw [← (T.hom a d).vcomp_assoc ((T.hom a d).hcomp ((T.hom a d).id₂ _) _),
      hswap ((T.comp a c d).mapIdHom (g, T.comp₁ f₁ f₂)) _, (T.hom a d).vcomp_assoc]
  congr 1
  rw [← (T.hom a d).vcomp_assoc ((T.hom a d).hcomp ((T.hom a d).id₂ ((T.hom a d).id₁ _)) _),
      (T.hom a d).leftUnitorInv_natural, (T.hom a d).vcomp_assoc]
  congr 1
  rw [(T.hom a d).vcomp_assoc, ← (T.comp a c d).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom a c).id_vcomp, (T.hom c d).vcomp_id]
  have hfactor2 :
      (T.comp a c d).mapHom2
        ((T.hom c d).leftUnitorInv (T.id₂ g),
         (T.hom a c).vcomp ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (f₁, f₂)) ((T.hom a c).id₂ θ))
          ((T.hom a c).leftUnitorInv θ)) =
      (T.hom a d).vcomp
        ((T.comp a c d).mapHom2 (a := (g, k)) (b := (g, T.comp₁ f₁ f₂))
          (f := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ (T.id₂ (T.comp₁ f₁ f₂)) θ))
          (g := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ (T.comp₂ (T.id₂ f₁) (T.id₂ f₂)) θ))
          ((T.hom c d).hcomp ((T.hom c d).id₂ (T.id₂ g)) ((T.hom c d).id₂ (T.id₂ g)),
           (T.hom a c).hcomp ((T.comp a b c).mapIdHom (f₁, f₂)) ((T.hom a c).id₂ θ)))
        ((T.comp a c d).mapHom2 (a := (g, k)) (b := (g, T.comp₁ f₁ f₂))
          (f := (T.id₂ g, θ))
          (g := ((T.hom c d).comp₁ (T.id₂ g) (T.id₂ g), (T.hom a c).comp₁ (T.id₂ (T.comp₁ f₁ f₂)) θ))
          ((T.hom c d).leftUnitorInv (T.id₂ g), (T.hom a c).leftUnitorInv θ)) := by
    rw [← (T.comp a c d).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom c d).hcomp_id, (T.hom c d).id_vcomp]
  rw [hfactor2, ← (T.hom a d).vcomp_assoc,
      ← (T.comp a c d).mapCompInv_natural
        (a := (g, k)) (b := (g, T.comp₁ f₁ f₂)) (c := (g, T.comp₁ f₁ f₂))
        (g₁ := (T.id₂ g, T.id₂ (T.comp₁ f₁ f₂))) (g₂ := (T.id₂ g, T.comp₂ (T.id₂ f₁) (T.id₂ f₂)))
        (f₁ := (T.id₂ g, θ)) (f₂ := (T.id₂ g, θ))
        ((T.hom c d).id₂ (T.id₂ g), (T.comp a b c).mapIdHom (f₁, f₂))
        ((T.hom c d).id₂ (T.id₂ g), (T.hom a c).id₂ θ),
      (T.comp a c d).map_id₂, (T.hom a d).vcomp_assoc, hL2,
      ← (T.hom a d).vcomp_assoc, (T.hom a d).interchange, (T.hom a d).id_vcomp]

private theorem bicat_leftUnitorInv_comp (B : Bicategory) {x y z : B.Obj}
    (α : B.Hom y z) (β : B.Hom x y) :
    B.vcomp (B.assocHom (B.id₁ z) α β) (B.hcomp (B.leftUnitorInv α) (B.id₂ β)) =
    B.leftUnitorInv (B.comp₁ α β) := by
  have hl := congrArg (fun t =>
    B.vcomp (B.assocHom (B.id₁ z) α β) (B.vcomp (B.hcomp (B.leftUnitorInv α) (B.id₂ β))
      (B.vcomp t (B.leftUnitorInv (B.comp₁ α β))))) (B.leftUnitor_comp α β)
  simp only [B.vcomp_assoc] at hl
  rw [B.leftUnitor_hom_inv, B.vcomp_id,
      ← B.vcomp_assoc (B.hcomp (B.leftUnitorInv α) (B.id₂ β)) (B.hcomp (B.leftUnitorHom α) (B.id₂ β)),
      B.interchange, B.leftUnitor_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.assocHom (B.id₁ z) α β), B.assoc_hom_inv, B.id_vcomp] at hl
  exact hl

private theorem bicat_assoc_lhs_inner (B : Bicategory) {x y : B.Obj}
    (α₂ : B.Hom x y) (w : B.Hom y y) (wL : B.Hom2 w (B.id₁ y)) :
    B.vcomp (B.vcomp (B.leftUnitorHom α₂) (B.hcomp wL (B.id₂ α₂)))
      (B.vcomp (B.leftUnitorHom (B.comp₁ w α₂))
        (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)) (B.id₂ (B.comp₁ w α₂)))
          (B.assocInv (B.id₁ y) w (B.comp₁ w α₂)))) =
    B.vcomp
      (B.vcomp (B.leftUnitorHom α₂)
        (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp wL wL)) (B.id₂ α₂))
          (B.assocInv w w α₂)))
      (B.leftUnitorHom (B.comp₁ w (B.comp₁ w α₂))) := by
  have hmid :
      B.vcomp (B.hcomp wL (B.id₂ α₂))
        (B.vcomp (B.leftUnitorHom (B.comp₁ w α₂)) (B.hcomp wL (B.id₂ (B.comp₁ w α₂)))) =
      B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp wL wL)) (B.id₂ α₂))
        (B.assocInv w w α₂) := by
    have hsp : B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp wL wL)) (B.id₂ α₂) =
        B.vcomp (B.hcomp (B.leftUnitorHom (B.id₁ y)) (B.id₂ α₂)) (B.hcomp (B.hcomp wL wL) (B.id₂ α₂)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp, B.vcomp_assoc, B.assocInv_natural wL wL (B.id₂ α₂),
        ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom (B.id₁ y)) (B.id₂ α₂)), ← B.leftUnitor_comp (B.id₁ y) α₂]
    have hsp2 : B.hcomp wL (B.hcomp wL (B.id₂ α₂)) =
        B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) (B.hcomp wL (B.id₂ α₂))) (B.hcomp wL (B.id₂ (B.comp₁ w α₂))) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id]
    rw [hsp2, ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ (B.id₁ y) α₂)),
    ← B.leftUnitor_natural (B.hcomp wL (B.id₂ α₂)), ← B.vcomp_assoc]
  rw [← B.leftUnitor_natural wL]
  have hsp : B.hcomp (B.vcomp wL (B.leftUnitorHom w)) (B.id₂ (B.comp₁ w α₂)) =
      B.vcomp (B.hcomp wL (B.id₂ (B.comp₁ w α₂))) (B.hcomp (B.leftUnitorHom w) (B.id₂ (B.comp₁ w α₂))) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsp]
  simp only [B.vcomp_assoc]
  rw [← B.leftUnitor_comp w (B.comp₁ w α₂)]
  have hmid' := congrArg (fun t => B.vcomp t (B.leftUnitorHom (B.comp₁ w (B.comp₁ w α₂)))) hmid
  simp only [B.vcomp_assoc] at hmid' ⊢
  rw [hmid']

private theorem bicat_assoc_lhs_top (B : Bicategory) {x y z : B.Obj}
    (α₁ : B.Hom y z) (α₂ : B.Hom x y)
    (w : B.Hom y y) (wL : B.Hom2 w (B.id₁ y))
    (v₁ v₂ : B.Hom z z)
    (nL_inv : B.Hom2 (B.id₁ z) v₁) (mL_inv : B.Hom2 (B.id₁ z) v₂) :
    let natR_b := B.vcomp (B.hcomp mL_inv (B.id₂ α₁))
      (B.vcomp (B.vcomp (B.leftUnitorInv α₁) (B.rightUnitorHom α₁)) (B.hcomp (B.id₂ α₁) wL))
    let p5_b := B.hcomp (B.id₂ (B.id₁ z))
      (B.vcomp (B.hcomp (B.id₂ v₁)
        (B.vcomp (B.assocHom v₂ α₁ α₂)
          (B.vcomp (B.hcomp natR_b (B.id₂ α₂)) (B.assocInv α₁ w α₂))))
        (B.assocHom v₁ α₁ (B.comp₁ w α₂)))
    let p4L_b := B.vcomp (B.assocHom (B.id₁ z) (B.comp₁ v₁ α₁) (B.comp₁ w α₂))
      (B.hcomp (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁)))
        (B.id₂ (B.comp₁ w α₂)))
    B.vcomp p5_b p4L_b =
    B.vcomp
      (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ (B.comp₁ v₂ (B.comp₁ α₁ α₂))))
        (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ (B.comp₁ α₁ α₂))))
          (B.vcomp (B.leftUnitorInv (B.comp₁ v₂ (B.comp₁ α₁ α₂)))
            (B.vcomp (B.hcomp mL_inv (B.id₂ (B.comp₁ α₁ α₂))) (B.leftUnitorInv (B.comp₁ α₁ α₂))))))
      (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom α₂) (B.hcomp wL (B.id₂ α₂)))) := by
  intro natR_b p5_b p4L_b
  let φw := B.vcomp (B.leftUnitorHom α₂) (B.hcomp wL (B.id₂ α₂))
  let X := B.vcomp (B.hcomp mL_inv (B.id₂ (B.comp₁ α₁ α₂))) (B.leftUnitorInv (B.comp₁ α₁ α₂))
  have hinner :
      B.vcomp (B.assocHom v₂ α₁ α₂)
        (B.vcomp (B.hcomp natR_b (B.id₂ α₂)) (B.assocInv α₁ w α₂)) =
      B.vcomp X (B.hcomp (B.id₂ α₁) φw) := by
    dsimp only [natR_b, X, φw]
    have hsp : B.hcomp (B.vcomp (B.hcomp mL_inv (B.id₂ α₁))
        (B.vcomp (B.vcomp (B.leftUnitorInv α₁) (B.rightUnitorHom α₁)) (B.hcomp (B.id₂ α₁) wL))) (B.id₂ α₂) =
        B.vcomp (B.hcomp (B.hcomp mL_inv (B.id₂ α₁)) (B.id₂ α₂))
          (B.vcomp (B.hcomp (B.leftUnitorInv α₁) (B.id₂ α₂))
            (B.vcomp (B.hcomp (B.rightUnitorHom α₁) (B.id₂ α₂))
              (B.hcomp (B.hcomp (B.id₂ α₁) wL) (B.id₂ α₂)))) := by
      simp only [B.vcomp_assoc]
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hsp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom v₂ α₁ α₂),
        ← B.assoc_natural mL_inv (B.id₂ α₁) (B.id₂ α₂), B.hcomp_id α₁ α₂]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom (B.id₁ z) α₁ α₂), bicat_leftUnitorInv_comp B α₁ α₂]
    rw [B.assocInv_natural (B.id₂ α₁) wL (B.id₂ α₂)]
    have htri : B.vcomp (B.hcomp (B.rightUnitorHom α₁) (B.id₂ α₂)) (B.assocInv α₁ (B.id₁ y) α₂) =
        B.hcomp (B.id₂ α₁) (B.leftUnitorHom α₂) := by
      have ht := congrArg (fun t => B.vcomp t (B.assocInv α₁ (B.id₁ y) α₂)) (B.triangle α₁ α₂)
      rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
      exact ht.symm
    rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom α₁) (B.id₂ α₂)), htri,
        B.interchange, B.id_vcomp]
  dsimp only [p5_b, p4L_b]
  rw [hinner]
  have hsp1 : B.hcomp (B.id₂ v₁) (B.vcomp X (B.hcomp (B.id₂ α₁) φw)) =
      B.vcomp (B.hcomp (B.id₂ v₁) X) (B.hcomp (B.id₂ v₁) (B.hcomp (B.id₂ α₁) φw)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsp1, B.vcomp_assoc,
      B.assoc_natural (B.id₂ v₁) (B.id₂ α₁) φw, B.hcomp_id v₁ α₁]
  have hsp2 : B.hcomp (B.id₂ (B.id₁ z))
      (B.vcomp (B.hcomp (B.id₂ v₁) X) (B.vcomp (B.assocHom v₁ α₁ α₂) (B.hcomp (B.id₂ (B.comp₁ v₁ α₁)) φw))) =
      B.vcomp (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ v₁) X))
        (B.vcomp (B.hcomp (B.id₂ (B.id₁ z)) (B.assocHom v₁ α₁ α₂))
          (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ (B.comp₁ v₁ α₁)) φw))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hsp2]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ (B.comp₁ v₁ α₁)) φw)),
      B.assoc_natural (B.id₂ (B.id₁ z)) (B.id₂ (B.comp₁ v₁ α₁)) φw, B.hcomp_id (B.id₁ z) (B.comp₁ v₁ α₁)]
  simp only [B.vcomp_assoc]
  have hswap : ∀ {p₁ p₂ : B.Hom y z} {q₁ q₂ : B.Hom x y}
      (η : B.Hom2 p₁ p₂) (ξ : B.Hom2 q₁ q₂),
      B.vcomp (B.hcomp (B.id₂ p₂) ξ) (B.hcomp η (B.id₂ q₁)) =
      B.vcomp (B.hcomp η (B.id₂ q₂)) (B.hcomp (B.id₂ p₁) ξ) := by
    intro _ _ _ _ η ξ
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  rw [hswap (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁))) φw]
  rw [← B.vcomp_assoc (B.assocHom (B.id₁ z) (B.comp₁ v₁ α₁) α₂)]
  have hsp3 : B.hcomp (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁))) (B.id₂ α₂) =
      B.vcomp (B.hcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.id₂ α₂))
        (B.vcomp (B.hcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.id₂ α₂)) (B.hcomp (B.leftUnitorInv α₁) (B.id₂ α₂))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hsp3]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocHom (B.id₁ z) (B.comp₁ v₁ α₁) α₂),
      bicat_leftUnitorInv_comp B (B.comp₁ v₁ α₁) α₂,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) (B.assocHom v₁ α₁ α₂)),
      B.leftUnitorInv_natural (B.assocHom v₁ α₁ α₂)]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocHom v₁ α₁ α₂),
      ← B.assoc_natural nL_inv (B.id₂ α₁) (B.id₂ α₂), B.hcomp_id α₁ α₂]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocHom (B.id₁ z) α₁ α₂), bicat_leftUnitorInv_comp B α₁ α₂]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ v₁) X)),
      B.leftUnitorInv_natural (B.hcomp (B.id₂ v₁) X)]
  simp only [B.vcomp_assoc]
  have hswX : B.vcomp (B.hcomp (B.id₂ v₁) X) (B.hcomp nL_inv (B.id₂ (B.comp₁ α₁ α₂))) =
      B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ (B.comp₁ α₁ α₂)))) (B.hcomp (B.id₂ (B.id₁ z)) X) := by
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ v₁) X), hswX]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) X), B.leftUnitorInv_natural X]
  dsimp only [X, φw]
  simp only [B.vcomp_assoc]

/-- Pure bicategory assembly for `assocCohLHS`: collapses `p5 • p4 • p3 • p2 • assocHom`
to `insert3L (α₁ • α₂) ∘ trim3R (α₁ • α₂)`. -/
private theorem bicat_assoc_lhs_collapse (B : Bicategory) {x y z : B.Obj}
    (α₁ : B.Hom y z) (α₂ : B.Hom x y)
    (u₁ u₂ : B.Hom x x) (w : B.Hom y y) (v₁ v₂ : B.Hom z z)
    (wL : B.Hom2 w (B.id₁ y)) (wL_inv : B.Hom2 (B.id₁ y) w)
    (hwL : B.vcomp wL wL_inv = B.id₂ (B.id₁ y))
    (nL_inv : B.Hom2 (B.id₁ z) v₁) (mL_inv : B.Hom2 (B.id₁ z) v₂)
    (nR : B.Hom2 u₂ (B.id₁ x)) (mR : B.Hom2 u₁ (B.id₁ x)) :
    let natR_b := B.vcomp (B.hcomp mL_inv (B.id₂ α₁))
      (B.vcomp (B.vcomp (B.leftUnitorInv α₁) (B.rightUnitorHom α₁)) (B.hcomp (B.id₂ α₁) wL))
    let p5_b := B.hcomp (B.id₂ (B.id₁ z))
      (B.vcomp (B.hcomp (B.id₂ v₁)
        (B.vcomp (B.assocHom v₂ α₁ α₂)
          (B.vcomp (B.hcomp natR_b (B.id₂ α₂)) (B.assocInv α₁ w α₂))))
        (B.assocHom v₁ α₁ (B.comp₁ w α₂)))
    let p4_b := B.vcomp (B.assocHom (B.id₁ z) (B.comp₁ v₁ α₁) (B.comp₁ w α₂))
      (B.hcomp
        (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁)))
          (B.vcomp (B.rightUnitorHom α₁) (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)))))
        (B.id₂ (B.comp₁ w α₂)))
    let r2_b := B.vcomp (B.hcomp (B.id₂ w)
      (B.vcomp (B.hcomp wL_inv (B.id₂ α₂))
        (B.vcomp (B.vcomp (B.leftUnitorInv α₂) (B.rightUnitorHom α₂)) (B.hcomp (B.id₂ α₂) mR))))
      (B.assocHom w α₂ u₁)
    let p3_b := B.vcomp (B.assocInv α₁ (B.comp₁ (B.id₁ y) w) (B.comp₁ w α₂))
      (B.hcomp (B.id₂ α₁)
        (B.vcomp (B.assocInv (B.id₁ y) w (B.comp₁ w α₂)) (B.hcomp (B.id₂ (B.id₁ y)) r2_b)))
    let r1_b := B.vcomp (B.assocHom (B.id₁ y) (B.comp₁ w α₂) u₁)
      (B.vcomp (B.hcomp (B.vcomp
        (B.vcomp (B.leftUnitorInv (B.comp₁ w α₂)) (B.vcomp (B.hcomp wL_inv (B.id₂ α₂)) (B.leftUnitorInv α₂)))
        (B.vcomp (B.rightUnitorHom α₂) (B.hcomp (B.id₂ α₂) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) nR)))))
        (B.id₂ u₁))
        (B.vcomp (B.assocInv α₂ (B.comp₁ (B.id₁ x) u₂) u₁) (B.hcomp (B.id₂ α₂) (B.assocInv (B.id₁ x) u₂ u₁))))
    let p2_b := B.hcomp (B.id₂ α₁) r1_b
    let p1_b := B.assocHom α₁ α₂ (B.comp₁ (B.id₁ x) (B.comp₁ u₂ u₁))
    B.vcomp p5_b (B.vcomp p4_b (B.vcomp p3_b (B.vcomp p2_b p1_b))) =
    B.vcomp
      (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ (B.comp₁ v₂ (B.comp₁ α₁ α₂))))
        (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ (B.comp₁ α₁ α₂))))
          (B.vcomp (B.leftUnitorInv (B.comp₁ v₂ (B.comp₁ α₁ α₂)))
            (B.vcomp (B.hcomp mL_inv (B.id₂ (B.comp₁ α₁ α₂))) (B.leftUnitorInv (B.comp₁ α₁ α₂))))))
      (B.vcomp (B.rightUnitorHom (B.comp₁ α₁ α₂))
        (B.hcomp (B.id₂ (B.comp₁ α₁ α₂))
          (B.vcomp (B.leftUnitorHom (B.id₁ x))
            (B.hcomp (B.id₂ (B.id₁ x))
              (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR)))))) := by
  intro natR_b p5_b p4_b r2_b p3_b r1_b p2_b p1_b
  -- Split `p4_b` into `p4L_b` and `hcomp idTrimR (id₂ (w • α₂))`
  have hp4 : p4_b = B.vcomp
      (B.vcomp (B.assocHom (B.id₁ z) (B.comp₁ v₁ α₁) (B.comp₁ w α₂))
        (B.hcomp (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁)))
          (B.id₂ (B.comp₁ w α₂))))
      (B.hcomp (B.vcomp (B.rightUnitorHom α₁) (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL))))
        (B.id₂ (B.comp₁ w α₂))) := by
    dsimp only [p4_b]
    have hsp : B.hcomp (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁)))
          (B.vcomp (B.rightUnitorHom α₁) (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)))))
        (B.id₂ (B.comp₁ w α₂)) =
        B.vcomp
          (B.hcomp (B.vcomp (B.leftUnitorInv (B.comp₁ v₁ α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁))) (B.id₂ (B.comp₁ w α₂)))
          (B.hcomp (B.vcomp (B.rightUnitorHom α₁) (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)))) (B.id₂ (B.comp₁ w α₂))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp, ← B.vcomp_assoc]
  rw [hp4, ← B.vcomp_assoc p5_b, ← B.vcomp_assoc p5_b,
      bicat_assoc_lhs_top B α₁ α₂ w wL v₁ v₂ nL_inv mL_inv]
  simp only [B.vcomp_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1
  -- Now collapse `(hcomp (id₂ α₁) φw) • (hcomp idTrimR (id₂ (w • α₂))) • p3_b • p2_b • p1_b`
  dsimp only [p3_b, p2_b, p1_b]
  have htri : B.vcomp
      (B.hcomp (B.vcomp (B.rightUnitorHom α₁) (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL))))
        (B.id₂ (B.comp₁ w α₂)))
      (B.assocInv α₁ (B.comp₁ (B.id₁ y) w) (B.comp₁ w α₂)) =
      B.hcomp (B.id₂ α₁)
        (B.vcomp (B.leftUnitorHom (B.comp₁ w α₂))
          (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)) (B.id₂ (B.comp₁ w α₂)))) := by
    have hsp : B.hcomp (B.vcomp (B.rightUnitorHom α₁)
        (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)))) (B.id₂ (B.comp₁ w α₂)) =
        B.vcomp (B.hcomp (B.rightUnitorHom α₁) (B.id₂ (B.comp₁ w α₂)))
          (B.hcomp (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL))) (B.id₂ (B.comp₁ w α₂))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp, B.vcomp_assoc,
        B.assocInv_natural (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)) (B.id₂ (B.comp₁ w α₂)),
        ← B.vcomp_assoc]
    have ht := congrArg (fun t => B.vcomp t (B.assocInv α₁ (B.id₁ y) (B.comp₁ w α₂))) (B.triangle α₁ (B.comp₁ w α₂))
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    rw [← ht, B.interchange, B.id_vcomp]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.vcomp (B.rightUnitorHom α₁) _) _), htri]
  -- Combine all `hcomp (id₂ α₁) _` factors
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ α₁) _),
      B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.id₂ α₁) _),
      B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.id₂ α₁) _),
      B.interchange, B.id_vcomp]
  have hmid := bicat_unit_mid_cancel B α₂ u₁ u₂ w w wL wL_inv hwL wL wL_inv hwL nR mR
  have hinn := bicat_assoc_lhs_inner B α₂ w wL
  have hcombine :
      B.vcomp
        (B.vcomp
          (B.vcomp (B.vcomp (B.leftUnitorHom α₂) (B.hcomp wL (B.id₂ α₂)))
            (B.vcomp (B.leftUnitorHom (B.comp₁ w α₂))
              (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp (B.id₂ (B.id₁ y)) wL)) (B.id₂ (B.comp₁ w α₂)))))
          (B.vcomp (B.assocInv (B.id₁ y) w (B.comp₁ w α₂)) (B.hcomp (B.id₂ (B.id₁ y)) r2_b)))
        r1_b =
      B.vcomp (B.rightUnitorHom α₂)
        (B.hcomp (B.id₂ α₂)
          (B.vcomp (B.leftUnitorHom (B.id₁ x))
            (B.hcomp (B.id₂ (B.id₁ x))
              (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR))))) := by
    have hinn' := congrArg (fun t => B.vcomp t (B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) r2_b) r1_b)) hinn
    dsimp only [r2_b, r1_b] at hinn' ⊢
    simp only [B.vcomp_assoc] at hinn' hmid ⊢
    rw [hinn']
    exact hmid
  rw [hcombine]
  have hsp3 : B.hcomp (B.id₂ α₁) (B.vcomp (B.rightUnitorHom α₂)
      (B.hcomp (B.id₂ α₂) (B.vcomp (B.leftUnitorHom (B.id₁ x))
        (B.hcomp (B.id₂ (B.id₁ x)) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR)))))) =
      B.vcomp (B.hcomp (B.id₂ α₁) (B.rightUnitorHom α₂))
        (B.hcomp (B.id₂ α₁) (B.hcomp (B.id₂ α₂) (B.vcomp (B.leftUnitorHom (B.id₁ x))
          (B.hcomp (B.id₂ (B.id₁ x)) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR)))))) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsp3, B.vcomp_assoc,
      B.assoc_natural (B.id₂ α₁) (B.id₂ α₂) _, B.hcomp_id α₁ α₂,
      ← B.vcomp_assoc, B.rightUnitor_comp α₁ α₂]

/-- Associativity coherence LHS reduction step for `TrihomomorphismPre.id T`. -/
private theorem id_assoc_coh_lhs_natR (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a e
    let α₁ := T.assoc₂ k h (T.comp₁ g f)
    let wL := (T.comp a c e).mapIdInv (T.comp₁ k h, T.comp₁ g f)
    let mL_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a c d).mapIdHom (h, T.comp₁ g f)))
      ((T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f)))
    T.vcomp₃
      ((T.assoc a c d e).toFun.natHom
        (a := ((k, h), T.comp₁ g f)) (b := ((k, h), T.comp₁ g f))
        ((T.id₂ k, T.id₂ h), T.id₂ (T.comp₁ g f)))
      (T.hcomp₃ (T.id₃ (T.assoc₂ k h (T.comp₁ g f)))
        (T.comp₃ ((T.comp c d e).mapIdHom (k, h)) (T.id₃ (T.id₂ (T.comp₁ g f))))) =
    B.vcomp (B.hcomp mL_inv (B.id₂ α₁))
      (B.vcomp (B.vcomp (B.leftUnitorInv α₁) (B.rightUnitorHom α₁)) (B.hcomp (B.id₂ α₁) wL)) := by
  intro B α₁ wL mL_inv
  rw [assoc_natHom_id T k h (T.comp₁ g f)]
  dsimp only [mL_inv, wL, α₁, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  rw [B.vcomp_assoc (B.hcomp _ (B.id₂ _)), B.vcomp_assoc (B.vcomp (B.leftUnitorInv _) (B.rightUnitorHom _))]
  refine congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_)
  rw [B.interchange, B.id_vcomp, B.vcomp_assoc, ← (T.comp a c e).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.comp c d e).mapId_inv_hom, (T.hom a c).id_vcomp, (T.comp a c e).map_id₂, B.vcomp_id]

private theorem id_assoc_coh_lhs_slide2 (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a e
    let α₂ := T.assoc₂ (T.comp₁ k h) g f
    let u1 := T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ g)) (T.id₂ f)
    let w := T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ (T.comp₁ g f))
    let wL_inv := (T.comp a c e).mapIdHom (T.comp₁ k h, T.comp₁ g f)
    let mR := B.vcomp ((T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f))
      (T.comp₃ ((T.comp b c e).mapIdInv (T.comp₁ k h, g)) (T.id₃ (T.id₂ f)))
    T.vcomp₃
      (B.assocHom w w α₂)
      (T.vcomp₃
        (T.hcomp₃
          (T.comp2NatL (T.id₂ (T.comp₁ g f)) (T.id₂ (T.comp₁ g f)) (T.id₂ (T.comp₁ k h))
            (T.id₂ (T.comp₁ g f)) (T.id₂ (T.comp₁ g f))
            (T.vcomp₃ ((T.hom a c).leftUnitorInv (T.id₂ (T.comp₁ g f)))
              ((T.hom a c).rightUnitorHom (T.id₂ (T.comp₁ g f)))))
          (T.id₃ α₂))
        (T.vcomp₃
          (B.assocInv w w α₂)
          (T.vcomp₃
            (T.hcomp₃ (T.id₃ w)
              (T.vcomp₃
                (T.hcomp₃ (T.comp₃ (T.id₃ (T.id₂ (T.comp₁ k h))) ((T.comp a b c).mapIdInv (g, f))) (T.id₃ α₂))
                ((T.assoc a b c e).toFun.natHom
                  (a := ((T.comp₁ k h, g), f)) (b := ((T.comp₁ k h, g), f))
                  ((T.id₂ (T.comp₁ k h), T.id₂ g), T.id₂ f))))
            (B.assocHom w α₂ u1)))) =
    B.vcomp (B.hcomp (B.id₂ w)
      (B.vcomp (B.hcomp wL_inv (B.id₂ α₂))
        (B.vcomp (B.vcomp (B.leftUnitorInv α₂) (B.rightUnitorHom α₂)) (B.hcomp (B.id₂ α₂) mR))))
      (B.assocHom w α₂ u1) := by
  intro B α₂ u1 w wL_inv mR
  rw [comp2NatL_id_id_eq_id T (T.comp₁ k h) (T.comp₁ g f)]
  dsimp only [wL_inv, mR, w, α₂, u1, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  rw [B.hcomp_id, B.id_vcomp, ← B.vcomp_assoc (B.assocHom w w α₂), B.assoc_hom_inv, B.id_vcomp]
  refine congrArg (fun t => B.vcomp (B.hcomp (B.id₂ w) t) (B.assocHom w α₂ u1)) ?_
  rw [assoc_natHom_id T (T.comp₁ k h) g f]
  dsimp only [GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃]
  rw [← B.vcomp_assoc]
  refine congrArg (fun t => B.vcomp t _) ?_
  rw [B.interchange, B.id_vcomp]
  refine congrArg (fun z => B.hcomp z (B.id₂ α₂)) ?_
  rw [← B.vcomp_assoc, ← (T.comp a c e).map_vcomp]
  dsimp only [Bicategory.prod]
  rw [(T.hom c e).id_vcomp, (T.comp a b c).mapId_inv_hom, (T.comp a c e).map_id₂, B.id_vcomp]

private theorem id_assoc_coh_lhs_step (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a e
    let α₁ := T.assoc₂ k h (T.comp₁ g f)
    let α₂ := T.assoc₂ (T.comp₁ k h) g f
    let u1 := T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ g)) (T.id₂ f)
    let u2 := T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ k h) g)) (T.id₂ f)
    let u3 := T.id₂ (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f)
    let w := T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ (T.comp₁ g f))
    let v1 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ h (T.comp₁ g f)))
    let v2 := T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.id₂ (T.comp₁ g f)))
    let wL := (T.comp a c e).mapIdInv (T.comp₁ k h, T.comp₁ g f)
    let wL_inv := (T.comp a c e).mapIdHom (T.comp₁ k h, T.comp₁ g f)
    let nL_inv := (T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f))
    let mL_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a c d).mapIdHom (h, T.comp₁ g f)))
      ((T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f)))
    let nR := (T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f)
    let mR := B.vcomp ((T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f))
      (T.comp₃ ((T.comp b c e).mapIdInv (T.comp₁ k h, g)) (T.id₃ (T.id₂ f)))
    let natR_b := B.vcomp (B.hcomp mL_inv (B.id₂ α₁))
      (B.vcomp (B.vcomp (B.leftUnitorInv α₁) (B.rightUnitorHom α₁)) (B.hcomp (B.id₂ α₁) wL))
    let p5_b := B.hcomp (B.id₂ (B.id₁ _))
      (B.vcomp (B.hcomp (B.id₂ v1)
        (B.vcomp (B.assocHom v2 α₁ α₂)
          (B.vcomp (B.hcomp natR_b (B.id₂ α₂)) (B.assocInv α₁ w α₂))))
        (B.assocHom v1 α₁ (B.comp₁ w α₂)))
    let p4_b := B.vcomp (B.assocHom (B.id₁ _) (B.comp₁ v1 α₁) (B.comp₁ w α₂))
      (B.hcomp
        (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ v1 α₁)) (B.vcomp (B.hcomp nL_inv (B.id₂ α₁)) (B.leftUnitorInv α₁)))
          (B.vcomp (B.rightUnitorHom α₁) (B.hcomp (B.id₂ α₁) (B.vcomp (B.leftUnitorHom (B.id₁ _)) (B.hcomp (B.id₂ (B.id₁ _)) wL)))))
        (B.id₂ (B.comp₁ w α₂)))
    let r2_b := B.vcomp (B.hcomp (B.id₂ w)
      (B.vcomp (B.hcomp wL_inv (B.id₂ α₂))
        (B.vcomp (B.vcomp (B.leftUnitorInv α₂) (B.rightUnitorHom α₂)) (B.hcomp (B.id₂ α₂) mR))))
      (B.assocHom w α₂ u1)
    let p3_b := B.vcomp (B.assocInv α₁ (B.comp₁ (B.id₁ _) w) (B.comp₁ w α₂))
      (B.hcomp (B.id₂ α₁)
        (B.vcomp (B.assocInv (B.id₁ _) w (B.comp₁ w α₂)) (B.hcomp (B.id₂ (B.id₁ _)) r2_b)))
    let r1_b := B.vcomp (B.assocHom (B.id₁ _) (B.comp₁ w α₂) u1)
      (B.vcomp (B.hcomp (B.vcomp
        (B.vcomp (B.leftUnitorInv (B.comp₁ w α₂)) (B.vcomp (B.hcomp wL_inv (B.id₂ α₂)) (B.leftUnitorInv α₂)))
        (B.vcomp (B.rightUnitorHom α₂) (B.hcomp (B.id₂ α₂) (B.vcomp (B.leftUnitorHom (B.id₁ _)) (B.hcomp (B.id₂ (B.id₁ _)) nR)))))
        (B.id₂ u1))
        (B.vcomp (B.assocInv α₂ (B.comp₁ (B.id₁ _) u2) u1) (B.hcomp (B.id₂ α₂) (B.assocInv (B.id₁ _) u2 u1))))
    let p2_b := B.hcomp (B.id₂ α₁) r1_b
    let p1_b := B.assocHom α₁ α₂ (B.comp₁ u3 (B.comp₁ u2 u1))
    (TrihomomorphismPre.id T).assocCohLHS k h g f =
      B.vcomp (B.vcomp p5_b (B.vcomp p4_b (B.vcomp p3_b (B.vcomp p2_b p1_b))))
        (B.hcomp (T.pentHom k h g f) (B.id₂ (B.comp₁ u3 (B.comp₁ u2 u1)))) := by
  intro B α₁ α₂ u1 u2 u3 w v1 v2 wL wL_inv nL_inv mL_inv nR mR natR_b p5_b p4_b r2_b p3_b r1_b p2_b p1_b
  dsimp only [TrihomomorphismPre.assocCohLHS, TrihomomorphismPre.id, TrihomomorphismData.id,
    TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
    TrihomomorphismData.χ₂, compProdIdEquiv, Pseudofunctor.id,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  rw [B.id_vcomp]
  rw [B.vcomp_assoc p5_b, B.vcomp_assoc p4_b, B.vcomp_assoc p3_b, B.vcomp_assoc p2_b]
  congr 1
  · -- `p5 = p5_b`
    dsimp only [p5_b, natR_b, mL_inv, wL]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    exact id_assoc_coh_lhs_natR T k h g f
  · congr 1
    -- `p4 = p4_b` closed automatically; now `p3 • (p2 • p1) = p3_b • (p2_b • p1_b)`
    congr 1
    -- `p3 = p3_b`
    dsimp only [p3_b, r2_b, wL_inv, mR]
    congr 1; congr 1; congr 1; congr 1
    exact id_assoc_coh_lhs_slide2 T k h g f

/-- Associativity coherence LHS for `TrihomomorphismPre.id T`. -/
private theorem id_assoc_coh_lhs (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a e
    let u3 := T.id₂ (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f)
    let v1 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ h (T.comp₁ g f)))
    let v2 := T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.id₂ (T.comp₁ g f)))
    let nL_inv := (T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f))
    let mL_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a c d).mapIdHom (h, T.comp₁ g f)))
      ((T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f)))
    let nR := (T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f)
    let mR := B.vcomp ((T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f))
      (T.comp₃ ((T.comp b c e).mapIdInv (T.comp₁ k h, g)) (T.id₃ (T.id₂ f)))
    let insert3L := B.vcomp (B.leftUnitorInv (B.comp₁ v1 (B.comp₁ v2 (T.pentTgt k h g f))))
      (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v2 (T.pentTgt k h g f))))
        (B.vcomp (B.leftUnitorInv (B.comp₁ v2 (T.pentTgt k h g f)))
          (B.vcomp (B.hcomp mL_inv (B.id₂ (T.pentTgt k h g f))) (B.leftUnitorInv (T.pentTgt k h g f)))))
    let trim3R := B.vcomp (B.rightUnitorHom (T.pentSrc k h g f))
      (B.hcomp (B.id₂ (T.pentSrc k h g f))
        (B.vcomp (B.leftUnitorHom u3)
          (B.hcomp (B.id₂ u3) (B.vcomp (B.leftUnitorHom u3) (B.hcomp nR mR)))))
    (TrihomomorphismPre.id T).assocCohLHS k h g f =
      B.vcomp insert3L (B.vcomp (T.pentHom k h g f) trim3R) := by
  intro B u3 v1 v2 nL_inv mL_inv nR mR insert3L trim3R
  let α₁ := T.assoc₂ k h (T.comp₁ g f)
  let α₂ := T.assoc₂ (T.comp₁ k h) g f
  let u1 := T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ g)) (T.id₂ f)
  let u2 := T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ k h) g)) (T.id₂ f)
  let w := T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ (T.comp₁ g f))
  let wL := (T.comp a c e).mapIdInv (T.comp₁ k h, T.comp₁ g f)
  let wL_inv := (T.comp a c e).mapIdHom (T.comp₁ k h, T.comp₁ g f)
  have hwL : B.vcomp wL wL_inv = B.id₂ (T.id₂ (T.comp₁ (T.comp₁ k h) (T.comp₁ g f))) :=
    (T.comp a c e).mapId_inv_hom (T.comp₁ k h, T.comp₁ g f)
  rw [id_assoc_coh_lhs_step T k h g f,
      bicat_assoc_lhs_collapse B α₁ α₂ u1 u2 w v1 v2 wL wL_inv hwL nL_inv mL_inv nR mR]
  have hsw : B.vcomp
      (B.hcomp (B.id₂ (T.pentTgt k h g f))
        (B.vcomp (B.leftUnitorHom u3) (B.hcomp (B.id₂ u3) (B.vcomp (B.leftUnitorHom u3) (B.hcomp nR mR)))))
      (B.hcomp (T.pentHom k h g f) (B.id₂ (B.comp₁ u3 (B.comp₁ u2 u1)))) =
      B.vcomp (B.hcomp (T.pentHom k h g f) (B.id₂ u3))
        (B.hcomp (B.id₂ (T.pentSrc k h g f))
          (B.vcomp (B.leftUnitorHom u3) (B.hcomp (B.id₂ u3) (B.vcomp (B.leftUnitorHom u3) (B.hcomp nR mR))))) := by
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  have htail : B.vcomp
      (B.vcomp (B.rightUnitorHom (T.pentTgt k h g f))
        (B.hcomp (B.id₂ (T.pentTgt k h g f))
          (B.vcomp (B.leftUnitorHom u3) (B.hcomp (B.id₂ u3) (B.vcomp (B.leftUnitorHom u3) (B.hcomp nR mR))))))
      (B.hcomp (T.pentHom k h g f) (B.id₂ (B.comp₁ u3 (B.comp₁ u2 u1)))) =
      B.vcomp (T.pentHom k h g f) trim3R := by
    dsimp only [trim3R]
    rw [B.vcomp_assoc, hsw, ← B.vcomp_assoc (B.rightUnitorHom (T.pentTgt k h g f)),
        ← B.rightUnitor_natural (T.pentHom k h g f), B.vcomp_assoc]
  change B.vcomp (B.vcomp insert3L _) _ = _
  rw [B.vcomp_assoc insert3L, htail]

/-! ### Pure Bicategory Lemmas for `assocCohRHS` -/

private theorem bicat_ins3_cancel_kL (B : Bicategory) {x y : B.Obj}
    (γ : B.Hom x y) (q₁ q₂ : B.Hom y y)
    (q₁L : B.Hom2 q₁ (B.id₁ y)) (q₁L_inv : B.Hom2 (B.id₁ y) q₁)
    (hq₁ : B.vcomp q₁L q₁L_inv = B.id₂ (B.id₁ y))
    (q₂L : B.Hom2 q₂ (B.id₁ y)) (q₂L_inv : B.Hom2 (B.id₁ y) q₂)
    (hq₂ : B.vcomp q₂L q₂L_inv = B.id₂ (B.id₁ y)) :
    let kL := B.vcomp (B.leftUnitorHom γ)
      (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp q₁L q₂L)) (B.id₂ γ))
        (B.assocInv q₁ q₂ γ))
    let insQ := B.vcomp (B.leftUnitorInv (B.comp₁ q₁ (B.comp₁ q₂ γ)))
      (B.vcomp (B.hcomp q₁L_inv (B.id₂ (B.comp₁ q₂ γ)))
        (B.vcomp (B.leftUnitorInv (B.comp₁ q₂ γ))
          (B.vcomp (B.hcomp q₂L_inv (B.id₂ γ)) (B.leftUnitorInv γ))))
    B.vcomp kL (B.vcomp (B.leftUnitorHom (B.comp₁ q₁ (B.comp₁ q₂ γ))) insQ) = B.id₂ γ := by
  intro kL insQ
  dsimp only [kL, insQ]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ q₁ (B.comp₁ q₂ γ))),
      B.leftUnitor_hom_inv, B.id_vcomp,
      ← B.vcomp_assoc (B.assocInv q₁ q₂ γ),
      ← B.hcomp_id q₂ γ,
      ← B.assocInv_natural q₁L_inv (B.id₂ q₂) (B.id₂ γ)]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp q₁L q₂L)) (B.id₂ γ)),
      B.interchange, B.id_vcomp,
      B.vcomp_assoc (B.leftUnitorHom (B.id₁ y)),
      B.interchange, hq₁, B.vcomp_id,
      ← B.leftUnitor_natural q₂L]
  have hsp : B.hcomp (B.vcomp q₂L (B.leftUnitorHom q₂)) (B.id₂ γ) =
      B.vcomp (B.hcomp q₂L (B.id₂ γ)) (B.hcomp (B.leftUnitorHom q₂) (B.id₂ γ)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsp]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.leftUnitorHom q₂) (B.id₂ γ)),
      ← B.leftUnitor_comp q₂ γ,
      ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ q₂ γ)),
      B.leftUnitor_hom_inv, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp q₂L (B.id₂ γ)),
      B.interchange, hq₂, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      B.leftUnitor_hom_inv]

private theorem bicat_r1_trim3R (B : Bicategory) {x y₁ y₂ z : B.Obj}
    (β₁ : B.Hom y₂ z) (β₂ : B.Hom y₁ y₂) (β₃ : B.Hom x y₁)
    (u₁ u₂ : B.Hom x x) (p₁ p₂ : B.Hom y₁ y₁)
    (nR : B.Hom2 u₂ (B.id₁ x)) (mR : B.Hom2 u₁ (B.id₁ x))
    (p₁L_inv : B.Hom2 (B.id₁ y₁) p₁) (p₂L_inv : B.Hom2 (B.id₁ y₁) p₂) :
    let φ_u := B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp nR mR)
    let insP := B.vcomp (B.hcomp p₁L_inv (B.id₂ (B.comp₁ p₂ β₃)))
      (B.vcomp (B.leftUnitorInv (B.comp₁ p₂ β₃))
        (B.vcomp (B.hcomp p₂L_inv (B.id₂ β₃)) (B.leftUnitorInv β₃)))
    let trimU := B.vcomp (B.rightUnitorHom β₃) (B.hcomp (B.id₂ β₃) φ_u)
    let r1_in := B.vcomp (B.hcomp (B.id₂ (B.id₁ y₁)) (B.vcomp insP trimU))
      (B.vcomp (B.assocHom (B.id₁ y₁) β₃ (B.comp₁ u₂ u₁))
        (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv β₃) (B.rightUnitorHom β₃)) (B.id₂ (B.comp₁ u₂ u₁)))
          (B.assocInv β₃ (B.id₁ x) (B.comp₁ u₂ u₁))))
    let r1_b := B.hcomp (B.id₂ β₁)
      (B.vcomp (B.hcomp (B.id₂ β₂) r1_in) (B.assocHom β₂ β₃ (B.comp₁ (B.id₁ x) (B.comp₁ u₂ u₁))))
    let r0_b := B.assocHom β₁ (B.comp₁ β₂ β₃) (B.comp₁ (B.id₁ x) (B.comp₁ u₂ u₁))
    let insP_full := B.vcomp (B.leftUnitorInv (B.comp₁ p₁ (B.comp₁ p₂ β₃))) insP
    let trim3R_src := B.vcomp (B.rightUnitorHom (B.comp₁ β₁ (B.comp₁ β₂ β₃)))
      (B.hcomp (B.id₂ (B.comp₁ β₁ (B.comp₁ β₂ β₃)))
        (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) φ_u)))
    B.vcomp r1_b r0_b =
      B.vcomp (B.hcomp (B.id₂ β₁) (B.hcomp (B.id₂ β₂) insP_full)) trim3R_src := by
  intro φ_u insP trimU r1_in r1_b r0_b insP_full trim3R_src
  have hr1_in : r1_in = B.vcomp insP_full
      (B.vcomp (B.rightUnitorHom β₃)
        (B.hcomp (B.id₂ β₃) (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) φ_u)))) := by
    dsimp only [r1_in, insP_full]
    have hsp : B.hcomp (B.id₂ (B.id₁ y₁)) (B.vcomp insP trimU) =
        B.vcomp (B.hcomp (B.id₂ (B.id₁ y₁)) insP) (B.hcomp (B.id₂ (B.id₁ y₁)) trimU) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp, B.vcomp_assoc,
        bicat_unit_tail_collapse B β₃ (B.comp₁ u₂ u₁) φ_u,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ y₁)) insP),
        B.leftUnitorInv_natural insP, B.vcomp_assoc]
  dsimp only [r1_b, r0_b, trim3R_src]
  rw [hr1_in]
  let φ_full := B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ x)) φ_u)
  have hsp2 : B.hcomp (B.id₂ β₂) (B.vcomp insP_full (B.vcomp (B.rightUnitorHom β₃) (B.hcomp (B.id₂ β₃) φ_full))) =
      B.vcomp (B.hcomp (B.id₂ β₂) insP_full)
        (B.vcomp (B.hcomp (B.id₂ β₂) (B.rightUnitorHom β₃))
          (B.hcomp (B.id₂ β₂) (B.hcomp (B.id₂ β₃) φ_full))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hsp2]
  simp only [B.vcomp_assoc]
  rw [B.assoc_natural (B.id₂ β₂) (B.id₂ β₃) φ_full, B.hcomp_id β₂ β₃,
      ← B.vcomp_assoc (B.hcomp (B.id₂ β₂) (B.rightUnitorHom β₃)),
      B.rightUnitor_comp β₂ β₃]
  have hsp1 : B.hcomp (B.id₂ β₁) (B.vcomp (B.hcomp (B.id₂ β₂) insP_full)
        (B.vcomp (B.rightUnitorHom (B.comp₁ β₂ β₃)) (B.hcomp (B.id₂ (B.comp₁ β₂ β₃)) φ_full))) =
      B.vcomp (B.hcomp (B.id₂ β₁) (B.hcomp (B.id₂ β₂) insP_full))
        (B.vcomp (B.hcomp (B.id₂ β₁) (B.rightUnitorHom (B.comp₁ β₂ β₃)))
          (B.hcomp (B.id₂ β₁) (B.hcomp (B.id₂ (B.comp₁ β₂ β₃)) φ_full))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hsp1]
  simp only [B.vcomp_assoc]
  rw [B.assoc_natural (B.id₂ β₁) (B.id₂ (B.comp₁ β₂ β₃)) φ_full, B.hcomp_id β₁ (B.comp₁ β₂ β₃),
      ← B.vcomp_assoc (B.hcomp (B.id₂ β₁) (B.rightUnitorHom (B.comp₁ β₂ β₃))),
      B.rightUnitor_comp β₁ (B.comp₁ β₂ β₃)]

private theorem bicat_r2_r3_mid (B : Bicategory) {x y₁ y₂ : B.Obj}
    (β₂ : B.Hom y₁ y₂) (β₃ : B.Hom x y₁)
    (p₁ p₂ : B.Hom y₁ y₁) (q₁ q₂ : B.Hom y₂ y₂)
    (p₁L : B.Hom2 p₁ (B.id₁ y₁)) (p₁L_inv : B.Hom2 (B.id₁ y₁) p₁)
    (hp₁ : B.vcomp p₁L p₁L_inv = B.id₂ (B.id₁ y₁))
    (p₂L : B.Hom2 p₂ (B.id₁ y₁)) (p₂L_inv : B.Hom2 (B.id₁ y₁) p₂)
    (hp₂ : B.vcomp p₂L p₂L_inv = B.id₂ (B.id₁ y₁))
    (q₁L_inv : B.Hom2 (B.id₁ y₂) q₁) (q₂L_inv : B.Hom2 (B.id₁ y₂) q₂) :
    let natM_b := B.vcomp (B.hcomp q₂L_inv (B.id₂ β₂))
      (B.vcomp (B.vcomp (B.leftUnitorInv β₂) (B.rightUnitorHom β₂)) (B.hcomp (B.id₂ β₂) p₂L))
    let r3_in := B.hcomp (B.id₂ (B.id₁ y₂))
      (B.vcomp (B.hcomp (B.id₂ q₁)
        (B.vcomp (B.assocHom q₂ β₂ β₃)
          (B.vcomp (B.hcomp natM_b (B.id₂ β₃)) (B.assocInv β₂ p₂ β₃))))
        (B.assocHom q₁ β₂ (B.comp₁ p₂ β₃)))
    let r2_in := B.vcomp (B.assocHom (B.id₁ y₂) (B.comp₁ q₁ β₂) (B.comp₁ p₂ β₃))
      (B.vcomp (B.hcomp
        (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ q₁ β₂)) (B.vcomp (B.hcomp q₁L_inv (B.id₂ β₂)) (B.leftUnitorInv β₂)))
          (B.vcomp (B.rightUnitorHom β₂) (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L)))))
        (B.id₂ (B.comp₁ p₂ β₃)))
        (B.vcomp (B.assocInv β₂ (B.comp₁ (B.id₁ y₁) p₁) (B.comp₁ p₂ β₃))
          (B.hcomp (B.id₂ β₂) (B.assocInv (B.id₁ y₁) p₁ (B.comp₁ p₂ β₃)))))
    let insP_full := B.vcomp (B.leftUnitorInv (B.comp₁ p₁ (B.comp₁ p₂ β₃)))
      (B.vcomp (B.hcomp p₁L_inv (B.id₂ (B.comp₁ p₂ β₃)))
        (B.vcomp (B.leftUnitorInv (B.comp₁ p₂ β₃))
          (B.vcomp (B.hcomp p₂L_inv (B.id₂ β₃)) (B.leftUnitorInv β₃))))
    let insQ_full := B.vcomp (B.leftUnitorInv (B.comp₁ q₁ (B.comp₁ q₂ (B.comp₁ β₂ β₃))))
      (B.vcomp (B.hcomp q₁L_inv (B.id₂ (B.comp₁ q₂ (B.comp₁ β₂ β₃))))
        (B.vcomp (B.leftUnitorInv (B.comp₁ q₂ (B.comp₁ β₂ β₃)))
          (B.vcomp (B.hcomp q₂L_inv (B.id₂ (B.comp₁ β₂ β₃))) (B.leftUnitorInv (B.comp₁ β₂ β₃)))))
    B.vcomp (B.vcomp r3_in r2_in) (B.hcomp (B.id₂ β₂) insP_full) = insQ_full := by
  intro natM_b r3_in r2_in insP_full insQ_full
  have hr2 : r2_in = B.vcomp
      (B.vcomp (B.assocHom (B.id₁ y₂) (B.comp₁ q₁ β₂) (B.comp₁ p₂ β₃))
        (B.hcomp (B.vcomp (B.leftUnitorInv (B.comp₁ q₁ β₂)) (B.vcomp (B.hcomp q₁L_inv (B.id₂ β₂)) (B.leftUnitorInv β₂)))
          (B.id₂ (B.comp₁ p₂ β₃))))
      (B.vcomp
        (B.hcomp (B.vcomp (B.rightUnitorHom β₂) (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L))))
          (B.id₂ (B.comp₁ p₂ β₃)))
        (B.vcomp (B.assocInv β₂ (B.comp₁ (B.id₁ y₁) p₁) (B.comp₁ p₂ β₃))
          (B.hcomp (B.id₂ β₂) (B.assocInv (B.id₁ y₁) p₁ (B.comp₁ p₂ β₃))))) := by
    dsimp only [r2_in]
    have hsp : B.hcomp (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ q₁ β₂)) (B.vcomp (B.hcomp q₁L_inv (B.id₂ β₂)) (B.leftUnitorInv β₂)))
          (B.vcomp (B.rightUnitorHom β₂) (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L)))))
        (B.id₂ (B.comp₁ p₂ β₃)) =
        B.vcomp
          (B.hcomp (B.vcomp (B.leftUnitorInv (B.comp₁ q₁ β₂)) (B.vcomp (B.hcomp q₁L_inv (B.id₂ β₂)) (B.leftUnitorInv β₂))) (B.id₂ (B.comp₁ p₂ β₃)))
          (B.hcomp (B.vcomp (B.rightUnitorHom β₂) (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L)))) (B.id₂ (B.comp₁ p₂ β₃))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp]
    simp only [B.vcomp_assoc]
  rw [hr2, ← B.vcomp_assoc r3_in,
      bicat_assoc_lhs_top B β₂ β₃ p₂ p₂L q₁ q₂ q₁L_inv q₂L_inv]
  have htri : B.vcomp
      (B.hcomp (B.vcomp (B.rightUnitorHom β₂) (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L))))
        (B.id₂ (B.comp₁ p₂ β₃)))
      (B.assocInv β₂ (B.comp₁ (B.id₁ y₁) p₁) (B.comp₁ p₂ β₃)) =
      B.hcomp (B.id₂ β₂)
        (B.vcomp (B.leftUnitorHom (B.comp₁ p₂ β₃))
          (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L)) (B.id₂ (B.comp₁ p₂ β₃)))) := by
    have hsp : B.hcomp (B.vcomp (B.rightUnitorHom β₂)
        (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L)))) (B.id₂ (B.comp₁ p₂ β₃)) =
        B.vcomp (B.hcomp (B.rightUnitorHom β₂) (B.id₂ (B.comp₁ p₂ β₃)))
          (B.hcomp (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L))) (B.id₂ (B.comp₁ p₂ β₃))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp, B.vcomp_assoc,
        B.assocInv_natural (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L)) (B.id₂ (B.comp₁ p₂ β₃)),
        ← B.vcomp_assoc]
    have ht := congrArg (fun t => B.vcomp t (B.assocInv β₂ (B.id₁ y₁) (B.comp₁ p₂ β₃))) (B.triangle β₂ (B.comp₁ p₂ β₃))
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    rw [← ht, B.interchange, B.id_vcomp]
  have hcancel :
      B.vcomp (B.vcomp (B.leftUnitorHom β₃) (B.hcomp p₂L (B.id₂ β₃)))
        (B.vcomp (B.vcomp (B.leftUnitorHom (B.comp₁ p₂ β₃))
            (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L)) (B.id₂ (B.comp₁ p₂ β₃))))
          (B.vcomp (B.assocInv (B.id₁ y₁) p₁ (B.comp₁ p₂ β₃)) insP_full)) =
      B.id₂ β₃ := by
    dsimp only [insP_full]
    rw [← B.leftUnitor_natural p₁L]
    have hsp : B.hcomp (B.vcomp p₁L (B.leftUnitorHom p₁)) (B.id₂ (B.comp₁ p₂ β₃)) =
        B.vcomp (B.hcomp p₁L (B.id₂ (B.comp₁ p₂ β₃))) (B.hcomp (B.leftUnitorHom p₁) (B.id₂ (B.comp₁ p₂ β₃))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.leftUnitorHom p₁) (B.id₂ (B.comp₁ p₂ β₃))),
        ← B.leftUnitor_comp p₁ (B.comp₁ p₂ β₃),
        ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ p₁ (B.comp₁ p₂ β₃))),
        B.leftUnitor_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp p₁L (B.id₂ (B.comp₁ p₂ β₃))),
        B.interchange, hp₁, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ p₂ β₃)),
        B.leftUnitor_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp p₂L (B.id₂ β₃)),
        B.interchange, hp₂, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        B.leftUnitor_hom_inv]
  change B.vcomp (B.vcomp (B.vcomp insQ_full (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom β₃) (B.hcomp p₂L (B.id₂ β₃))))) _) _ = _
  rw [B.vcomp_assoc insQ_full, B.vcomp_assoc insQ_full]
  have hbot : B.vcomp
      (B.vcomp (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom β₃) (B.hcomp p₂L (B.id₂ β₃))))
        (B.vcomp (B.hcomp (B.vcomp (B.rightUnitorHom β₂) (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ y₁)) (B.hcomp (B.id₂ (B.id₁ y₁)) p₁L))))
            (B.id₂ (B.comp₁ p₂ β₃)))
          (B.vcomp (B.assocInv β₂ (B.comp₁ (B.id₁ y₁) p₁) (B.comp₁ p₂ β₃))
            (B.hcomp (B.id₂ β₂) (B.assocInv (B.id₁ y₁) p₁ (B.comp₁ p₂ β₃))))))
      (B.hcomp (B.id₂ β₂) insP_full) = B.id₂ (B.comp₁ β₂ β₃) := by
    rw [← B.vcomp_assoc (B.hcomp (B.vcomp (B.rightUnitorHom β₂) _) _), htri,
        B.vcomp_assoc (B.hcomp (B.id₂ β₂) _),
        B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp]
    simp only [B.vcomp_assoc] at hcancel ⊢
    rw [hcancel, B.hcomp_id]
  rw [hbot, B.vcomp_id]

private theorem bicat_r4_r3_top (B : Bicategory) {x y₂ z : B.Obj}
    (β₁ : B.Hom y₂ z) (γ : B.Hom x y₂)
    (q₁ q₂ : B.Hom y₂ y₂) (v₁ v₂ : B.Hom z z)
    (q₁L : B.Hom2 q₁ (B.id₁ y₂)) (q₁L_inv : B.Hom2 (B.id₁ y₂) q₁)
    (hq₁ : B.vcomp q₁L q₁L_inv = B.id₂ (B.id₁ y₂))
    (q₂L : B.Hom2 q₂ (B.id₁ y₂)) (q₂L_inv : B.Hom2 (B.id₁ y₂) q₂)
    (hq₂ : B.vcomp q₂L q₂L_inv = B.id₂ (B.id₁ y₂))
    (nL_inv : B.Hom2 (B.id₁ z) v₁) (mL_inv : B.Hom2 (B.id₁ z) v₂) :
    let insV := B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ β₁)))
      (B.vcomp (B.leftUnitorInv (B.comp₁ v₂ β₁))
        (B.vcomp (B.hcomp mL_inv (B.id₂ β₁)) (B.leftUnitorInv β₁)))
    let trimQ := B.vcomp (B.rightUnitorHom β₁)
      (B.hcomp (B.id₂ β₁) (B.vcomp (B.leftUnitorHom (B.id₁ y₂)) (B.hcomp q₁L q₂L)))
    let r4_b := B.hcomp (B.id₂ (B.id₁ z))
      (B.vcomp (B.hcomp (B.id₂ v₁) (B.assocHom v₂ β₁ γ))
        (B.vcomp (B.assocHom v₁ (B.comp₁ v₂ β₁) γ)
          (B.vcomp (B.hcomp (B.vcomp insV trimQ) (B.id₂ γ))
            (B.vcomp (B.assocInv β₁ (B.comp₁ q₁ q₂) γ) (B.hcomp (B.id₂ β₁) (B.assocInv q₁ q₂ γ))))))
    let r3_out := B.vcomp (B.assocHom (B.id₁ z) β₁ (B.comp₁ q₁ (B.comp₁ q₂ γ)))
      (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv β₁) (B.rightUnitorHom β₁)) (B.id₂ (B.comp₁ q₁ (B.comp₁ q₂ γ))))
        (B.assocInv β₁ (B.id₁ y₂) (B.comp₁ q₁ (B.comp₁ q₂ γ))))
    let insQ_full := B.vcomp (B.leftUnitorInv (B.comp₁ q₁ (B.comp₁ q₂ γ)))
      (B.vcomp (B.hcomp q₁L_inv (B.id₂ (B.comp₁ q₂ γ)))
        (B.vcomp (B.leftUnitorInv (B.comp₁ q₂ γ))
          (B.vcomp (B.hcomp q₂L_inv (B.id₂ γ)) (B.leftUnitorInv γ))))
    let insV_full := B.vcomp (B.leftUnitorInv (B.comp₁ v₁ (B.comp₁ v₂ (B.comp₁ β₁ γ))))
      (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ (B.comp₁ β₁ γ))))
        (B.vcomp (B.leftUnitorInv (B.comp₁ v₂ (B.comp₁ β₁ γ)))
          (B.vcomp (B.hcomp mL_inv (B.id₂ (B.comp₁ β₁ γ))) (B.leftUnitorInv (B.comp₁ β₁ γ)))))
    B.vcomp r4_b (B.vcomp r3_out (B.hcomp (B.id₂ β₁) insQ_full)) = insV_full := by
  intro insV trimQ r4_b r3_out insQ_full insV_full
  let kL := B.vcomp (B.leftUnitorHom γ)
    (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom (B.id₁ y₂)) (B.hcomp q₁L q₂L)) (B.id₂ γ))
      (B.assocInv q₁ q₂ γ))
  -- Step 1: split `r4_b` into `r4_top` and `r4_bot`
  have hr4_split : r4_b = B.vcomp
      (B.hcomp (B.id₂ (B.id₁ z))
        (B.vcomp (B.hcomp (B.id₂ v₁) (B.assocHom v₂ β₁ γ))
          (B.vcomp (B.assocHom v₁ (B.comp₁ v₂ β₁) γ) (B.hcomp insV (B.id₂ γ)))))
      (B.hcomp (B.id₂ (B.id₁ z))
        (B.vcomp (B.hcomp trimQ (B.id₂ γ))
          (B.vcomp (B.assocInv β₁ (B.comp₁ q₁ q₂) γ) (B.hcomp (B.id₂ β₁) (B.assocInv q₁ q₂ γ))))) := by
    dsimp only [r4_b]
    have hsp : B.hcomp (B.vcomp insV trimQ) (B.id₂ γ) =
        B.vcomp (B.hcomp insV (B.id₂ γ)) (B.hcomp trimQ (B.id₂ γ)) := by
      rw [B.interchange, B.id_vcomp]
    rw [B.interchange, B.id_vcomp, hsp]
    simp only [B.vcomp_assoc]
  -- Step 2: collapse `r4_bot` to `hcomp (id₂ (id₁ z)) (hcomp (id₂ β₁) kL)`
  have hkβ₁ :
      B.vcomp (B.hcomp trimQ (B.id₂ γ))
        (B.vcomp (B.assocInv β₁ (B.comp₁ q₁ q₂) γ) (B.hcomp (B.id₂ β₁) (B.assocInv q₁ q₂ γ))) =
      B.hcomp (B.id₂ β₁) kL := by
    dsimp only [trimQ, kL]
    have hsp : B.hcomp (B.vcomp (B.rightUnitorHom β₁)
        (B.hcomp (B.id₂ β₁) (B.vcomp (B.leftUnitorHom (B.id₁ y₂)) (B.hcomp q₁L q₂L)))) (B.id₂ γ) =
        B.vcomp (B.hcomp (B.rightUnitorHom β₁) (B.id₂ γ))
          (B.hcomp (B.hcomp (B.id₂ β₁) (B.vcomp (B.leftUnitorHom (B.id₁ y₂)) (B.hcomp q₁L q₂L))) (B.id₂ γ)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ β₁) _) (B.id₂ γ)),
        B.assocInv_natural (B.id₂ β₁) (B.vcomp (B.leftUnitorHom (B.id₁ y₂)) (B.hcomp q₁L q₂L)) (B.id₂ γ)]
    simp only [B.vcomp_assoc]
    have ht := congrArg (fun t => B.vcomp t (B.assocInv β₁ (B.id₁ y₂) γ)) (B.triangle β₁ γ)
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom β₁) (B.id₂ γ)), ← ht,
        B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  -- Step 3: collapse `r4_bot • r3_out • (id₂ β₁ • insQ_full)` to `leftUnitorInv (β₁ • γ)`
  have hbot : B.vcomp
      (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ β₁) kL))
      (B.vcomp r3_out (B.hcomp (B.id₂ β₁) insQ_full)) = B.leftUnitorInv (B.comp₁ β₁ γ) := by
    dsimp only [r3_out]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ β₁) kL)),
        B.assoc_natural (B.id₂ (B.id₁ z)) (B.id₂ β₁) kL, B.hcomp_id (B.id₁ z) β₁]
    simp only [B.vcomp_assoc]
    have hsw : B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.id₁ z) β₁)) kL)
        (B.hcomp (B.vcomp (B.leftUnitorInv β₁) (B.rightUnitorHom β₁)) (B.id₂ (B.comp₁ q₁ (B.comp₁ q₂ γ)))) =
        B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv β₁) (B.rightUnitorHom β₁)) (B.id₂ γ))
          (B.hcomp (B.id₂ (B.comp₁ β₁ (B.id₁ y₂))) kL) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ (B.id₁ z) β₁)) kL), hsw]
    simp only [B.vcomp_assoc]
    have hspLR : B.hcomp (B.vcomp (B.leftUnitorInv β₁) (B.rightUnitorHom β₁)) (B.id₂ γ) =
        B.vcomp (B.hcomp (B.leftUnitorInv β₁) (B.id₂ γ)) (B.hcomp (B.rightUnitorHom β₁) (B.id₂ γ)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hspLR]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom (B.id₁ z) β₁ γ), bicat_leftUnitorInv_comp B β₁ γ]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ β₁ (B.id₁ y₂))) kL),
        ← B.hcomp_id β₁ (B.id₁ y₂),
        B.assocInv_natural (B.id₂ β₁) (B.id₂ (B.id₁ y₂)) kL]
    simp only [B.vcomp_assoc]
    have ht := congrArg (fun t => B.vcomp t (B.assocInv β₁ (B.id₁ y₂) γ)) (B.triangle β₁ γ)
    rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at ht
    rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom β₁) (B.id₂ γ)), ← ht,
        ← B.vcomp_assoc (B.hcomp (B.id₂ β₁) (B.leftUnitorHom γ)),
        B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp,
        ← B.leftUnitor_natural kL,
        B.vcomp_assoc, bicat_ins3_cancel_kL B γ q₁ q₂ q₁L q₁L_inv hq₁ q₂L q₂L_inv hq₂,
        B.hcomp_id, B.vcomp_id]
  -- Step 4: collapse `r4_top • leftUnitorInv (β₁ • γ)` to `insV_full`
  rw [hr4_split, hkβ₁, B.vcomp_assoc, hbot, B.leftUnitorInv_natural]
  dsimp only [insV, insV_full]
  congr 1
  have hspV : B.hcomp (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ β₁)))
        (B.vcomp (B.leftUnitorInv (B.comp₁ v₂ β₁))
          (B.vcomp (B.hcomp mL_inv (B.id₂ β₁)) (B.leftUnitorInv β₁)))) (B.id₂ γ) =
      B.vcomp (B.hcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ β₁))) (B.id₂ γ))
        (B.vcomp (B.hcomp (B.leftUnitorInv (B.comp₁ v₂ β₁)) (B.id₂ γ))
          (B.vcomp (B.hcomp (B.hcomp mL_inv (B.id₂ β₁)) (B.id₂ γ))
            (B.hcomp (B.leftUnitorInv β₁) (B.id₂ γ)))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hspV]
  rw [← B.vcomp_assoc (B.assocHom v₁ (B.comp₁ v₂ β₁) γ),
      ← B.assoc_natural nL_inv (B.id₂ (B.comp₁ v₂ β₁)) (B.id₂ γ), B.hcomp_id (B.comp₁ v₂ β₁) γ]
  simp only [B.vcomp_assoc]
  have hsw1 : B.vcomp (B.hcomp (B.id₂ v₁) (B.assocHom v₂ β₁ γ))
      (B.hcomp nL_inv (B.id₂ (B.comp₁ (B.comp₁ v₂ β₁) γ))) =
      B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ (B.comp₁ β₁ γ))))
        (B.hcomp (B.id₂ (B.id₁ z)) (B.assocHom v₂ β₁ γ)) := by
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ v₁) (B.assocHom v₂ β₁ γ)), hsw1]
  simp only [B.vcomp_assoc]
  congr 1
  rw [← B.vcomp_assoc (B.assocHom (B.id₁ z) (B.comp₁ v₂ β₁) γ),
      bicat_leftUnitorInv_comp B (B.comp₁ v₂ β₁) γ,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) (B.assocHom v₂ β₁ γ)),
      B.leftUnitorInv_natural (B.assocHom v₂ β₁ γ)]
  simp only [B.vcomp_assoc]
  congr 1
  rw [← B.vcomp_assoc (B.assocHom v₂ β₁ γ),
      ← B.assoc_natural mL_inv (B.id₂ β₁) (B.id₂ γ), B.hcomp_id β₁ γ,
      B.vcomp_assoc, bicat_leftUnitorInv_comp B β₁ γ]

private theorem bicat_r5_slide (B : Bicategory) {x z : B.Obj}
    {s t : B.Hom x z} (π : B.Hom2 s t)
    (v₁ v₂ : B.Hom z z)
    (nL_inv : B.Hom2 (B.id₁ z) v₁) (mL_inv : B.Hom2 (B.id₁ z) v₂) :
    let ins_s := B.vcomp (B.leftUnitorInv (B.comp₁ v₁ (B.comp₁ v₂ s)))
      (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ s)))
        (B.vcomp (B.leftUnitorInv (B.comp₁ v₂ s))
          (B.vcomp (B.hcomp mL_inv (B.id₂ s)) (B.leftUnitorInv s))))
    let ins_t := B.vcomp (B.leftUnitorInv (B.comp₁ v₁ (B.comp₁ v₂ t)))
      (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ t)))
        (B.vcomp (B.leftUnitorInv (B.comp₁ v₂ t))
          (B.vcomp (B.hcomp mL_inv (B.id₂ t)) (B.leftUnitorInv t))))
    B.vcomp (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ v₁) (B.hcomp (B.id₂ v₂) π))) ins_s =
      B.vcomp ins_t π := by
  intro ins_s ins_t
  dsimp only [ins_s, ins_t]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) _), B.leftUnitorInv_natural]
  simp only [B.vcomp_assoc]
  congr 1
  have hsw1 : B.vcomp (B.hcomp (B.id₂ v₁) (B.hcomp (B.id₂ v₂) π)) (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ s))) =
      B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v₂ t))) (B.hcomp (B.id₂ (B.id₁ z)) (B.hcomp (B.id₂ v₂) π)) := by
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ v₁) _), hsw1]
  simp only [B.vcomp_assoc]
  congr 1
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) _), B.leftUnitorInv_natural]
  simp only [B.vcomp_assoc]
  congr 1
  have hsw2 : B.vcomp (B.hcomp (B.id₂ v₂) π) (B.hcomp mL_inv (B.id₂ s)) =
      B.vcomp (B.hcomp mL_inv (B.id₂ t)) (B.hcomp (B.id₂ (B.id₁ z)) π) := by
    rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ v₂) π), hsw2,
      B.vcomp_assoc, B.leftUnitorInv_natural]

/-- Associativity coherence RHS reduction step for `TrihomomorphismPre.id T`. -/
private theorem id_assoc_coh_rhs_step (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a e
    let β₁ := T.comp₂ (T.id₂ k) (T.assoc₂ h g f)
    let β₂ := T.assoc₂ k (T.comp₁ h g) f
    let β₃ := T.comp₂ (T.assoc₂ k h g) (T.id₂ f)
    let u1 := T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ g)) (T.id₂ f)
    let u2 := T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ k h) g)) (T.id₂ f)
    let u3 := T.id₂ (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f)
    let p1 := T.comp₂ (T.id₂ (T.comp₁ k (T.comp₁ h g))) (T.id₂ f)
    let p2 := T.comp₂ (T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ h g))) (T.id₂ f)
    let q1 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ (T.comp₁ h g) f))
    let q2 := T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ (T.comp₁ h g)) (T.id₂ f))
    let v1 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ h (T.comp₁ g f)))
    let v2 := T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.id₂ (T.comp₁ g f)))
    let nR := (T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f)
    let mR := B.vcomp ((T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f))
      (T.comp₃ ((T.comp b c e).mapIdInv (T.comp₁ k h, g)) (T.id₃ (T.id₂ f)))
    let p1L := (T.comp a b e).mapIdInv (T.comp₁ k (T.comp₁ h g), f)
    let p1L_inv := (T.comp a b e).mapIdHom (T.comp₁ k (T.comp₁ h g), f)
    let p2L := B.vcomp ((T.comp a b e).mapIdInv (T.comp₁ k (T.comp₁ h g), f))
      (T.comp₃ ((T.comp b d e).mapIdInv (k, T.comp₁ h g)) (T.id₃ (T.id₂ f)))
    let p2L_inv := B.vcomp (T.comp₃ ((T.comp b d e).mapIdHom (k, T.comp₁ h g)) (T.id₃ (T.id₂ f)))
      ((T.comp a b e).mapIdHom (T.comp₁ k (T.comp₁ h g), f))
    let q1L := (T.comp a d e).mapIdInv (k, T.comp₁ (T.comp₁ h g) f)
    let q1L_inv := (T.comp a d e).mapIdHom (k, T.comp₁ (T.comp₁ h g) f)
    let q2L := B.vcomp ((T.comp a d e).mapIdInv (k, T.comp₁ (T.comp₁ h g) f))
      (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a b d).mapIdInv (T.comp₁ h g, f)))
    let q2L_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a b d).mapIdHom (T.comp₁ h g, f)))
      ((T.comp a d e).mapIdHom (k, T.comp₁ (T.comp₁ h g) f))
    let nL_inv := (T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f))
    let mL_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a c d).mapIdHom (h, T.comp₁ g f)))
      ((T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f)))
    let φ_u := B.vcomp (B.leftUnitorHom u3) (B.hcomp nR mR)
    let insP := B.vcomp (B.hcomp p1L_inv (B.id₂ (B.comp₁ p2 β₃)))
      (B.vcomp (B.leftUnitorInv (B.comp₁ p2 β₃))
        (B.vcomp (B.hcomp p2L_inv (B.id₂ β₃)) (B.leftUnitorInv β₃)))
    let trimU := B.vcomp (B.rightUnitorHom β₃) (B.hcomp (B.id₂ β₃) φ_u)
    let r1_in := B.vcomp (B.hcomp (B.id₂ (B.id₁ _)) (B.vcomp insP trimU))
      (B.vcomp (B.assocHom (B.id₁ _) β₃ (B.comp₁ u2 u1))
        (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv β₃) (B.rightUnitorHom β₃)) (B.id₂ (B.comp₁ u2 u1)))
          (B.assocInv β₃ u3 (B.comp₁ u2 u1))))
    let r1_b := B.hcomp (B.id₂ β₁)
      (B.vcomp (B.hcomp (B.id₂ β₂) r1_in) (B.assocHom β₂ β₃ (B.comp₁ u3 (B.comp₁ u2 u1))))
    let r0_b := B.assocHom β₁ (B.comp₁ β₂ β₃) (B.comp₁ u3 (B.comp₁ u2 u1))
    let natM_b := B.vcomp (B.hcomp q2L_inv (B.id₂ β₂))
      (B.vcomp (B.vcomp (B.leftUnitorInv β₂) (B.rightUnitorHom β₂)) (B.hcomp (B.id₂ β₂) p2L))
    let r3_in := B.hcomp (B.id₂ (B.id₁ _))
      (B.vcomp (B.hcomp (B.id₂ q1)
        (B.vcomp (B.assocHom q2 β₂ β₃)
          (B.vcomp (B.hcomp natM_b (B.id₂ β₃)) (B.assocInv β₂ p2 β₃))))
        (B.assocHom q1 β₂ (B.comp₁ p2 β₃)))
    let r2_in := B.vcomp (B.assocHom (B.id₁ _) (B.comp₁ q1 β₂) (B.comp₁ p2 β₃))
      (B.vcomp (B.hcomp
        (B.vcomp
          (B.vcomp (B.leftUnitorInv (B.comp₁ q1 β₂)) (B.vcomp (B.hcomp q1L_inv (B.id₂ β₂)) (B.leftUnitorInv β₂)))
          (B.vcomp (B.rightUnitorHom β₂) (B.hcomp (B.id₂ β₂) (B.vcomp (B.leftUnitorHom (B.id₁ _)) (B.hcomp (B.id₂ (B.id₁ _)) p1L)))))
        (B.id₂ (B.comp₁ p2 β₃)))
        (B.vcomp (B.assocInv β₂ (B.comp₁ (B.id₁ _) p1) (B.comp₁ p2 β₃))
          (B.hcomp (B.id₂ β₂) (B.assocInv (B.id₁ _) p1 (B.comp₁ p2 β₃)))))
    let r3_out := B.vcomp (B.assocHom (B.id₁ _) β₁ (B.comp₁ q1 (B.comp₁ q2 (B.comp₁ β₂ β₃))))
      (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorInv β₁) (B.rightUnitorHom β₁)) (B.id₂ (B.comp₁ q1 (B.comp₁ q2 (B.comp₁ β₂ β₃)))))
        (B.assocInv β₁ (B.id₁ _) (B.comp₁ q1 (B.comp₁ q2 (B.comp₁ β₂ β₃)))))
    let insV := B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v2 β₁)))
      (B.vcomp (B.leftUnitorInv (B.comp₁ v2 β₁))
        (B.vcomp (B.hcomp mL_inv (B.id₂ β₁)) (B.leftUnitorInv β₁)))
    let trimQ := B.vcomp (B.rightUnitorHom β₁)
      (B.hcomp (B.id₂ β₁) (B.vcomp (B.leftUnitorHom (B.id₁ _)) (B.hcomp q1L q2L)))
    let r4_b := B.hcomp (B.id₂ (B.id₁ _))
      (B.vcomp (B.hcomp (B.id₂ v1) (B.assocHom v2 β₁ (B.comp₁ β₂ β₃)))
        (B.vcomp (B.assocHom v1 (B.comp₁ v2 β₁) (B.comp₁ β₂ β₃))
          (B.vcomp (B.hcomp (B.vcomp insV trimQ) (B.id₂ (B.comp₁ β₂ β₃)))
            (B.vcomp (B.assocInv β₁ (B.comp₁ q1 q2) (B.comp₁ β₂ β₃)) (B.hcomp (B.id₂ β₁) (B.assocInv q1 q2 (B.comp₁ β₂ β₃)))))))
    let r5_b := B.hcomp (B.id₂ (B.id₁ _)) (B.hcomp (B.id₂ v1) (B.hcomp (B.id₂ v2) (T.pentHom k h g f)))
    (TrihomomorphismPre.id T).assocCohRHS k h g f =
      B.vcomp r5_b (B.vcomp r4_b (B.vcomp r3_out (B.vcomp (B.hcomp (B.id₂ β₁) (B.vcomp r3_in r2_in)) (B.vcomp r1_b r0_b)))) := by
  intro B β₁ β₂ β₃ u1 u2 u3 p1 p2 q1 q2 v1 v2 nR mR p1L p1L_inv p2L p2L_inv q1L q1L_inv q2L q2L_inv
    nL_inv mL_inv φ_u insP trimU r1_in r1_b r0_b natM_b r3_in r2_in r3_out insV trimQ r4_b r5_b
  dsimp only [TrihomomorphismPre.assocCohRHS, TrihomomorphismPre.id, TrihomomorphismData.id,
    TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
    TrihomomorphismData.χ₂, compProdIdEquiv, Pseudofunctor.id,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  congr 1
  congr 1
  · -- `r4 = r4_b`
    dsimp only [r4_b, insV, trimQ]
    congr 1; congr 1; congr 1; congr 1; congr 1
    have hsplit : T.comp₃ (T.id₃ (T.id₂ k)) (T.vcomp₃ (idTrimLInv T (T.assoc₂ h g f)) (idTrimR T (T.assoc₂ h g f))) =
        B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) (idTrimLInv T (T.assoc₂ h g f)))
          (T.comp₃ (T.id₃ (T.id₂ k)) (idTrimR T (T.assoc₂ h g f))) := by
      dsimp only [GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃]
      rw [← (T.comp a d e).map_vcomp]
      dsimp only [Bicategory.prod]
      rw [(T.hom d e).id_vcomp]
    change B.vcomp _ (B.vcomp _ (B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) (T.vcomp₃ (idTrimLInv T (T.assoc₂ h g f)) (idTrimR T (T.assoc₂ h g f)))) _)) = _
    rw [hsplit]
    have hL := comp2L_split_idTrimLInv T k (T.assoc₂ h g f)
    have hR := comp2L_merge_idTrimR T k (T.assoc₂ h g f)
    have hLR := congr (congrArg (T.hom a e).vcomp hL) hR
    dsimp only [B, nL_inv, mL_inv, q1L, q2L, v2, β₁, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃] at hLR ⊢
    simp only [(T.hom a e).vcomp_assoc] at hLR ⊢
    exact hLR
  · -- `r3 • r2 • (r1 • r0)`
    have hr32 : B.vcomp r3_out (B.vcomp (B.hcomp (B.id₂ β₁) (B.vcomp r3_in r2_in)) (B.vcomp r1_b r0_b)) =
        B.vcomp (B.vcomp r3_out (B.hcomp (B.id₂ β₁) r3_in)) (B.vcomp (B.hcomp (B.id₂ β₁) r2_in) (B.vcomp r1_b r0_b)) := by
      have hsp : B.hcomp (B.id₂ β₁) (B.vcomp r3_in r2_in) =
          B.vcomp (B.hcomp (B.id₂ β₁) r3_in) (B.hcomp (B.id₂ β₁) r2_in) := by
        rw [B.interchange, B.id_vcomp]
      rw [hsp]
      simp only [B.vcomp_assoc]
    rw [hr32]
    congr 1
    · -- `r3 = B.vcomp r3_out (B.hcomp (B.id₂ β₁) r3_in)`
      dsimp only [r3_out, r3_in, natM_b]
      simp only [B.vcomp_assoc]
      congr 1; congr 1
      · congr 1
        have hcid : T.comp₃ (T.id₃ (T.id₂ k)) (T.id₃ (T.assoc₂ h g f)) = T.id₃ β₁ :=
          (T.comp a d e).map_id₂ (a := (k, T.comp₁ (T.comp₁ h g) f)) (b := (k, T.comp₁ h (T.comp₁ g f)))
            (T.id₂ k, T.assoc₂ h g f)
        change B.vcomp (B.hcomp (B.id₂ (T.id₂ (T.comp₁ k (T.comp₁ h (T.comp₁ g f))))) (T.comp₃ (T.id₃ (T.id₂ k)) (T.id₃ (T.assoc₂ h g f)))) _ = _
        rw [hcid]
        dsimp only [GPSTricategoryData.id₃, PseudonaturalTrans.id]
        rw [B.hcomp_id, B.id_vcomp]
      · congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
        have hnat := assoc_natHom_id T k (T.comp₁ h g) f
        dsimp only [GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
          GPSTricategoryData.id₃, GPSTricategoryData.comp₃] at hnat
        rw [B.vcomp_assoc (B.leftUnitorInv β₂)] at hnat
        exact hnat
    · congr 1
      -- `r1 • r0 = r1_b • r0_b`
      congr 1
      · -- `r1 = r1_b`
        dsimp only [r1_b, r1_in, insP, trimU, φ_u]
        congr 1; congr 1; congr 1; congr 1; congr 1
        · have hsplit : T.comp₃ (T.vcomp₃ (idTrimLInv T (T.assoc₂ k h g)) (idTrimR T (T.assoc₂ k h g))) (T.id₃ (T.id₂ f)) =
              B.vcomp (T.comp₃ (idTrimLInv T (T.assoc₂ k h g)) (T.id₃ (T.id₂ f)))
                (T.comp₃ (idTrimR T (T.assoc₂ k h g)) (T.id₃ (T.id₂ f))) := by
            dsimp only [GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃]
            rw [← (T.comp a b e).map_vcomp]
            dsimp only [Bicategory.prod]
            rw [(T.hom a b).id_vcomp]
          change B.vcomp _ (B.vcomp _ (B.vcomp (T.comp₃ (T.vcomp₃ (idTrimLInv T (T.assoc₂ k h g)) (idTrimR T (T.assoc₂ k h g))) (T.id₃ (T.id₂ f))) _)) = _
          rw [hsplit]
          have hL := comp2R_split_idTrimLInv T (T.assoc₂ k h g) f
          have hR := comp2R_merge_idTrimR T (T.assoc₂ k h g) f
          have hLR := congr (congrArg (T.hom a e).vcomp hL) hR
          dsimp only [B, p1L_inv, p2L_inv, nR, mR, p2, u3, β₃, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, GPSTricategoryData.comp₃] at hLR ⊢
          simp only [(T.hom a e).vcomp_assoc] at hLR ⊢
          exact hLR
        · congr 1; congr 1; congr 1
          have hcid : T.comp₃ (T.id₃ (T.assoc₂ k h g)) (T.id₃ (T.id₂ f)) = T.id₃ β₃ :=
            (T.comp a b e).map_id₂ (a := (T.comp₁ (T.comp₁ k h) g, f)) (b := (T.comp₁ k (T.comp₁ h g), f))
              (T.assoc₂ k h g, T.id₂ f)
          change B.vcomp (B.hcomp (B.id₂ (T.id₂ (T.comp₁ (T.comp₁ k (T.comp₁ h g)) f))) (T.comp₃ (T.id₃ (T.assoc₂ k h g)) (T.id₃ (T.id₂ f)))) _ = _
          rw [hcid]
          dsimp only [GPSTricategoryData.id₃, PseudonaturalTrans.id]
          rw [B.hcomp_id, B.id_vcomp]
      · -- `r0 = r0_b`
        dsimp only [r0_b]
        rw [B.hcomp_id, B.id_vcomp, B.hcomp_id, B.vcomp_id]

/-- Associativity coherence RHS for `TrihomomorphismPre.id T`. -/
private theorem id_assoc_coh_rhs (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    let B := T.hom a e
    let u3 := T.id₂ (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f)
    let v1 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ h (T.comp₁ g f)))
    let v2 := T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.id₂ (T.comp₁ g f)))
    let nL_inv := (T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f))
    let mL_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a c d).mapIdHom (h, T.comp₁ g f)))
      ((T.comp a d e).mapIdHom (k, T.comp₁ h (T.comp₁ g f)))
    let nR := (T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f)
    let mR := B.vcomp ((T.comp a b e).mapIdInv (T.comp₁ (T.comp₁ k h) g, f))
      (T.comp₃ ((T.comp b c e).mapIdInv (T.comp₁ k h, g)) (T.id₃ (T.id₂ f)))
    let insert3L := B.vcomp (B.leftUnitorInv (B.comp₁ v1 (B.comp₁ v2 (T.pentTgt k h g f))))
      (B.vcomp (B.hcomp nL_inv (B.id₂ (B.comp₁ v2 (T.pentTgt k h g f))))
        (B.vcomp (B.leftUnitorInv (B.comp₁ v2 (T.pentTgt k h g f)))
          (B.vcomp (B.hcomp mL_inv (B.id₂ (T.pentTgt k h g f))) (B.leftUnitorInv (T.pentTgt k h g f)))))
    let trim3R := B.vcomp (B.rightUnitorHom (T.pentSrc k h g f))
      (B.hcomp (B.id₂ (T.pentSrc k h g f))
        (B.vcomp (B.leftUnitorHom u3)
          (B.hcomp (B.id₂ u3) (B.vcomp (B.leftUnitorHom u3) (B.hcomp nR mR)))))
    (TrihomomorphismPre.id T).assocCohRHS k h g f =
      B.vcomp insert3L (B.vcomp (T.pentHom k h g f) trim3R) := by
  intro B u3 v1 v2 nL_inv mL_inv nR mR insert3L trim3R
  let β₁ := T.comp₂ (T.id₂ k) (T.assoc₂ h g f)
  let β₂ := T.assoc₂ k (T.comp₁ h g) f
  let β₃ := T.comp₂ (T.assoc₂ k h g) (T.id₂ f)
  let u1 := T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ k h)) (T.id₂ g)) (T.id₂ f)
  let u2 := T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ k h) g)) (T.id₂ f)
  let p1 := T.comp₂ (T.id₂ (T.comp₁ k (T.comp₁ h g))) (T.id₂ f)
  let p2 := T.comp₂ (T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ h g))) (T.id₂ f)
  let q1 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ (T.comp₁ h g) f))
  let q2 := T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ (T.comp₁ h g)) (T.id₂ f))
  let p1L := (T.comp a b e).mapIdInv (T.comp₁ k (T.comp₁ h g), f)
  let p1L_inv := (T.comp a b e).mapIdHom (T.comp₁ k (T.comp₁ h g), f)
  let p2L := B.vcomp ((T.comp a b e).mapIdInv (T.comp₁ k (T.comp₁ h g), f))
    (T.comp₃ ((T.comp b d e).mapIdInv (k, T.comp₁ h g)) (T.id₃ (T.id₂ f)))
  let p2L_inv := B.vcomp (T.comp₃ ((T.comp b d e).mapIdHom (k, T.comp₁ h g)) (T.id₃ (T.id₂ f)))
    ((T.comp a b e).mapIdHom (T.comp₁ k (T.comp₁ h g), f))
  let q1L := (T.comp a d e).mapIdInv (k, T.comp₁ (T.comp₁ h g) f)
  let q1L_inv := (T.comp a d e).mapIdHom (k, T.comp₁ (T.comp₁ h g) f)
  let q2L := B.vcomp ((T.comp a d e).mapIdInv (k, T.comp₁ (T.comp₁ h g) f))
    (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a b d).mapIdInv (T.comp₁ h g, f)))
  let q2L_inv := B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) ((T.comp a b d).mapIdHom (T.comp₁ h g, f)))
    ((T.comp a d e).mapIdHom (k, T.comp₁ (T.comp₁ h g) f))
  have hp1 : B.vcomp p1L p1L_inv = B.id₂ (T.id₂ (T.comp₁ (T.comp₁ k (T.comp₁ h g)) f)) :=
    (T.comp a b e).mapId_inv_hom (T.comp₁ k (T.comp₁ h g), f)
  have hp2 : B.vcomp p2L p2L_inv = B.id₂ (T.id₂ (T.comp₁ (T.comp₁ k (T.comp₁ h g)) f)) := by
    dsimp only [p2L, p2L_inv, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp a b e).mapHom2 _), ← (T.comp a b e).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.comp b d e).mapId_inv_hom, (T.hom a b).id_vcomp, (T.comp a b e).map_id₂,
        B.id_vcomp, (T.comp a b e).mapId_inv_hom]
  have hq1 : B.vcomp q1L q1L_inv = B.id₂ (T.id₂ (T.comp₁ k (T.comp₁ (T.comp₁ h g) f))) :=
    (T.comp a d e).mapId_inv_hom (k, T.comp₁ (T.comp₁ h g) f)
  have hq2 : B.vcomp q2L q2L_inv = B.id₂ (T.id₂ (T.comp₁ k (T.comp₁ (T.comp₁ h g) f))) := by
    dsimp only [q2L, q2L_inv, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp a d e).mapHom2 _), ← (T.comp a d e).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.hom d e).id_vcomp, (T.comp a b d).mapId_inv_hom, (T.comp a d e).map_id₂,
        B.id_vcomp, (T.comp a d e).mapId_inv_hom]
  rw [id_assoc_coh_rhs_step T k h g f,
      bicat_r1_trim3R B β₁ β₂ β₃ u1 u2 p1 p2 nR mR p1L_inv p2L_inv]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ β₁) _),
      B.interchange, B.id_vcomp,
      bicat_r2_r3_mid B β₂ β₃ p1 p2 q1 q2 p1L p1L_inv hp1 p2L p2L_inv hp2 q1L_inv q2L_inv]
  rw [← B.vcomp_assoc _ _ trim3R,
      ← B.vcomp_assoc _ _ trim3R,
      bicat_r4_r3_top B β₁ (B.comp₁ β₂ β₃) q1 q2 v1 v2 q1L q1L_inv hq1 q2L q2L_inv hq2 nL_inv mL_inv,
      ← B.vcomp_assoc _ _ trim3R,
      bicat_r5_slide B (T.pentHom k h g f) v1 v2 nL_inv mL_inv,
      B.vcomp_assoc]

/-- Associativity coherence for `TrihomomorphismPre.id T`. -/
private theorem id_assoc_coh (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (TrihomomorphismPre.id T).assocCohLHS k h g f = (TrihomomorphismPre.id T).assocCohRHS k h g f :=
  (id_assoc_coh_lhs T k h g f).trans (id_assoc_coh_rhs T k h g f).symm

/-- Identity weak trihomomorphism `Id_T : T → T`. -/
def Trihomomorphism.id (T : GPSTricategory) : Trihomomorphism T T where
  toTrihomomorphismPre := TrihomomorphismPre.id T
  trihom_assoc_coh k h g f := id_assoc_coh T k h g f
  trihom_unit_coh g f := id_unit_coh T g f

/-- Identity constructive triequivalence `T ≃ T`. -/
def Triequivalence.id (T : GPSTricategory) : Triequivalence T T where
  toFun := Trihomomorphism.id T
  localBiequiv a b := Biequivalence.id (T.hom a b)
  localBiequiv_eq _ _ := rfl
  invObj a := a
  biessSurj y := InternalBiequiv.refl T y

end TriDHTT
