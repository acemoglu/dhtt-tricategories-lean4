/-
  TriDHTT — Constructive Bicategory Strictification (Mac Lane–Bénabou Coherence)
  For every weak `B : Bicategory`, constructs:
  1. `strictifyBicat B : Strict2Cat` with `Obj := B.Obj : Type 0` via free composable
     1-cell paths `BicatPath1 B a b`, strict list-append 1-cell composition, and 2-cells
     `B.Hom2 (eval₁ p) (eval₁ q)`.
  2. `bicatStrictifyEquiv B : Biequivalence B (Bicategory.ofStrict2Cat (strictifyBicat B))`.
  100% constructive (zero `Classical.choice`, zero `sorry`, zero `Quot.sound`, Mathlib-free).
-/
import TriDHTT.Coherence.Biequivalence

set_option autoImplicit false

namespace TriDHTT

/-! ## 1. Free Composable 1-Cell Paths `BicatPath1` and Evaluation -/

/-- Free composable 1-cell paths in a weak bicategory `B`. -/
inductive BicatPath1 (B : Bicategory) : B.Obj → B.Obj → Type where
  | nil : ∀ {a : B.Obj}, BicatPath1 B a a
  | cons : ∀ {a b c : B.Obj}, B.Hom b c → BicatPath1 B a b → BicatPath1 B a c

namespace BicatPath1

/-- Strict composition of paths by list append: `q ++ p`. -/
@[reducible] def append {B : Bicategory} {a b c : B.Obj} :
    BicatPath1 B b c → BicatPath1 B a b → BicatPath1 B a c
  | .nil, p => p
  | .cons g q, p => .cons g (append q p)

@[simp] theorem nil_append {B : Bicategory} {a b : B.Obj} (p : BicatPath1 B a b) :
    append .nil p = p := rfl

@[simp] theorem append_nil {B : Bicategory} {a b : B.Obj} :
    (p : BicatPath1 B a b) → append p .nil = p
  | .nil => rfl
  | .cons f p => congrArg (BicatPath1.cons f) (append_nil p)

theorem append_assoc {B : Bicategory} {a b c d : B.Obj} :
    (r : BicatPath1 B c d) → (q : BicatPath1 B b c) → (p : BicatPath1 B a b) →
    append (append r q) p = append r (append q p)
  | .nil, _, _ => rfl
  | .cons k r, q, p => congrArg (BicatPath1.cons k) (append_assoc r q p)

/-- Right-associated evaluation of a 1-cell path in `B`. -/
@[reducible] def eval₁ {B : Bicategory} {a b : B.Obj} : BicatPath1 B a b → B.Hom a b
  | .nil => B.id₁ _
  | .cons f p => B.comp₁ f (eval₁ p)

/-- Forward compositor 2-isomorphism `eval₁ q ∘ eval₁ p ⇛ eval₁ (q ++ p)`. -/
def evalCompHom (B : Bicategory) {a b c : B.Obj} :
    (q : BicatPath1 B b c) → (p : BicatPath1 B a b) →
    B.Hom2 (B.comp₁ q.eval₁ p.eval₁) (q.append p).eval₁
  | .nil, p => B.leftUnitorHom p.eval₁
  | .cons g q, p =>
      B.vcomp (B.hcomp (B.id₂ g) (evalCompHom B q p))
        (B.assocHom g q.eval₁ p.eval₁)

/-- Inverse compositor 2-isomorphism `eval₁ (q ++ p) ⇛ eval₁ q ∘ eval₁ p`. -/
def evalCompInv (B : Bicategory) {a b c : B.Obj} :
    (q : BicatPath1 B b c) → (p : BicatPath1 B a b) →
    B.Hom2 (q.append p).eval₁ (B.comp₁ q.eval₁ p.eval₁)
  | .nil, p => B.leftUnitorInv p.eval₁
  | .cons g q, p =>
      B.vcomp (B.assocInv g q.eval₁ p.eval₁)
        (B.hcomp (B.id₂ g) (evalCompInv B q p))

theorem evalComp_inv_hom (B : Bicategory) {a b c : B.Obj} :
    (q : BicatPath1 B b c) → (p : BicatPath1 B a b) →
    B.vcomp (evalCompInv B q p) (evalCompHom B q p) = B.id₂ (B.comp₁ q.eval₁ p.eval₁)
  | .nil, p => B.leftUnitor_inv_hom p.eval₁
  | .cons g q, p => by
      dsimp only [evalCompInv, evalCompHom, eval₁, append]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ g) (evalCompInv B q p)),
          B.interchange, B.id_vcomp, evalComp_inv_hom B q p, B.hcomp_id, B.id_vcomp,
          B.assoc_inv_hom]

theorem evalComp_hom_inv (B : Bicategory) {a b c : B.Obj} :
    (q : BicatPath1 B b c) → (p : BicatPath1 B a b) →
    B.vcomp (evalCompHom B q p) (evalCompInv B q p) = B.id₂ (q.append p).eval₁
  | .nil, p => B.leftUnitor_hom_inv p.eval₁
  | .cons g q, p => by
      dsimp only [evalCompInv, evalCompHom, eval₁, append]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom g q.eval₁ p.eval₁),
          B.assoc_hom_inv, B.id_vcomp, B.interchange, B.id_vcomp,
          evalComp_hom_inv B q p, B.hcomp_id]

end BicatPath1

/-! ## 2. Homogeneous `eqToHom2B` Transport & `evalComp` Coherence -/

/-- Canonical identity 2-cell in `B` induced by propositional equality of 1-cells. -/
def eqToHom2B (B : Bicategory) {a b : B.Obj} {f g : B.Hom a b} (h : f = g) :
    B.Hom2 f g :=
  match g, h with
  | _, rfl => B.id₂ f

@[simp] theorem eqToHom2B_refl (B : Bicategory) {a b : B.Obj} (f : B.Hom a b) :
    eqToHom2B B (rfl : f = f) = B.id₂ f := rfl

theorem eqToHom2B_trans (B : Bicategory) {a b : B.Obj} {f g h : B.Hom a b}
    (h₁ : f = g) (h₂ : g = h) :
    B.vcomp (eqToHom2B B h₂) (eqToHom2B B h₁) = eqToHom2B B (h₁.trans h₂) := by
  cases h₁; cases h₂
  exact B.id_vcomp (B.id₂ f)

theorem eqToHom2B_congrArg_cons (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) {p₁ p₂ : BicatPath1 B a b} (h : p₁ = p₂) :
    eqToHom2B B (congrArg BicatPath1.eval₁ (congrArg (BicatPath1.cons g) h)) =
      B.hcomp (B.id₂ g) (eqToHom2B B (congrArg BicatPath1.eval₁ h)) := by
  cases h
  exact (B.hcomp_id g p₁.eval₁).symm

/-- Right-unit coherence for `evalCompHom`:
`eqToHom₂ (p ++ [] = p) ∘ evalCompHom p [] = ρ_{eval₁ p}`. -/
theorem evalComp_rightUnit (B : Bicategory) {a b : B.Obj} :
    (p : BicatPath1 B a b) →
    B.vcomp (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p)))
      (BicatPath1.evalCompHom B p .nil) =
    B.rightUnitorHom p.eval₁
  | .nil => by
      change B.vcomp (B.id₂ (B.id₁ a)) (B.leftUnitorHom (B.id₁ a)) = B.rightUnitorHom (B.id₁ a)
      rw [B.id_vcomp]
      exact B.leftUnitor_id_eq_rightUnitor_id a
  | .cons f p => by
      have hstep : eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (.cons f p))) =
          B.hcomp (B.id₂ f) (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p))) :=
        eqToHom2B_congrArg_cons B f (BicatPath1.append_nil p)
      rw [hstep]
      dsimp only [BicatPath1.evalCompHom, BicatPath1.eval₁, BicatPath1.append]
      rw [← B.vcomp_assoc, B.interchange, B.id_vcomp,
          evalComp_rightUnit B p, B.rightUnitor_comp]

/-- Associativity hexagon for `evalCompHom` (proved by induction on `r` using
Kelly's `leftUnitor_comp_assoc` in the base case and Mac Lane's `pentagon` in the step). -/
theorem evalComp_assoc (B : Bicategory) {a b c d : B.Obj} :
    (r : BicatPath1 B c d) → (q : BicatPath1 B b c) → (p : BicatPath1 B a b) →
    B.vcomp (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc r q p)))
      (B.vcomp (BicatPath1.evalCompHom B (r.append q) p)
        (B.hcomp (BicatPath1.evalCompHom B r q) (B.id₂ p.eval₁))) =
    B.vcomp (BicatPath1.evalCompHom B r (q.append p))
      (B.vcomp (B.hcomp (B.id₂ r.eval₁) (BicatPath1.evalCompHom B q p))
        (B.assocHom r.eval₁ q.eval₁ p.eval₁))
  | .nil, q, p => by
      change B.vcomp (B.id₂ (q.append p).eval₁)
        (B.vcomp (BicatPath1.evalCompHom B q p) (B.hcomp (B.leftUnitorHom q.eval₁) (B.id₂ p.eval₁))) =
        B.vcomp (B.leftUnitorHom (q.append p).eval₁)
          (B.vcomp (B.hcomp (B.id₂ (B.id₁ _)) (BicatPath1.evalCompHom B q p))
            (B.assocHom (B.id₁ _) q.eval₁ p.eval₁))
      rw [B.id_vcomp, ← B.vcomp_assoc,
          ← B.leftUnitor_natural (BicatPath1.evalCompHom B q p),
          B.vcomp_assoc, B.leftUnitor_comp_assoc]
  | .cons k r, q, p => by
      have hstep : eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (.cons k r) q p)) =
          B.hcomp (B.id₂ k) (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc r q p))) :=
        eqToHom2B_congrArg_cons B k (BicatPath1.append_assoc r q p)
      rw [hstep]
      dsimp only [BicatPath1.append, BicatPath1.evalCompHom, BicatPath1.eval₁]
      have hLsplit :
          B.hcomp (B.vcomp (B.hcomp (B.id₂ k) (BicatPath1.evalCompHom B r q))
            (B.assocHom k r.eval₁ q.eval₁)) (B.id₂ p.eval₁) =
          B.vcomp (B.hcomp (B.hcomp (B.id₂ k) (BicatPath1.evalCompHom B r q)) (B.id₂ p.eval₁))
            (B.hcomp (B.assocHom k r.eval₁ q.eval₁) (B.id₂ p.eval₁)) := by
        rw [B.interchange, B.id_vcomp]
      rw [hLsplit]
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.assocHom k (r.append q).eval₁ p.eval₁),
          ← B.assoc_natural (B.id₂ k) (BicatPath1.evalCompHom B r q) (B.id₂ p.eval₁)]
      simp only [← B.vcomp_assoc]
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
          B.vcomp_assoc (eqToHom2B B _), evalComp_assoc B r q p]
      have hRsplit :
          B.hcomp (B.id₂ k)
            (B.vcomp (BicatPath1.evalCompHom B r (q.append p))
              (B.vcomp (B.hcomp (B.id₂ r.eval₁) (BicatPath1.evalCompHom B q p))
                (B.assocHom r.eval₁ q.eval₁ p.eval₁))) =
          B.vcomp (B.hcomp (B.id₂ k) (BicatPath1.evalCompHom B r (q.append p)))
            (B.vcomp (B.hcomp (B.id₂ k) (B.hcomp (B.id₂ r.eval₁) (BicatPath1.evalCompHom B q p)))
              (B.hcomp (B.id₂ k) (B.assocHom r.eval₁ q.eval₁ p.eval₁))) := by
        rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
      rw [hRsplit]
      simp only [B.vcomp_assoc]
      rw [B.pentagon k r.eval₁ q.eval₁ p.eval₁]
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ k) (B.hcomp (B.id₂ r.eval₁) (BicatPath1.evalCompHom B q p))),
          B.assoc_natural (B.id₂ k) (B.id₂ r.eval₁) (BicatPath1.evalCompHom B q p),
          B.hcomp_id, B.vcomp_assoc]

/-! ## 3. The Strictified Strict 2-Category `strictifyBicat B` -/

/-- Core strict 2-category of `strictifyBicat B`. -/
abbrev strictifyBicatCore (B : Bicategory) : Strict2CatCore where
  Obj := B.Obj
  Hom := BicatPath1 B
  Hom2 p q := B.Hom2 p.eval₁ q.eval₁
  id₁ _ := .nil
  comp₁ q p := q.append p
  id_comp₁ p := BicatPath1.nil_append p
  comp₁_id p := BicatPath1.append_nil p
  assoc₁ r q p := BicatPath1.append_assoc r q p
  id₂ p := B.id₂ p.eval₁
  vcomp β α := B.vcomp β α
  id_vcomp α := B.id_vcomp α
  vcomp_id α := B.vcomp_id α
  vcomp_assoc γ β α := B.vcomp_assoc γ β α
  hcomp {_ _ _} {q₁ q₂} {p₁ p₂} β α :=
    B.vcomp (BicatPath1.evalCompHom B q₂ p₂)
      (B.vcomp (B.hcomp β α) (BicatPath1.evalCompInv B q₁ p₁))
  hcomp_id q p := by
    rw [B.hcomp_id, B.id_vcomp, BicatPath1.evalComp_hom_inv]
  interchange β₂ β₁ α₂ α₁ := by
    rw [B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (BicatPath1.evalCompInv B _ _),
        BicatPath1.evalComp_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp β₂ α₂), B.interchange]

private theorem strictify_eqToHom₂_eq (B : Bicategory) {a b : B.Obj}
    {p q : BicatPath1 B a b} (h : p = q) :
    (strictifyBicatCore B).eqToHom₂ h = eqToHom2B B (congrArg BicatPath1.eval₁ h) := by
  cases h; rfl

/-- **Constructive Mac Lane–Bénabou Strictification**: turns any weak
`B : Bicategory` into a strict 2-category `strictifyBicat B : Strict2Cat`
with the exact same `Obj := B.Obj : Type 0`. -/
abbrev strictifyBicat (B : Bicategory) : Strict2Cat where
  toStrict2CatCore := strictifyBicatCore B
  id_hcomp {_ _} {_ _} Φ := by
    dsimp only [strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
    rw [strictify_eqToHom₂_eq, strictify_eqToHom₂_eq]
    rw [eqToHom2B_refl, eqToHom2B_refl, B.id_vcomp, B.vcomp_id,
        ← B.vcomp_assoc, ← B.leftUnitor_natural Φ, B.vcomp_assoc,
        B.leftUnitor_hom_inv, B.vcomp_id]
  hcomp_id_right {_ _} {p₁ p₂} Φ := by
    dsimp only [strictifyBicatCore]
    rw [strictify_eqToHom₂_eq, strictify_eqToHom₂_eq]
    rw [← B.vcomp_assoc, evalComp_rightUnit B p₂]
    have hinv : B.vcomp (B.rightUnitorHom p₁.eval₁) (BicatPath1.evalCompInv B p₁ .nil) =
        eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p₁)) := by
      have h1 := congrArg (fun z => B.vcomp z (BicatPath1.evalCompInv B p₁ .nil)) (evalComp_rightUnit B p₁)
      rw [B.vcomp_assoc, BicatPath1.evalComp_hom_inv, B.vcomp_id] at h1
      exact h1.symm
    have hstep : B.vcomp (B.rightUnitorHom p₂.eval₁)
        (B.vcomp (B.hcomp Φ (B.id₂ (B.id₁ _))) (BicatPath1.evalCompInv B p₁ .nil)) =
        B.vcomp Φ (B.vcomp (B.rightUnitorHom p₁.eval₁) (BicatPath1.evalCompInv B p₁ .nil)) := by
      rw [← B.vcomp_assoc, ← B.rightUnitor_natural Φ, B.vcomp_assoc]
    exact hstep.trans (congrArg (B.vcomp Φ) hinv)
  hcomp_assoc {_ _ _ _} {r₁ r₂} {q₁ q₂} {p₁ p₂} Θ Ψ Φ := by
    dsimp only [strictifyBicatCore]
    rw [strictify_eqToHom₂_eq, strictify_eqToHom₂_eq]
    have hL : B.hcomp (B.vcomp (BicatPath1.evalCompHom B r₂ q₂)
          (B.vcomp (B.hcomp Θ Ψ) (BicatPath1.evalCompInv B r₁ q₁))) Φ =
        B.vcomp (B.hcomp (BicatPath1.evalCompHom B r₂ q₂) (B.id₂ p₂.eval₁))
          (B.vcomp (B.hcomp (B.hcomp Θ Ψ) Φ)
            (B.hcomp (BicatPath1.evalCompInv B r₁ q₁) (B.id₂ p₁.eval₁))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id]
    have hR : B.hcomp Θ (B.vcomp (BicatPath1.evalCompHom B q₂ p₂)
          (B.vcomp (B.hcomp Ψ Φ) (BicatPath1.evalCompInv B q₁ p₁))) =
        B.vcomp (B.hcomp (B.id₂ r₂.eval₁) (BicatPath1.evalCompHom B q₂ p₂))
          (B.vcomp (B.hcomp Θ (B.hcomp Ψ Φ))
            (B.hcomp (B.id₂ r₁.eval₁) (BicatPath1.evalCompInv B q₁ p₁))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id]
    rw [hL, hR]
    simp only [← B.vcomp_assoc]
    have hev := evalComp_assoc B r₂ q₂ p₂
    rw [← B.vcomp_assoc (eqToHom2B B _)] at hev
    rw [hev]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom r₂.eval₁ q₂.eval₁ p₂.eval₁),
        ← B.assoc_natural Θ Ψ Φ]
    simp only [B.vcomp_assoc]
    congr 1; congr 1; congr 1
    have h1 := evalComp_assoc B r₁ q₁ p₁
    have h2 := congrArg (fun z =>
      B.vcomp (B.vcomp (B.hcomp (B.id₂ r₁.eval₁) (BicatPath1.evalCompInv B q₁ p₁))
        (BicatPath1.evalCompInv B r₁ (q₁.append p₁)))
        (B.vcomp z (B.vcomp (B.hcomp (BicatPath1.evalCompInv B r₁ q₁) (B.id₂ p₁.eval₁))
          (BicatPath1.evalCompInv B (r₁.append q₁) p₁)))) h1
    simp only [B.vcomp_assoc] at h2
    rw [← B.vcomp_assoc (B.hcomp (BicatPath1.evalCompHom B r₁ q₁) (B.id₂ p₁.eval₁)),
        B.interchange, BicatPath1.evalComp_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        BicatPath1.evalComp_hom_inv, B.vcomp_id] at h2
    rw [← B.vcomp_assoc (BicatPath1.evalCompInv B r₁ (q₁.append p₁)),
        BicatPath1.evalComp_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ r₁.eval₁) (BicatPath1.evalCompInv B q₁ p₁))
          (B.hcomp (B.id₂ r₁.eval₁) (BicatPath1.evalCompHom B q₁ p₁)),
        B.interchange, B.id_vcomp, BicatPath1.evalComp_inv_hom, B.hcomp_id, B.id_vcomp] at h2
    exact h2.symm

private theorem strictifyBicat_eqToHom₂ (B : Bicategory) {a b : B.Obj}
    {p q : BicatPath1 B a b} (h : p = q) :
    (strictifyBicat B).eqToHom₂ h = eqToHom2B B (congrArg BicatPath1.eval₁ h) := by
  cases h; rfl

/-! ## 4. Helper Lemmas for Singleton Paths `.cons f .nil` -/

namespace BicatPath1

/-- For a singleton path `.cons g .nil`, `evalCompHom` simplifies via `B.triangle`
to `ρ_g ⋆ id_{p.eval₁}`. -/
theorem evalCompHom_singleton (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) (p : BicatPath1 B a b) :
    evalCompHom B (.cons g .nil) p =
      B.hcomp (B.rightUnitorHom g) (B.id₂ p.eval₁) := by
  dsimp only [evalCompHom, eval₁]
  exact B.triangle g p.eval₁

theorem evalCompInv_singleton (B : Bicategory) {a b c : B.Obj}
    (g : B.Hom b c) (p : BicatPath1 B a b) :
    evalCompInv B (.cons g .nil) p =
      B.hcomp (B.rightUnitorInv g) (B.id₂ p.eval₁) := by
  have h1 : B.vcomp (evalCompInv B (.cons g .nil) p)
      (B.hcomp (B.rightUnitorHom g) (B.id₂ p.eval₁)) =
      B.id₂ (B.comp₁ (B.comp₁ g (B.id₁ b)) p.eval₁) := by
    rw [← evalCompHom_singleton]; exact evalComp_inv_hom B (.cons g .nil) p
  have h2 := congrArg (fun z => B.vcomp z (B.hcomp (B.rightUnitorInv g) (B.id₂ p.eval₁))) h1
  rw [B.vcomp_assoc, B.interchange, B.rightUnitor_hom_inv, B.id_vcomp,
      B.hcomp_id, B.vcomp_id, B.id_vcomp] at h2
  exact h2

/-- Right-unitor coherence on `f ∘ id`: `ρ_{f ∘ id} = ρ_f ⋆ id_{id}`. -/
theorem rightUnitor_comp_id (B : Bicategory) {a b : B.Obj} (f : B.Hom a b) :
    B.rightUnitorHom (B.comp₁ f (B.id₁ a)) =
      B.hcomp (B.rightUnitorHom f) (B.id₂ (B.id₁ a)) := by
  have hn := B.rightUnitor_natural (B.rightUnitorHom f)
  have hc := congrArg (B.vcomp (B.rightUnitorInv f)) hn
  rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.rightUnitor_inv_hom, B.id_vcomp, B.id_vcomp] at hc
  exact hc

/-- Inverse right-unitor coherence on `f ∘ id`: `ρ⁻¹_{f ∘ id} = ρ⁻¹_f ⋆ id_{id}`. -/
theorem rightUnitorInv_comp_id (B : Bicategory) {a b : B.Obj} (f : B.Hom a b) :
    B.rightUnitorInv (B.comp₁ f (B.id₁ a)) =
      B.hcomp (B.rightUnitorInv f) (B.id₂ (B.id₁ a)) := by
  have h1 := B.rightUnitor_inv_hom (B.comp₁ f (B.id₁ a))
  rw [rightUnitor_comp_id B f] at h1
  have h2 := congrArg (fun z => B.vcomp z (B.hcomp (B.rightUnitorInv f) (B.id₂ (B.id₁ a)))) h1
  rw [B.vcomp_assoc, B.interchange, B.rightUnitor_hom_inv, B.id_vcomp,
      B.hcomp_id, B.vcomp_id, B.id_vcomp] at h2
  exact h2

end BicatPath1

/-! ## 5. Forward and Backward Pseudofunctors `toStrict` and `fromStrict` -/

/-- Forward pseudofunctor `B → strictifyBicat B` sending `f` to `[f]` (`BicatPath1.cons f .nil`). -/
def toStrict (B : Bicategory) :
    Pseudofunctor B (Bicategory.ofStrict2Cat (strictifyBicat B)) where
  mapObj a := a
  mapHom f := .cons f .nil
  mapHom2 α := B.hcomp α (B.id₂ (B.id₁ _))
  map_id₂ f := B.hcomp_id f (B.id₁ _)
  map_vcomp β α := by
    dsimp only [Bicategory.ofStrict2Cat, strictifyBicat, strictifyBicatCore]
    rw [B.interchange, B.id_vcomp]
  mapCompHom g f := B.assocInv g f (B.id₁ _)
  mapCompInv g f := B.assocHom g f (B.id₁ _)
  mapComp_inv_hom g f := B.assoc_hom_inv g f (B.id₁ _)
  mapComp_hom_inv g f := B.assoc_inv_hom g f (B.id₁ _)
  mapComp_natural {a b c} {g₁ g₂} {f₁ f₂} β α := by
    dsimp only [Bicategory.ofStrict2Cat, strictifyBicat, strictifyBicatCore]
    rw [BicatPath1.evalCompHom_singleton, BicatPath1.evalCompInv_singleton]
    have hsimp :
        B.vcomp (B.hcomp (B.rightUnitorHom g₂) (B.id₂ (B.comp₁ f₂ (B.id₁ a))))
          (B.vcomp (B.hcomp (B.hcomp β (B.id₂ (B.id₁ b))) (B.hcomp α (B.id₂ (B.id₁ a))))
            (B.hcomp (B.rightUnitorInv g₁) (B.id₂ (B.comp₁ f₁ (B.id₁ a))))) =
        B.hcomp β (B.hcomp α (B.id₂ (B.id₁ a))) := by
      rw [← B.vcomp_assoc, B.interchange, B.id_vcomp, ← B.rightUnitor_natural β,
          B.interchange, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id, B.vcomp_id]
    exact (B.assocInv_natural β α (B.id₂ (B.id₁ a))).trans
      (congrArg (B.vcomp (B.assocInv g₂ f₂ (B.id₁ a))) hsimp.symm)
  mapIdHom a := B.rightUnitorInv (B.id₁ a)
  mapIdInv a := B.rightUnitorHom (B.id₁ a)
  mapId_inv_hom a := B.rightUnitor_hom_inv (B.id₁ a)
  mapId_hom_inv a := B.rightUnitor_inv_hom (B.id₁ a)
  map_assoc {a b c d} h g f := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [strictifyBicat_eqToHom₂, eqToHom2B_refl, B.vcomp_id]
    have hR :
        B.vcomp (BicatPath1.evalCompHom B (.cons h .nil) (.cons (B.comp₁ g f) .nil))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ h (B.id₁ c))) (B.assocInv g f (B.id₁ a)))
            (BicatPath1.evalCompInv B (.cons h .nil) (.cons g (.cons f .nil)))) =
        B.hcomp (B.id₂ h) (B.assocInv g f (B.id₁ a)) := by
      rw [BicatPath1.evalCompHom_singleton, BicatPath1.evalCompInv_singleton,
          ← B.vcomp_assoc, B.interchange, B.id_vcomp, B.vcomp_id,
          B.interchange, B.rightUnitor_hom_inv, B.vcomp_id]
    have hL :
        B.vcomp (BicatPath1.evalCompHom B (.cons (B.comp₁ h g) .nil) (.cons f .nil))
          (B.vcomp (B.hcomp (B.assocInv h g (B.id₁ b)) (B.id₂ (B.comp₁ f (B.id₁ a))))
            (BicatPath1.evalCompInv B (.cons h (.cons g .nil)) (.cons f .nil))) =
        B.assocInv h g (B.comp₁ f (B.id₁ a)) := by
      rw [BicatPath1.evalCompHom_singleton]
      change B.vcomp (B.hcomp (B.rightUnitorHom (B.comp₁ h g)) (B.id₂ (B.comp₁ f (B.id₁ a))))
        (B.vcomp (B.hcomp (B.assocInv h g (B.id₁ b)) (B.id₂ (B.comp₁ f (B.id₁ a))))
          (B.vcomp (B.assocInv h (B.comp₁ g (B.id₁ b)) (B.comp₁ f (B.id₁ a)))
            (B.hcomp (B.id₂ h) (BicatPath1.evalCompInv B (.cons g .nil) (.cons f .nil))))) =
        B.assocInv h g (B.comp₁ f (B.id₁ a))
      rw [BicatPath1.evalCompInv_singleton]
      have hrg : B.vcomp (B.rightUnitorHom (B.comp₁ h g)) (B.assocInv h g (B.id₁ b)) =
          B.hcomp (B.id₂ h) (B.rightUnitorHom g) := by
        have h1 := congrArg (fun z => B.vcomp z (B.assocInv h g (B.id₁ b))) (B.rightUnitor_comp h g)
        rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at h1
        exact h1.symm
      rw [← B.vcomp_assoc, ← B.vcomp_assoc,
          B.interchange, B.id_vcomp, hrg,
          B.assocInv_natural (B.id₂ h) (B.rightUnitorHom g) (B.id₂ (B.comp₁ f (B.id₁ a))),
          B.vcomp_assoc, B.interchange, B.id_vcomp, B.interchange,
          B.rightUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.hcomp_id, B.vcomp_id]
    rw [hL, hR]
    have hp := B.pentagon_inv h g f (B.id₁ a)
    have hp2 := congrArg (B.vcomp (B.hcomp (B.assocHom h g f) (B.id₂ (B.id₁ a)))) hp
    rw [← B.vcomp_assoc, B.interchange, B.assoc_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp] at hp2
    exact hp2.symm
  map_leftUnitor {a b} f := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [strictifyBicat_eqToHom₂, eqToHom2B_refl]
    rw [BicatPath1.evalCompHom_singleton]
    dsimp only [BicatPath1.evalCompInv, BicatPath1.eval₁]
    rw [← B.vcomp_assoc (B.hcomp (B.rightUnitorHom (B.id₁ b)) _),
        B.interchange, B.rightUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc, ← B.leftUnitor_comp f (B.id₁ a), B.leftUnitor_hom_inv]
  map_rightUnitor {a b} f := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [strictifyBicat_eqToHom₂, eqToHom2B_refl]
    rw [BicatPath1.evalCompHom_singleton, BicatPath1.evalCompInv_singleton]
    have hsimp :
        B.vcomp (B.hcomp (B.rightUnitorHom f) (B.id₂ (B.comp₁ (B.id₁ a) (B.id₁ a))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f (B.id₁ a))) (B.rightUnitorInv (B.id₁ a)))
            (B.hcomp (B.rightUnitorInv f) (B.id₂ (B.id₁ a)))) =
        B.hcomp (B.id₂ f) (B.rightUnitorInv (B.id₁ a)) := by
      rw [← B.vcomp_assoc, B.interchange, B.id_vcomp, B.vcomp_id,
          B.interchange, B.rightUnitor_hom_inv, B.vcomp_id]
    rw [hsimp, ← B.rightUnitorInv_comp f (B.id₁ a),
        ← BicatPath1.rightUnitor_comp_id B f, B.rightUnitor_hom_inv]

/-- Backward pseudofunctor `strictifyBicat B → B` given by path evaluation `BicatPath1.eval₁`. -/
def fromStrict (B : Bicategory) :
    Pseudofunctor (Bicategory.ofStrict2Cat (strictifyBicat B)) B where
  mapObj a := a
  mapHom p := p.eval₁
  mapHom2 α := α
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  mapCompHom q p := BicatPath1.evalCompHom B q p
  mapCompInv q p := BicatPath1.evalCompInv B q p
  mapComp_inv_hom q p := BicatPath1.evalComp_inv_hom B q p
  mapComp_hom_inv q p := BicatPath1.evalComp_hom_inv B q p
  mapComp_natural β α := by
    dsimp only [Bicategory.ofStrict2Cat, strictifyBicat, strictifyBicatCore]
    rw [B.vcomp_assoc, B.vcomp_assoc, BicatPath1.evalComp_inv_hom, B.vcomp_id]
  mapIdHom a := B.id₂ (B.id₁ a)
  mapIdInv a := B.id₂ (B.id₁ a)
  mapId_inv_hom _ := B.id_vcomp _
  mapId_hom_inv _ := B.id_vcomp _
  map_assoc r q p := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [strictifyBicat_eqToHom₂]
    exact evalComp_assoc B r q p
  map_leftUnitor p := by
    dsimp only [Bicategory.ofStrict2Cat, BicatPath1.evalCompHom, BicatPath1.eval₁]
    rw [strictifyBicat_eqToHom₂, eqToHom2B_refl, B.hcomp_id, B.vcomp_id, B.id_vcomp]
  map_rightUnitor p := by
    dsimp only [Bicategory.ofStrict2Cat, BicatPath1.eval₁]
    rw [strictifyBicat_eqToHom₂, B.hcomp_id, B.vcomp_id]
    exact evalComp_rightUnit B p

/-! ## 6. Unit Adjoint Equivalence `Id_B ≃ fromStrict ∘ toStrict` -/

private def strictifyUnitTo (B : Bicategory) :
    PseudonaturalTrans (Pseudofunctor.id B) ((fromStrict B).comp (toStrict B)) where
  app a := B.id₁ a
  natHom {a _} f :=
    B.vcomp (B.rightUnitorInv (B.comp₁ f (B.id₁ a)))
      (B.vcomp (B.rightUnitorInv f) (B.leftUnitorHom f))
  natInv {a _} f :=
    B.vcomp (B.leftUnitorInv f)
      (B.vcomp (B.rightUnitorHom f) (B.rightUnitorHom (B.comp₁ f (B.id₁ a))))
  nat_inv_hom {a _} f := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.rightUnitorHom (B.comp₁ f (B.id₁ a))), B.rightUnitor_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.rightUnitorHom f), B.rightUnitor_hom_inv, B.id_vcomp,
        B.leftUnitor_inv_hom]
  nat_hom_inv {a _} f := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.leftUnitorHom f), B.leftUnitor_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.rightUnitorInv f), B.rightUnitor_inv_hom, B.id_vcomp,
        B.rightUnitor_inv_hom]
  nat_naturality {a _} {f₁ f₂} α := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    rw [← B.vcomp_assoc, B.rightUnitorInv_natural (B.hcomp α (B.id₂ (B.id₁ a))),
        B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp α (B.id₂ (B.id₁ a))),
        B.rightUnitorInv_natural α, B.vcomp_assoc, B.leftUnitor_natural α]
    simp only [B.vcomp_assoc]
  nat_id a := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    rw [B.vcomp_id, B.hcomp_id, B.vcomp_id,
        B.leftUnitor_id_eq_rightUnitor_id, B.leftUnitorInv_id_eq_rightUnitorInv_id,
        B.rightUnitor_inv_hom, B.vcomp_id, B.vcomp_id,
        BicatPath1.rightUnitorInv_comp_id B (B.id₁ a)]
  nat_comp {a b c} g f := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    rw [B.hcomp_id, B.vcomp_id, BicatPath1.evalCompHom_singleton]
    dsimp only [BicatPath1.eval₁]
    have hLsplit :
        B.hcomp (B.id₂ (B.comp₁ g (B.id₁ b)))
          (B.vcomp (B.rightUnitorInv (B.comp₁ f (B.id₁ a)))
            (B.vcomp (B.rightUnitorInv f) (B.leftUnitorHom f))) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ g (B.id₁ b))) (B.rightUnitorInv (B.comp₁ f (B.id₁ a))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ g (B.id₁ b))) (B.rightUnitorInv f))
            (B.hcomp (B.id₂ (B.comp₁ g (B.id₁ b))) (B.leftUnitorHom f))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
    have hRsplit :
        B.hcomp
          (B.vcomp (B.rightUnitorInv (B.comp₁ g (B.id₁ b)))
            (B.vcomp (B.rightUnitorInv g) (B.leftUnitorHom g)))
          (B.id₂ f) =
        B.vcomp (B.hcomp (B.rightUnitorInv (B.comp₁ g (B.id₁ b))) (B.id₂ f))
          (B.vcomp (B.hcomp (B.rightUnitorInv g) (B.id₂ f))
            (B.hcomp (B.leftUnitorHom g) (B.id₂ f))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
    rw [hLsplit, hRsplit]
    simp only [B.vcomp_assoc]
    -- Collapse `(λ_g ⋆ id_f) ∘ α⁻¹_{id_c, g, f} = λ_{g ∘ f}`
    rw [← B.leftUnitor_comp g f]
    -- Collapse `(id_{g∘id} ⋆ λ_f) ∘ α_{g∘id, id, f} ∘ (ρ⁻¹_{g∘id} ⋆ id_f) = id`
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ g (B.id₁ b))) (B.leftUnitorHom f)),
        B.triangle (B.comp₁ g (B.id₁ b)) f,
        ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom (B.comp₁ g (B.id₁ b))) (B.id₂ f)),
        B.interchange, B.rightUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp]
    -- Collapse `α⁻¹_{g∘id, f∘id, id} ∘ (id_{g∘id} ⋆ ρ⁻¹_{f∘id}) = ρ⁻¹_{(g∘id)∘(f∘id)}`
    rw [← B.vcomp_assoc (B.assocInv (B.comp₁ g (B.id₁ b)) (B.comp₁ f (B.id₁ a)) (B.id₁ a)),
        ← B.rightUnitorInv_comp (B.comp₁ g (B.id₁ b)) (B.comp₁ f (B.id₁ a))]
    -- Push `((α⁻¹_{g,f,id} ∘ (ρ_g ⋆ id)) ⋆ id)` past `ρ⁻¹_{(g∘id)∘(f∘id)}`
    rw [← B.vcomp_assoc (B.hcomp _ (B.id₂ (B.id₁ a))),
        B.rightUnitorInv_natural (B.vcomp (B.assocInv g f (B.id₁ a))
          (B.hcomp (B.rightUnitorHom g) (B.id₂ (B.comp₁ f (B.id₁ a)))))]
    simp only [B.vcomp_assoc]
    -- Push `ρ_g ⋆ id_{f∘id}` past `(id_{g∘id} ⋆ ρ⁻¹_f) ∘ (ρ⁻¹_g ⋆ id_f)`
    have hmid :
        B.vcomp (B.hcomp (B.rightUnitorHom g) (B.id₂ (B.comp₁ f (B.id₁ a))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ g (B.id₁ b))) (B.rightUnitorInv f))
            (B.hcomp (B.rightUnitorInv g) (B.id₂ f))) =
        B.hcomp (B.id₂ g) (B.rightUnitorInv f) := by
      rw [← B.vcomp_assoc, B.interchange, B.vcomp_id, B.id_vcomp,
          B.interchange, B.rightUnitor_hom_inv, B.vcomp_id]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ g (B.id₁ b))) (B.rightUnitorInv f)),
        ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom g) (B.id₂ (B.comp₁ f (B.id₁ a)))),
        hmid,
        ← B.vcomp_assoc (B.assocInv g f (B.id₁ a)),
        ← B.rightUnitorInv_comp g f]

private def strictifyUnitInv (B : Bicategory) :
    PseudonaturalTrans ((fromStrict B).comp (toStrict B)) (Pseudofunctor.id B) where
  app a := B.id₁ a
  natHom {a _} f := B.leftUnitorHom (B.comp₁ f (B.id₁ a))
  natInv {a _} f := B.leftUnitorInv (B.comp₁ f (B.id₁ a))
  nat_inv_hom {a _} f := B.leftUnitor_inv_hom (B.comp₁ f (B.id₁ a))
  nat_hom_inv {a _} f := B.leftUnitor_hom_inv (B.comp₁ f (B.id₁ a))
  nat_naturality {a _} {f₁ f₂} α := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    exact B.leftUnitor_natural (B.hcomp α (B.id₂ (B.id₁ a)))
  nat_id a := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    rw [B.vcomp_id, B.hcomp_id, B.id_vcomp,
        B.leftUnitorInv_id_eq_rightUnitorInv_id, B.rightUnitor_inv_hom,
        ← B.leftUnitor_natural (B.rightUnitorInv (B.id₁ a)),
        B.leftUnitor_id_eq_rightUnitor_id, B.rightUnitor_inv_hom]
  nat_comp {a b c} g f := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, fromStrict, toStrict, BicatPath1.eval₁]
    rw [B.hcomp_id, B.id_vcomp, BicatPath1.evalCompHom_singleton]
    dsimp only [BicatPath1.eval₁]
    rw [← B.leftUnitor_natural,
        B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (B.id₂ g) (B.leftUnitorHom (B.comp₁ f (B.id₁ a)))),
        B.triangle g (B.comp₁ f (B.id₁ a)),
        ← B.leftUnitor_comp (B.comp₁ g (B.id₁ b)) (B.comp₁ f (B.id₁ a))]

private def mkInvMod {B C : Bicategory} {F G : Pseudofunctor B C}
    {θ η : PseudonaturalTrans F G}
    (hom : Modification θ η)
    (invApp : ∀ a : B.Obj, C.Hom2 (η.app a) (θ.app a))
    (inv_hom : ∀ a : B.Obj, C.vcomp (invApp a) (hom.app a) = C.id₂ (θ.app a))
    (hom_inv : ∀ a : B.Obj, C.vcomp (hom.app a) (invApp a) = C.id₂ (η.app a)) :
    InvertibleModification θ η where
  hom := hom
  inv := {
    app := invApp
    naturality := fun {a b} f => by
      have h := congrArg (fun z =>
        C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (invApp a))
          (C.vcomp z (C.hcomp (invApp b) (C.id₂ (F.mapHom f))))) (hom.naturality f)
      simp only [C.vcomp_assoc] at h
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G.mapHom f)) (invApp a)),
          C.interchange, C.id_vcomp, inv_hom a, C.hcomp_id, C.id_vcomp] at h
      rw [C.interchange, hom_inv b, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h
      exact h.symm
  }
  inv_hom := inv_hom
  hom_inv := hom_inv

private theorem strictifyUnit_unit_nat (B : Bicategory) {a b : B.Obj} (f : B.Hom a b) :
    B.vcomp (B.hcomp (B.id₂ f) (B.leftUnitorInv (B.id₁ a)))
      ((PseudonaturalTrans.id (Pseudofunctor.id B)).natHom f) =
    B.vcomp (((strictifyUnitInv B).vcomp (strictifyUnitTo B)).natHom f)
      (B.hcomp (B.leftUnitorInv (B.id₁ b)) (B.id₂ f)) := by
  dsimp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
    Pseudofunctor.id, Pseudofunctor.comp, fromStrict, toStrict, BicatPath1.eval₁,
    strictifyUnitTo, strictifyUnitInv]
  have hL : B.hcomp (B.id₂ (B.id₁ b))
      (B.vcomp (B.rightUnitorInv (B.comp₁ f (B.id₁ a)))
        (B.vcomp (B.rightUnitorInv f) (B.leftUnitorHom f))) =
      B.vcomp (B.hcomp (B.id₂ (B.id₁ b)) (B.rightUnitorInv (B.comp₁ f (B.id₁ a))))
        (B.vcomp (B.hcomp (B.id₂ (B.id₁ b)) (B.rightUnitorInv f))
          (B.hcomp (B.id₂ (B.id₁ b)) (B.leftUnitorHom f))) := by
    rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
  rw [hL]
  simp only [B.vcomp_assoc]
  rw [← B.leftUnitorInv_comp (B.id₁ b) f,
      B.leftUnitorInv_natural (B.leftUnitorHom f),
      ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom (B.comp₁ f (B.id₁ a))) (B.id₂ (B.id₁ a))),
      ← B.leftUnitor_comp (B.comp₁ f (B.id₁ a)) (B.id₁ a),
      ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ (B.comp₁ f (B.id₁ a)) (B.id₁ a))),
      ← B.leftUnitor_natural (B.rightUnitorInv (B.comp₁ f (B.id₁ a))),
      B.vcomp_assoc,
      ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ f (B.id₁ a))),
      ← B.leftUnitor_natural (B.rightUnitorInv f),
      B.vcomp_assoc,
      ← B.vcomp_assoc (B.leftUnitorHom f),
      B.leftUnitor_hom_inv, B.id_vcomp,
      ← B.vcomp_assoc (B.assocHom f (B.id₁ a) (B.id₁ a)),
      B.rightUnitorInv_comp f (B.id₁ a),
      ← B.vcomp_assoc (B.assocHom f (B.id₁ a) (B.id₁ a)),
      B.assoc_hom_inv, B.id_vcomp,
      ← B.leftUnitorInv_id_eq_rightUnitorInv_id]

private theorem strictifyUnit_counit_nat (B : Bicategory) {a b : B.Obj} (f : B.Hom a b) :
    B.vcomp (B.hcomp (B.id₂ (B.comp₁ f (B.id₁ a))) (B.leftUnitorHom (B.id₁ a)))
      (((strictifyUnitTo B).vcomp (strictifyUnitInv B)).natHom f) =
    B.vcomp ((PseudonaturalTrans.id ((fromStrict B).comp (toStrict B))).natHom f)
      (B.hcomp (B.leftUnitorHom (B.id₁ b)) (B.id₂ (B.comp₁ f (B.id₁ a)))) := by
  dsimp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
    Pseudofunctor.comp, fromStrict, toStrict, BicatPath1.eval₁,
    strictifyUnitTo, strictifyUnitInv]
  have hR : B.hcomp
      (B.vcomp (B.rightUnitorInv (B.comp₁ f (B.id₁ a)))
        (B.vcomp (B.rightUnitorInv f) (B.leftUnitorHom f)))
      (B.id₂ (B.id₁ a)) =
      B.vcomp (B.hcomp (B.rightUnitorInv (B.comp₁ f (B.id₁ a))) (B.id₂ (B.id₁ a)))
        (B.vcomp (B.hcomp (B.rightUnitorInv f) (B.id₂ (B.id₁ a)))
          (B.hcomp (B.leftUnitorHom f) (B.id₂ (B.id₁ a)))) := by
    rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
  rw [hR]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.leftUnitorHom f) (B.id₂ (B.id₁ a))),
      ← B.leftUnitor_comp f (B.id₁ a),
      ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ f (B.id₁ a))),
      ← B.leftUnitor_natural (B.leftUnitorHom (B.comp₁ f (B.id₁ a))),
      B.vcomp_assoc (B.leftUnitorHom (B.comp₁ f (B.id₁ a))),
      B.leftUnitor_comp_assoc (B.id₁ b) (B.comp₁ f (B.id₁ a)),
      ← BicatPath1.rightUnitorInv_comp_id B f,
      ← B.vcomp_assoc (B.hcomp (B.rightUnitorInv (B.comp₁ f (B.id₁ a))) (B.id₂ (B.id₁ a))),
      B.rightUnitorInv_natural (B.rightUnitorInv (B.comp₁ f (B.id₁ a))),
      ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ f (B.id₁ a))) (B.leftUnitorHom (B.id₁ a))),
      B.leftUnitor_id_eq_rightUnitor_id,
      B.rightUnitor_comp (B.comp₁ f (B.id₁ a)) (B.id₁ a),
      ← B.vcomp_assoc (B.rightUnitorHom (B.comp₁ (B.comp₁ f (B.id₁ a)) (B.id₁ a))),
      ← B.vcomp_assoc (B.rightUnitorHom (B.comp₁ (B.comp₁ f (B.id₁ a)) (B.id₁ a))),
      B.rightUnitor_hom_inv, B.id_vcomp, ← B.vcomp_assoc]

/-- Unit pseudonatural adjoint equivalence `Id_B ≃ fromStrict ∘ toStrict`. -/
def strictifyUnit (B : Bicategory) :
    PseudonaturalAdjointEquiv (Pseudofunctor.id B) ((fromStrict B).comp (toStrict B)) where
  toFun := strictifyUnitTo B
  invFun := strictifyUnitInv B
  unit := mkInvMod
    { app := fun a => B.leftUnitorInv (B.id₁ a)
      naturality := fun f => strictifyUnit_unit_nat B f }
    (fun a => B.leftUnitorHom (B.id₁ a))
    (fun a => B.leftUnitor_hom_inv (B.id₁ a))
    (fun a => B.leftUnitor_inv_hom (B.id₁ a))
  counit := mkInvMod
    { app := fun a => B.leftUnitorHom (B.id₁ a)
      naturality := fun f => strictifyUnit_counit_nat B f }
    (fun a => B.leftUnitorInv (B.id₁ a))
    (fun a => B.leftUnitor_inv_hom (B.id₁ a))
    (fun a => B.leftUnitor_hom_inv (B.id₁ a))
  triangle_left a := (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).triangle_left a
  triangle_right a := (PseudonaturalAdjointEquiv.refl (Pseudofunctor.id B)).triangle_right a

/-! ## 7. Counit Adjoint Equivalence `toStrict ∘ fromStrict ≃ Id_{strictifyBicat B}` -/

private theorem strictify_hcomp_nil_left (B : Bicategory) {a b : B.Obj}
    {p₁ p₂ : BicatPath1 B a b} (α : (strictifyBicat B).Hom2 p₁ p₂) :
    (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.nil : BicatPath1 B b b)) α = α := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    BicatPath1.eval₁, BicatPath1.append]
  rw [← B.vcomp_assoc, ← B.leftUnitor_natural α, B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id]

private theorem evalComp_hcomp_nil_left (B : Bicategory) {a b : B.Obj}
    {p₁ p₂ : BicatPath1 B a b} (α : B.Hom2 p₁.eval₁ p₂.eval₁) :
    B.vcomp (BicatPath1.evalCompHom B .nil p₂)
      (B.vcomp (B.hcomp (B.id₂ (BicatPath1.nil : BicatPath1 B b b).eval₁) α)
        (BicatPath1.evalCompInv B .nil p₁)) = α :=
  strictify_hcomp_nil_left B α

private theorem strictify_hcomp_nil_right (B : Bicategory) {a b : B.Obj}
    {p₁ p₂ : BicatPath1 B a b} (α : (strictifyBicat B).Hom2 p₁ p₂) :
    (strictifyBicat B).hcomp α ((strictifyBicat B).id₂ (.nil : BicatPath1 B a a)) =
      B.vcomp (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p₂).symm))
        (B.vcomp α (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p₁)))) := by
  have h := (strictifyBicat B).hcomp_id_right α
  have h2 := congrArg (B.vcomp (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p₂).symm))) h
  dsimp only [strictifyBicat, strictifyBicatCore] at h2 ⊢
  rw [strictify_eqToHom₂_eq, strictify_eqToHom₂_eq] at h2
  rw [← B.vcomp_assoc, eqToHom2B_trans, eqToHom2B_refl, B.id_vcomp] at h2
  exact h2

private theorem evalComp_hcomp_nil_right (B : Bicategory) {a b : B.Obj}
    {p₁ p₂ : BicatPath1 B a b} (α : B.Hom2 p₁.eval₁ p₂.eval₁) :
    B.vcomp (BicatPath1.evalCompHom B p₂ .nil)
      (B.vcomp (B.hcomp α (B.id₂ (BicatPath1.nil : BicatPath1 B a a).eval₁))
        (BicatPath1.evalCompInv B p₁ .nil)) =
      B.vcomp (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p₂).symm))
        (B.vcomp α (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p₁)))) :=
  strictify_hcomp_nil_right B α

private def strictifyCounitTo (B : Bicategory) :
    PseudonaturalTrans ((toStrict B).comp (fromStrict B))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat (strictifyBicat B))) where
  app _ := .nil
  natHom p := BicatPath1.evalCompHom B p .nil
  natInv p := BicatPath1.evalCompInv B p .nil
  nat_inv_hom p := BicatPath1.evalComp_inv_hom B p .nil
  nat_hom_inv p := BicatPath1.evalComp_hom_inv B p .nil
  nat_naturality {a b} {p₁ p₂} α := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, toStrict, fromStrict,
      Bicategory.ofStrict2Cat]
    rw [evalComp_hcomp_nil_left B (p₁ := .cons p₁.eval₁ .nil) (p₂ := .cons p₂.eval₁ .nil)]
    rw [B.vcomp_assoc, B.vcomp_assoc, BicatPath1.evalComp_inv_hom, B.vcomp_id]
  nat_id a := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, toStrict, fromStrict,
      Bicategory.ofStrict2Cat]
    rw [evalComp_hcomp_nil_left B (p₁ := .nil) (p₂ := .cons (B.id₁ a) .nil),
        strictifyBicat_eqToHom₂, eqToHom2B_refl]
    dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
    simp only [B.hcomp_id, B.id_vcomp, B.vcomp_id]
    rw [B.leftUnitor_hom_inv, B.leftUnitor_id_eq_rightUnitor_id, B.rightUnitor_hom_inv]
  nat_comp {a b c} q p := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, toStrict, fromStrict,
      Bicategory.ofStrict2Cat]
    have h0 := evalComp_hcomp_nil_left B
      (p₁ := (BicatPath1.cons q.eval₁ BicatPath1.nil).append (BicatPath1.cons p.eval₁ BicatPath1.nil))
      (p₂ := BicatPath1.cons (q.append p).eval₁ BicatPath1.nil)
      (B.vcomp (B.hcomp (BicatPath1.evalCompHom B q p) (B.id₂ (B.id₁ a)))
        (B.assocInv q.eval₁ p.eval₁ (B.id₁ a)))
    rw [h0]
    have hnil_assoc : (strictifyBicat B).eqToHom₂
        (BicatPath1.append_assoc (.nil : BicatPath1 B c c) (.cons q.eval₁ .nil) (.cons p.eval₁ .nil)).symm =
        B.id₂ (B.comp₁ q.eval₁ (B.comp₁ p.eval₁ (B.id₁ a))) := rfl
    rw [hnil_assoc, B.vcomp_id,
        B.hcomp_id (q.append p).eval₁ BicatPath1.nil.eval₁, B.id_vcomp, BicatPath1.evalComp_hom_inv, B.id_vcomp]
    rw [strictifyBicat_eqToHom₂, strictifyBicat_eqToHom₂]
    have hmid := evalComp_assoc B q .nil (.cons p.eval₁ .nil)
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (BicatPath1.evalCompHom B (q.append .nil) (.cons p.eval₁ .nil)),
        ← B.vcomp_assoc (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc q .nil (.cons p.eval₁ .nil)))),
        hmid]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (BicatPath1.evalCompInv B q (.cons p.eval₁ .nil)),
        BicatPath1.evalComp_inv_hom, B.id_vcomp]
    dsimp only [BicatPath1.evalCompHom, BicatPath1.eval₁]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ q.eval₁) (B.leftUnitorHom (B.comp₁ p.eval₁ (B.id₁ a)))),
        B.triangle q.eval₁ (B.comp₁ p.eval₁ (B.id₁ a)),
        BicatPath1.evalCompInv_singleton, B.interchange, B.rightUnitor_hom_inv,
        B.id_vcomp, B.hcomp_id, B.vcomp_id]
    have hqp := evalComp_assoc B q p .nil
    have hqp2 := congrArg (fun z =>
      B.vcomp (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc q p .nil).symm))
        (B.vcomp z (B.assocInv q.eval₁ p.eval₁ (B.id₁ a)))) hqp
    simp only [B.vcomp_assoc] at hqp2
    rw [← B.vcomp_assoc (eqToHom2B B _), eqToHom2B_trans, eqToHom2B_refl, B.id_vcomp] at hqp2
    rw [B.assoc_hom_inv, B.vcomp_id] at hqp2
    exact hqp2

private def strictifyCounitInv (B : Bicategory) :
    PseudonaturalTrans (Pseudofunctor.id (Bicategory.ofStrict2Cat (strictifyBicat B)))
      ((toStrict B).comp (fromStrict B)) where
  app _ := .nil
  natHom p := B.rightUnitorInv p.eval₁
  natInv p := B.rightUnitorHom p.eval₁
  nat_inv_hom p := B.rightUnitor_hom_inv p.eval₁
  nat_hom_inv p := B.rightUnitor_inv_hom p.eval₁
  nat_naturality {a b} {p₁ p₂} α := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, toStrict, fromStrict,
      Bicategory.ofStrict2Cat]
    rw [evalComp_hcomp_nil_left,
        evalComp_hcomp_nil_right B (p₁ := .cons p₁.eval₁ .nil) (p₂ := .cons p₂.eval₁ .nil)]
    have h1 : eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (.cons p₂.eval₁ .nil)).symm) =
        B.id₂ (B.comp₁ p₂.eval₁ (B.id₁ a)) := rfl
    have h2 : eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (.cons p₁.eval₁ .nil))) =
        B.id₂ (B.comp₁ p₁.eval₁ (B.id₁ a)) := rfl
    rw [h1, h2, B.id_vcomp, B.vcomp_id]
    exact B.rightUnitorInv_natural α
  nat_id a := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, toStrict, fromStrict,
      Bicategory.ofStrict2Cat]
    rw [evalComp_hcomp_nil_left, evalComp_hcomp_nil_right]
    simp only [strictifyBicat_eqToHom₂, eqToHom2B_refl, B.hcomp_id, B.id_vcomp, B.vcomp_id]
  nat_comp {a b c} q p := by
    dsimp only [Pseudofunctor.comp, Pseudofunctor.id, toStrict, fromStrict,
      Bicategory.ofStrict2Cat]
    rw [evalComp_hcomp_nil_left, evalComp_hcomp_nil_right]
    simp only [strictifyBicat_eqToHom₂, eqToHom2B_refl, B.id_vcomp, B.vcomp_id]
    rw [BicatPath1.evalCompHom_singleton, BicatPath1.evalCompInv_singleton,
        BicatPath1.evalCompHom_singleton]
    have hR :
        B.vcomp (B.hcomp (B.rightUnitorHom q.eval₁) (B.id₂ (B.comp₁ p.eval₁ (B.id₁ a))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ q.eval₁ (B.id₁ b))) (B.rightUnitorInv p.eval₁))
            (B.hcomp (B.rightUnitorInv q.eval₁) (B.id₂ p.eval₁))) =
        B.hcomp (B.id₂ q.eval₁) (B.rightUnitorInv p.eval₁) := by
      rw [← B.vcomp_assoc, B.interchange, B.id_vcomp, B.vcomp_id,
          B.interchange, B.rightUnitor_hom_inv, B.vcomp_id]
    have hL :
        B.vcomp (B.hcomp (B.rightUnitorHom q.eval₁) (B.id₂ p.eval₁))
          (B.vcomp (B.hcomp (B.rightUnitorInv q.eval₁) (B.id₂ p.eval₁))
            (BicatPath1.evalCompInv B q p)) =
        BicatPath1.evalCompInv B q p := by
      rw [← B.vcomp_assoc, B.interchange, B.rightUnitor_hom_inv, B.id_vcomp,
          B.hcomp_id, B.id_vcomp]
    simp only [B.vcomp_assoc]
    rw [hL]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ q.eval₁ (B.id₁ b))) (B.rightUnitorInv p.eval₁)),
        ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom q.eval₁) (B.id₂ (B.comp₁ p.eval₁ (B.id₁ a)))),
        hR]
    rw [← B.vcomp_assoc (B.assocInv q.eval₁ p.eval₁ (B.id₁ a)),
        ← B.rightUnitorInv_comp q.eval₁ p.eval₁,
        ← B.vcomp_assoc (B.hcomp (BicatPath1.evalCompHom B q p) (B.id₂ (B.id₁ a))),
        B.rightUnitorInv_natural (BicatPath1.evalCompHom B q p),
        B.vcomp_assoc, BicatPath1.evalComp_hom_inv, B.vcomp_id]

private def strictifyCounitUnitMod (B : Bicategory) :
    Modification (PseudonaturalTrans.id ((toStrict B).comp (fromStrict B)))
      ((strictifyCounitInv B).vcomp (strictifyCounitTo B)) where
  app a := (strictifyBicat B).id₂ (.nil : BicatPath1 B a a)
  naturality {a b} p := by
    dsimp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
      Pseudofunctor.comp, toStrict, fromStrict, Bicategory.ofStrict2Cat,
      strictifyCounitTo, strictifyCounitInv, BicatPath1.append]
    simp only [B.hcomp_id, B.id_vcomp, BicatPath1.evalComp_hom_inv]
    rw [evalComp_hcomp_nil_left B (p₁ := .cons p.eval₁ .nil) (p₂ := p.append .nil),
        evalComp_hcomp_nil_right B (p₁ := p) (p₂ := .cons p.eval₁ .nil)]
    simp only [strictifyBicat_eqToHom₂, eqToHom2B_refl, B.id_vcomp, B.vcomp_id]
    rw [B.vcomp_assoc, evalComp_rightUnit B p, B.rightUnitor_inv_hom]

private def strictifyCounitCounitMod (B : Bicategory) :
    Modification ((strictifyCounitTo B).vcomp (strictifyCounitInv B))
      (PseudonaturalTrans.id (Pseudofunctor.id (Bicategory.ofStrict2Cat (strictifyBicat B)))) where
  app a := (strictifyBicat B).id₂ (.nil : BicatPath1 B a a)
  naturality {a b} p := by
    dsimp only [PseudonaturalTrans.id, PseudonaturalTrans.vcomp,
      Pseudofunctor.id, Pseudofunctor.comp, toStrict, fromStrict,
      Bicategory.ofStrict2Cat, strictifyCounitTo, strictifyCounitInv, BicatPath1.append]
    simp only [B.hcomp_id, B.id_vcomp, BicatPath1.evalComp_hom_inv]
    rw [evalComp_hcomp_nil_left B (p₁ := p) (p₂ := .cons p.eval₁ .nil),
        evalComp_hcomp_nil_right B (p₁ := .cons p.eval₁ .nil) (p₂ := p.append .nil)]
    simp only [strictifyBicat_eqToHom₂, eqToHom2B_refl, B.id_vcomp, B.vcomp_id]
    simp only [← B.vcomp_assoc]
    rw [eqToHom2B_trans, eqToHom2B_refl, B.id_vcomp]
    have hev := congrArg (fun z =>
      B.vcomp (eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p).symm))
        (B.vcomp z (B.rightUnitorInv p.eval₁))) (evalComp_rightUnit B p)
    simp only [B.vcomp_assoc] at hev
    rw [← B.vcomp_assoc (eqToHom2B B _), eqToHom2B_trans, eqToHom2B_refl, B.id_vcomp,
        B.rightUnitor_hom_inv, B.vcomp_id] at hev
    exact hev

/-- Counit pseudonatural adjoint equivalence `toStrict ∘ fromStrict ≃ Id_{strictifyBicat B}`. -/
def strictifyCounit (B : Bicategory) :
    PseudonaturalAdjointEquiv ((toStrict B).comp (fromStrict B))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat (strictifyBicat B))) where
  toFun := strictifyCounitTo B
  invFun := strictifyCounitInv B
  unit := mkInvMod (strictifyCounitUnitMod B)
    (fun a => (strictifyBicat B).id₂ (.nil : BicatPath1 B a a))
    (fun a => B.id_vcomp (B.id₂ (B.id₁ a)))
    (fun a => B.id_vcomp (B.id₂ (B.id₁ a)))
  counit := mkInvMod (strictifyCounitCounitMod B)
    (fun a => (strictifyBicat B).id₂ (.nil : BicatPath1 B a a))
    (fun a => B.id_vcomp (B.id₂ (B.id₁ a)))
    (fun a => B.id_vcomp (B.id₂ (B.id₁ a)))
  triangle_left a := by
    change B.vcomp (B.id₂ (B.id₁ a))
      (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ .nil) ((strictifyBicat B).id₂ .nil))
        (B.vcomp (B.id₂ (B.id₁ a))
          (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ .nil) ((strictifyBicat B).id₂ .nil))
            (B.id₂ (B.id₁ a))))) = B.id₂ (B.id₁ a)
    rw [(strictifyBicat B).hcomp_id]
    dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.append, BicatPath1.eval₁]
    simp only [B.id_vcomp]
  triangle_right a := by
    change B.vcomp (B.id₂ (B.id₁ a))
      (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ .nil) ((strictifyBicat B).id₂ .nil))
        (B.vcomp (B.id₂ (B.id₁ a))
          (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ .nil) ((strictifyBicat B).id₂ .nil))
            (B.id₂ (B.id₁ a))))) = B.id₂ (B.id₁ a)
    rw [(strictifyBicat B).hcomp_id]
    dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.append, BicatPath1.eval₁]
    simp only [B.id_vcomp]

/-! ## 8. Main Theorem: Constructive Bicategory Strictification Biequivalence -/

/-- **Mac Lane–Bénabou Bicategory Coherence Theorem (Constructive):**
Every weak bicategory `B` is biequivalent to the strict 2-category `strictifyBicat B`. -/
def bicatStrictifyEquiv (B : Bicategory) :
    Biequivalence B (Bicategory.ofStrict2Cat (strictifyBicat B)) where
  toFun := toStrict B
  invFun := fromStrict B
  unit := strictifyUnit B
  counit := strictifyCounit B

end TriDHTT
