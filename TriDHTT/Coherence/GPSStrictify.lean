/-
  TriDHTT — Constructive Strictification of Weak GPS Tricategories (Milestone 4A)
  Constructs for every weak `T : GPSTricategory`:
  1. `st (T : GPSTricategory) : GrayCategory` (with `(st T).Obj := T.Obj : Type 0`),
     built via Gurski's (2013, Ch. 8–10) strict 2-category-valued presheaf Gray-category
     over `K z a := strictifyBicat (T.hom z a)` (indexed over `T.Obj : Type 0`),
     restricted on 1-cells to composable paths `Path₁ T a b` of representables and
     on 2-cells to coherent pseudonatural modifications.
  2. `stLocalBiequiv (T : GPSTricategory) (a b : T.Obj) :
        Biequivalence (T.hom a b) (Bicategory.ofStrict2Cat ((st T).hom a b))`
     establishing the local bicategorical Yoneda biequivalence constructively.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.BicategoryCoherence
import TriDHTT.Coherence.IndexedStrict2Cat
import TriDHTT.Coherence.Trihomomorphism

set_option autoImplicit false

namespace TriDHTT

/-! ## 1. Strict 2-Functoriality of `strictifyBicat` (`strictifyMap`, `strictifyPsNat`, `strictifyMod`) -/

section StrictifyFunctoriality

/-- Action of a pseudofunctor `P : B → C` on composable 1-cell paths `BicatPath1 B x y`. -/
@[reducible] def BicatPath1.map {B C : Bicategory} (P : Pseudofunctor B C) {x y : B.Obj} :
    BicatPath1 B x y → BicatPath1 C (P.mapObj x) (P.mapObj y)
  | .nil => .nil
  | .cons f p => .cons (P.mapHom f) (p.map P)

@[simp] theorem BicatPath1.map_nil {B C : Bicategory} (P : Pseudofunctor B C) (x : B.Obj) :
    (BicatPath1.nil (B := B) (a := x)).map P = .nil := rfl

@[simp] theorem BicatPath1.map_cons {B C : Bicategory} (P : Pseudofunctor B C) {x y z : B.Obj}
    (f : B.Hom y z) (p : BicatPath1 B x y) :
    (BicatPath1.cons f p).map P = .cons (P.mapHom f) (p.map P) := rfl

theorem BicatPath1.map_append {B C : Bicategory} (P : Pseudofunctor B C) {x y z : B.Obj} :
    (q : BicatPath1 B y z) → (p : BicatPath1 B x y) →
    (q.append p).map P = (q.map P).append (p.map P)
  | .nil, _ => rfl
  | .cons g q, p => congrArg (BicatPath1.cons (P.mapHom g)) (BicatPath1.map_append P q p)

/-- Canonical invertible comparison 2-cell `P(eval₁ p) ⇛ eval₁ (p.map P)` in `C`. -/
def evalMapInv {B C : Bicategory} (P : Pseudofunctor B C) {x y : B.Obj} :
    (p : BicatPath1 B x y) → C.Hom2 (P.mapHom p.eval₁) (p.map P).eval₁
  | .nil => P.mapIdInv _
  | .cons f p => C.vcomp (C.hcomp (C.id₂ (P.mapHom f)) (evalMapInv P p)) (P.mapCompInv f p.eval₁)

/-- Inverse comparison 2-cell `eval₁ (p.map P) ⇛ P(eval₁ p)` in `C`. -/
def evalMapHom {B C : Bicategory} (P : Pseudofunctor B C) {x y : B.Obj} :
    (p : BicatPath1 B x y) → C.Hom2 (p.map P).eval₁ (P.mapHom p.eval₁)
  | .nil => P.mapIdHom _
  | .cons f p => C.vcomp (P.mapCompHom f p.eval₁) (C.hcomp (C.id₂ (P.mapHom f)) (evalMapHom P p))

theorem evalMap_inv_hom {B C : Bicategory} (P : Pseudofunctor B C) {x y : B.Obj} :
    (p : BicatPath1 B x y) →
    C.vcomp (evalMapInv P p) (evalMapHom P p) = C.id₂ (p.map P).eval₁
  | .nil => P.mapId_inv_hom _
  | .cons f p => by
    dsimp only [evalMapInv, evalMapHom]
    rw [C.vcomp_assoc, ← C.vcomp_assoc (P.mapCompInv f p.eval₁), P.mapComp_inv_hom,
        C.id_vcomp, C.interchange, C.id_vcomp, evalMap_inv_hom P p, C.hcomp_id]

theorem evalMap_hom_inv {B C : Bicategory} (P : Pseudofunctor B C) {x y : B.Obj} :
    (p : BicatPath1 B x y) →
    C.vcomp (evalMapHom P p) (evalMapInv P p) = C.id₂ (P.mapHom p.eval₁)
  | .nil => P.mapId_hom_inv _
  | .cons f p => by
    dsimp only [evalMapInv, evalMapHom]
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom f)) (evalMapHom P p)),
        C.interchange, C.id_vcomp, evalMap_hom_inv P p, C.hcomp_id, C.id_vcomp, P.mapComp_hom_inv]

/-- Coherence of `evalMapHom` with `BicatPath1.evalCompHom`:
`P(evalCompHom q p) ∘ mapCompHom (eval₁ q) (eval₁ p) ∘ (evalMapHom q ⋆ evalMapHom p)
 = evalMapHom (q ++ p) ∘ evalCompHom (q.map P) (p.map P)`. -/

theorem strictifyBicat_eqToHom₂' (C : Bicategory) {x y : C.Obj}
    {p q : BicatPath1 C x y} (h : p = q) :
    (strictifyBicat C).eqToHom₂ h = eqToHom2B C (congrArg BicatPath1.eval₁ h) := by
  cases h; rfl

private theorem eqToHom2B_symm_trans (C : Bicategory) {x y : C.Obj}
    {f g : C.Hom x y} (h : f = g) :
    C.vcomp (eqToHom2B C h.symm) (eqToHom2B C h) = C.id₂ f := by
  cases h; exact C.id_vcomp _

private theorem eqToHom2B_trans_symm (C : Bicategory) {x y : C.Obj}
    {f g : C.Hom x y} (h : f = g) :
    C.vcomp (eqToHom2B C h) (eqToHom2B C h.symm) = C.id₂ g := by
  cases h; exact C.id_vcomp _

theorem evalMapHom_append {B C : Bicategory} (P : Pseudofunctor B C) {x y z : B.Obj} :
    (q : BicatPath1 B y z) → (p : BicatPath1 B x y) →
    C.vcomp (P.mapHom2 (BicatPath1.evalCompHom B q p))
      (C.vcomp (P.mapCompHom q.eval₁ p.eval₁) (C.hcomp (evalMapHom P q) (evalMapHom P p))) =
    C.vcomp (evalMapHom P (q.append p))
      (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q p).symm))
        (BicatPath1.evalCompHom C (q.map P) (p.map P)))
  | .nil, p => by
    dsimp only [BicatPath1.append, BicatPath1.map, BicatPath1.evalCompHom, BicatPath1.eval₁,
      evalMapHom, eqToHom2B]
    rw [C.id_vcomp]
    have hsp : C.hcomp (P.mapIdHom y) (evalMapHom P p) =
        C.vcomp (C.hcomp (P.mapIdHom y) (C.id₂ (P.mapHom p.eval₁)))
          (C.hcomp (C.id₂ (C.id₁ (P.mapObj y))) (evalMapHom P p)) := by
      rw [C.interchange, C.vcomp_id, C.id_vcomp]
    rw [hsp, ← C.vcomp_assoc (P.mapCompHom (B.id₁ y) p.eval₁),
        ← C.vcomp_assoc (P.mapHom2 (B.leftUnitorHom p.eval₁)),
        P.map_leftUnitor p.eval₁, C.leftUnitor_natural (evalMapHom P p)]
  | .cons g q, p => by
    have ih := evalMapHom_append P q p
    dsimp only [BicatPath1.append, BicatPath1.map, BicatPath1.evalCompHom, BicatPath1.eval₁,
      evalMapHom]
    have hstep : eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P (.cons g q) p).symm) =
        C.hcomp (C.id₂ (P.mapHom g))
          (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q p).symm)) :=
      eqToHom2B_congrArg_cons C (P.mapHom g) (BicatPath1.map_append P q p).symm
    rw [hstep]
    -- RHS: push `C.hcomp (C.id₂ (P.mapHom g))` together and substitute `ih.symm`
    have hrhs : C.vcomp (C.vcomp (P.mapCompHom g (q.append p).eval₁)
          (C.hcomp (C.id₂ (P.mapHom g)) (evalMapHom P (q.append p))))
        (C.vcomp (C.hcomp (C.id₂ (P.mapHom g))
            (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q p).symm)))
          (C.vcomp (C.hcomp (C.id₂ (P.mapHom g)) (BicatPath1.evalCompHom C (q.map P) (p.map P)))
            (C.assocHom (P.mapHom g) (q.map P).eval₁ (p.map P).eval₁))) =
        C.vcomp (P.mapCompHom g (q.append p).eval₁)
          (C.vcomp (C.hcomp (C.id₂ (P.mapHom g))
            (C.vcomp (P.mapHom2 (BicatPath1.evalCompHom B q p))
              (C.vcomp (P.mapCompHom q.eval₁ p.eval₁) (C.hcomp (evalMapHom P q) (evalMapHom P p)))))
            (C.assocHom (P.mapHom g) (q.map P).eval₁ (p.map P).eval₁)) := by
      rw [ih]
      simp only [C.vcomp_assoc]
      congr 1
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom g)) (evalMapHom P (q.append p))),
          C.interchange, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom g)) _),
          C.interchange, C.id_vcomp, C.vcomp_assoc]
    rw [hrhs]
    -- Split the middle `hcomp` on RHS
    have hspR : C.hcomp (C.id₂ (P.mapHom g))
        (C.vcomp (P.mapHom2 (BicatPath1.evalCompHom B q p))
          (C.vcomp (P.mapCompHom q.eval₁ p.eval₁) (C.hcomp (evalMapHom P q) (evalMapHom P p)))) =
        C.vcomp (C.hcomp (C.id₂ (P.mapHom g)) (P.mapHom2 (BicatPath1.evalCompHom B q p)))
          (C.vcomp (C.hcomp (C.id₂ (P.mapHom g)) (P.mapCompHom q.eval₁ p.eval₁))
            (C.hcomp (C.id₂ (P.mapHom g)) (C.hcomp (evalMapHom P q) (evalMapHom P p)))) := by
      rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
    rw [hspR]
    simp only [C.vcomp_assoc]
    -- Naturality of `assocHom` on `(id₂ (P g), evalMapHom q, evalMapHom p)`
    rw [C.assoc_natural (C.id₂ (P.mapHom g)) (evalMapHom P q) (evalMapHom P p)]
    -- Naturality of `P.mapCompHom` on `(id₂ g, evalCompHom B q p)`
    rw [← C.vcomp_assoc (P.mapCompHom g (q.append p).eval₁),
        ← P.map_id₂ g, ← P.mapComp_natural (B.id₂ g) (BicatPath1.evalCompHom B q p), P.map_id₂ g]
    -- Apply `P.map_assoc`
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom g)) (P.mapCompHom q.eval₁ p.eval₁)),
        ← C.vcomp_assoc (P.mapCompHom g (B.comp₁ q.eval₁ p.eval₁)),
        ← P.map_assoc g q.eval₁ p.eval₁]
    -- Match LHS
    rw [P.map_vcomp]
    simp only [C.vcomp_assoc]
    congr 1; congr 1; congr 1
    rw [C.interchange, C.id_vcomp]

/-- Every pseudofunctor `P : B → C` induces a **strict 2-functor**
`strictifyMap P : strictifyBicat B → strictifyBicat C`. -/
def strictifyMap {B C : Bicategory} (P : Pseudofunctor B C) :
    Strict2Functor (strictifyBicat B) (strictifyBicat C) where
  mapObj := P.mapObj
  mapHom p := p.map P
  mapHom2 {x y} {p q} Φ :=
    C.vcomp (evalMapInv P q) (C.vcomp (P.mapHom2 Φ) (evalMapHom P p))
  map_id₁ _ := rfl
  map_comp₁ q p := BicatPath1.map_append P q p
  map_id₂ p := by
    dsimp only [strictifyBicat, strictifyBicatCore]
    rw [P.map_id₂, C.id_vcomp, evalMap_inv_hom]
  map_vcomp {x y} {p q r} Ψ Φ := by
    dsimp only [strictifyBicat, strictifyBicatCore]
    rw [P.map_vcomp]
    simp only [C.vcomp_assoc]
    congr 1
    rw [← C.vcomp_assoc (evalMapHom P q), evalMap_hom_inv, C.id_vcomp]
  map_hcomp {x y z} {q₁ q₂} {p₁ p₂} Ψ Φ := by
    dsimp only [strictifyBicat, strictifyBicatCore]
    have h1 := evalMapHom_append P q₁ p₁
    have h2 := evalMapHom_append P q₂ p₂
    -- Convert `h2` to `evalMapInv` form
    have h2' : C.vcomp (evalMapInv P (q₂.append p₂))
        (C.vcomp (P.mapHom2 (BicatPath1.evalCompHom B q₂ p₂)) (P.mapCompHom q₂.eval₁ p₂.eval₁)) =
        C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q₂ p₂).symm))
          (C.vcomp (BicatPath1.evalCompHom C (q₂.map P) (p₂.map P))
            (C.hcomp (evalMapInv P q₂) (evalMapInv P p₂))) := by
      have hA := congrArg (fun t => C.vcomp (evalMapInv P (q₂.append p₂))
        (C.vcomp t (C.hcomp (evalMapInv P q₂) (evalMapInv P p₂)))) h2
      simp only [C.vcomp_assoc] at hA
      rw [C.interchange, evalMap_hom_inv, evalMap_hom_inv, C.hcomp_id, C.vcomp_id] at hA
      rw [← C.vcomp_assoc (evalMapInv P (q₂.append p₂)) (evalMapHom P (q₂.append p₂)), evalMap_inv_hom, C.id_vcomp] at hA
      exact hA
    -- Convert `h1` to `evalCompInv` form
    have h1' : C.vcomp (P.mapHom2 (BicatPath1.evalCompInv B q₁ p₁)) (evalMapHom P (q₁.append p₁)) =
        C.vcomp (P.mapCompHom q₁.eval₁ p₁.eval₁)
          (C.vcomp (C.hcomp (evalMapHom P q₁) (evalMapHom P p₁))
            (C.vcomp (BicatPath1.evalCompInv C (q₁.map P) (p₁.map P))
              (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q₁ p₁))))) := by
      have hA := congrArg (fun t => C.vcomp (P.mapHom2 (BicatPath1.evalCompInv B q₁ p₁))
        (C.vcomp t (C.vcomp (BicatPath1.evalCompInv C (q₁.map P) (p₁.map P))
          (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q₁ p₁)))))) h1.symm
      simp only [C.vcomp_assoc] at hA
      rw [← C.vcomp_assoc (BicatPath1.evalCompHom C (q₁.map P) (p₁.map P)),
          BicatPath1.evalComp_hom_inv, C.id_vcomp,
          eqToHom2B_symm_trans, C.vcomp_id] at hA
      rw [← C.vcomp_assoc (P.mapHom2 (BicatPath1.evalCompInv B q₁ p₁)),
          ← P.map_vcomp, BicatPath1.evalComp_inv_hom, P.map_id₂, C.id_vcomp] at hA
      exact hA
    -- Assemble
    rw [P.map_vcomp, P.map_vcomp]
    simp only [C.vcomp_assoc]
    rw [h1']
    rw [← C.vcomp_assoc (P.mapHom2 (B.hcomp Ψ Φ)), P.mapComp_natural Ψ Φ]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (P.mapHom2 (BicatPath1.evalCompHom B q₂ p₂)),
        ← C.vcomp_assoc (evalMapInv P (q₂.append p₂)), h2']
    have hE1 := strictifyBicat_eqToHom₂' C (BicatPath1.map_append P q₁ p₁)
    have hE2 := strictifyBicat_eqToHom₂' C (BicatPath1.map_append P q₂ p₂).symm
    rw [hE1, hE2]
    simp only [C.vcomp_assoc]
    congr 1; congr 1
    rw [← C.vcomp_assoc (C.hcomp (evalMapInv P q₂) (evalMapInv P p₂)),
        C.interchange, ← C.vcomp_assoc (C.hcomp _ _), C.interchange]
    simp only [C.vcomp_assoc]

/-- Singleton-path right-unitor helper for `strictifyPsNat`. -/

private theorem evalCompHom_eqToHom2B_left (C : Bicategory) {x y z : C.Obj}
    {q₁ q₂ : BicatPath1 C y z} (hq : q₁ = q₂) (p : BicatPath1 C x y) :
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (congrArg (fun u => u.append p) hq)))
      (BicatPath1.evalCompHom C q₁ p) =
    C.vcomp (BicatPath1.evalCompHom C q₂ p)
      (C.hcomp (eqToHom2B C (congrArg BicatPath1.eval₁ hq)) (C.id₂ p.eval₁)) := by
  cases hq; dsimp only [eqToHom2B]; rw [C.id_vcomp, C.hcomp_id, C.vcomp_id]

private theorem evalCompInv_eqToHom2B_right (C : Bicategory) {x y z : C.Obj}
    (q : BicatPath1 C y z) {p₁ p₂ : BicatPath1 C x y} (hp : p₁ = p₂) :
    C.vcomp (BicatPath1.evalCompInv C q p₂)
      (eqToHom2B C (congrArg BicatPath1.eval₁ (congrArg (BicatPath1.append q) hp))) =
    C.vcomp (C.hcomp (C.id₂ q.eval₁) (eqToHom2B C (congrArg BicatPath1.eval₁ hp)))
      (BicatPath1.evalCompInv C q p₁) := by
  cases hp; dsimp only [eqToHom2B]; rw [C.vcomp_id, C.hcomp_id, C.id_vcomp]

private def singleEvalHom (C : Bicategory) {x y : C.Obj} (f : C.Hom x y) :
    C.Hom2 (BicatPath1.cons f .nil).eval₁ f :=
  C.rightUnitorHom f

private def singleEvalInv (C : Bicategory) {x y : C.Obj} (f : C.Hom x y) :
    C.Hom2 f (BicatPath1.cons f .nil).eval₁ :=
  C.rightUnitorInv f

/-- Every `PseudonaturalTrans θ : P ⇒ Q` induces a `Strict2PsNat` between
`strictifyMap P` and `strictifyMap Q`. -/
def strictifyPsNat {B C : Bicategory} {P Q : Pseudofunctor B C}
    (θ : PseudonaturalTrans P Q) :
    Strict2PsNat (strictifyMap P) (strictifyMap Q) where
  app x := BicatPath1.cons (θ.app x) .nil
  natHom {x y} p :=
    C.vcomp (BicatPath1.evalCompHom C (p.map Q) (.cons (θ.app x) .nil))
      (C.vcomp (C.hcomp (evalMapInv Q p) (singleEvalInv C (θ.app x)))
        (C.vcomp (θ.natHom p.eval₁)
          (C.vcomp (C.hcomp (singleEvalHom C (θ.app y)) (evalMapHom P p))
            (BicatPath1.evalCompInv C (.cons (θ.app y) .nil) (p.map P)))))
  natInv {x y} p :=
    C.vcomp (BicatPath1.evalCompHom C (.cons (θ.app y) .nil) (p.map P))
      (C.vcomp (C.hcomp (singleEvalInv C (θ.app y)) (evalMapInv P p))
        (C.vcomp (θ.natInv p.eval₁)
          (C.vcomp (C.hcomp (evalMapHom Q p) (singleEvalHom C (θ.app x)))
            (BicatPath1.evalCompInv C (p.map Q) (.cons (θ.app x) .nil)))))
  nat_inv_hom {x y} p := by
    dsimp only [strictifyBicat, strictifyBicatCore, strictifyMap, singleEvalHom, singleEvalInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (p.map Q) _), BicatPath1.evalComp_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (evalMapHom Q p) _), C.interchange, evalMap_hom_inv,
        C.rightUnitor_hom_inv, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (θ.natInv p.eval₁), θ.nat_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.rightUnitorInv (θ.app y)) _), C.interchange,
        C.rightUnitor_inv_hom, evalMap_inv_hom, C.hcomp_id, C.id_vcomp,
        BicatPath1.evalComp_hom_inv]
  nat_hom_inv {x y} p := by
    dsimp only [strictifyBicat, strictifyBicatCore, strictifyMap, singleEvalHom, singleEvalInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (.cons (θ.app y) .nil) _), BicatPath1.evalComp_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (θ.app y)) _), C.interchange,
        C.rightUnitor_hom_inv, evalMap_hom_inv, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (θ.natHom p.eval₁), θ.nat_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (evalMapInv Q p) _), C.interchange, evalMap_inv_hom,
        C.rightUnitor_inv_hom, C.hcomp_id, C.id_vcomp,
        BicatPath1.evalComp_hom_inv]
  nat_naturality {x y} {p q} Φ := by
    dsimp only [strictifyBicat, strictifyBicatCore, strictifyMap, singleEvalHom, singleEvalInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (.cons (θ.app y) .nil) (q.map P)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (BicatPath1.evalCompInv C (p.map Q) (.cons (θ.app x) .nil)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    congr 1
    rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P q)),
        C.interchange, C.vcomp_id, ← C.vcomp_assoc (evalMapHom P q), evalMap_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.vcomp (evalMapInv Q q) _) (C.id₂ _)),
        C.interchange, C.id_vcomp, C.vcomp_assoc (evalMapInv Q q),
        C.vcomp_assoc (Q.mapHom2 Φ), evalMap_hom_inv, C.vcomp_id]
    have hspL : C.hcomp (C.rightUnitorHom (θ.app y)) (C.vcomp (P.mapHom2 Φ) (evalMapHom P p)) =
        C.vcomp (C.hcomp (C.id₂ (θ.app y)) (P.mapHom2 Φ))
          (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p)) := by
      rw [C.interchange, C.id_vcomp]
    have hspR : C.hcomp (C.vcomp (evalMapInv Q q) (Q.mapHom2 Φ)) (C.rightUnitorInv (θ.app x)) =
        C.vcomp (C.hcomp (evalMapInv Q q) (C.rightUnitorInv (θ.app x)))
          (C.hcomp (Q.mapHom2 Φ) (C.id₂ (θ.app x))) := by
      rw [C.interchange, C.vcomp_id]
    rw [hspL, hspR]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (θ.natHom q.eval₁), ← θ.nat_naturality Φ]
    simp only [C.vcomp_assoc]
  nat_id x := by
    rw [strictifyBicat_eqToHom₂' C, strictifyBicat_eqToHom₂' C]
    dsimp only [strictifyBicat, strictifyBicatCore, strictifyMap, singleEvalHom, singleEvalInv,
      BicatPath1.map, BicatPath1.eval₁, evalMapHom, evalMapInv]
    have hE1 : eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.nil_append (BicatPath1.cons (θ.app x) .nil))) =
        C.id₂ (C.comp₁ (θ.app x) (C.id₁ (P.mapObj x))) := rfl
    rw [hE1, C.id_vcomp, C.vcomp_id]
    have hRU : BicatPath1.evalCompInv C (.cons (θ.app x) .nil) .nil =
        C.rightUnitorInv (BicatPath1.cons (θ.app x) .nil).eval₁ := by
      have h := evalComp_rightUnit C (BicatPath1.cons (θ.app x) .nil)
      have hinv := congrArg (fun t => C.vcomp (BicatPath1.evalCompInv C (.cons (θ.app x) .nil) .nil)
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (.cons (θ.app x) .nil)).symm)) t)) h
      rw [← C.vcomp_assoc (eqToHom2B C _), eqToHom2B_symm_trans, C.id_vcomp,
          BicatPath1.evalComp_inv_hom] at hinv
      have hinv2 := congrArg (fun t => C.vcomp t (C.rightUnitorInv (BicatPath1.cons (θ.app x) .nil).eval₁)) hinv
      simp only [C.vcomp_assoc] at hinv2
      rw [C.rightUnitor_hom_inv, C.vcomp_id, C.id_vcomp] at hinv2
      dsimp only [eqToHom2B] at hinv2
      rw [C.vcomp_id] at hinv2
      exact hinv2.symm
    rw [hRU]
    dsimp only [BicatPath1.evalCompHom, BicatPath1.eval₁]
    -- Now pure bicategory cancellation using `θ.nat_id x`
    have hsp1 : C.hcomp (C.rightUnitorHom (θ.app x)) (P.mapIdHom x) =
        C.vcomp (C.hcomp (C.id₂ (θ.app x)) (P.mapIdHom x))
          (C.hcomp (C.rightUnitorHom (θ.app x)) (C.id₂ (C.id₁ (P.mapObj x)))) := by
      rw [C.interchange, C.id_vcomp, C.vcomp_id]
    rw [hsp1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (θ.natHom (B.id₁ x)), ← θ.nat_id x]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (Q.mapIdInv x) (C.rightUnitorInv (θ.app x))),
        C.interchange, Q.mapId_inv_hom, C.vcomp_id,
        ← C.vcomp_assoc (C.leftUnitorHom _),
        ← C.leftUnitor_natural (C.rightUnitorInv (θ.app x)),
        C.vcomp_assoc, ← C.vcomp_assoc (C.leftUnitorHom (θ.app x)),
        C.leftUnitor_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.rightUnitorHom (θ.app x)),
        ← C.rightUnitor_natural (C.rightUnitorHom (θ.app x)),
        C.vcomp_assoc, C.rightUnitor_hom_inv, C.vcomp_id, C.rightUnitor_inv_hom]
  nat_comp {x y z} q p := by
    dsimp only [strictifyBicat, strictifyBicatCore, strictifyMap, singleEvalHom, singleEvalInv]
    -- Reduce to `θ.nat_comp q.eval₁ p.eval₁` using `evalMapHom_append` and `evalComp_assoc`
    have hEq1 := strictifyBicat_eqToHom₂' C
      ((congrArg (fun u => u.append (.cons (θ.app x) .nil)) (BicatPath1.map_append Q q p)).trans
        (BicatPath1.append_assoc (q.map Q) (p.map Q) (.cons (θ.app x) .nil)))
    have hEq2 := strictifyBicat_eqToHom₂' C
      ((BicatPath1.append_assoc (.cons (θ.app z) .nil) (q.map P) (p.map P)).trans
        (congrArg (BicatPath1.append (.cons (θ.app z) .nil)) (BicatPath1.map_append P q p).symm))
    have hEq3 := strictifyBicat_eqToHom₂' C
      (BicatPath1.append_assoc (q.map Q) (.cons (θ.app y) .nil) (p.map P))
    rw [hEq1, hEq2, hEq3]
    -- Split the two `eqToHom2B` transports on LHS
    have hT1 : eqToHom2B C (congrArg BicatPath1.eval₁
          ((congrArg (fun u => u.append (.cons (θ.app x) .nil)) (BicatPath1.map_append Q q p)).trans
            (BicatPath1.append_assoc (q.map Q) (p.map Q) (.cons (θ.app x) .nil)))) =
        C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (q.map Q) (p.map Q) (.cons (θ.app x) .nil))))
          (eqToHom2B C (congrArg BicatPath1.eval₁ (congrArg (fun u => u.append (.cons (θ.app x) .nil)) (BicatPath1.map_append Q q p)))) := by
      rw [eqToHom2B_trans]
    have hT2 : eqToHom2B C (congrArg BicatPath1.eval₁
          ((BicatPath1.append_assoc (.cons (θ.app z) .nil) (q.map P) (p.map P)).trans
            (congrArg (BicatPath1.append (.cons (θ.app z) .nil)) (BicatPath1.map_append P q p).symm))) =
        C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (congrArg (BicatPath1.append (.cons (θ.app z) .nil)) (BicatPath1.map_append P q p).symm)))
          (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (.cons (θ.app z) .nil) (q.map P) (p.map P)))) := by
      rw [eqToHom2B_trans]
    rw [hT1, hT2]
    -- Naturality of `evalCompHom` / `evalCompInv` w.r.t. `map_append`
    have hNatQ := evalCompHom_eqToHom2B_left C (BicatPath1.map_append Q q p) (.cons (θ.app x) .nil)
    have hNatP := evalCompInv_eqToHom2B_right C (.cons (θ.app z) .nil) (BicatPath1.map_append P q p).symm
    -- Apply `evalComp_assoc` on Q side and P side, plus `evalMapHom_append`
    have hQ := evalMapHom_append Q q p
    have hQinv : C.vcomp (evalMapInv Q (q.append p))
        (C.vcomp (Q.mapHom2 (BicatPath1.evalCompHom B q p)) (Q.mapCompHom q.eval₁ p.eval₁)) =
        C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append Q q p).symm))
          (C.vcomp (BicatPath1.evalCompHom C (q.map Q) (p.map Q))
            (C.hcomp (evalMapInv Q q) (evalMapInv Q p))) := by
      have hA := congrArg (fun t => C.vcomp (evalMapInv Q (q.append p))
        (C.vcomp t (C.hcomp (evalMapInv Q q) (evalMapInv Q p)))) hQ
      simp only [C.vcomp_assoc] at hA
      rw [C.interchange, evalMap_hom_inv, evalMap_hom_inv, C.hcomp_id, C.vcomp_id] at hA
      rw [← C.vcomp_assoc (evalMapInv Q (q.append p)) (evalMapHom Q (q.append p)), evalMap_inv_hom, C.id_vcomp] at hA
      exact hA
    have hQ2 : C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append Q q p))) (evalMapInv Q (q.append p)) =
        C.vcomp (BicatPath1.evalCompHom C (q.map Q) (p.map Q))
          (C.vcomp (C.hcomp (evalMapInv Q q) (evalMapInv Q p))
            (C.vcomp (Q.mapCompInv q.eval₁ p.eval₁) (Q.mapHom2 (BicatPath1.evalCompInv B q p)))) := by
      have hA := congrArg (fun t => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append Q q p)))
        (C.vcomp t (C.vcomp (Q.mapCompInv q.eval₁ p.eval₁) (Q.mapHom2 (BicatPath1.evalCompInv B q p))))) hQinv
      simp only [C.vcomp_assoc] at hA
      rw [← C.vcomp_assoc (Q.mapCompHom q.eval₁ p.eval₁), Q.mapComp_hom_inv, C.id_vcomp,
          ← Q.map_vcomp, BicatPath1.evalComp_hom_inv, Q.map_id₂, C.vcomp_id] at hA
      rw [← C.vcomp_assoc (eqToHom2B C _), eqToHom2B_trans_symm, C.id_vcomp] at hA
      exact hA
    -- Simplify LHS using `hNatQ`, `hNatP`, `hQ2`, `evalMapHom_append P q p`, and `θ.nat_comp`
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (eqToHom2B C (congrArg BicatPath1.eval₁ (congrArg (fun u => u.append (.cons (θ.app x) .nil)) (BicatPath1.map_append Q q p)))),
        hNatQ]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (.cons (θ.app z) .nil) ((q.append p).map P)), hNatP]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (θ.app z)) (evalMapHom P (q.append p))),
        C.interchange, C.vcomp_id]
    have hP2 : C.vcomp (evalMapHom P (q.append p))
        (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q p).symm)) =
        C.vcomp (P.mapHom2 (BicatPath1.evalCompHom B q p))
          (C.vcomp (P.mapCompHom q.eval₁ p.eval₁)
            (C.vcomp (C.hcomp (evalMapHom P q) (evalMapHom P p))
              (BicatPath1.evalCompInv C (q.map P) (p.map P)))) := by
      have hA := congrArg (fun t => C.vcomp t (BicatPath1.evalCompInv C (q.map P) (p.map P))) (evalMapHom_append P q p)
      simp only [C.vcomp_assoc] at hA
      rw [BicatPath1.evalComp_hom_inv, C.vcomp_id] at hA
      exact hA.symm
    rw [hP2]
    -- Push `hQ2` into the Q-side `hcomp`
    rw [← C.vcomp_assoc (C.hcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append Q q p))) _),
        C.interchange, C.id_vcomp, hQ2]
    -- Now cancel `evalCompHom B q p` across `θ.natHom` using `θ.nat_naturality`
    have hspP : C.hcomp (C.rightUnitorHom (θ.app z))
          (C.vcomp (P.mapHom2 (BicatPath1.evalCompHom B q p))
            (C.vcomp (P.mapCompHom q.eval₁ p.eval₁)
              (C.vcomp (C.hcomp (evalMapHom P q) (evalMapHom P p))
                (BicatPath1.evalCompInv C (q.map P) (p.map P))))) =
        C.vcomp (C.hcomp (C.id₂ (θ.app z)) (P.mapHom2 (BicatPath1.evalCompHom B q p)))
          (C.vcomp (C.hcomp (C.id₂ (θ.app z)) (P.mapCompHom q.eval₁ p.eval₁))
            (C.hcomp (C.rightUnitorHom (θ.app z))
              (C.vcomp (C.hcomp (evalMapHom P q) (evalMapHom P p))
                (BicatPath1.evalCompInv C (q.map P) (p.map P))))) := by
      rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
    rw [hspP]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (θ.natHom (q.append p).eval₁),
        ← θ.nat_naturality (BicatPath1.evalCompHom B q p)]
    have hspQ : C.hcomp (C.vcomp (BicatPath1.evalCompHom C (q.map Q) (p.map Q))
          (C.vcomp (C.hcomp (evalMapInv Q q) (evalMapInv Q p))
            (C.vcomp (Q.mapCompInv q.eval₁ p.eval₁) (Q.mapHom2 (BicatPath1.evalCompInv B q p)))))
          (C.rightUnitorInv (θ.app x)) =
        C.vcomp (C.hcomp (BicatPath1.evalCompHom C (q.map Q) (p.map Q)) (C.id₂ _))
          (C.vcomp (C.hcomp (C.hcomp (evalMapInv Q q) (evalMapInv Q p)) (C.rightUnitorInv (θ.app x)))
            (C.vcomp (C.hcomp (Q.mapCompInv q.eval₁ p.eval₁) (C.id₂ (θ.app x)))
              (C.hcomp (Q.mapHom2 (BicatPath1.evalCompInv B q p)) (C.id₂ (θ.app x))))) := by
      simp only [C.interchange, C.id_vcomp, C.vcomp_id]
    rw [hspQ]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (Q.mapHom2 (BicatPath1.evalCompInv B q p)) (C.id₂ (θ.app x))),
        C.interchange, C.id_vcomp, ← Q.map_vcomp, BicatPath1.evalComp_inv_hom, Q.map_id₂,
        C.hcomp_id, C.id_vcomp]
    -- Apply `θ.nat_comp q.eval₁ p.eval₁`
    rw [← C.vcomp_assoc (θ.natHom (B.comp₁ q.eval₁ p.eval₁)), θ.nat_comp q.eval₁ p.eval₁]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (Q.mapCompInv q.eval₁ p.eval₁) (C.id₂ (θ.app x))),
        C.interchange, Q.mapComp_inv_hom, C.id_vcomp, C.hcomp_id, C.id_vcomp]
    -- Apply `evalComp_assoc` on Q side
    rw [← C.vcomp_assoc (BicatPath1.evalCompHom C ((q.map Q).append (p.map Q)) (BicatPath1.cons (θ.app x) .nil)),
        ← C.vcomp_assoc (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (q.map Q) (p.map Q) (BicatPath1.cons (θ.app x) .nil)))),
        evalComp_assoc C (q.map Q) (p.map Q) (BicatPath1.cons (θ.app x) .nil)]
    -- Apply `evalComp_assoc` (inverted) on P side
    have hAssocP : C.vcomp (C.hcomp (C.id₂ _) (BicatPath1.evalCompInv C (q.map P) (p.map P)))
        (C.vcomp (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app z) .nil) ((q.map P).append (p.map P)))
          (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (BicatPath1.cons (θ.app z) .nil) (q.map P) (p.map P))))) =
        C.vcomp (C.assocHom (BicatPath1.cons (θ.app z) .nil).eval₁ (q.map P).eval₁ (p.map P).eval₁)
          (C.vcomp (C.hcomp (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app z) .nil) (q.map P)) (C.id₂ (p.map P).eval₁))
            (BicatPath1.evalCompInv C ((BicatPath1.cons (θ.app z) .nil).append (q.map P)) (p.map P))) := by
      have hA := evalComp_assoc C (BicatPath1.cons (θ.app z) .nil) (q.map P) (p.map P)
      have h1 := congrArg (fun t =>
        C.vcomp (C.hcomp (C.id₂ (BicatPath1.cons (θ.app z) .nil).eval₁) (BicatPath1.evalCompInv C (q.map P) (p.map P)))
          (C.vcomp (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app z) .nil) ((q.map P).append (p.map P)))
            (C.vcomp t
              (C.vcomp (C.hcomp (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app z) .nil) (q.map P)) (C.id₂ (p.map P).eval₁))
                (BicatPath1.evalCompInv C ((BicatPath1.cons (θ.app z) .nil).append (q.map P)) (p.map P)))))) hA
      simp only [C.vcomp_assoc] at h1
      rw [← C.vcomp_assoc (C.hcomp (BicatPath1.evalCompHom C (BicatPath1.cons (θ.app z) .nil) (q.map P)) _),
          C.interchange, BicatPath1.evalComp_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
          BicatPath1.evalComp_hom_inv, C.vcomp_id] at h1
      rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app z) .nil) ((q.map P).append (p.map P)))
            (BicatPath1.evalCompHom C (BicatPath1.cons (θ.app z) .nil) ((q.map P).append (p.map P))),
          BicatPath1.evalComp_inv_hom, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ _) (BicatPath1.evalCompInv C (q.map P) (p.map P)))
            (C.hcomp (C.id₂ _) (BicatPath1.evalCompHom C (q.map P) (p.map P))),
          C.interchange, C.id_vcomp, BicatPath1.evalComp_inv_hom, C.hcomp_id, C.id_vcomp] at h1
      exact h1
    -- On RHS, `evalComp_assoc C (q.map Q) (.cons (θ.app y) .nil) (p.map P)`
    have hAssocM := evalComp_assoc C (q.map Q) (BicatPath1.cons (θ.app y) .nil) (p.map P)
    have hAssocM' : C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app y) .nil) (p.map P)))
        (C.vcomp (BicatPath1.evalCompInv C (q.map Q) ((BicatPath1.cons (θ.app y) .nil).append (p.map P)))
          (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (q.map Q) (BicatPath1.cons (θ.app y) .nil) (p.map P))))
            (C.vcomp (BicatPath1.evalCompHom C ((q.map Q).append (BicatPath1.cons (θ.app y) .nil)) (p.map P))
              (C.hcomp (BicatPath1.evalCompHom C (q.map Q) (BicatPath1.cons (θ.app y) .nil)) (C.id₂ (p.map P).eval₁))))) =
        C.assocHom (q.map Q).eval₁ (BicatPath1.cons (θ.app y) .nil).eval₁ (p.map P).eval₁ := by
      have h1 := congrArg (fun t => C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app y) .nil) (p.map P)))
        (C.vcomp (BicatPath1.evalCompInv C (q.map Q) ((BicatPath1.cons (θ.app y) .nil).append (p.map P))) t)) hAssocM
      rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (q.map Q) _) (BicatPath1.evalCompHom C (q.map Q) _),
          BicatPath1.evalComp_inv_hom, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompInv C _ _))
            (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompHom C _ _)),
          C.interchange, C.id_vcomp, BicatPath1.evalComp_inv_hom, C.hcomp_id, C.id_vcomp] at h1
      exact h1
    -- Match RHS cleanly using `congrArg` on outer `evalCompHom` and `evalCompInv`
    have hspP2 : C.hcomp (C.rightUnitorHom (θ.app z))
          (C.vcomp (C.hcomp (evalMapHom P q) (evalMapHom P p)) (BicatPath1.evalCompInv C (q.map P) (p.map P))) =
        C.vcomp (C.hcomp (C.rightUnitorHom (θ.app z)) (C.hcomp (evalMapHom P q) (evalMapHom P p)))
          (C.hcomp (C.id₂ _) (BicatPath1.evalCompInv C (q.map P) (p.map P))) := by
      rw [C.interchange, C.vcomp_id]
    rw [hspP2]
    simp only [C.vcomp_assoc]
    rw [hAssocP]
    -- Now outer `evalCompHom` on left and `evalCompInv` on right match!
    refine congrArg (C.vcomp (BicatPath1.evalCompHom C (q.map Q) ((p.map Q).append (.cons (θ.app x) .nil)))) ?_
    -- Split `hcomp (id₂ (q.map Q).eval₁) (evalCompHom C (p.map Q) _)` on RHS
    have hRHS_push : C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁)
          (C.vcomp (BicatPath1.evalCompHom C (p.map Q) (.cons (θ.app x) .nil))
            (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x)))
              (C.vcomp (θ.natHom p.eval₁)
                (C.vcomp (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p))
                  (BicatPath1.evalCompInv C (.cons (θ.app y) .nil) (p.map P)))))))
        (C.vcomp (BicatPath1.evalCompInv C (q.map Q) ((BicatPath1.cons (θ.app y) .nil).append (p.map P)))
          (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (q.map Q) (.cons (θ.app y) .nil) (p.map P))))
            (C.vcomp (BicatPath1.evalCompHom C ((q.map Q).append (.cons (θ.app y) .nil)) (p.map P))
              (C.vcomp (C.hcomp
                (C.vcomp (BicatPath1.evalCompHom C (q.map Q) (.cons (θ.app y) .nil))
                  (C.vcomp (C.hcomp (evalMapInv Q q) (C.rightUnitorInv (θ.app y)))
                    (C.vcomp (θ.natHom q.eval₁)
                      (C.vcomp (C.hcomp (C.rightUnitorHom (θ.app z)) (evalMapHom P q))
                        (BicatPath1.evalCompInv C (.cons (θ.app z) .nil) (q.map P))))))
                (C.id₂ (p.map P).eval₁))
                (BicatPath1.evalCompInv C ((BicatPath1.cons (θ.app z) .nil).append (q.map P)) (p.map P)))))) =
        C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompHom C (p.map Q) (.cons (θ.app x) .nil)))
          (C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁)
            (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x)))
              (C.vcomp (θ.natHom p.eval₁)
                (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p)))))
            (C.vcomp (C.assocHom (q.map Q).eval₁ (BicatPath1.cons (θ.app y) .nil).eval₁ (p.map P).eval₁)
              (C.vcomp (C.hcomp
                (C.vcomp (C.hcomp (evalMapInv Q q) (C.rightUnitorInv (θ.app y)))
                  (C.vcomp (θ.natHom q.eval₁)
                    (C.hcomp (C.rightUnitorHom (θ.app z)) (evalMapHom P q))))
                (C.id₂ (p.map P).eval₁))
                (C.vcomp (C.hcomp (BicatPath1.evalCompInv C (.cons (θ.app z) .nil) (q.map P)) (C.id₂ (p.map P).eval₁))
                  (BicatPath1.evalCompInv C ((BicatPath1.cons (θ.app z) .nil).append (q.map P)) (p.map P)))))) := by
      -- Factor `evalCompHom` and `evalCompInv` out of both `hcomp`s and apply `hAssocM'`
      have hL1 : C.hcomp (C.id₂ (q.map Q).eval₁)
            (C.vcomp (BicatPath1.evalCompHom C (p.map Q) (.cons (θ.app x) .nil))
              (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x)))
                (C.vcomp (θ.natHom p.eval₁)
                  (C.vcomp (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p))
                    (BicatPath1.evalCompInv C (.cons (θ.app y) .nil) (p.map P)))))) =
          C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompHom C (p.map Q) (.cons (θ.app x) .nil)))
            (C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁)
              (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x)))
                (C.vcomp (θ.natHom p.eval₁)
                  (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p)))))
              (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompInv C (.cons (θ.app y) .nil) (p.map P)))) := by
        rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]; simp only [C.vcomp_assoc]
      have hR1 : C.hcomp
            (C.vcomp (BicatPath1.evalCompHom C (q.map Q) (.cons (θ.app y) .nil))
              (C.vcomp (C.hcomp (evalMapInv Q q) (C.rightUnitorInv (θ.app y)))
                (C.vcomp (θ.natHom q.eval₁)
                  (C.vcomp (C.hcomp (C.rightUnitorHom (θ.app z)) (evalMapHom P q))
                    (BicatPath1.evalCompInv C (.cons (θ.app z) .nil) (q.map P))))))
            (C.id₂ (p.map P).eval₁) =
          C.vcomp (C.hcomp (BicatPath1.evalCompHom C (q.map Q) (.cons (θ.app y) .nil)) (C.id₂ (p.map P).eval₁))
            (C.vcomp (C.hcomp
              (C.vcomp (C.hcomp (evalMapInv Q q) (C.rightUnitorInv (θ.app y)))
                (C.vcomp (θ.natHom q.eval₁)
                  (C.hcomp (C.rightUnitorHom (θ.app z)) (evalMapHom P q))))
              (C.id₂ (p.map P).eval₁))
              (C.hcomp (BicatPath1.evalCompInv C (.cons (θ.app z) .nil) (q.map P)) (C.id₂ (p.map P).eval₁))) := by
        rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]; simp only [C.vcomp_assoc]
      rw [hL1, hR1]
      simp only [C.vcomp_assoc]
      congr 1; congr 1
      rw [← hAssocM']; simp only [C.vcomp_assoc]
    rw [hRHS_push]
    refine congrArg (C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁) (BicatPath1.evalCompHom C (p.map Q) (.cons (θ.app x) .nil)))) ?_
    have hCore :
        C.vcomp (C.assocHom (q.map Q).eval₁ (p.map Q).eval₁ (BicatPath1.cons (θ.app x) .nil).eval₁)
          (C.vcomp (C.hcomp (C.hcomp (evalMapInv Q q) (evalMapInv Q p)) (C.rightUnitorInv (θ.app x)))
            (C.vcomp (C.assocInv (Q.mapHom q.eval₁) (Q.mapHom p.eval₁) (θ.app x))
              (C.vcomp (C.hcomp (C.id₂ (Q.mapHom q.eval₁)) (θ.natHom p.eval₁))
                (C.vcomp (C.assocHom (Q.mapHom q.eval₁) (θ.app y) (P.mapHom p.eval₁))
                  (C.vcomp (C.hcomp (θ.natHom q.eval₁) (C.id₂ (P.mapHom p.eval₁)))
                    (C.vcomp (C.assocInv (θ.app z) (P.mapHom q.eval₁) (P.mapHom p.eval₁))
                      (C.vcomp (C.hcomp (C.rightUnitorHom (θ.app z)) (C.hcomp (evalMapHom P q) (evalMapHom P p)))
                        (C.assocHom (BicatPath1.cons (θ.app z) .nil).eval₁ (q.map P).eval₁ (p.map P).eval₁)))))))) =
        C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁)
            (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x)))
              (C.vcomp (θ.natHom p.eval₁) (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p)))))
          (C.vcomp (C.assocHom (q.map Q).eval₁ (BicatPath1.cons (θ.app y) .nil).eval₁ (p.map P).eval₁)
            (C.hcomp (C.vcomp (C.hcomp (evalMapInv Q q) (C.rightUnitorInv (θ.app y)))
              (C.vcomp (θ.natHom q.eval₁) (C.hcomp (C.rightUnitorHom (θ.app z)) (evalMapHom P q))))
              (C.id₂ (p.map P).eval₁))) := by
      -- Pull `assocHom` on left across `evalMapInv Q q, evalMapInv Q p, rightUnitorInv (θ.app x)`
      rw [← C.vcomp_assoc (C.assocHom (q.map Q).eval₁ (p.map Q).eval₁ _),
          ← C.assoc_natural (evalMapInv Q q) (evalMapInv Q p) (C.rightUnitorInv (θ.app x)),
          C.vcomp_assoc,
          ← C.vcomp_assoc (C.assocHom (Q.mapHom q.eval₁) (Q.mapHom p.eval₁) (θ.app x)),
          C.assoc_hom_inv, C.id_vcomp]
      -- Pull `assocHom` on right across `rightUnitorHom (θ.app z), evalMapHom P q, evalMapHom P p`
      have hNat2 := C.assocInv_natural (C.rightUnitorHom (θ.app z)) (evalMapHom P q) (evalMapHom P p)
      rw [← C.vcomp_assoc (C.assocInv (θ.app z) (P.mapHom q.eval₁) (P.mapHom p.eval₁)),
          ← hNat2, C.vcomp_assoc, C.assoc_inv_hom, C.vcomp_id]
      -- Push `evalMapInv Q q` past `θ.natHom p.eval₁`
      have hsw1 : C.vcomp (C.hcomp (evalMapInv Q q) (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x))))
          (C.hcomp (C.id₂ (Q.mapHom q.eval₁)) (θ.natHom p.eval₁)) =
          C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁) (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x))) (θ.natHom p.eval₁)))
            (C.hcomp (evalMapInv Q q) (C.id₂ (C.comp₁ (θ.app y) (P.mapHom p.eval₁)))) := by
        rw [C.interchange, C.vcomp_id, C.interchange, C.id_vcomp, C.vcomp_id]
      rw [← C.vcomp_assoc (C.hcomp (evalMapInv Q q) _), hsw1]
      simp only [C.vcomp_assoc]
      -- Split `C.hcomp (C.id₂ (q.map Q).eval₁) (vcomp A (vcomp B C))` on RHS
      have hspR : C.hcomp (C.id₂ (q.map Q).eval₁)
            (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x)))
              (C.vcomp (θ.natHom p.eval₁) (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p)))) =
          C.vcomp (C.hcomp (C.id₂ (q.map Q).eval₁)
              (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (θ.app x))) (θ.natHom p.eval₁)))
            (C.hcomp (C.id₂ (q.map Q).eval₁) (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p))) := by
        rw [C.interchange, C.id_vcomp, C.vcomp_assoc]
      rw [hspR, C.vcomp_assoc]
      congr 1
      -- Now match the middle square using `assoc_natural`
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (q.map Q).eval₁) _),
          C.assoc_natural (C.id₂ (q.map Q).eval₁) (C.rightUnitorHom (θ.app y)) (evalMapHom P p),
          C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.hcomp (evalMapInv Q q) _),
          ← C.hcomp_id (θ.app y) (P.mapHom p.eval₁),
          C.assoc_natural (evalMapInv Q q) (C.id₂ (θ.app y)) (C.id₂ (P.mapHom p.eval₁)),
          C.vcomp_assoc]
      congr 1
      rw [C.interchange (θ.natHom q.eval₁), C.id_vcomp,
          C.interchange (C.hcomp (evalMapInv Q q) (C.id₂ (θ.app y))), C.id_vcomp,
          C.interchange (C.hcomp (C.id₂ (q.map Q).eval₁) (C.rightUnitorHom (θ.app y))), C.vcomp_id,
          ← C.vcomp_assoc (C.hcomp (C.id₂ (q.map Q).eval₁) (C.rightUnitorHom (θ.app y))),
          C.interchange, C.id_vcomp, C.rightUnitor_hom_inv]
    have hFin := congrArg (fun t => C.vcomp t (C.vcomp (C.hcomp (BicatPath1.evalCompInv C (BicatPath1.cons (θ.app z) .nil) (q.map P)) (C.id₂ (p.map P).eval₁))
      (BicatPath1.evalCompInv C ((BicatPath1.cons (θ.app z) .nil).append (q.map P)) (p.map P)))) hCore
    simp only [C.vcomp_assoc] at hFin
    exact hFin

/-- Every `Modification m : θ ⇛ η` induces a `Strict2Mod` between
`strictifyPsNat θ` and `strictifyPsNat η`. -/
def strictifyMod {B C : Bicategory} {P Q : Pseudofunctor B C}
    {θ η : PseudonaturalTrans P Q} (m : Modification θ η) :
    Strict2Mod (strictifyPsNat θ) (strictifyPsNat η) where
  app x := C.hcomp (m.app x) (C.id₂ (C.id₁ (P.mapObj x)))
  naturality {x y} p := by
    dsimp only [strictifyBicat, strictifyBicatCore, strictifyMap, strictifyPsNat,
      singleEvalHom, singleEvalInv]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (.cons (η.app y) .nil) (p.map P)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (BicatPath1.evalCompInv C (p.map Q) (.cons (θ.app x) .nil)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    congr 1
    rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom P p)),
        C.interchange, C.vcomp_id, ← C.rightUnitor_natural (m.app y),
        ← C.vcomp_assoc (C.hcomp (C.id₂ (p.map Q).eval₁) _),
        C.interchange, C.id_vcomp, C.rightUnitorInv_natural (m.app x)]
    have hsp1 : C.hcomp (C.vcomp (m.app y) (C.rightUnitorHom (θ.app y))) (evalMapHom P p) =
        C.vcomp (C.hcomp (m.app y) (C.id₂ (P.mapHom p.eval₁)))
          (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P p)) := by
      rw [C.interchange, C.id_vcomp]
    have hsp2 : C.hcomp (evalMapInv Q p) (C.vcomp (C.rightUnitorInv (η.app x)) (m.app x)) =
        C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (η.app x)))
          (C.hcomp (C.id₂ (Q.mapHom p.eval₁)) (m.app x)) := by
      rw [C.interchange, C.vcomp_id]
    rw [hsp1, hsp2]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (η.natHom p.eval₁), ← m.naturality p.eval₁]
    simp only [C.vcomp_assoc]

end StrictifyFunctoriality

/-! ## 2. Curried Left & Right Composition Pseudofunctors in a `GPSTricategory` -/

section CurriedComp

/-- Inclusion pseudofunctor `y ↦ (x, y)` into a product bicategory `B₁ × B₂`. -/
def Pseudofunctor.fixLeft (B₁ B₂ : Bicategory) (x : B₁.Obj) :
    Pseudofunctor B₂ (B₁.prod B₂) where
  mapObj y := (x, y)
  mapHom α := (B₁.id₁ x, α)
  mapHom2 Φ := (B₁.id₂ (B₁.id₁ x), Φ)
  map_id₂ _ := rfl
  map_vcomp _ _ := Prod.ext (B₁.id_vcomp _).symm rfl
  mapCompHom β α := (B₁.leftUnitorHom (B₁.id₁ x), B₂.id₂ (B₂.comp₁ β α))
  mapCompInv β α := (B₁.leftUnitorInv (B₁.id₁ x), B₂.id₂ (B₂.comp₁ β α))
  mapComp_inv_hom _ _ := Prod.ext (B₁.leftUnitor_inv_hom _) (B₂.id_vcomp _)
  mapComp_hom_inv _ _ := Prod.ext (B₁.leftUnitor_hom_inv _) (B₂.id_vcomp _)
  mapComp_natural Ψ Φ := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.id₂ (B₁.id₁ x)) (B₁.leftUnitorHom (B₁.id₁ x)) =
        B₁.vcomp (B₁.leftUnitorHom (B₁.id₁ x)) (B₁.hcomp (B₁.id₂ (B₁.id₁ x)) (B₁.id₂ (B₁.id₁ x)))
      rw [B₁.hcomp_id, B₁.vcomp_id, B₁.id_vcomp]
    · change B₂.vcomp (B₂.hcomp Ψ Φ) (B₂.id₂ _) = B₂.vcomp (B₂.id₂ _) (B₂.hcomp Ψ Φ)
      rw [B₂.id_vcomp, B₂.vcomp_id]
  mapIdHom y := (B₁.id₂ (B₁.id₁ x), B₂.id₂ (B₂.id₁ y))
  mapIdInv y := (B₁.id₂ (B₁.id₁ x), B₂.id₂ (B₂.id₁ y))
  mapId_inv_hom y := Prod.ext (B₁.id_vcomp _) (B₂.id_vcomp _)
  mapId_hom_inv y := Prod.ext (B₁.id_vcomp _) (B₂.id_vcomp _)
  map_assoc γ β α := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.id₂ (B₁.id₁ x))
          (B₁.vcomp (B₁.leftUnitorHom (B₁.id₁ x))
            (B₁.hcomp (B₁.leftUnitorHom (B₁.id₁ x)) (B₁.id₂ (B₁.id₁ x)))) =
        B₁.vcomp (B₁.leftUnitorHom (B₁.id₁ x))
          (B₁.vcomp (B₁.hcomp (B₁.id₂ (B₁.id₁ x)) (B₁.leftUnitorHom (B₁.id₁ x)))
            (B₁.assocHom (B₁.id₁ x) (B₁.id₁ x) (B₁.id₁ x)))
      rw [B₁.id_vcomp, B₁.triangle (B₁.id₁ x) (B₁.id₁ x), ← B₁.leftUnitor_id_eq_rightUnitor_id x]
    · change B₂.vcomp (B₂.assocHom γ β α) (B₂.vcomp (B₂.id₂ _) (B₂.hcomp (B₂.id₂ _) (B₂.id₂ _))) =
        B₂.vcomp (B₂.id₂ _) (B₂.vcomp (B₂.hcomp (B₂.id₂ _) (B₂.id₂ _)) (B₂.assocHom γ β α))
      rw [B₂.hcomp_id, B₂.hcomp_id, B₂.id_vcomp, B₂.vcomp_id, B₂.id_vcomp, B₂.id_vcomp]
  map_leftUnitor α := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.id₂ (B₁.id₁ x))
          (B₁.vcomp (B₁.leftUnitorHom (B₁.id₁ x)) (B₁.hcomp (B₁.id₂ (B₁.id₁ x)) (B₁.id₂ (B₁.id₁ x)))) =
        B₁.leftUnitorHom (B₁.id₁ x)
      rw [B₁.hcomp_id, B₁.vcomp_id, B₁.id_vcomp]
    · change B₂.vcomp (B₂.leftUnitorHom α) (B₂.vcomp (B₂.id₂ _) (B₂.hcomp (B₂.id₂ _) (B₂.id₂ _))) =
        B₂.leftUnitorHom α
      rw [B₂.hcomp_id, B₂.id_vcomp, B₂.vcomp_id]
  map_rightUnitor α := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.id₂ (B₁.id₁ x))
          (B₁.vcomp (B₁.leftUnitorHom (B₁.id₁ x)) (B₁.hcomp (B₁.id₂ (B₁.id₁ x)) (B₁.id₂ (B₁.id₁ x)))) =
        B₁.rightUnitorHom (B₁.id₁ x)
      rw [B₁.hcomp_id, B₁.vcomp_id, B₁.id_vcomp, B₁.leftUnitor_id_eq_rightUnitor_id x]
    · change B₂.vcomp (B₂.rightUnitorHom α) (B₂.vcomp (B₂.id₂ _) (B₂.hcomp (B₂.id₂ _) (B₂.id₂ _))) =
        B₂.rightUnitorHom α
      rw [B₂.hcomp_id, B₂.id_vcomp, B₂.vcomp_id]

/-- Inclusion pseudofunctor `x ↦ (x, y)` into a product bicategory `B₁ × B₂`. -/
def Pseudofunctor.fixRight (B₁ B₂ : Bicategory) (y : B₂.Obj) :
    Pseudofunctor B₁ (B₁.prod B₂) where
  mapObj x := (x, y)
  mapHom α := (α, B₂.id₁ y)
  mapHom2 Φ := (Φ, B₂.id₂ (B₂.id₁ y))
  map_id₂ _ := rfl
  map_vcomp _ _ := Prod.ext rfl (B₂.id_vcomp _).symm
  mapCompHom β α := (B₁.id₂ (B₁.comp₁ β α), B₂.leftUnitorHom (B₂.id₁ y))
  mapCompInv β α := (B₁.id₂ (B₁.comp₁ β α), B₂.leftUnitorInv (B₂.id₁ y))
  mapComp_inv_hom _ _ := Prod.ext (B₁.id_vcomp _) (B₂.leftUnitor_inv_hom _)
  mapComp_hom_inv _ _ := Prod.ext (B₁.id_vcomp _) (B₂.leftUnitor_hom_inv _)
  mapComp_natural Ψ Φ := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.hcomp Ψ Φ) (B₁.id₂ _) = B₁.vcomp (B₁.id₂ _) (B₁.hcomp Ψ Φ)
      rw [B₁.id_vcomp, B₁.vcomp_id]
    · change B₂.vcomp (B₂.id₂ (B₂.id₁ y)) (B₂.leftUnitorHom (B₂.id₁ y)) =
        B₂.vcomp (B₂.leftUnitorHom (B₂.id₁ y)) (B₂.hcomp (B₂.id₂ (B₂.id₁ y)) (B₂.id₂ (B₂.id₁ y)))
      rw [B₂.hcomp_id, B₂.vcomp_id, B₂.id_vcomp]
  mapIdHom x := (B₁.id₂ (B₁.id₁ x), B₂.id₂ (B₂.id₁ y))
  mapIdInv x := (B₁.id₂ (B₁.id₁ x), B₂.id₂ (B₂.id₁ y))
  mapId_inv_hom x := Prod.ext (B₁.id_vcomp _) (B₂.id_vcomp _)
  mapId_hom_inv x := Prod.ext (B₁.id_vcomp _) (B₂.id_vcomp _)
  map_assoc γ β α := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.assocHom γ β α) (B₁.vcomp (B₁.id₂ _) (B₁.hcomp (B₁.id₂ _) (B₁.id₂ _))) =
        B₁.vcomp (B₁.id₂ _) (B₁.vcomp (B₁.hcomp (B₁.id₂ _) (B₁.id₂ _)) (B₁.assocHom γ β α))
      rw [B₁.hcomp_id, B₁.hcomp_id, B₁.id_vcomp, B₁.vcomp_id, B₁.id_vcomp, B₁.id_vcomp]
    · change B₂.vcomp (B₂.id₂ (B₂.id₁ y))
          (B₂.vcomp (B₂.leftUnitorHom (B₂.id₁ y))
            (B₂.hcomp (B₂.leftUnitorHom (B₂.id₁ y)) (B₂.id₂ (B₂.id₁ y)))) =
        B₂.vcomp (B₂.leftUnitorHom (B₂.id₁ y))
          (B₂.vcomp (B₂.hcomp (B₂.id₂ (B₂.id₁ y)) (B₂.leftUnitorHom (B₂.id₁ y)))
            (B₂.assocHom (B₂.id₁ y) (B₂.id₁ y) (B₂.id₁ y)))
      rw [B₂.id_vcomp, B₂.triangle (B₂.id₁ y) (B₂.id₁ y), ← B₂.leftUnitor_id_eq_rightUnitor_id y]
  map_leftUnitor α := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.leftUnitorHom α) (B₁.vcomp (B₁.id₂ _) (B₁.hcomp (B₁.id₂ _) (B₁.id₂ _))) =
        B₁.leftUnitorHom α
      rw [B₁.hcomp_id, B₁.id_vcomp, B₁.vcomp_id]
    · change B₂.vcomp (B₂.id₂ (B₂.id₁ y))
          (B₂.vcomp (B₂.leftUnitorHom (B₂.id₁ y)) (B₂.hcomp (B₂.id₂ (B₂.id₁ y)) (B₂.id₂ (B₂.id₁ y)))) =
        B₂.leftUnitorHom (B₂.id₁ y)
      rw [B₂.hcomp_id, B₂.vcomp_id, B₂.id_vcomp]
  map_rightUnitor α := by
    refine Prod.ext ?_ ?_
    · change B₁.vcomp (B₁.rightUnitorHom α) (B₁.vcomp (B₁.id₂ _) (B₁.hcomp (B₁.id₂ _) (B₁.id₂ _))) =
        B₁.rightUnitorHom α
      rw [B₁.hcomp_id, B₁.id_vcomp, B₁.vcomp_id]
    · change B₂.vcomp (B₂.id₂ (B₂.id₁ y))
          (B₂.vcomp (B₂.leftUnitorHom (B₂.id₁ y)) (B₂.hcomp (B₂.id₂ (B₂.id₁ y)) (B₂.id₂ (B₂.id₁ y)))) =
        B₂.rightUnitorHom (B₂.id₁ y)
      rw [B₂.hcomp_id, B₂.vcomp_id, B₂.id_vcomp, B₂.leftUnitor_id_eq_rightUnitor_id y]

/-- Left-curried composition pseudofunctor `f ⊗ - : T.hom z a → T.hom z b` for `f : T.Hom₁ a b`. -/
def gpsCompL (T : GPSTricategory) (z a b : T.Obj) (f : T.Hom₁ a b) :
    Pseudofunctor (T.hom z a) (T.hom z b) :=
  Pseudofunctor.comp (T.comp z a b) (Pseudofunctor.fixLeft (T.hom a b) (T.hom z a) f)

/-- Right-curried composition pseudofunctor `- ⊗ k : T.hom z a → T.hom z' a` for `k : T.Hom₁ z' z`. -/
def gpsCompR (T : GPSTricategory) (z' z a : T.Obj) (k : T.Hom₁ z' z) :
    Pseudofunctor (T.hom z a) (T.hom z' a) :=
  Pseudofunctor.comp (T.comp z' z a) (Pseudofunctor.fixRight (T.hom z a) (T.hom z' z) k)

end CurriedComp

/-! ## 3. Diagram Gray-Category (`diagramGray`) — Strict 2-Cat Presheaf Gray-Category (`Type 0`) -/

section DiagramGray

theorem s2_eqToHom₂_vcomp_left (B : Strict2Cat) {a b : B.Obj}
    {f g h : B.Hom a b} (p : g = h) (q : f = g) :
    B.vcomp (B.eqToHom₂ p) (B.eqToHom₂ q) = B.eqToHom₂ (q.trans p) := by
  cases p; cases q; exact B.id_vcomp (B.id₂ f)

theorem s2_eqToHom₂_vcomp_assoc (B : Strict2Cat) {a b : B.Obj}
    {f g h k : B.Hom a b} (p : h = k) (q : g = h) (α : B.Hom2 f g) :
    B.vcomp (B.eqToHom₂ p) (B.vcomp (B.eqToHom₂ q) α) = B.vcomp (B.eqToHom₂ (q.trans p)) α := by
  rw [← B.vcomp_assoc, s2_eqToHom₂_vcomp_left]

theorem s2_eqToHom₂_symm_left (B : Strict2Cat) {a b : B.Obj}
    {f g : B.Hom a b} (p : f = g) :
    B.vcomp (B.eqToHom₂ p.symm) (B.eqToHom₂ p) = B.id₂ f := by
  cases p; exact B.id_vcomp (B.id₂ f)

theorem s2_eqToHom₂_symm_right (B : Strict2Cat) {a b : B.Obj}
    {f g : B.Hom a b} (p : f = g) :
    B.vcomp (B.eqToHom₂ p) (B.eqToHom₂ p.symm) = B.id₂ g := by
  cases p; exact B.id_vcomp (B.id₂ f)

theorem s2_hcomp_eqToHom₂_id (B : Strict2Cat) {a b c : B.Obj}
    {g₁ g₂ : B.Hom b c} (p : g₁ = g₂) (f : B.Hom a b) :
    B.hcomp (B.eqToHom₂ p) (B.id₂ f) = B.eqToHom₂ (congrArg (fun x => B.comp₁ x f) p) := by
  cases p; exact B.hcomp_id g₁ f

theorem s2_hcomp_id_eqToHom₂ (B : Strict2Cat) {a b c : B.Obj}
    (g : B.Hom b c) {f₁ f₂ : B.Hom a b} (p : f₁ = f₂) :
    B.hcomp (B.id₂ g) (B.eqToHom₂ p) = B.eqToHom₂ (congrArg (B.comp₁ g) p) := by
  cases p; exact B.hcomp_id g f₁

theorem s2_hcomp_id_vcomp (B : Strict2Cat) {a b c : B.Obj}
    (g : B.Hom b c) {f₁ f₂ f₃ : B.Hom a b} (β : B.Hom2 f₂ f₃) (α : B.Hom2 f₁ f₂) :
    B.hcomp (B.id₂ g) (B.vcomp β α) = B.vcomp (B.hcomp (B.id₂ g) β) (B.hcomp (B.id₂ g) α) := by
  rw [B.interchange, B.id_vcomp]

theorem s2_hcomp_vcomp_id (B : Strict2Cat) {a b c : B.Obj}
    {g₁ g₂ g₃ : B.Hom b c} (β : B.Hom2 g₂ g₃) (α : B.Hom2 g₁ g₂) (f : B.Hom a b) :
    B.hcomp (B.vcomp β α) (B.id₂ f) = B.vcomp (B.hcomp β (B.id₂ f)) (B.hcomp α (B.id₂ f)) := by
  rw [B.interchange, B.id_vcomp]

private theorem s2_id_hcomp_conj (B : Strict2Cat) {a b : B.Obj} {f g : B.Hom a b}
    (α : B.Hom2 f g) :
    B.vcomp (B.eqToHom₂ ((B.id_comp₁ g).trans (B.comp₁_id g).symm))
      (B.hcomp (B.id₂ (B.id₁ b)) α) =
    B.vcomp (B.hcomp α (B.id₂ (B.id₁ a)))
      (B.eqToHom₂ ((B.id_comp₁ f).trans (B.comp₁_id f).symm)) := by
  have h1 := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm) z) (B.id_hcomp α)
  rw [← B.vcomp_assoc, s2_eqToHom₂_vcomp_left] at h1
  have h2 := congrArg (fun z => B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm) z) (B.hcomp_id_right α)
  rw [← B.vcomp_assoc, s2_eqToHom₂_symm_left, B.id_vcomp] at h2
  rw [h1, h2]
  simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_left]

private theorem s2_whiskerL_id_functor {A B : Strict2Cat} {F₁ F₂ : Strict2Functor A B}
    (α : Strict2PsNat F₁ F₂) :
    α.whiskerL (Strict2Functor.id B) = α := by
  refine Strict2PsNat.ext (fun _ => rfl) ?_
  intro a b f
  dsimp only [Strict2PsNat.whiskerL, Strict2Functor.id, Strict2Functor.comp]
  simp only [Strict2CatCore.eqToHom₂_refl, B.id_vcomp, B.vcomp_id]

private theorem s2_whiskerL_comp_functor {A B C D : Strict2Cat}
    (H : Strict2Functor C D) (G : Strict2Functor B C)
    {F₁ F₂ : Strict2Functor A B} (α : Strict2PsNat F₁ F₂) :
    α.whiskerL (H.comp G) = (α.whiskerL G).whiskerL H := by
  refine Strict2PsNat.ext (fun _ => rfl) ?_
  intro a b f
  dsimp only [Strict2PsNat.whiskerL, Strict2Functor.comp]
  rw [H.map_vcomp, H.map_vcomp, H.map_eqToHom₂, H.map_eqToHom₂]
  simp only [Strict2CatCore.eqToHom₂_refl, D.id_vcomp, D.vcomp_id, D.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_left]

/-- Data of a `Type 0` diagram of strict 2-categories indexed by `I` with transitions `E`. -/
structure DiagData where
  Obj : Type
  I : Type
  E : I → I → Type
  K : Obj → I → Strict2Cat
  D : ∀ (a : Obj) {z' z : I}, E z' z → Strict2Functor (K a z) (K a z')

/-- 1-cell `F : a → b` in `diagramGray Δ`: a family of strict 2-functors `F.app z : K a z → K b z`
equipped with pseudonaturality squares `F.nat k : D b k ∘ F.app z ⇒ F.app z' ∘ D a k`. -/
structure Diag1Cell (Δ : DiagData) (a b : Δ.Obj) where
  app : ∀ (z : Δ.I), Strict2Functor (Δ.K a z) (Δ.K b z)
  nat : ∀ {z' z : Δ.I} (k : Δ.E z' z),
    Strict2PsNat ((Δ.D b k).comp (app z)) ((app z').comp (Δ.D a k))

namespace Diag1Cell

theorem ext {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (happ : F.app = G.app)
    (hnat : ∀ {z' z : Δ.I} (k : Δ.E z' z), HEq (F.nat k) (G.nat k)) : F = G := by
  cases F with | mk app₁ nat₁ =>
  cases G with | mk app₂ nat₂ =>
  dsimp only at happ hnat
  subst happ
  have hn : @nat₁ = @nat₂ := by
    funext z' z k
    exact eq_of_heq (hnat k)
  subst hn
  rfl

/-- Identity 1-cell in `diagramGray Δ`. -/
def id (Δ : DiagData) (a : Δ.Obj) : Diag1Cell Δ a a where
  app z := Strict2Functor.id (Δ.K a z)
  nat k := Strict2PsNat.id (Δ.D a k)

/-- Composition of 1-cells in `diagramGray Δ`. -/
def comp {Δ : DiagData} {a b c : Δ.Obj} (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    Diag1Cell Δ a c where
  app z := (G.app z).comp (F.app z)
  nat {z' z} k :=
    ((F.nat k).whiskerL (G.app z')).vcomp ((G.nat k).whiskerR (F.app z))

theorem id_comp {Δ : DiagData} {a b : Δ.Obj} (F : Diag1Cell Δ a b) :
    comp (id Δ b) F = F := by
  refine ext rfl ?_
  intro z' z k
  dsimp only [comp, id]
  refine heq_of_eq ?_
  erw [s2_whiskerL_id_functor, Strict2PsNat.whiskerR_id, Strict2PsNat.vcomp_id]

theorem comp_id {Δ : DiagData} {a b : Δ.Obj} (F : Diag1Cell Δ a b) :
    comp F (id Δ a) = F := by
  refine ext rfl ?_
  intro z' z k
  dsimp only [comp, id]
  refine heq_of_eq ?_
  erw [Strict2PsNat.whiskerL_id, Strict2PsNat.id_vcomp]
  rfl

theorem comp_assoc {Δ : DiagData} {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    comp (comp H G) F = comp H (comp G F) := by
  refine ext rfl ?_
  intro z' z k
  dsimp only [comp]
  refine heq_of_eq ?_
  erw [s2_whiskerL_comp_functor, Strict2PsNat.whiskerL_vcomp, Strict2PsNat.whiskerR_vcomp,
      Strict2PsNat.vcomp_assoc]
  rfl

end Diag1Cell

/-- 2-cell `θ : F ⇒ G` in `diagramGray Δ`: a family of pseudonatural transformations
`θ.app z : F.app z ⇒ G.app z` together with invertible modification witnesses
`θ.nat k : G.nat k • (D b k ⋆_L θ.app z) ⇛ (θ.app z' ⋆_R D a k) • F.nat k`. -/
structure Diag2Cell {Δ : DiagData} {a b : Δ.Obj} (F G : Diag1Cell Δ a b) where
  app : ∀ (z : Δ.I), Strict2PsNat (F.app z) (G.app z)
  nat : ∀ {z' z : Δ.I} (k : Δ.E z' z),
    Strict2Mod
      ((G.nat k).vcomp ((app z).whiskerL (Δ.D b k)))
      (((app z').whiskerR (Δ.D a k)).vcomp (F.nat k))
  natInv : ∀ {z' z : Δ.I} (k : Δ.E z' z),
    Strict2Mod
      (((app z').whiskerR (Δ.D a k)).vcomp (F.nat k))
      ((G.nat k).vcomp ((app z).whiskerL (Δ.D b k)))
  nat_inv_hom : ∀ {z' z : Δ.I} (k : Δ.E z' z),
    (natInv k).vcomp (nat k) = Strict2Mod.id _
  nat_hom_inv : ∀ {z' z : Δ.I} (k : Δ.E z' z),
    (nat k).vcomp (natInv k) = Strict2Mod.id _

namespace Diag2Cell

theorem ext {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ η : Diag2Cell F G}
    (happ : ∀ z, θ.app z = η.app z)
    (hnat : ∀ {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj),
      (Δ.K b z').vcomp
        ((Δ.K b z').eqToHom₂ (congrArg (fun t => (Δ.K b z').comp₁ (t.app ((Δ.D a k).mapObj x)) ((F.nat k).app x)) (happ z')))
        ((Δ.K b z').vcomp ((θ.nat k).app x)
          ((Δ.K b z').eqToHom₂ (congrArg (fun t => (Δ.K b z').comp₁ ((G.nat k).app x) ((Δ.D b k).mapHom (t.app x))) (happ z).symm))) =
      (η.nat k).app x) :
    θ = η := by
  have happ' : θ.app = η.app := funext happ
  cases θ with | mk app₁ nat₁ inv₁ ih₁ hi₁ =>
  cases η with | mk app₂ nat₂ inv₂ ih₂ hi₂ =>
  dsimp only at happ' happ hnat
  subst happ'
  have hnat' : @nat₁ = @nat₂ := by
    funext z' z k
    refine Strict2Mod.ext fun x => ?_
    have h := hnat k x
    change (Δ.K b z').vcomp ((Δ.K b z').id₂ _) ((Δ.K b z').vcomp ((nat₁ k).app x) ((Δ.K b z').id₂ _)) = (nat₂ k).app x at h
    rw [(Δ.K b z').vcomp_id, (Δ.K b z').id_vcomp] at h
    exact h
  subst hnat'
  have hinv' : @inv₁ = @inv₂ := by
    funext z' z k
    refine Strict2Mod.ext fun x => ?_
    have h1 := congrArg (fun m => m.app x) (ih₁ k)
    have h2 := congrArg (fun m => m.app x) (hi₂ k)
    dsimp only [Strict2Mod.vcomp, Strict2Mod.id] at h1 h2
    calc (inv₁ k).app x
        = (Δ.K b z').vcomp ((inv₁ k).app x) ((Δ.K b z').id₂ _) := ((Δ.K b z').vcomp_id _).symm
      _ = (Δ.K b z').vcomp ((inv₁ k).app x) ((Δ.K b z').vcomp ((nat₁ k).app x) ((inv₂ k).app x)) := by rw [h2]
      _ = (Δ.K b z').vcomp ((Δ.K b z').vcomp ((inv₁ k).app x) ((nat₁ k).app x)) ((inv₂ k).app x) :=
            ((Δ.K b z').vcomp_assoc _ _ _).symm
      _ = (Δ.K b z').vcomp ((Δ.K b z').id₂ _) ((inv₂ k).app x) := by rw [h1]
      _ = (inv₂ k).app x := (Δ.K b z').id_vcomp _
  subst hinv'
  rfl

theorem extMod {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ η : Diag2Cell F G}
    (happ : ∀ z, θ.app z = η.app z)
    (hnat : ∀ {z' z : Δ.I} (k : Δ.E z' z),
      let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
      C.vcomp (C.eqToHom₂ (congrArg (fun t => Strict2PsNat.vcomp (t.whiskerR (Δ.D a k)) (F.nat k)) (happ z')))
        (C.vcomp (θ.nat k)
          (C.eqToHom₂ (congrArg (fun t => Strict2PsNat.vcomp (G.nat k) (t.whiskerL (Δ.D b k))) (happ z).symm))) =
      η.nat k) :
    θ = η := by
  refine ext happ fun {z' z} k x => ?_
  have h := congrArg (fun m => m.app x) (hnat k)
  dsimp only [Strict2Mod.vcomp] at h
  rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app] at h
  exact h

private theorem s2_id_hcomp_eq (C : Strict2Cat) {a b : C.Obj} {f g : C.Hom a b} (α : C.Hom2 f g) :
    C.hcomp (C.id₂ (C.id₁ b)) α =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ g).symm)
        (C.vcomp α (C.eqToHom₂ (C.id_comp₁ f))) := by
  have hc := congrArg (fun t => C.vcomp (C.eqToHom₂ (C.id_comp₁ g).symm) t) (C.id_hcomp α)
  rw [← C.vcomp_assoc, s2_eqToHom₂_symm_left, C.id_vcomp] at hc
  exact hc

theorem s2_hcomp_id_right_eq (C : Strict2Cat) {a b : C.Obj} {f g : C.Hom a b} (α : C.Hom2 f g) :
    C.hcomp α (C.id₂ (C.id₁ a)) =
      C.vcomp (C.eqToHom₂ (C.comp₁_id g).symm)
        (C.vcomp α (C.eqToHom₂ (C.comp₁_id f))) := by
  have hc := congrArg (fun t => C.vcomp (C.eqToHom₂ (C.comp₁_id g).symm) t) (C.hcomp_id_right α)
  rw [← C.vcomp_assoc, s2_eqToHom₂_symm_left, C.id_vcomp] at hc
  exact hc

theorem s2_hcomp_assoc_eq (C : Strict2Cat) {a b c d : C.Obj}
    {h₁ h₂ : C.Hom c d} {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂) :
    C.hcomp (C.hcomp γ β) α =
      C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂).symm)
        (C.vcomp (C.hcomp γ (C.hcomp β α)) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁))) := by
  have hc := congrArg (fun t => C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂).symm) t) (C.hcomp_assoc γ β α)
  rw [← C.vcomp_assoc, s2_eqToHom₂_symm_left, C.id_vcomp] at hc
  exact hc

theorem s2_hcomp_id_transport_left (C : Strict2Cat) {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} (hg : g₁ = g₂) {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.hcomp (C.id₂ g₁) α =
      C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x f₂) hg.symm))
        (C.vcomp (C.hcomp (C.id₂ g₂) α)
          (C.eqToHom₂ (congrArg (fun x => C.comp₁ x f₁) hg))) := by
  cases hg; simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]

theorem s2_hcomp_id_transport_right (C : Strict2Cat) {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} (α : C.Hom2 g₁ g₂) {f₁ f₂ : C.Hom a b} (hf : f₁ = f₂) :
    C.hcomp α (C.id₂ f₁) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ g₂) hf.symm))
        (C.vcomp (C.hcomp α (C.id₂ f₂))
          (C.eqToHom₂ (congrArg (C.comp₁ g₁) hf))) := by
  cases hf; simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]

/-- Identity 2-cell `id_F : F ⇒ F` in `diagramGray Δ`. -/
def id {Δ : DiagData} {a b : Δ.Obj} (F : Diag1Cell Δ a b) : Diag2Cell F F where
  app z := Strict2PsNat.id (F.app z)
  nat {z' z} k :=
    (PsNat2Cat (Δ.K a z) (Δ.K b z')).eqToHom₂
      ((congrArg (Strict2PsNat.vcomp (F.nat k)) (Strict2PsNat.whiskerL_id (Δ.D b k) (F.app z))).trans
        ((Strict2PsNat.vcomp_id (F.nat k)).trans
          ((Strict2PsNat.id_vcomp (F.nat k)).symm.trans
            (congrArg (fun t => Strict2PsNat.vcomp t (F.nat k)) (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)).symm))))
  natInv {z' z} k :=
    (PsNat2Cat (Δ.K a z) (Δ.K b z')).eqToHom₂
      ((congrArg (Strict2PsNat.vcomp (F.nat k)) (Strict2PsNat.whiskerL_id (Δ.D b k) (F.app z))).trans
        ((Strict2PsNat.vcomp_id (F.nat k)).trans
          ((Strict2PsNat.id_vcomp (F.nat k)).symm.trans
            (congrArg (fun t => Strict2PsNat.vcomp t (F.nat k)) (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)).symm)))).symm
  nat_inv_hom {z' z} k := Strict2Mod.ext fun x => by
    dsimp only [Strict2Mod.vcomp, Strict2Mod.id]
    rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, s2_eqToHom₂_symm_left]
  nat_hom_inv {z' z} k := Strict2Mod.ext fun x => by
    dsimp only [Strict2Mod.vcomp, Strict2Mod.id]
    rw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, s2_eqToHom₂_symm_right]

private theorem s2_five_inv (C : Strict2Cat) {a b : C.Obj}
    {f₀ f₁ f₂ f₃ f₄ f₅ : C.Hom a b}
    (u₅ : C.Hom2 f₄ f₅) (v₅ : C.Hom2 f₅ f₄) (h₅ : C.vcomp v₅ u₅ = C.id₂ f₄)
    (u₄ : C.Hom2 f₃ f₄) (v₄ : C.Hom2 f₄ f₃) (h₄ : C.vcomp v₄ u₄ = C.id₂ f₃)
    (u₃ : C.Hom2 f₂ f₃) (v₃ : C.Hom2 f₃ f₂) (h₃ : C.vcomp v₃ u₃ = C.id₂ f₂)
    (u₂ : C.Hom2 f₁ f₂) (v₂ : C.Hom2 f₂ f₁) (h₂ : C.vcomp v₂ u₂ = C.id₂ f₁)
    (u₁ : C.Hom2 f₀ f₁) (v₁ : C.Hom2 f₁ f₀) (h₁ : C.vcomp v₁ u₁ = C.id₂ f₀) :
    C.vcomp (C.vcomp v₁ (C.vcomp v₂ (C.vcomp v₃ (C.vcomp v₄ v₅))))
      (C.vcomp u₅ (C.vcomp u₄ (C.vcomp u₃ (C.vcomp u₂ u₁)))) = C.id₂ f₀ := by
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc v₅ u₅, h₅, C.id_vcomp,
      ← C.vcomp_assoc v₄ u₄, h₄, C.id_vcomp,
      ← C.vcomp_assoc v₃ u₃, h₃, C.id_vcomp,
      ← C.vcomp_assoc v₂ u₂, h₂, C.id_vcomp, h₁]

/-- Vertical composition `θ₂ • θ₁ : F ⇒ H` of 2-cells in `diagramGray Δ`. -/
def vcomp {Δ : DiagData} {a b : Δ.Obj} {F G H : Diag1Cell Δ a b}
    (θ₂ : Diag2Cell G H) (θ₁ : Diag2Cell F G) : Diag2Cell F H where
  app z := (θ₂.app z).vcomp (θ₁.app z)
  nat {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    let p1 : (H.nat k).vcomp (((θ₂.app z).vcomp (θ₁.app z)).whiskerL (Δ.D b k)) =
        ((H.nat k).vcomp ((θ₂.app z).whiskerL (Δ.D b k))).vcomp ((θ₁.app z).whiskerL (Δ.D b k)) :=
      (congrArg (Strict2PsNat.vcomp (H.nat k)) (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ₂.app z) (θ₁.app z))).trans
        (Strict2PsNat.vcomp_assoc (H.nat k) ((θ₂.app z).whiskerL (Δ.D b k)) ((θ₁.app z).whiskerL (Δ.D b k))).symm
    let p2 : (((θ₂.app z').whiskerR (Δ.D a k)).vcomp (G.nat k)).vcomp ((θ₁.app z).whiskerL (Δ.D b k)) =
        ((θ₂.app z').whiskerR (Δ.D a k)).vcomp ((G.nat k).vcomp ((θ₁.app z).whiskerL (Δ.D b k))) :=
      Strict2PsNat.vcomp_assoc ((θ₂.app z').whiskerR (Δ.D a k)) (G.nat k) ((θ₁.app z).whiskerL (Δ.D b k))
    let p3 : ((θ₂.app z').whiskerR (Δ.D a k)).vcomp (((θ₁.app z').whiskerR (Δ.D a k)).vcomp (F.nat k)) =
        ((((θ₂.app z').vcomp (θ₁.app z')).whiskerR (Δ.D a k))).vcomp (F.nat k) :=
      (Strict2PsNat.vcomp_assoc ((θ₂.app z').whiskerR (Δ.D a k)) ((θ₁.app z').whiskerR (Δ.D a k)) (F.nat k)).symm
    C.vcomp (C.eqToHom₂ p3)
      (C.vcomp (C.hcomp (C.id₂ ((θ₂.app z').whiskerR (Δ.D a k))) (θ₁.nat k))
        (C.vcomp (C.eqToHom₂ p2)
          (C.vcomp (C.hcomp (θ₂.nat k) (C.id₂ ((θ₁.app z).whiskerL (Δ.D b k))))
            (C.eqToHom₂ p1))))
  natInv {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    let p1 : (H.nat k).vcomp (((θ₂.app z).vcomp (θ₁.app z)).whiskerL (Δ.D b k)) =
        ((H.nat k).vcomp ((θ₂.app z).whiskerL (Δ.D b k))).vcomp ((θ₁.app z).whiskerL (Δ.D b k)) :=
      (congrArg (Strict2PsNat.vcomp (H.nat k)) (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ₂.app z) (θ₁.app z))).trans
        (Strict2PsNat.vcomp_assoc (H.nat k) ((θ₂.app z).whiskerL (Δ.D b k)) ((θ₁.app z).whiskerL (Δ.D b k))).symm
    let p2 : (((θ₂.app z').whiskerR (Δ.D a k)).vcomp (G.nat k)).vcomp ((θ₁.app z).whiskerL (Δ.D b k)) =
        ((θ₂.app z').whiskerR (Δ.D a k)).vcomp ((G.nat k).vcomp ((θ₁.app z).whiskerL (Δ.D b k))) :=
      Strict2PsNat.vcomp_assoc ((θ₂.app z').whiskerR (Δ.D a k)) (G.nat k) ((θ₁.app z).whiskerL (Δ.D b k))
    let p3 : ((θ₂.app z').whiskerR (Δ.D a k)).vcomp (((θ₁.app z').whiskerR (Δ.D a k)).vcomp (F.nat k)) =
        ((((θ₂.app z').vcomp (θ₁.app z')).whiskerR (Δ.D a k))).vcomp (F.nat k) :=
      (Strict2PsNat.vcomp_assoc ((θ₂.app z').whiskerR (Δ.D a k)) ((θ₁.app z').whiskerR (Δ.D a k)) (F.nat k)).symm
    C.vcomp (C.eqToHom₂ p1.symm)
      (C.vcomp (C.hcomp (θ₂.natInv k) (C.id₂ ((θ₁.app z).whiskerL (Δ.D b k))))
        (C.vcomp (C.eqToHom₂ p2.symm)
          (C.vcomp (C.hcomp (C.id₂ ((θ₂.app z').whiskerR (Δ.D a k))) (θ₁.natInv k))
            (C.eqToHom₂ p3.symm))))
  nat_inv_hom {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    s2_five_inv C
      _ _ (s2_eqToHom₂_symm_left C _)
      _ _ (by rw [C.interchange, C.id_vcomp]; exact (congrArg (C.hcomp _) (θ₁.nat_inv_hom k)).trans (C.hcomp_id _ _))
      _ _ (s2_eqToHom₂_symm_left C _)
      _ _ (by rw [C.interchange, C.id_vcomp]; exact (congrArg (fun t => C.hcomp t _) (θ₂.nat_inv_hom k)).trans (C.hcomp_id _ _))
      _ _ (s2_eqToHom₂_symm_left C _)
  nat_hom_inv {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    s2_five_inv C
      _ _ (s2_eqToHom₂_symm_right C _)
      _ _ (by rw [C.interchange, C.id_vcomp]; exact (congrArg (fun t => C.hcomp t _) (θ₂.nat_hom_inv k)).trans (C.hcomp_id _ _))
      _ _ (s2_eqToHom₂_symm_right C _)
      _ _ (by rw [C.interchange, C.id_vcomp]; exact (congrArg (C.hcomp _) (θ₁.nat_hom_inv k)).trans (C.hcomp_id _ _))
      _ _ (s2_eqToHom₂_symm_right C _)

private theorem s2_diag_id_vcomp (C : Strict2Cat) {x y₁ y₂ z : C.Obj}
    {g₁ : C.Hom z z} {f₁ : C.Hom y₂ z} {k₁ : C.Hom x y₂}
    {g₂ : C.Hom y₁ z} {k₂ : C.Hom x y₁} {l₂ : C.Hom y₁ y₁}
    {u v : C.Hom x z}
    (h_g1 : g₁ = C.id₁ z)
    (α : C.Hom2 (C.comp₁ g₂ k₂) (C.comp₁ f₁ k₁))
    (p1 : v = C.comp₁ (C.comp₁ g₂ l₂) k₂)
    (p_id : C.comp₁ g₂ l₂ = C.comp₁ g₁ g₂)
    (p2 : C.comp₁ (C.comp₁ g₁ g₂) k₂ = C.comp₁ g₁ (C.comp₁ g₂ k₂))
    (p3 : C.comp₁ g₁ (C.comp₁ f₁ k₁) = u)
    (pL : u = C.comp₁ f₁ k₁)
    (pR' : C.comp₁ g₂ k₂ = v) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ p3)
          (C.vcomp (C.hcomp (C.id₂ g₁) α)
            (C.vcomp (C.eqToHom₂ p2)
              (C.vcomp (C.hcomp (C.eqToHom₂ p_id) (C.id₂ k₂))
                (C.eqToHom₂ p1)))))
        (C.eqToHom₂ pR')) = α := by
  rw [s2_hcomp_eqToHom₂_id C,
      s2_hcomp_id_transport_left C h_g1 α,
      s2_id_hcomp_eq C α]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]

private theorem s2_diag_vcomp_id (C : Strict2Cat) {x y₁ y₂ z : C.Obj}
    {f₁ : C.Hom y₂ z} {f₂ : C.Hom x y₂} {k₁ : C.Hom x x}
    {g₂ : C.Hom y₁ z} {k₂ : C.Hom x y₁} {l₁ : C.Hom y₂ y₂}
    {u v : C.Hom x z}
    (h_k1 : k₁ = C.id₁ x)
    (α : C.Hom2 (C.comp₁ g₂ k₂) (C.comp₁ f₁ f₂))
    (p1 : v = C.comp₁ (C.comp₁ g₂ k₂) k₁)
    (p2 : C.comp₁ (C.comp₁ f₁ f₂) k₁ = C.comp₁ f₁ (C.comp₁ f₂ k₁))
    (p_id : C.comp₁ f₂ k₁ = C.comp₁ l₁ f₂)
    (p3 : C.comp₁ f₁ (C.comp₁ l₁ f₂) = u)
    (pL : u = C.comp₁ f₁ f₂)
    (pR' : C.comp₁ g₂ k₂ = v) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ p3)
          (C.vcomp (C.hcomp (C.id₂ f₁) (C.eqToHom₂ p_id))
            (C.vcomp (C.eqToHom₂ p2)
              (C.vcomp (C.hcomp α (C.id₂ k₁))
                (C.eqToHom₂ p1)))))
        (C.eqToHom₂ pR')) = α := by
  rw [s2_hcomp_id_eqToHom₂ C,
      s2_hcomp_id_transport_right C α h_k1,
      s2_hcomp_id_right_eq C α]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]

theorem id_vcomp {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b} (θ : Diag2Cell F G) :
    vcomp (id G) θ = θ := by
  refine extMod (fun z => Strict2PsNat.id_vcomp (θ.app z)) ?_
  intro z' z k
  exact s2_diag_id_vcomp (PsNat2Cat (Δ.K a z) (Δ.K b z'))
    (Strict2PsNat.whiskerR_id (G.app z') (Δ.D a k)) (θ.nat k) _ _ _ _ _ _

theorem vcomp_id {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b} (θ : Diag2Cell F G) :
    vcomp θ (id F) = θ := by
  refine extMod (fun z => Strict2PsNat.vcomp_id (θ.app z)) ?_
  intro z' z k
  exact s2_diag_vcomp_id (PsNat2Cat (Δ.K a z) (Δ.K b z'))
    (Strict2PsNat.whiskerL_id (Δ.D b k) (F.app z)) (θ.nat k) _ _ _ _ _ _

private theorem s2_diag_vcomp_assoc (C : Strict2Cat) {a b c d e f g h : C.Obj}
    {u₃ : C.Hom g h} {u₂ : C.Hom f g} {u₁ : C.Hom e f} {u₃₂ : C.Hom f h}
    {v₃ : C.Hom d h} {v₂ : C.Hom c g} {v₁ : C.Hom b f} {v₀ : C.Hom a e}
    {w₃ : C.Hom c d} {w₂ : C.Hom b c} {w₁ : C.Hom a b} {w₂₁ : C.Hom a c}
    {sL tL sR tR : C.Hom a h}
    {xL1 : C.Hom b h} {xL2 : C.Hom b h} {xR1 : C.Hom a g} {xR2 : C.Hom a g}
    (hu32 : u₃₂ = C.comp₁ u₃ u₂)
    (hw21 : w₂₁ = C.comp₁ w₂ w₁)
    (α₃ : C.Hom2 (C.comp₁ v₃ w₃) (C.comp₁ u₃ v₂))
    (α₂ : C.Hom2 (C.comp₁ v₂ w₂) (C.comp₁ u₂ v₁))
    (α₁ : C.Hom2 (C.comp₁ v₁ w₁) (C.comp₁ u₁ v₀))
    (pL : tL = tR) (pR : sR = sL)
    (a1 : sL = C.comp₁ xL1 w₁) (a2 : C.comp₁ xL2 w₁ = C.comp₁ u₃₂ (C.comp₁ v₁ w₁)) (a3 : C.comp₁ u₃₂ (C.comp₁ u₁ v₀) = tL)
    (b1 : xL1 = C.comp₁ (C.comp₁ v₃ w₃) w₂) (b2 : C.comp₁ (C.comp₁ u₃ v₂) w₂ = C.comp₁ u₃ (C.comp₁ v₂ w₂)) (b3 : C.comp₁ u₃ (C.comp₁ u₂ v₁) = xL2)
    (c1 : sR = C.comp₁ (C.comp₁ v₃ w₃) w₂₁) (c2 : C.comp₁ (C.comp₁ u₃ v₂) w₂₁ = C.comp₁ u₃ xR1) (c3 : C.comp₁ u₃ xR2 = tR)
    (d1 : xR1 = C.comp₁ (C.comp₁ v₂ w₂) w₁) (d2 : C.comp₁ (C.comp₁ u₂ v₁) w₁ = C.comp₁ u₂ (C.comp₁ v₁ w₁)) (d3 : C.comp₁ u₂ (C.comp₁ u₁ v₀) = xR2) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ a3)
          (C.vcomp (C.hcomp (C.id₂ u₃₂) α₁)
            (C.vcomp (C.eqToHom₂ a2)
              (C.vcomp (C.hcomp
                (C.vcomp (C.eqToHom₂ b3)
                  (C.vcomp (C.hcomp (C.id₂ u₃) α₂)
                    (C.vcomp (C.eqToHom₂ b2)
                      (C.vcomp (C.hcomp α₃ (C.id₂ w₂))
                        (C.eqToHom₂ b1)))))
                (C.id₂ w₁))
                (C.eqToHom₂ a1)))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ c3)
      (C.vcomp (C.hcomp (C.id₂ u₃)
        (C.vcomp (C.eqToHom₂ d3)
          (C.vcomp (C.hcomp (C.id₂ u₂) α₁)
            (C.vcomp (C.eqToHom₂ d2)
              (C.vcomp (C.hcomp α₂ (C.id₂ w₁))
                (C.eqToHom₂ d1))))))
        (C.vcomp (C.eqToHom₂ c2)
          (C.vcomp (C.hcomp α₃ (C.id₂ w₂₁))
            (C.eqToHom₂ c1)))) := by
  simp only [s2_hcomp_id_vcomp C, s2_hcomp_vcomp_id C, s2_hcomp_id_eqToHom₂ C, s2_hcomp_eqToHom₂_id C]
  rw [s2_hcomp_id_transport_right C α₃ hw21,
      s2_hcomp_id_transport_left C hu32 α₁,
      ← C.hcomp_id u₃ u₂,
      ← C.hcomp_id w₂ w₁,
      s2_hcomp_assoc_eq C (C.id₂ u₃) (C.id₂ u₂) α₁,
      s2_hcomp_assoc_eq C (C.id₂ u₃) α₂ (C.id₂ w₁),
      s2_hcomp_assoc_eq C α₃ (C.id₂ w₂) (C.id₂ w₁)]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]

theorem vcomp_assoc {Δ : DiagData} {a b : Δ.Obj} {F G H K : Diag1Cell Δ a b}
    (θ₃ : Diag2Cell H K) (θ₂ : Diag2Cell G H) (θ₁ : Diag2Cell F G) :
    vcomp (vcomp θ₃ θ₂) θ₁ = vcomp θ₃ (vcomp θ₂ θ₁) := by
  refine extMod (fun z => Strict2PsNat.vcomp_assoc (θ₃.app z) (θ₂.app z) (θ₁.app z)) ?_
  intro z' z k
  exact s2_diag_vcomp_assoc (PsNat2Cat (Δ.K a z) (Δ.K b z'))
    (Strict2PsNat.whiskerR_vcomp (θ₃.app z') (θ₂.app z') (Δ.D a k))
    (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ₂.app z) (θ₁.app z))
    (θ₃.nat k) (θ₂.nat k) (θ₁.nat k)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem s2_hcomp_id_inv_left (C : Strict2Cat) {a b c : C.Obj}
    (g : C.Hom b c) {f₁ f₂ : C.Hom a b} (β : C.Hom2 f₂ f₁) (α : C.Hom2 f₁ f₂)
    (h : C.vcomp β α = C.id₂ f₁) :
    C.vcomp (C.hcomp (C.id₂ g) β) (C.hcomp (C.id₂ g) α) = C.id₂ (C.comp₁ g f₁) := by
  rw [C.interchange, C.id_vcomp, h, C.hcomp_id]

theorem s2_hcomp_id_inv_right (C : Strict2Cat) {a b c : C.Obj}
    {g₁ g₂ : C.Hom b c} (β : C.Hom2 g₂ g₁) (α : C.Hom2 g₁ g₂) (f : C.Hom a b)
    (h : C.vcomp β α = C.id₂ g₁) :
    C.vcomp (C.hcomp β (C.id₂ f)) (C.hcomp α (C.id₂ f)) = C.id₂ (C.comp₁ g₁ f) := by
  rw [C.interchange, C.id_vcomp, h, C.hcomp_id]

theorem strict2Mod_inter_inv_hom {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    (β : Strict2PsNat G₁ G₂) (α : Strict2PsNat F₁ F₂) :
    (PsNat2Cat A C).vcomp (Strict2Mod.interInv β α) (Strict2Mod.inter β α) =
      (PsNat2Cat A C).id₂ ((β.whiskerR F₂).vcomp (α.whiskerL G₁)) :=
  Strict2Mod.ext fun x => β.nat_inv_hom (α.app x)

theorem strict2Mod_inter_hom_inv {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    (β : Strict2PsNat G₁ G₂) (α : Strict2PsNat F₁ F₂) :
    (PsNat2Cat A C).vcomp (Strict2Mod.inter β α) (Strict2Mod.interInv β α) =
      (PsNat2Cat A C).id₂ ((α.whiskerL G₂).vcomp (β.whiskerR F₁)) :=
  Strict2Mod.ext fun x => β.nat_hom_inv (α.app x)

private theorem strict2Mod_whiskerL_inv {A B C : Strict2Cat} (G : Strict2Functor B C)
    {F₁ F₂ : Strict2Functor A B} {α₁ α₂ : Strict2PsNat F₁ F₂}
    (m₂ : Strict2Mod α₂ α₁) (m₁ : Strict2Mod α₁ α₂)
    (h : m₂.vcomp m₁ = Strict2Mod.id α₁) :
    (PsNat2Cat A C).vcomp (m₂.whiskerL G) (m₁.whiskerL G) =
      (PsNat2Cat A C).id₂ (α₁.whiskerL G) :=
  Strict2Mod.ext fun x => by
    change C.vcomp (G.mapHom2 (m₂.app x)) (G.mapHom2 (m₁.app x)) = C.id₂ (G.mapHom (α₁.app x))
    rw [← G.map_vcomp]
    have hx := congrArg (fun m => m.app x) h
    dsimp only [Strict2Mod.vcomp, Strict2Mod.id] at hx
    rw [hx, G.map_id₂]

private theorem strict2Mod_whiskerR_inv {A B C : Strict2Cat} {G₁ G₂ : Strict2Functor B C}
    {β₁ β₂ : Strict2PsNat G₁ G₂} (n₂ : Strict2Mod β₂ β₁) (n₁ : Strict2Mod β₁ β₂)
    (F : Strict2Functor A B) (h : n₂.vcomp n₁ = Strict2Mod.id β₁) :
    (PsNat2Cat A C).vcomp (n₂.whiskerR F) (n₁.whiskerR F) =
      (PsNat2Cat A C).id₂ (β₁.whiskerR F) :=
  Strict2Mod.ext fun x => congrArg (fun m => m.app (F.mapObj x)) h

/-- Left whiskering `G ⋆_L θ : G ∘ F₁ ⇒ G ∘ F₂` of a 2-cell in `diagramGray Δ`. -/
def whiskerL {Δ : DiagData} {a b c : Δ.Obj} (G : Diag1Cell Δ b c)
    {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂) :
    Diag2Cell (G.comp F₁) (G.comp F₂) where
  app z := (θ.app z).whiskerL (G.app z)
  nat {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    let p1 : ((G.comp F₂).nat k).vcomp (((θ.app z).whiskerL (G.app z)).whiskerL (Δ.D c k)) =
        ((F₂.nat k).whiskerL (G.app z')).vcomp
          (((G.nat k).whiskerR (F₂.app z)).vcomp ((θ.app z).whiskerL ((Δ.D c k).comp (G.app z)))) :=
      (congrArg (Strict2PsNat.vcomp ((G.comp F₂).nat k)) (s2_whiskerL_comp_functor (Δ.D c k) (G.app z) (θ.app z)).symm).trans
        (Strict2PsNat.vcomp_assoc ((F₂.nat k).whiskerL (G.app z')) ((G.nat k).whiskerR (F₂.app z)) ((θ.app z).whiskerL ((Δ.D c k).comp (G.app z))))
    let p2 : ((F₂.nat k).whiskerL (G.app z')).vcomp
          (((θ.app z).whiskerL ((G.app z').comp (Δ.D b k))).vcomp ((G.nat k).whiskerR (F₁.app z))) =
        (((F₂.nat k).vcomp ((θ.app z).whiskerL (Δ.D b k))).whiskerL (G.app z')).vcomp ((G.nat k).whiskerR (F₁.app z)) :=
      (Strict2PsNat.vcomp_assoc ((F₂.nat k).whiskerL (G.app z')) ((θ.app z).whiskerL ((G.app z').comp (Δ.D b k))) ((G.nat k).whiskerR (F₁.app z))).symm.trans
        (congrArg (fun t => Strict2PsNat.vcomp t ((G.nat k).whiskerR (F₁.app z)))
          ((congrArg (Strict2PsNat.vcomp ((F₂.nat k).whiskerL (G.app z'))) (s2_whiskerL_comp_functor (G.app z') (Δ.D b k) (θ.app z))).trans
            (Strict2PsNat.whiskerL_vcomp (G.app z') (F₂.nat k) ((θ.app z).whiskerL (Δ.D b k))).symm))
    let p3 : ((((θ.app z').whiskerR (Δ.D a k)).vcomp (F₁.nat k)).whiskerL (G.app z')).vcomp ((G.nat k).whiskerR (F₁.app z)) =
        (((θ.app z').whiskerL (G.app z')).whiskerR (Δ.D a k)).vcomp ((G.comp F₁).nat k) :=
      (congrArg (fun t => Strict2PsNat.vcomp t ((G.nat k).whiskerR (F₁.app z)))
          (Strict2PsNat.whiskerL_vcomp (G.app z') ((θ.app z').whiskerR (Δ.D a k)) (F₁.nat k))).trans
        (Strict2PsNat.vcomp_assoc (((θ.app z').whiskerL (G.app z')).whiskerR (Δ.D a k)) ((F₁.nat k).whiskerL (G.app z')) ((G.nat k).whiskerR (F₁.app z)))
    C.vcomp (C.eqToHom₂ p3)
      (C.vcomp (C.hcomp ((θ.nat k).whiskerL (G.app z')) (C.id₂ ((G.nat k).whiskerR (F₁.app z))))
        (C.vcomp (C.eqToHom₂ p2)
          (C.vcomp (C.hcomp (C.id₂ ((F₂.nat k).whiskerL (G.app z'))) (Strict2Mod.inter (G.nat k) (θ.app z)))
            (C.eqToHom₂ p1))))
  natInv {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    let p1 : ((G.comp F₂).nat k).vcomp (((θ.app z).whiskerL (G.app z)).whiskerL (Δ.D c k)) =
        ((F₂.nat k).whiskerL (G.app z')).vcomp
          (((G.nat k).whiskerR (F₂.app z)).vcomp ((θ.app z).whiskerL ((Δ.D c k).comp (G.app z)))) :=
      (congrArg (Strict2PsNat.vcomp ((G.comp F₂).nat k)) (s2_whiskerL_comp_functor (Δ.D c k) (G.app z) (θ.app z)).symm).trans
        (Strict2PsNat.vcomp_assoc ((F₂.nat k).whiskerL (G.app z')) ((G.nat k).whiskerR (F₂.app z)) ((θ.app z).whiskerL ((Δ.D c k).comp (G.app z))))
    let p2 : ((F₂.nat k).whiskerL (G.app z')).vcomp
          (((θ.app z).whiskerL ((G.app z').comp (Δ.D b k))).vcomp ((G.nat k).whiskerR (F₁.app z))) =
        (((F₂.nat k).vcomp ((θ.app z).whiskerL (Δ.D b k))).whiskerL (G.app z')).vcomp ((G.nat k).whiskerR (F₁.app z)) :=
      (Strict2PsNat.vcomp_assoc ((F₂.nat k).whiskerL (G.app z')) ((θ.app z).whiskerL ((G.app z').comp (Δ.D b k))) ((G.nat k).whiskerR (F₁.app z))).symm.trans
        (congrArg (fun t => Strict2PsNat.vcomp t ((G.nat k).whiskerR (F₁.app z)))
          ((congrArg (Strict2PsNat.vcomp ((F₂.nat k).whiskerL (G.app z'))) (s2_whiskerL_comp_functor (G.app z') (Δ.D b k) (θ.app z))).trans
            (Strict2PsNat.whiskerL_vcomp (G.app z') (F₂.nat k) ((θ.app z).whiskerL (Δ.D b k))).symm))
    let p3 : ((((θ.app z').whiskerR (Δ.D a k)).vcomp (F₁.nat k)).whiskerL (G.app z')).vcomp ((G.nat k).whiskerR (F₁.app z)) =
        (((θ.app z').whiskerL (G.app z')).whiskerR (Δ.D a k)).vcomp ((G.comp F₁).nat k) :=
      (congrArg (fun t => Strict2PsNat.vcomp t ((G.nat k).whiskerR (F₁.app z)))
          (Strict2PsNat.whiskerL_vcomp (G.app z') ((θ.app z').whiskerR (Δ.D a k)) (F₁.nat k))).trans
        (Strict2PsNat.vcomp_assoc (((θ.app z').whiskerL (G.app z')).whiskerR (Δ.D a k)) ((F₁.nat k).whiskerL (G.app z')) ((G.nat k).whiskerR (F₁.app z)))
    C.vcomp (C.eqToHom₂ p1.symm)
      (C.vcomp (C.hcomp (C.id₂ ((F₂.nat k).whiskerL (G.app z'))) (Strict2Mod.interInv (G.nat k) (θ.app z)))
        (C.vcomp (C.eqToHom₂ p2.symm)
          (C.vcomp (C.hcomp ((θ.natInv k).whiskerL (G.app z')) (C.id₂ ((G.nat k).whiskerR (F₁.app z))))
            (C.eqToHom₂ p3.symm))))
  nat_inv_hom {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    s2_five_inv C
      _ _ (s2_eqToHom₂_symm_left C _)
      _ _ (s2_hcomp_id_inv_right C _ _ _ (strict2Mod_whiskerL_inv (G.app z') (θ.natInv k) (θ.nat k) (θ.nat_inv_hom k)))
      _ _ (s2_eqToHom₂_symm_left C _)
      _ _ (s2_hcomp_id_inv_left C _ _ _ (strict2Mod_inter_inv_hom (G.nat k) (θ.app z)))
      _ _ (s2_eqToHom₂_symm_left C _)
  nat_hom_inv {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    s2_five_inv C
      _ _ (s2_eqToHom₂_symm_right C _)
      _ _ (s2_hcomp_id_inv_left C _ _ _ (strict2Mod_inter_hom_inv (G.nat k) (θ.app z)))
      _ _ (s2_eqToHom₂_symm_right C _)
      _ _ (s2_hcomp_id_inv_right C _ _ _ (strict2Mod_whiskerL_inv (G.app z') (θ.nat k) (θ.natInv k) (θ.nat_hom_inv k)))
      _ _ (s2_eqToHom₂_symm_right C _)

/-- Right whiskering `η ⋆_R F : G₁ ∘ F ⇒ G₂ ∘ F` of a 2-cell in `diagramGray Δ`. -/
def whiskerR {Δ : DiagData} {a b c : Δ.Obj} {G₁ G₂ : Diag1Cell Δ b c}
    (η : Diag2Cell G₁ G₂) (F : Diag1Cell Δ a b) :
    Diag2Cell (G₁.comp F) (G₂.comp F) where
  app z := (η.app z).whiskerR (F.app z)
  nat {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    let p1 : ((G₂.comp F).nat k).vcomp (((η.app z).whiskerR (F.app z)).whiskerL (Δ.D c k)) =
        ((F.nat k).whiskerL (G₂.app z')).vcomp
          (((G₂.nat k).vcomp ((η.app z).whiskerL (Δ.D c k))).whiskerR (F.app z)) :=
      Strict2PsNat.vcomp_assoc ((F.nat k).whiskerL (G₂.app z')) ((G₂.nat k).whiskerR (F.app z)) (((η.app z).whiskerL (Δ.D c k)).whiskerR (F.app z))
    let p2 : ((F.nat k).whiskerL (G₂.app z')).vcomp
          ((((η.app z').whiskerR (Δ.D b k)).vcomp (G₁.nat k)).whiskerR (F.app z)) =
        (((F.nat k).whiskerL (G₂.app z')).vcomp ((η.app z').whiskerR ((Δ.D b k).comp (F.app z)))).vcomp ((G₁.nat k).whiskerR (F.app z)) :=
      (Strict2PsNat.vcomp_assoc ((F.nat k).whiskerL (G₂.app z')) ((η.app z').whiskerR ((Δ.D b k).comp (F.app z))) ((G₁.nat k).whiskerR (F.app z))).symm
    let p3 : (((η.app z').whiskerR ((F.app z').comp (Δ.D a k))).vcomp ((F.nat k).whiskerL (G₁.app z'))).vcomp ((G₁.nat k).whiskerR (F.app z)) =
        (((η.app z').whiskerR (F.app z')).whiskerR (Δ.D a k)).vcomp ((G₁.comp F).nat k) :=
      Strict2PsNat.vcomp_assoc (((η.app z').whiskerR (F.app z')).whiskerR (Δ.D a k)) ((F.nat k).whiskerL (G₁.app z')) ((G₁.nat k).whiskerR (F.app z))
    C.vcomp (C.eqToHom₂ p3)
      (C.vcomp (C.hcomp (Strict2Mod.interInv (η.app z') (F.nat k)) (C.id₂ ((G₁.nat k).whiskerR (F.app z))))
        (C.vcomp (C.eqToHom₂ p2)
          (C.vcomp (C.hcomp (C.id₂ ((F.nat k).whiskerL (G₂.app z'))) ((η.nat k).whiskerR (F.app z)))
            (C.eqToHom₂ p1))))
  natInv {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    let p1 : ((G₂.comp F).nat k).vcomp (((η.app z).whiskerR (F.app z)).whiskerL (Δ.D c k)) =
        ((F.nat k).whiskerL (G₂.app z')).vcomp
          (((G₂.nat k).vcomp ((η.app z).whiskerL (Δ.D c k))).whiskerR (F.app z)) :=
      Strict2PsNat.vcomp_assoc ((F.nat k).whiskerL (G₂.app z')) ((G₂.nat k).whiskerR (F.app z)) (((η.app z).whiskerL (Δ.D c k)).whiskerR (F.app z))
    let p2 : ((F.nat k).whiskerL (G₂.app z')).vcomp
          ((((η.app z').whiskerR (Δ.D b k)).vcomp (G₁.nat k)).whiskerR (F.app z)) =
        (((F.nat k).whiskerL (G₂.app z')).vcomp ((η.app z').whiskerR ((Δ.D b k).comp (F.app z)))).vcomp ((G₁.nat k).whiskerR (F.app z)) :=
      (Strict2PsNat.vcomp_assoc ((F.nat k).whiskerL (G₂.app z')) ((η.app z').whiskerR ((Δ.D b k).comp (F.app z))) ((G₁.nat k).whiskerR (F.app z))).symm
    let p3 : (((η.app z').whiskerR ((F.app z').comp (Δ.D a k))).vcomp ((F.nat k).whiskerL (G₁.app z'))).vcomp ((G₁.nat k).whiskerR (F.app z)) =
        (((η.app z').whiskerR (F.app z')).whiskerR (Δ.D a k)).vcomp ((G₁.comp F).nat k) :=
      Strict2PsNat.vcomp_assoc (((η.app z').whiskerR (F.app z')).whiskerR (Δ.D a k)) ((F.nat k).whiskerL (G₁.app z')) ((G₁.nat k).whiskerR (F.app z))
    C.vcomp (C.eqToHom₂ p1.symm)
      (C.vcomp (C.hcomp (C.id₂ ((F.nat k).whiskerL (G₂.app z'))) ((η.natInv k).whiskerR (F.app z)))
        (C.vcomp (C.eqToHom₂ p2.symm)
          (C.vcomp (C.hcomp (Strict2Mod.inter (η.app z') (F.nat k)) (C.id₂ ((G₁.nat k).whiskerR (F.app z))))
            (C.eqToHom₂ p3.symm))))
  nat_inv_hom {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    s2_five_inv C
      _ _ (s2_eqToHom₂_symm_left C _)
      _ _ (s2_hcomp_id_inv_right C _ _ _ (strict2Mod_inter_hom_inv (η.app z') (F.nat k)))
      _ _ (s2_eqToHom₂_symm_left C _)
      _ _ (s2_hcomp_id_inv_left C _ _ _ (strict2Mod_whiskerR_inv (η.natInv k) (η.nat k) (F.app z) (η.nat_inv_hom k)))
      _ _ (s2_eqToHom₂_symm_left C _)
  nat_hom_inv {z' z} k :=
    let C := PsNat2Cat (Δ.K a z) (Δ.K c z')
    s2_five_inv C
      _ _ (s2_eqToHom₂_symm_right C _)
      _ _ (s2_hcomp_id_inv_left C _ _ _ (strict2Mod_whiskerR_inv (η.nat k) (η.natInv k) (F.app z) (η.nat_hom_inv k)))
      _ _ (s2_eqToHom₂_symm_right C _)
      _ _ (s2_hcomp_id_inv_right C _ _ _ (strict2Mod_inter_inv_hom (η.app z') (F.nat k)))
      _ _ (s2_eqToHom₂_symm_right C _)

/-- Equality-induced 2-cell in `diagramGray Δ`. -/
@[reducible] def eqToHom₁ {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b} (h : F = G) :
    Diag2Cell F G := by
  cases h; exact id F

private theorem eqToHom₁_app_defeq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} (h : F = G) (z : Δ.I)
    (hdef : F.app z = G.app z) :
    (eqToHom₁ h).app z = (PsNat2Cat (Δ.K a z) (Δ.K b z)).eqToHom₁ hdef := by
  cases h; rfl

private theorem eqToHom₁_nat_app {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} (h : F = G) {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ p : (Δ.K b z').comp₁ ((G.nat k).app x) ((Δ.D b k).mapHom (((eqToHom₁ h).app z).app x)) =
          (Δ.K b z').comp₁ (((eqToHom₁ h).app z').app ((Δ.D a k).mapObj x)) ((F.nat k).app x),
      ((eqToHom₁ h).nat k).app x = (Δ.K b z').eqToHom₂ p := by
  cases h
  exact ⟨_, PsNat2Cat_eqToHom₂_app _ x⟩

private theorem s2_psnat_natHom_id {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) (x : A.Obj) :
    α.natHom (A.id₁ x) = B.eqToHom₂
      ((congrArg (B.comp₁ (α.app x)) (F.map_id₁ x)).trans
        ((B.comp₁_id (α.app x)).trans
          ((B.id_comp₁ (α.app x)).symm.trans
            (congrArg (fun t => B.comp₁ t (α.app x)) (G.map_id₁ x).symm)))) := by
  have h1 := α.nat_id x
  have hA := congrArg (B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x)) (G.map_id₁ x)).trans (B.id_comp₁ (α.app x))).symm)) h1
  rw [← B.vcomp_assoc, s2_eqToHom₂_symm_left, B.id_vcomp, B.vcomp_id] at hA
  have hB := congrArg (fun t => B.vcomp t (B.eqToHom₂ ((congrArg (B.comp₁ (α.app x)) (F.map_id₁ x)).trans (B.comp₁_id (α.app x))))) hA
  rw [B.vcomp_assoc, s2_eqToHom₂_symm_left, B.vcomp_id, s2_eqToHom₂_vcomp_left] at hB
  exact hB

private theorem s2_psnat_natInv_id {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) (x : A.Obj) :
    α.natInv (A.id₁ x) = B.eqToHom₂
      ((congrArg (B.comp₁ (α.app x)) (F.map_id₁ x)).trans
        ((B.comp₁_id (α.app x)).trans
          ((B.id_comp₁ (α.app x)).symm.trans
            (congrArg (fun t => B.comp₁ t (α.app x)) (G.map_id₁ x).symm)))).symm := by
  have h2 := α.nat_inv_hom (A.id₁ x)
  rw [s2_psnat_natHom_id α x] at h2
  have h3 := congrArg (fun t => B.vcomp t (B.eqToHom₂
      ((congrArg (B.comp₁ (α.app x)) (F.map_id₁ x)).trans
        ((B.comp₁_id (α.app x)).trans
          ((B.id_comp₁ (α.app x)).symm.trans
            (congrArg (fun t => B.comp₁ t (α.app x)) (G.map_id₁ x).symm)))).symm)) h2
  rw [B.vcomp_assoc, s2_eqToHom₂_symm_right, B.vcomp_id, B.id_vcomp] at h3
  exact h3

private theorem s2_psnat_natHom_comp {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    α.natHom (A.comp₁ g f) =
      B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app x)) (G.map_comp₁ g f)).trans
          (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app x))).symm)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natHom f))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f)))
            (B.vcomp (B.hcomp (α.natHom g) (B.id₂ (F.mapHom f)))
              (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
                (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)).symm)))) := by
  have h1 := α.nat_comp g f
  have hA := congrArg (B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app x)) (G.map_comp₁ g f)).trans
      (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app x))).symm)) h1
  rw [← B.vcomp_assoc, s2_eqToHom₂_symm_left, B.id_vcomp] at hA
  have hB := congrArg (fun t => B.vcomp t (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
      (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)).symm)) hA
  rw [B.vcomp_assoc, s2_eqToHom₂_symm_right, B.vcomp_id] at hB
  simp only [B.vcomp_assoc] at hB
  exact hB

private theorem s2_psnat_natInv_comp {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    α.natInv (A.comp₁ g f) =
      B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
          (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)))
        (B.vcomp (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f)).symm)
            (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f))
              (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app x)) (G.map_comp₁ g f)).trans
                (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app x))))))) := by
  have hL := congrArg (B.vcomp (α.natInv (A.comp₁ g f))) (s2_psnat_natHom_comp α g f)
  rw [α.nat_inv_hom] at hL
  let rhs := B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
        (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)))
      (B.vcomp (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f)).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f))
            (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app x)) (G.map_comp₁ g f)).trans
              (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app x)))))))
  have hR := congrArg (fun t => B.vcomp t rhs) hL
  rw [B.id_vcomp] at hR
  change α.natInv (A.comp₁ g f) = rhs
  rw [hR]
  dsimp only [rhs]
  simp only [B.vcomp_assoc]
  have hcancel :
      B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app x)) (G.map_comp₁ g f)).trans
          (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app x))).symm)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natHom f))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f)))
            (B.vcomp (B.hcomp (α.natHom g) (B.id₂ (F.mapHom f)))
              (B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
                  (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)).symm)
                (B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
                    (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)))
                  (B.vcomp (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f)))
                    (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f)).symm)
                      (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f))
                        (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app x)) (G.map_comp₁ g f)).trans
                          (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app x)))))))))))) =
      B.id₂ (B.comp₁ (G.mapHom (A.comp₁ g f)) (α.app x)) := by
    rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), s2_eqToHom₂_symm_left, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (α.natHom g) (B.id₂ (F.mapHom f))),
        B.interchange, B.id_vcomp, α.nat_hom_inv, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), s2_eqToHom₂_symm_right, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom g)) (α.natHom f)),
        B.interchange, B.id_vcomp, α.nat_hom_inv, B.hcomp_id, B.id_vcomp,
        s2_eqToHom₂_symm_left]
  rw [hcancel, B.vcomp_id]

theorem s2_hcomp_swap (B : Strict2Cat) {a b c : B.Obj}
    {g₁ g₂ : B.Hom b c} {f₁ f₂ : B.Hom a b} (β : B.Hom2 g₁ g₂) (α : B.Hom2 f₁ f₂) :
    B.vcomp (B.hcomp β (B.id₂ f₂)) (B.hcomp (B.id₂ g₁) α) =
    B.vcomp (B.hcomp (B.id₂ g₂) α) (B.hcomp β (B.id₂ f₁)) := by
  rw [B.interchange, B.interchange, B.vcomp_id, B.id_vcomp, B.id_vcomp, B.vcomp_id]

private theorem diag_id_nat_app {Δ : DiagData} {a b : Δ.Obj} (F : Diag1Cell Δ a b)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ p : (Δ.K b z').comp₁ ((F.nat k).app x) ((Δ.D b k).mapHom ((Δ.K b z).id₁ ((F.app z).mapObj x))) =
          (Δ.K b z').comp₁ ((Δ.K b z').id₁ ((F.app z').mapObj ((Δ.D a k).mapObj x))) ((F.nat k).app x),
      ((id F).nat k).app x = (Δ.K b z').eqToHom₂ p :=
  ⟨_, PsNat2Cat_eqToHom₂_app _ x⟩

private theorem psnat2cat_five_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {α₀ α₁ α₂ α₃ α₄ α₅ : Strict2PsNat F G}
    (p₅ : α₄ = α₅) (m₄ : Strict2Mod α₃ α₄) (p₃ : α₂ = α₃) (m₂ : Strict2Mod α₁ α₂) (p₁ : α₀ = α₁)
    (x : A.Obj) :
    let C := PsNat2Cat A B
    (C.vcomp (C.eqToHom₂ p₅) (C.vcomp m₄ (C.vcomp (C.eqToHom₂ p₃) (C.vcomp m₂ (C.eqToHom₂ p₁))))).app x =
    B.vcomp (B.eqToHom₂ (congrArg (fun t => t.app x) p₅))
      (B.vcomp (m₄.app x)
        (B.vcomp (B.eqToHom₂ (congrArg (fun t => t.app x) p₃))
          (B.vcomp (m₂.app x)
            (B.eqToHom₂ (congrArg (fun t => t.app x) p₁))))) := by
  cases p₅; cases p₃; cases p₁; rfl

private theorem diag_vcomp_nat_app {Δ : DiagData} {a b : Δ.Obj} {F G H : Diag1Cell Δ a b}
    (θ₂ : Diag2Cell G H) (θ₁ : Diag2Cell F G)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ (p1 : (Δ.K b z').comp₁ ((H.nat k).app x) ((Δ.D b k).mapHom ((Δ.K b z).comp₁ ((θ₂.app z).app x) ((θ₁.app z).app x))) =
            (Δ.K b z').comp₁ ((Δ.K b z').comp₁ ((H.nat k).app x) ((Δ.D b k).mapHom ((θ₂.app z).app x))) ((Δ.D b k).mapHom ((θ₁.app z).app x)))
      (p2 : (Δ.K b z').comp₁ ((Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((G.nat k).app x)) ((Δ.D b k).mapHom ((θ₁.app z).app x)) =
            (Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((Δ.K b z').comp₁ ((G.nat k).app x) ((Δ.D b k).mapHom ((θ₁.app z).app x))))
      (p3 : (Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((Δ.K b z').comp₁ ((θ₁.app z').app ((Δ.D a k).mapObj x)) ((F.nat k).app x)) =
            (Δ.K b z').comp₁ ((Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((θ₁.app z').app ((Δ.D a k).mapObj x))) ((F.nat k).app x)),
      ((vcomp θ₂ θ₁).nat k).app x =
        (Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ p3)
          ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((θ₂.app z').app ((Δ.D a k).mapObj x))) ((θ₁.nat k).app x))
            ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ p2)
              ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((θ₂.nat k).app x) ((Δ.K b z').id₂ ((Δ.D b k).mapHom ((θ₁.app z).app x))))
                ((Δ.K b z').eqToHom₂ p1)))) :=
  ⟨_, _, _, psnat2cat_five_app _ _ _ _ _ x⟩

private theorem diag_whiskerL_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ (p1 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x)) ((G.nat k).app ((F₂.app z).mapObj x)))
              ((Δ.D c k).mapHom ((G.app z).mapHom ((θ.app z).app x))) =
            (Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x))
              ((Δ.K c z').comp₁ ((G.nat k).app ((F₂.app z).mapObj x)) ((Δ.D c k).mapHom ((G.app z).mapHom ((θ.app z).app x)))))
      (p2 : (Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x))
              ((Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.D b k).mapHom ((θ.app z).app x))) ((G.nat k).app ((F₁.app z).mapObj x))) =
            (Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.K b z').comp₁ ((F₂.nat k).app x) ((Δ.D b k).mapHom ((θ.app z).app x))))
              ((G.nat k).app ((F₁.app z).mapObj x)))
      (p3 : (Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.K b z').comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((F₁.nat k).app x)))
              ((G.nat k).app ((F₁.app z).mapObj x)) =
            (Δ.K c z').comp₁ ((G.app z').mapHom ((θ.app z').app ((Δ.D a k).mapObj x)))
              ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₁.nat k).app x)) ((G.nat k).app ((F₁.app z).mapObj x)))),
      ((whiskerL G θ).nat k).app x =
        (Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p3)
          ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((G.app z').mapHom2 ((θ.nat k).app x)) ((Δ.K c z').id₂ ((G.nat k).app ((F₁.app z).mapObj x))))
            ((Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p2)
              ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((G.app z').mapHom ((F₂.nat k).app x))) ((G.nat k).natHom ((θ.app z).app x)))
                ((Δ.K c z').eqToHom₂ p1)))) :=
  ⟨_, _, _, psnat2cat_five_app _ _ _ _ _ x⟩

private theorem diag_whiskerR_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} (η : Diag2Cell G₁ G₂) (F : Diag1Cell Δ a b)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ (p1 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x)) ((G₂.nat k).app ((F.app z).mapObj x)))
              ((Δ.D c k).mapHom ((η.app z).app ((F.app z).mapObj x))) =
            (Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x))
              ((Δ.K c z').comp₁ ((G₂.nat k).app ((F.app z).mapObj x)) ((Δ.D c k).mapHom ((η.app z).app ((F.app z).mapObj x)))))
      (p2 : (Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x))
              ((Δ.K c z').comp₁ ((η.app z').app ((Δ.D b k).mapObj ((F.app z).mapObj x))) ((G₁.nat k).app ((F.app z).mapObj x))) =
            (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x)) ((η.app z').app ((Δ.D b k).mapObj ((F.app z).mapObj x))))
              ((G₁.nat k).app ((F.app z).mapObj x)))
      (p3 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((η.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x))) ((G₁.app z').mapHom ((F.nat k).app x)))
              ((G₁.nat k).app ((F.app z).mapObj x)) =
            (Δ.K c z').comp₁ ((η.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x)))
              ((Δ.K c z').comp₁ ((G₁.app z').mapHom ((F.nat k).app x)) ((G₁.nat k).app ((F.app z).mapObj x)))),
      ((whiskerR η F).nat k).app x =
        (Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p3)
          ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((η.app z').natInv ((F.nat k).app x)) ((Δ.K c z').id₂ ((G₁.nat k).app ((F.app z).mapObj x))))
            ((Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p2)
              ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((G₂.app z').mapHom ((F.nat k).app x))) ((η.nat k).app ((F.app z).mapObj x)))
                ((Δ.K c z').eqToHom₂ p1)))) :=
  ⟨_, _, _, psnat2cat_five_app _ _ _ _ _ x⟩

private theorem s2_diag_whisker_id (C : Strict2Cat) {x y₁ y₂ z : C.Obj}
    {u₁ u₂ v₁ v₂ : C.Hom x z}
    {g₁ g₂ : C.Hom y₁ z} {f : C.Hom x y₁}
    {h : C.Hom y₂ z} {k₁ k₂ : C.Hom x y₂}
    (pL : u₂ = v₂) (pR : v₁ = u₁)
    (p1 : u₁ = C.comp₁ h k₁) (pk : k₁ = k₂)
    (p2 : C.comp₁ h k₂ = C.comp₁ g₁ f) (pg : g₁ = g₂)
    (p3 : C.comp₁ g₂ f = u₂) (pr : v₁ = v₂) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ p3)
          (C.vcomp (C.hcomp (C.eqToHom₂ pg) (C.id₂ f))
            (C.vcomp (C.eqToHom₂ p2)
              (C.vcomp (C.hcomp (C.id₂ h) (C.eqToHom₂ pk))
                (C.eqToHom₂ p1)))))
        (C.eqToHom₂ pR)) = C.eqToHom₂ pr := by
  rw [s2_hcomp_eqToHom₂_id C, s2_hcomp_id_eqToHom₂ C]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  exact s2_eqToHom₂_vcomp_left C _ _

theorem whiskerL_id {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    whiskerL G (id F) = id (G.comp F) := by
  refine ext (fun z => Strict2PsNat.whiskerL_id (G.app z) (F.app z)) ?_
  intro z' z k x
  obtain ⟨p1, p2, p3, hW⟩ := diag_whiskerL_nat_app G (id F) k x
  obtain ⟨pid, hId⟩ := diag_id_nat_app F k x
  obtain ⟨pid', hId'⟩ := diag_id_nat_app (G.comp F) k x
  rw [hW, hId, hId']
  erw [(G.app z').map_eqToHom₂, s2_psnat_natHom_id (G.nat k)]
  exact s2_diag_whisker_id (Δ.K c z') _ _ _ _ _ _ _ _

theorem whiskerR_id {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    whiskerR (id G) F = id (G.comp F) := by
  refine ext (fun z => Strict2PsNat.whiskerR_id (G.app z) (F.app z)) ?_
  intro z' z k x
  obtain ⟨p1, p2, p3, hW⟩ := diag_whiskerR_nat_app (id G) F k x
  obtain ⟨pid, hId⟩ := diag_id_nat_app G k ((F.app z).mapObj x)
  obtain ⟨pid', hId'⟩ := diag_id_nat_app (G.comp F) k x
  rw [hW, hId, hId']
  exact s2_diag_whisker_id (Δ.K c z') _ _ _ _ _ _ _ _

private theorem s2_diag_id_whiskerL (C : Strict2Cat)
    {a b c d e : C.Obj}
    {uL vL uR vR s0 t0 w₁ w₂ : C.Hom a e}
    {f₂ : C.Hom b e} {g₂ : C.Hom a b}
    {h1 : C.Hom e e} {h2 : C.Hom a a} {h3 : C.Hom a a}
    {k : C.Hom c e} {m₁ m₂ : C.Hom a c}
    {n₁ n₂ : C.Hom d e} {p₁ : C.Hom a d} {p₂ : C.Hom a b}
    (α : C.Hom2 s0 t0)
    (hh1 : h1 = C.id₁ e) (hh2 : h2 = C.id₁ a) (hh3 : h3 = C.id₁ a)
    (pL : vL = vR) (pR : uR = uL)
    (a1 : uL = C.comp₁ n₁ p₁) (pe2 : n₁ = n₂)
    (a2 : C.comp₁ n₂ p₁ = C.comp₁ h1 w₁)
    (b1 : w₁ = C.comp₁ k m₁) (pm : m₁ = m₂)
    (b2 : C.comp₁ k m₂ = C.comp₁ s0 h3)
    (b3 : C.comp₁ t0 h3 = w₂)
    (a3 : C.comp₁ h1 w₂ = vL)
    (c1 : uR = C.comp₁ s0 h2)
    (c2 : C.comp₁ t0 h2 = C.comp₁ f₂ (C.comp₁ g₂ h2))
    (pe1 : C.comp₁ g₂ h2 = p₂)
    (c3 : C.comp₁ f₂ p₂ = vR) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ a3)
          (C.vcomp (C.hcomp (C.id₂ h1)
            (C.vcomp (C.eqToHom₂ b3)
              (C.vcomp (C.hcomp α (C.id₂ h3))
                (C.vcomp (C.eqToHom₂ b2)
                  (C.vcomp (C.hcomp (C.id₂ k) (C.eqToHom₂ pm))
                    (C.eqToHom₂ b1))))))
            (C.vcomp (C.eqToHom₂ a2)
              (C.vcomp (C.hcomp (C.eqToHom₂ pe2) (C.id₂ p₁))
                (C.eqToHom₂ a1)))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ c3)
      (C.vcomp (C.hcomp (C.id₂ f₂) (C.eqToHom₂ pe1))
        (C.vcomp (C.eqToHom₂ c2)
          (C.vcomp (C.hcomp α (C.id₂ h2))
            (C.eqToHom₂ c1)))) := by
  rw [s2_hcomp_id_transport_left C hh1, s2_hcomp_id_transport_right C α hh3,
      s2_hcomp_id_transport_right C α hh2]
  simp only [s2_hcomp_eqToHom₂_id C, s2_hcomp_id_eqToHom₂ C, s2_hcomp_id_vcomp C,
    s2_id_hcomp_eq C, s2_hcomp_id_right_eq C, C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]

private theorem s2_diag_whiskerR_id1 (C : Strict2Cat)
    {a b c d e : C.Obj}
    {uL vL uR vR s0 t0 w₁ w₂ : C.Hom a e}
    {f₂ : C.Hom b e} {g₂ : C.Hom a b}
    {h1 : C.Hom e e} {h2 : C.Hom a a} {h3 : C.Hom e e}
    {n₁ n₂ : C.Hom d e} {p₁ : C.Hom a d} {p₂ : C.Hom a b}
    {k₁ k₂ : C.Hom c e} {m : C.Hom a c}
    (α : C.Hom2 s0 t0)
    (hh1 : h1 = C.id₁ e) (hh2 : h2 = C.id₁ a) (hh3 : h3 = C.id₁ e)
    (pL : vL = vR) (pR : uR = uL)
    (a1 : uL = C.comp₁ n₁ p₁) (pe2 : n₁ = n₂)
    (a2 : C.comp₁ n₂ p₁ = C.comp₁ h1 w₁)
    (b1 : w₁ = C.comp₁ h3 s0)
    (b2 : C.comp₁ h3 t0 = C.comp₁ k₁ m) (pk : k₁ = k₂)
    (b3 : C.comp₁ k₂ m = w₂)
    (a3 : C.comp₁ h1 w₂ = vL)
    (c1 : uR = C.comp₁ s0 h2)
    (c2 : C.comp₁ t0 h2 = C.comp₁ f₂ (C.comp₁ g₂ h2))
    (pe1 : C.comp₁ g₂ h2 = p₂)
    (c3 : C.comp₁ f₂ p₂ = vR) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ a3)
          (C.vcomp (C.hcomp (C.id₂ h1)
            (C.vcomp (C.eqToHom₂ b3)
              (C.vcomp (C.hcomp (C.eqToHom₂ pk) (C.id₂ m))
                (C.vcomp (C.eqToHom₂ b2)
                  (C.vcomp (C.hcomp (C.id₂ h3) α)
                    (C.eqToHom₂ b1))))))
            (C.vcomp (C.eqToHom₂ a2)
              (C.vcomp (C.hcomp (C.eqToHom₂ pe2) (C.id₂ p₁))
                (C.eqToHom₂ a1)))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ c3)
      (C.vcomp (C.hcomp (C.id₂ f₂) (C.eqToHom₂ pe1))
        (C.vcomp (C.eqToHom₂ c2)
          (C.vcomp (C.hcomp α (C.id₂ h2))
            (C.eqToHom₂ c1)))) := by
  rw [s2_hcomp_id_transport_left C hh1, s2_hcomp_id_transport_left C hh3,
      s2_hcomp_id_transport_right C α hh2]
  simp only [s2_hcomp_eqToHom₂_id C, s2_hcomp_id_eqToHom₂ C, s2_hcomp_id_vcomp C,
    s2_id_hcomp_eq C, s2_hcomp_id_right_eq C, C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]

theorem id_whiskerL {Δ : DiagData} {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    (θ : Diag2Cell F₁ F₂) :
    vcomp (eqToHom₁ (Diag1Cell.id_comp F₂)) (whiskerL (Diag1Cell.id Δ b) θ) =
    vcomp θ (eqToHom₁ (Diag1Cell.id_comp F₁)) := by
  refine ext (fun z => by
    change ((eqToHom₁ (Diag1Cell.id_comp F₂)).app z).vcomp ((θ.app z).whiskerL (Strict2Functor.id (Δ.K b z))) =
      (θ.app z).vcomp ((eqToHom₁ (Diag1Cell.id_comp F₁)).app z)
    rw [eqToHom₁_app_defeq (Diag1Cell.id_comp F₂) z rfl,
        eqToHom₁_app_defeq (Diag1Cell.id_comp F₁) z rfl,
        s2_whiskerL_id_functor]
    exact (Strict2PsNat.id_vcomp _).trans (Strict2PsNat.vcomp_id _).symm) ?_
  intro z' z k x
  obtain ⟨a1, a2, a3, hL⟩ := diag_vcomp_nat_app (eqToHom₁ (Diag1Cell.id_comp F₂)) (whiskerL (Diag1Cell.id Δ b) θ) k x
  obtain ⟨b1, b2, b3, hW⟩ := diag_whiskerL_nat_app (Diag1Cell.id Δ b) θ k x
  obtain ⟨pe2, hE2⟩ := eqToHom₁_nat_app (Diag1Cell.id_comp F₂) k x
  obtain ⟨c1, c2, c3, hR⟩ := diag_vcomp_nat_app θ (eqToHom₁ (Diag1Cell.id_comp F₁)) k x
  obtain ⟨pe1, hE1⟩ := eqToHom₁_nat_app (Diag1Cell.id_comp F₁) k x
  rw [hL, hW, hE2, hR, hE1]
  have h1 : (((eqToHom₁ (Diag1Cell.id_comp F₂)).app z').app ((Δ.D a k).mapObj x)) = (Δ.K b z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.id_comp F₂) z' rfl]; rfl
  have h2 : (Δ.D b k).mapHom (((eqToHom₁ (Diag1Cell.id_comp F₁)).app z).app x) = (Δ.K b z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.id_comp F₁) z rfl]; exact (Δ.D b k).map_id₁ _
  have h3 : ((Diag1Cell.id Δ b).nat k).app ((F₁.app z).mapObj x) = (Δ.K b z').id₁ _ := rfl
  have h4 : ((Diag1Cell.id Δ b).nat k).natHom ((θ.app z).app x) =
      (Δ.K b z').eqToHom₂ (((Δ.K b z').id_comp₁ _).trans ((Δ.K b z').comp₁_id _).symm) := rfl
  rw [h4]
  exact s2_diag_id_whiskerL (Δ.K b z') ((θ.nat k).app x) h1 h2 h3 _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem whiskerR_id1 {Δ : DiagData} {a b : Δ.Obj} {G₁ G₂ : Diag1Cell Δ a b}
    (η : Diag2Cell G₁ G₂) :
    vcomp (eqToHom₁ (Diag1Cell.comp_id G₂)) (whiskerR η (Diag1Cell.id Δ a)) =
    vcomp η (eqToHom₁ (Diag1Cell.comp_id G₁)) := by
  refine ext (fun z => by
    change ((eqToHom₁ (Diag1Cell.comp_id G₂)).app z).vcomp ((η.app z).whiskerR (Strict2Functor.id (Δ.K a z))) =
      (η.app z).vcomp ((eqToHom₁ (Diag1Cell.comp_id G₁)).app z)
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_id G₂) z rfl,
        eqToHom₁_app_defeq (Diag1Cell.comp_id G₁) z rfl]
    exact (Strict2PsNat.id_vcomp _).trans (Strict2PsNat.vcomp_id _).symm) ?_
  intro z' z k x
  obtain ⟨a1, a2, a3, hL⟩ := diag_vcomp_nat_app (eqToHom₁ (Diag1Cell.comp_id G₂)) (whiskerR η (Diag1Cell.id Δ a)) k x
  obtain ⟨b1, b2, b3, hW⟩ := diag_whiskerR_nat_app η (Diag1Cell.id Δ a) k x
  obtain ⟨pe2, hE2⟩ := eqToHom₁_nat_app (Diag1Cell.comp_id G₂) k x
  obtain ⟨c1, c2, c3, hR⟩ := diag_vcomp_nat_app η (eqToHom₁ (Diag1Cell.comp_id G₁)) k x
  obtain ⟨pe1, hE1⟩ := eqToHom₁_nat_app (Diag1Cell.comp_id G₁) k x
  rw [hL, hW, hE2, hR, hE1]
  have h1 : (((eqToHom₁ (Diag1Cell.comp_id G₂)).app z').app ((Δ.D a k).mapObj x)) = (Δ.K b z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_id G₂) z' rfl]; rfl
  have h2 : (Δ.D b k).mapHom (((eqToHom₁ (Diag1Cell.comp_id G₁)).app z).app x) = (Δ.K b z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_id G₁) z rfl]; exact (Δ.D b k).map_id₁ _
  have h3 : (G₂.app z').mapHom (((Diag1Cell.id Δ a).nat k).app x) = (Δ.K b z').id₁ _ :=
    (G₂.app z').map_id₁ _
  have h4 : (η.app z').natInv (((Diag1Cell.id Δ a).nat k).app x) = (Δ.K b z').eqToHom₂ _ :=
    s2_psnat_natInv_id (η.app z') ((Δ.D a k).mapObj x)
  rw [h4]
  exact s2_diag_whiskerR_id1 (Δ.K b z') ((η.nat k).app x) h1 h2 h3 _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem s2_hcomp_assoc_right (C : Strict2Cat) {a b c d : C.Obj}
    {h₁ h₂ : C.Hom c d} {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂) :
    C.hcomp γ (C.hcomp β α) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂))
        (C.vcomp (C.hcomp (C.hcomp γ β) α) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁).symm)) := by
  have hc := congrArg (fun t => C.vcomp t (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁).symm)) (C.hcomp_assoc γ β α).symm
  rw [C.vcomp_assoc, s2_eqToHom₂_symm_right, C.vcomp_id] at hc
  rw [C.vcomp_assoc] at hc
  exact hc

private theorem s2_diag_interchange_grid (C : Strict2Cat)
    {a0 a1 a2 b0 b1 b2 c0 c1 c2 : C.Obj}
    {u1 : C.Hom a1 a2} {u2 : C.Hom a0 a1} {v1 : C.Hom b1 b2} {v2 : C.Hom b0 b1}
    {w1 : C.Hom c1 c2} {w2 : C.Hom c0 c1}
    {f' : C.Hom b2 a2} {f'' : C.Hom c2 b2}
    {g' : C.Hom b1 a1} {g'' : C.Hom c1 b1}
    {h' : C.Hom b0 a0} {h'' : C.Hom c0 b0}
    {sL tL sR tR : C.Hom c0 a2}
    (α : C.Hom2 (C.comp₁ f'' w1) (C.comp₁ v1 g''))
    (β : C.Hom2 (C.comp₁ g'' w2) (C.comp₁ v2 h''))
    (γ : C.Hom2 (C.comp₁ f' v1) (C.comp₁ u1 g'))
    (δ : C.Hom2 (C.comp₁ g' v2) (C.comp₁ u2 h'))
    (pL : tL = tR) (pR : sR = sL)
    (l1 : sL = C.comp₁ f' (C.comp₁ (C.comp₁ f'' w1) w2))
    (l2 : C.comp₁ f' (C.comp₁ (C.comp₁ v1 g'') w2) = C.comp₁ f' (C.comp₁ v1 (C.comp₁ g'' w2)))
    (l3 : C.comp₁ f' (C.comp₁ v1 (C.comp₁ v2 h'')) = C.comp₁ (C.comp₁ (C.comp₁ f' v1) v2) h'')
    (l4 : C.comp₁ (C.comp₁ (C.comp₁ u1 g') v2) h'' = C.comp₁ (C.comp₁ u1 (C.comp₁ g' v2)) h'')
    (l5 : C.comp₁ (C.comp₁ u1 (C.comp₁ u2 h')) h'' = tL)
    (r1 : sR = C.comp₁ (C.comp₁ f' (C.comp₁ f'' w1)) w2)
    (r2 : C.comp₁ (C.comp₁ f' (C.comp₁ v1 g'')) w2 = C.comp₁ (C.comp₁ (C.comp₁ f' v1) g'') w2)
    (r3 : C.comp₁ (C.comp₁ (C.comp₁ u1 g') g'') w2 = C.comp₁ u1 (C.comp₁ g' (C.comp₁ g'' w2)))
    (r4 : C.comp₁ u1 (C.comp₁ g' (C.comp₁ v2 h'')) = C.comp₁ u1 (C.comp₁ (C.comp₁ g' v2) h''))
    (r5 : C.comp₁ u1 (C.comp₁ (C.comp₁ u2 h') h'') = tR) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ l5)
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ u1) δ) (C.id₂ h''))
            (C.vcomp (C.eqToHom₂ l4)
              (C.vcomp (C.hcomp (C.hcomp γ (C.id₂ v2)) (C.id₂ h''))
                (C.vcomp (C.eqToHom₂ l3)
                  (C.vcomp (C.hcomp (C.id₂ f') (C.hcomp (C.id₂ v1) β))
                    (C.vcomp (C.eqToHom₂ l2)
                      (C.vcomp (C.hcomp (C.id₂ f') (C.hcomp α (C.id₂ w2)))
                        (C.eqToHom₂ l1)))))))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ r5)
      (C.vcomp (C.hcomp (C.id₂ u1) (C.hcomp δ (C.id₂ h'')))
        (C.vcomp (C.eqToHom₂ r4)
          (C.vcomp (C.hcomp (C.id₂ u1) (C.hcomp (C.id₂ g') β))
            (C.vcomp (C.eqToHom₂ r3)
              (C.vcomp (C.hcomp (C.hcomp γ (C.id₂ g'')) (C.id₂ w2))
                (C.vcomp (C.eqToHom₂ r2)
                  (C.vcomp (C.hcomp (C.hcomp (C.id₂ f') α) (C.id₂ w2))
                    (C.eqToHom₂ r1)))))))) := by
  rw [s2_hcomp_assoc_eq C (C.id₂ u1) δ (C.id₂ h''),
      s2_hcomp_assoc_eq C γ (C.id₂ v2) (C.id₂ h''),
      s2_hcomp_assoc_eq C γ (C.id₂ g'') (C.id₂ w2),
      s2_hcomp_assoc_eq C (C.id₂ f') α (C.id₂ w2)]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  have hmid : ∀ {s : C.Hom c0 a2} (tail : C.Hom2 s (C.comp₁ f' (C.comp₁ v1 (C.comp₁ g'' w2)))),
      C.vcomp (C.hcomp γ (C.hcomp (C.id₂ v2) (C.id₂ h'')))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ f' v1 (C.comp₁ v2 h'')).symm)
          (C.vcomp (C.hcomp (C.id₂ f') (C.hcomp (C.id₂ v1) β)) tail)) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ u1 g' (C.comp₁ v2 h'')).symm)
        (C.vcomp (C.hcomp (C.id₂ u1) (C.hcomp (C.id₂ g') β))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ u1 g' (C.comp₁ g'' w2)))
            (C.vcomp (C.hcomp γ (C.hcomp (C.id₂ g'') (C.id₂ w2)))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ f' v1 (C.comp₁ g'' w2)).symm) tail)))) := by
    intro s tail
    rw [C.hcomp_id v2 h'', C.hcomp_id g'' w2,
        s2_hcomp_assoc_right C (C.id₂ f') (C.id₂ v1) β, C.hcomp_id f' v1,
        s2_hcomp_assoc_right C (C.id₂ u1) (C.id₂ g') β, C.hcomp_id u1 g']
    simp only [C.vcomp_assoc]
    repeat erw [s2_eqToHom₂_vcomp_assoc C]
    repeat erw [s2_eqToHom₂_vcomp_left C]
    simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp γ (C.id₂ (C.comp₁ v2 h''))),
        s2_hcomp_swap C γ β, C.vcomp_assoc]
  rw [hmid]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]

private theorem s2_diag_grid_nested (C : Strict2Cat)
    {a0 a1 a2 b0 b1 b2 c0 c1 c2 : C.Obj}
    {u1 : C.Hom a1 a2} {u2 : C.Hom a0 a1} {v1 : C.Hom b1 b2} {v2 : C.Hom b0 b1}
    {w1 : C.Hom c1 c2} {w2 : C.Hom c0 c1}
    {f' : C.Hom b2 a2} {f'' : C.Hom c2 b2}
    {g' : C.Hom b1 a1} {g'' : C.Hom c1 b1}
    {h' : C.Hom b0 a0} {h'' : C.Hom c0 b0}
    {sL tL sR tR : C.Hom c0 a2}
    {xL1 xL2 : C.Hom c0 b2} {yL1 yL2 : C.Hom b0 a2}
    {xR1 xR2 : C.Hom c1 a2} {yR1 yR2 : C.Hom c0 a1}
    (α : C.Hom2 (C.comp₁ f'' w1) (C.comp₁ v1 g''))
    (β : C.Hom2 (C.comp₁ g'' w2) (C.comp₁ v2 h''))
    (γ : C.Hom2 (C.comp₁ f' v1) (C.comp₁ u1 g'))
    (δ : C.Hom2 (C.comp₁ g' v2) (C.comp₁ u2 h'))
    (pL : tL = tR) (pR : sR = sL)
    (a1 : sL = C.comp₁ f' xL1) (a2 : C.comp₁ f' xL2 = C.comp₁ yL1 h'') (a3 : C.comp₁ yL2 h'' = tL)
    (b1 : xL1 = C.comp₁ (C.comp₁ f'' w1) w2) (b2 : C.comp₁ (C.comp₁ v1 g'') w2 = C.comp₁ v1 (C.comp₁ g'' w2)) (b3 : C.comp₁ v1 (C.comp₁ v2 h'') = xL2)
    (c1 : yL1 = C.comp₁ (C.comp₁ f' v1) v2) (c2 : C.comp₁ (C.comp₁ u1 g') v2 = C.comp₁ u1 (C.comp₁ g' v2)) (c3 : C.comp₁ u1 (C.comp₁ u2 h') = yL2)
    (d1 : sR = C.comp₁ xR1 w2) (d2 : C.comp₁ xR2 w2 = C.comp₁ u1 yR1) (d3 : C.comp₁ u1 yR2 = tR)
    (e1 : xR1 = C.comp₁ f' (C.comp₁ f'' w1)) (e2 : C.comp₁ f' (C.comp₁ v1 g'') = C.comp₁ (C.comp₁ f' v1) g'') (e3 : C.comp₁ (C.comp₁ u1 g') g'' = xR2)
    (q1 : yR1 = C.comp₁ g' (C.comp₁ g'' w2)) (q2 : C.comp₁ g' (C.comp₁ v2 h'') = C.comp₁ (C.comp₁ g' v2) h'') (q3 : C.comp₁ (C.comp₁ u2 h') h'' = yR2) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ a3)
          (C.vcomp (C.hcomp
            (C.vcomp (C.eqToHom₂ c3)
              (C.vcomp (C.hcomp (C.id₂ u1) δ)
                (C.vcomp (C.eqToHom₂ c2)
                  (C.vcomp (C.hcomp γ (C.id₂ v2)) (C.eqToHom₂ c1)))))
            (C.id₂ h''))
            (C.vcomp (C.eqToHom₂ a2)
              (C.vcomp (C.hcomp (C.id₂ f')
                (C.vcomp (C.eqToHom₂ b3)
                  (C.vcomp (C.hcomp (C.id₂ v1) β)
                    (C.vcomp (C.eqToHom₂ b2)
                      (C.vcomp (C.hcomp α (C.id₂ w2)) (C.eqToHom₂ b1))))))
                (C.eqToHom₂ a1)))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ d3)
      (C.vcomp (C.hcomp (C.id₂ u1)
        (C.vcomp (C.eqToHom₂ q3)
          (C.vcomp (C.hcomp δ (C.id₂ h''))
            (C.vcomp (C.eqToHom₂ q2)
              (C.vcomp (C.hcomp (C.id₂ g') β) (C.eqToHom₂ q1))))))
        (C.vcomp (C.eqToHom₂ d2)
          (C.vcomp (C.hcomp
            (C.vcomp (C.eqToHom₂ e3)
              (C.vcomp (C.hcomp γ (C.id₂ g''))
                (C.vcomp (C.eqToHom₂ e2)
                  (C.vcomp (C.hcomp (C.id₂ f') α) (C.eqToHom₂ e1)))))
            (C.id₂ w2))
            (C.eqToHom₂ d1)))) := by
  simp only [s2_hcomp_id_vcomp C, s2_hcomp_vcomp_id C, s2_hcomp_id_eqToHom₂ C, s2_hcomp_eqToHom₂_id C]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  have hL := s2_diag_interchange_grid C α β γ δ pL pR
    (a1.trans (congrArg (C.comp₁ f') b1))
    (congrArg (C.comp₁ f') b2)
    ((congrArg (C.comp₁ f') b3).trans (a2.trans (congrArg (fun t => C.comp₁ t h'') c1)))
    (congrArg (fun t => C.comp₁ t h'') c2)
    ((congrArg (fun t => C.comp₁ t h'') c3).trans a3)
    (d1.trans (congrArg (fun t => C.comp₁ t w2) e1))
    (congrArg (fun t => C.comp₁ t w2) e2)
    ((congrArg (fun t => C.comp₁ t w2) e3).trans (d2.trans (congrArg (C.comp₁ u1) q1)))
    (congrArg (C.comp₁ u1) q2)
    ((congrArg (C.comp₁ u1) q3).trans d3)
  simp only [C.vcomp_assoc] at hL
  repeat erw [s2_eqToHom₂_vcomp_assoc C] at hL
  repeat erw [s2_eqToHom₂_vcomp_left C] at hL
  exact hL

private theorem s2_functor_map_five {A B : Strict2Cat} (G : Strict2Functor A B)
    {x y z1 z2 : A.Obj}
    {s0 s5 : A.Hom x y}
    {g₁ : A.Hom z1 y} {f₁ f₂ : A.Hom x z1}
    {g₂ g₃ : A.Hom z2 y} {f₃ : A.Hom x z2}
    (c1 : s0 = A.comp₁ g₂ f₃)
    (β : A.Hom2 g₂ g₃)
    (c2 : A.comp₁ g₃ f₃ = A.comp₁ g₁ f₁)
    (α : A.Hom2 f₁ f₂)
    (c3 : A.comp₁ g₁ f₂ = s5) :
    G.mapHom2 (A.vcomp (A.eqToHom₂ c3)
      (A.vcomp (A.hcomp (A.id₂ g₁) α)
        (A.vcomp (A.eqToHom₂ c2)
          (A.vcomp (A.hcomp β (A.id₂ f₃))
            (A.eqToHom₂ c1))))) =
    B.vcomp (B.eqToHom₂ ((G.map_comp₁ g₁ f₂).symm.trans (congrArg G.mapHom c3)))
      (B.vcomp (B.hcomp (B.id₂ (G.mapHom g₁)) (G.mapHom2 α))
        (B.vcomp (B.eqToHom₂ ((G.map_comp₁ g₃ f₃).symm.trans ((congrArg G.mapHom c2).trans (G.map_comp₁ g₁ f₁))))
          (B.vcomp (B.hcomp (G.mapHom2 β) (B.id₂ (G.mapHom f₃)))
            (B.eqToHom₂ ((congrArg G.mapHom c1).trans (G.map_comp₁ g₂ f₃)))))) := by
  simp only [G.map_vcomp, G.map_hcomp, G.map_eqToHom₂, G.map_id₂, B.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc B]
  repeat erw [s2_eqToHom₂_vcomp_left B]

private theorem s2_functor_map_five_rev {A B : Strict2Cat} (G : Strict2Functor A B)
    {x y z1 z2 : A.Obj}
    {s0 s5 : A.Hom x y}
    {g₁ g₂ : A.Hom z1 y} {f₁ : A.Hom x z1}
    {g₃ : A.Hom z2 y} {f₂ f₃ : A.Hom x z2}
    (c1 : s0 = A.comp₁ g₃ f₂)
    (α : A.Hom2 f₂ f₃)
    (c2 : A.comp₁ g₃ f₃ = A.comp₁ g₁ f₁)
    (β : A.Hom2 g₁ g₂)
    (c3 : A.comp₁ g₂ f₁ = s5) :
    G.mapHom2 (A.vcomp (A.eqToHom₂ c3)
      (A.vcomp (A.hcomp β (A.id₂ f₁))
        (A.vcomp (A.eqToHom₂ c2)
          (A.vcomp (A.hcomp (A.id₂ g₃) α)
            (A.eqToHom₂ c1))))) =
    B.vcomp (B.eqToHom₂ ((G.map_comp₁ g₂ f₁).symm.trans (congrArg G.mapHom c3)))
      (B.vcomp (B.hcomp (G.mapHom2 β) (B.id₂ (G.mapHom f₁)))
        (B.vcomp (B.eqToHom₂ ((G.map_comp₁ g₃ f₃).symm.trans ((congrArg G.mapHom c2).trans (G.map_comp₁ g₁ f₁))))
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom g₃)) (G.mapHom2 α))
            (B.eqToHom₂ ((congrArg G.mapHom c1).trans (G.map_comp₁ g₃ f₂)))))) := by
  simp only [G.map_vcomp, G.map_hcomp, G.map_eqToHom₂, G.map_id₂, B.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc B]
  repeat erw [s2_eqToHom₂_vcomp_left B]

private theorem s2_diag_grid_nested_conj (C : Strict2Cat)
    {a0 a1 a2 b0 b1 b2 c0 c1 c2 : C.Obj}
    {u1 : C.Hom a1 a2} {u2 : C.Hom a0 a1} {v1 : C.Hom b1 b2} {v2 : C.Hom b0 b1}
    {w1 : C.Hom c1 c2} {w2 : C.Hom c0 c1}
    {f' : C.Hom b2 a2} {f'' : C.Hom c2 b2}
    {g' : C.Hom b1 a1} {g'' : C.Hom c1 b1}
    {h' : C.Hom b0 a0} {h'' : C.Hom c0 b0}
    {sL tL sR tR : C.Hom c0 a2}
    {xL1 xL2 : C.Hom c0 b2} {yL1 yL2 : C.Hom b0 a2}
    {xR1 xR2 : C.Hom c1 a2} {yR1 yR2 : C.Hom c0 a1}
    {sγ tγ : C.Hom b1 a2} {sδ tδ : C.Hom b0 a1}
    (hsγ : sγ = C.comp₁ f' v1) (htγ : tγ = C.comp₁ u1 g')
    (hsδ : sδ = C.comp₁ g' v2) (htδ : tδ = C.comp₁ u2 h')
    (α : C.Hom2 (C.comp₁ f'' w1) (C.comp₁ v1 g''))
    (β : C.Hom2 (C.comp₁ g'' w2) (C.comp₁ v2 h''))
    (γ : C.Hom2 sγ tγ) (δ : C.Hom2 sδ tδ)
    (pL : tL = tR) (pR : sR = sL)
    (a1 : sL = C.comp₁ f' xL1) (a2 : C.comp₁ f' xL2 = C.comp₁ yL1 h'') (a3 : C.comp₁ yL2 h'' = tL)
    (b1 : xL1 = C.comp₁ (C.comp₁ f'' w1) w2) (b2 : C.comp₁ (C.comp₁ v1 g'') w2 = C.comp₁ v1 (C.comp₁ g'' w2)) (b3 : C.comp₁ v1 (C.comp₁ v2 h'') = xL2)
    (c1 : yL1 = C.comp₁ sγ v2) (c2 : C.comp₁ tγ v2 = C.comp₁ u1 sδ) (c3 : C.comp₁ u1 tδ = yL2)
    (d1 : sR = C.comp₁ xR1 w2) (d2 : C.comp₁ xR2 w2 = C.comp₁ u1 yR1) (d3 : C.comp₁ u1 yR2 = tR)
    (e1 : xR1 = C.comp₁ f' (C.comp₁ f'' w1)) (e2 : C.comp₁ f' (C.comp₁ v1 g'') = C.comp₁ sγ g'') (e3 : C.comp₁ tγ g'' = xR2)
    (q1 : yR1 = C.comp₁ g' (C.comp₁ g'' w2)) (q2 : C.comp₁ g' (C.comp₁ v2 h'') = C.comp₁ sδ h'') (q3 : C.comp₁ tδ h'' = yR2) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ a3)
          (C.vcomp (C.hcomp
            (C.vcomp (C.eqToHom₂ c3)
              (C.vcomp (C.hcomp (C.id₂ u1) δ)
                (C.vcomp (C.eqToHom₂ c2)
                  (C.vcomp (C.hcomp γ (C.id₂ v2)) (C.eqToHom₂ c1)))))
            (C.id₂ h''))
            (C.vcomp (C.eqToHom₂ a2)
              (C.vcomp (C.hcomp (C.id₂ f')
                (C.vcomp (C.eqToHom₂ b3)
                  (C.vcomp (C.hcomp (C.id₂ v1) β)
                    (C.vcomp (C.eqToHom₂ b2)
                      (C.vcomp (C.hcomp α (C.id₂ w2)) (C.eqToHom₂ b1))))))
                (C.eqToHom₂ a1)))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ d3)
      (C.vcomp (C.hcomp (C.id₂ u1)
        (C.vcomp (C.eqToHom₂ q3)
          (C.vcomp (C.hcomp δ (C.id₂ h''))
            (C.vcomp (C.eqToHom₂ q2)
              (C.vcomp (C.hcomp (C.id₂ g') β) (C.eqToHom₂ q1))))))
        (C.vcomp (C.eqToHom₂ d2)
          (C.vcomp (C.hcomp
            (C.vcomp (C.eqToHom₂ e3)
              (C.vcomp (C.hcomp γ (C.id₂ g''))
                (C.vcomp (C.eqToHom₂ e2)
                  (C.vcomp (C.hcomp (C.id₂ f') α) (C.eqToHom₂ e1)))))
            (C.id₂ w2))
            (C.eqToHom₂ d1)))) := by
  subst hsγ; subst htγ; subst hsδ; subst htδ
  exact s2_diag_grid_nested C α β γ δ pL pR a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e3 q1 q2 q3

theorem whiskerL_vcomp {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ F₃ : Diag1Cell Δ a b}
    (θ₂ : Diag2Cell F₂ F₃) (θ₁ : Diag2Cell F₁ F₂) :
    whiskerL G (vcomp θ₂ θ₁) = vcomp (whiskerL G θ₂) (whiskerL G θ₁) := by
  refine ext (fun z => Strict2PsNat.whiskerL_vcomp (G.app z) (θ₂.app z) (θ₁.app z)) ?_
  intro z' z k x
  obtain ⟨a1, a2, a3, hL⟩ := diag_whiskerL_nat_app G (vcomp θ₂ θ₁) k x
  obtain ⟨c1, c2, c3, hV⟩ := diag_vcomp_nat_app θ₂ θ₁ k x
  obtain ⟨d1, d2, d3, hR⟩ := diag_vcomp_nat_app (whiskerL G θ₂) (whiskerL G θ₁) k x
  obtain ⟨e1, e2, e3, hW2⟩ := diag_whiskerL_nat_app G θ₂ k x
  obtain ⟨q1, q2, q3, hW1⟩ := diag_whiskerL_nat_app G θ₁ k x
  rw [hL, hV, hR, hW2, hW1]
  erw [s2_functor_map_five (G.app z') c1 ((θ₂.nat k).app x) c2 ((θ₁.nat k).app x) c3,
       s2_psnat_natHom_comp (G.nat k) ((θ₂.app z).app x) ((θ₁.app z).app x)]
  exact s2_diag_grid_nested_conj (Δ.K c z')
    ((G.app z').map_comp₁ _ _) ((G.app z').map_comp₁ _ _)
    ((G.app z').map_comp₁ _ _) ((G.app z').map_comp₁ _ _)
    ((G.nat k).natHom ((θ₂.app z).app x)) ((G.nat k).natHom ((θ₁.app z).app x))
    ((G.app z').mapHom2 ((θ₂.nat k).app x)) ((G.app z').mapHom2 ((θ₁.nat k).app x))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem s2_psnat_vcomp_natInv {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (β : Strict2PsNat G H) (α : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y) :
    ∃ (c1 : B.comp₁ (H.mapHom f) (B.comp₁ (β.app x) (α.app x)) = B.comp₁ (B.comp₁ (H.mapHom f) (β.app x)) (α.app x))
      (c2 : B.comp₁ (B.comp₁ (β.app y) (G.mapHom f)) (α.app x) = B.comp₁ (β.app y) (B.comp₁ (G.mapHom f) (α.app x)))
      (c3 : B.comp₁ (β.app y) (B.comp₁ (α.app y) (F.mapHom f)) = B.comp₁ (B.comp₁ (β.app y) (α.app y)) (F.mapHom f)),
      (β.vcomp α).natInv f =
        B.vcomp (B.eqToHom₂ c3)
          (B.vcomp (B.hcomp (B.id₂ (β.app y)) (α.natInv f))
            (B.vcomp (B.eqToHom₂ c2)
              (B.vcomp (B.hcomp (β.natInv f) (B.id₂ (α.app x)))
                (B.eqToHom₂ c1)))) :=
  ⟨_, _, _, rfl⟩

theorem whiskerR_vcomp {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ G₃ : Diag1Cell Δ b c} (η₂ : Diag2Cell G₂ G₃) (η₁ : Diag2Cell G₁ G₂)
    (F : Diag1Cell Δ a b) :
    whiskerR (vcomp η₂ η₁) F = vcomp (whiskerR η₂ F) (whiskerR η₁ F) := by
  refine ext (fun z => Strict2PsNat.whiskerR_vcomp (η₂.app z) (η₁.app z) (F.app z)) ?_
  intro z' z k x
  obtain ⟨a1, a2, a3, hL⟩ := diag_whiskerR_nat_app (vcomp η₂ η₁) F k x
  obtain ⟨b1, b2, b3, hV⟩ := diag_vcomp_nat_app η₂ η₁ k ((F.app z).mapObj x)
  obtain ⟨d1, d2, d3, hR⟩ := diag_vcomp_nat_app (whiskerR η₂ F) (whiskerR η₁ F) k x
  obtain ⟨e1, e2, e3, hW2⟩ := diag_whiskerR_nat_app η₂ F k x
  obtain ⟨q1, q2, q3, hW1⟩ := diag_whiskerR_nat_app η₁ F k x
  obtain ⟨c1, c2, c3, hNI⟩ := s2_psnat_vcomp_natInv (η₂.app z') (η₁.app z') ((F.nat k).app x)
  rw [hL, hV, hR, hW2, hW1]
  erw [hNI]
  exact s2_diag_grid_nested (Δ.K c z')
    ((η₂.nat k).app ((F.app z).mapObj x)) ((η₁.nat k).app ((F.app z).mapObj x))
    ((η₂.app z').natInv ((F.nat k).app x)) ((η₁.app z').natInv ((F.nat k).app x))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem s2_psnat_vcomp_natHom {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (β : Strict2PsNat G H) (α : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y) :
    (β.vcomp α).natHom f =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom f) (β.app x) (α.app x)))
        (B.vcomp (B.hcomp (β.natHom f) (B.id₂ (α.app x)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (β.app y) (G.mapHom f) (α.app x)).symm)
            (B.vcomp (B.hcomp (B.id₂ (β.app y)) (α.natHom f))
              (B.eqToHom₂ (B.assoc₁ (β.app y) (α.app y) (F.mapHom f)))))) :=
  rfl

private theorem s2_psnat_whiskerL_natHom {A B C : Strict2Cat} (H : Strict2Functor B C)
    {F G : Strict2Functor A B} (α : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y) :
    (α.whiskerL H).natHom f =
      C.vcomp (C.eqToHom₂ (H.map_comp₁ (G.mapHom f) (α.app x)))
        (C.vcomp (H.mapHom2 (α.natHom f))
          (C.eqToHom₂ (H.map_comp₁ (α.app y) (F.mapHom f)).symm)) :=
  rfl

private theorem s2_psnat_whiskerL_natInv {A B C : Strict2Cat} (H : Strict2Functor B C)
    {F G : Strict2Functor A B} (α : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y) :
    (α.whiskerL H).natInv f =
      C.vcomp (C.eqToHom₂ (H.map_comp₁ (α.app y) (F.mapHom f)))
        (C.vcomp (H.mapHom2 (α.natInv f))
          (C.eqToHom₂ (H.map_comp₁ (G.mapHom f) (α.app x)).symm)) :=
  rfl

/-- Pure `Strict2Cat` 3-step chain helper for `comp_whiskerL`: handles the extra `eqToHom₂`
wrappers from `s2_psnat_whiskerL_natHom` around `β`. -/
private theorem s2_diag_three_chain_wrap (C : Strict2Cat)
    {x0 x1 x2 xL y0 y1 y2 y3 : C.Obj}
    {uL vL uR vR : C.Hom x0 y3}
    {h1 : C.Hom y3 y3} {h2 : C.Hom x0 x0}
    {wL1 wL2 : C.Hom x0 y3} {wR1 wR2 : C.Hom x0 y3}
    {mL1 mL2 : C.Hom x0 y2} {mR1 mR2 : C.Hom x1 y3}
    {aL : C.Hom y2 y3} {bL : C.Hom x0 x1} {fbL : C.Hom x0 x2}
    {eL1 eL2 : C.Hom xL y3} {eL3 : C.Hom x0 xL}
    {eR1 : C.Hom y1 y3} {eR2 eR3 : C.Hom x0 y1}
    {sα tα : C.Hom x0 y0} {qα : C.Hom y0 y2} {qαR : C.Hom y0 y3}
    {sβ tβ sβ' tβ' : C.Hom x1 y2}
    {sγ tγ : C.Hom x2 y3} {fγ : C.Hom x1 x2} {qγR : C.Hom x0 x1}
    (α : C.Hom2 sα tα) (β : C.Hom2 sβ tβ) (γ : C.Hom2 sγ tγ)
    (hh1 : h1 = C.id₁ y3) (hh2 : h2 = C.id₁ x0)
    (hqαR : qαR = C.comp₁ aL qα) (hqγR : qγR = bL) (hfbL : fbL = C.comp₁ fγ bL)
    (pL : vL = vR) (pR : uR = uL)
    (oL1 : uL = C.comp₁ eL1 eL3) (peL : eL1 = eL2)
    (oL2 : C.comp₁ eL2 eL3 = C.comp₁ h1 wL1)
    (oL3 : C.comp₁ h1 wL2 = vL)
    (L1 : wL1 = C.comp₁ aL mL1)
    (Lb1 : mL1 = C.comp₁ qα sα)
    (Lb2 : C.comp₁ qα tα = C.comp₁ sβ' bL)
    (pβ1 : sβ' = sβ) (pβ2 : tβ = tβ')
    (Lb3 : C.comp₁ tβ' bL = mL2)
    (L2 : C.comp₁ aL mL2 = C.comp₁ sγ fbL)
    (L3 : C.comp₁ tγ fbL = wL2)
    (oR1 : uR = C.comp₁ wR1 h2)
    (oR2 : C.comp₁ wR2 h2 = C.comp₁ eR1 eR2) (peR : eR2 = eR3)
    (oR3 : C.comp₁ eR1 eR3 = vR)
    (R1 : wR1 = C.comp₁ qαR sα)
    (R2 : C.comp₁ qαR tα = C.comp₁ mR1 qγR)
    (Rt1 : mR1 = C.comp₁ aL sβ)
    (Rt2 : C.comp₁ aL tβ = C.comp₁ sγ fγ)
    (Rt3 : C.comp₁ tγ fγ = mR2)
    (R3 : C.comp₁ mR2 qγR = wR2) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ oL3)
          (C.vcomp (C.hcomp (C.id₂ h1)
            (C.vcomp (C.eqToHom₂ L3)
              (C.vcomp (C.hcomp γ (C.id₂ fbL))
                (C.vcomp (C.eqToHom₂ L2)
                  (C.vcomp (C.hcomp (C.id₂ aL)
                    (C.vcomp (C.eqToHom₂ Lb3)
                      (C.vcomp (C.hcomp (C.vcomp (C.eqToHom₂ pβ2) (C.vcomp β (C.eqToHom₂ pβ1))) (C.id₂ bL))
                        (C.vcomp (C.eqToHom₂ Lb2)
                          (C.vcomp (C.hcomp (C.id₂ qα) α)
                            (C.eqToHom₂ Lb1))))))
                    (C.eqToHom₂ L1))))))
            (C.vcomp (C.eqToHom₂ oL2)
              (C.vcomp (C.hcomp (C.eqToHom₂ peL) (C.id₂ eL3))
                (C.eqToHom₂ oL1)))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ oR3)
      (C.vcomp (C.hcomp (C.id₂ eR1) (C.eqToHom₂ peR))
        (C.vcomp (C.eqToHom₂ oR2)
          (C.vcomp (C.hcomp
            (C.vcomp (C.eqToHom₂ R3)
              (C.vcomp (C.hcomp
                (C.vcomp (C.eqToHom₂ Rt3)
                  (C.vcomp (C.hcomp γ (C.id₂ fγ))
                    (C.vcomp (C.eqToHom₂ Rt2)
                      (C.vcomp (C.hcomp (C.id₂ aL) β)
                        (C.eqToHom₂ Rt1)))))
                (C.id₂ qγR))
                (C.vcomp (C.eqToHom₂ R2)
                  (C.vcomp (C.hcomp (C.id₂ qαR) α)
                    (C.eqToHom₂ R1)))))
            (C.id₂ h2))
            (C.eqToHom₂ oR1)))) := by
  subst hqγR; subst hfbL; subst pβ1; subst pβ2
  rw [s2_hcomp_id_transport_left C hh1,
      s2_hcomp_id_transport_right C _ hh2,
      s2_hcomp_id_transport_left C hqαR α]
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id,
    s2_hcomp_id_vcomp C, s2_hcomp_vcomp_id C, s2_hcomp_id_eqToHom₂ C,
    s2_hcomp_eqToHom₂_id C, s2_id_hcomp_eq C, s2_hcomp_id_right_eq C]
  rw [← C.hcomp_id aL qα,
      ← C.hcomp_id fγ qγR,
      s2_hcomp_assoc_eq C (C.id₂ aL) (C.id₂ qα) α,
      s2_hcomp_assoc_eq C (C.id₂ aL) β (C.id₂ qγR),
      s2_hcomp_assoc_eq C γ (C.id₂ fγ) (C.id₂ qγR)]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]

theorem comp_whiskerL {Δ : DiagData} {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b}
    (θ : Diag2Cell F₁ F₂) :
    vcomp (eqToHom₁ (Diag1Cell.comp_assoc H G F₂)) (whiskerL (H.comp G) θ) =
    vcomp (whiskerL H (whiskerL G θ)) (eqToHom₁ (Diag1Cell.comp_assoc H G F₁)) := by
  refine ext (fun z => by
    change ((eqToHom₁ (Diag1Cell.comp_assoc H G F₂)).app z).vcomp ((θ.app z).whiskerL ((H.app z).comp (G.app z))) =
      (((θ.app z).whiskerL (G.app z)).whiskerL (H.app z)).vcomp ((eqToHom₁ (Diag1Cell.comp_assoc H G F₁)).app z)
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G F₂) z rfl,
        eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G F₁) z rfl,
        s2_whiskerL_comp_functor]
    exact (Strict2PsNat.id_vcomp _).trans (Strict2PsNat.vcomp_id _).symm) ?_
  intro z' z k x
  obtain ⟨oL1, oL2, oL3, hL⟩ := diag_vcomp_nat_app (eqToHom₁ (Diag1Cell.comp_assoc H G F₂)) (whiskerL (H.comp G) θ) k x
  obtain ⟨peL, hEL⟩ := eqToHom₁_nat_app (Diag1Cell.comp_assoc H G F₂) k x
  obtain ⟨L1, L2, L3, hWL⟩ := diag_whiskerL_nat_app (H.comp G) θ k x
  obtain ⟨oR1, oR2, oR3, hR⟩ := diag_vcomp_nat_app (whiskerL H (whiskerL G θ)) (eqToHom₁ (Diag1Cell.comp_assoc H G F₁)) k x
  obtain ⟨peR, hER⟩ := eqToHom₁_nat_app (Diag1Cell.comp_assoc H G F₁) k x
  obtain ⟨R1, R2, R3, hWR1⟩ := diag_whiskerL_nat_app H (whiskerL G θ) k x
  obtain ⟨Rt1, Rt2, Rt3, hWR2⟩ := diag_whiskerL_nat_app G θ k x
  rw [hL, hEL, hWL, hR, hER, hWR1, hWR2]
  have hh1 : ((eqToHom₁ (Diag1Cell.comp_assoc H G F₂)).app z').app ((Δ.D a k).mapObj x) = (Δ.K d z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G F₂) z' rfl]; rfl
  have hh2 : (Δ.D d k).mapHom (((eqToHom₁ (Diag1Cell.comp_assoc H G F₁)).app z).app x) = (Δ.K d z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G F₁) z rfl]; exact (Δ.D d k).map_id₁ _
  have hqαR : (H.app z').mapHom (((G.comp F₂).nat k).app x) =
      (Δ.K d z').comp₁ ((H.app z').mapHom ((G.app z').mapHom ((F₂.nat k).app x)))
        ((H.app z').mapHom ((G.nat k).app ((F₂.app z).mapObj x))) :=
    (H.app z').map_comp₁ _ _
  have hfbL : (((H.comp G).nat k).app ((F₁.app z).mapObj x)) =
      (Δ.K d z').comp₁ ((H.app z').mapHom ((G.nat k).app ((F₁.app z).mapObj x)))
        ((H.nat k).app ((G.app z).mapObj ((F₁.app z).mapObj x))) := rfl
  have hqγR : ((H.nat k).app (((G.comp F₁).app z).mapObj x)) =
      ((H.nat k).app ((G.app z).mapObj ((F₁.app z).mapObj x))) := rfl
  erw [s2_psnat_vcomp_natHom ((G.nat k).whiskerL (H.app z')) ((H.nat k).whiskerR (G.app z)) ((θ.app z).app x),
       s2_psnat_whiskerL_natHom (H.app z') (G.nat k) ((θ.app z).app x),
       s2_functor_map_five_rev (H.app z') Rt1 ((G.nat k).natHom ((θ.app z).app x)) Rt2 ((G.app z').mapHom2 ((θ.nat k).app x)) Rt3]
  exact s2_diag_three_chain_wrap (Δ.K d z')
    ((H.nat k).natHom ((G.app z).mapHom ((θ.app z).app x)))
    ((H.app z').mapHom2 ((G.nat k).natHom ((θ.app z).app x)))
    ((H.app z').mapHom2 ((G.app z').mapHom2 ((θ.nat k).app x)))
    hh1 hh2 hqαR hqγR hfbL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Dual 3-step chain helper where the middle cell `β` is right-whiskered on LHS (`id • β`)
and left-whiskered on RHS (`β • id`) — used for `whiskerR_comp` and `whisker_mid`. -/
private theorem s2_diag_three_chain_R (C : Strict2Cat)
    {x0 x1 x2 xL y0 y1 y2 y3 : C.Obj}
    {uL vL uR vR : C.Hom x0 y3}
    {h1 : C.Hom y3 y3} {h2 : C.Hom x0 x0}
    {wL1 wL2 : C.Hom x0 y3} {wR1 wR2 : C.Hom x0 y3}
    {mL1 mL2 : C.Hom x0 y2} {mR1 mR2 : C.Hom x1 y3}
    {aL : C.Hom y2 y3} {bL : C.Hom x0 x1} {fbL : C.Hom x0 x2}
    {eL1 eL2 : C.Hom xL y3} {eL3 : C.Hom x0 xL}
    {eR1 : C.Hom y1 y3} {eR2 eR3 : C.Hom x0 y1}
    {sα tα : C.Hom x0 y0} {qα : C.Hom y0 y2} {qαR : C.Hom y0 y3}
    {sβ tβ : C.Hom x1 y2} {qγR : C.Hom x0 x1}
    {sγ tγ sγ' tγ' : C.Hom x2 y3} {fγ : C.Hom x1 x2}
    (α : C.Hom2 sα tα) (β : C.Hom2 sβ tβ) (γ : C.Hom2 sγ tγ)
    (hh1 : h1 = C.id₁ y3) (hh2 : h2 = C.id₁ x0)
    (hqαR : qαR = C.comp₁ aL qα) (hqγR : qγR = bL) (hfbL : fbL = C.comp₁ fγ bL)
    (pL : vL = vR) (pR : uR = uL)
    (oL1 : uL = C.comp₁ eL1 eL3) (peL : eL1 = eL2)
    (oL2 : C.comp₁ eL2 eL3 = C.comp₁ h1 wL1)
    (oL3 : C.comp₁ h1 wL2 = vL)
    (L1 : wL1 = C.comp₁ aL mL1)
    (Lb1 : mL1 = C.comp₁ qα sα)
    (Lb2 : C.comp₁ qα tα = C.comp₁ sβ bL)
    (Lb3 : C.comp₁ tβ bL = mL2)
    (L2 : C.comp₁ aL mL2 = C.comp₁ sγ' fbL)
    (pγ1 : sγ' = sγ) (pγ2 : tγ = tγ')
    (L3 : C.comp₁ tγ' fbL = wL2)
    (oR1 : uR = C.comp₁ wR1 h2)
    (oR2 : C.comp₁ wR2 h2 = C.comp₁ eR1 eR2) (peR : eR2 = eR3)
    (oR3 : C.comp₁ eR1 eR3 = vR)
    (R1 : wR1 = C.comp₁ qαR sα)
    (R2 : C.comp₁ qαR tα = C.comp₁ mR1 qγR)
    (Rt1 : mR1 = C.comp₁ aL sβ)
    (Rt2 : C.comp₁ aL tβ = C.comp₁ sγ fγ)
    (Rt3 : C.comp₁ tγ fγ = mR2)
    (R3 : C.comp₁ mR2 qγR = wR2) :
    C.vcomp (C.eqToHom₂ pL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ oL3)
          (C.vcomp (C.hcomp (C.id₂ h1)
            (C.vcomp (C.eqToHom₂ L3)
              (C.vcomp (C.hcomp (C.vcomp (C.eqToHom₂ pγ2) (C.vcomp γ (C.eqToHom₂ pγ1))) (C.id₂ fbL))
                (C.vcomp (C.eqToHom₂ L2)
                  (C.vcomp (C.hcomp (C.id₂ aL)
                    (C.vcomp (C.eqToHom₂ Lb3)
                      (C.vcomp (C.hcomp β (C.id₂ bL))
                        (C.vcomp (C.eqToHom₂ Lb2)
                          (C.vcomp (C.hcomp (C.id₂ qα) α)
                            (C.eqToHom₂ Lb1))))))
                    (C.eqToHom₂ L1))))))
            (C.vcomp (C.eqToHom₂ oL2)
              (C.vcomp (C.hcomp (C.eqToHom₂ peL) (C.id₂ eL3))
                (C.eqToHom₂ oL1)))))
        (C.eqToHom₂ pR)) =
    C.vcomp (C.eqToHom₂ oR3)
      (C.vcomp (C.hcomp (C.id₂ eR1) (C.eqToHom₂ peR))
        (C.vcomp (C.eqToHom₂ oR2)
          (C.vcomp (C.hcomp
            (C.vcomp (C.eqToHom₂ R3)
              (C.vcomp (C.hcomp
                (C.vcomp (C.eqToHom₂ Rt3)
                  (C.vcomp (C.hcomp γ (C.id₂ fγ))
                    (C.vcomp (C.eqToHom₂ Rt2)
                      (C.vcomp (C.hcomp (C.id₂ aL) β)
                        (C.eqToHom₂ Rt1)))))
                (C.id₂ qγR))
                (C.vcomp (C.eqToHom₂ R2)
                  (C.vcomp (C.hcomp (C.id₂ qαR) α)
                    (C.eqToHom₂ R1)))))
            (C.id₂ h2))
            (C.eqToHom₂ oR1)))) := by
  subst hqγR; subst hfbL; subst pγ1; subst pγ2
  rw [s2_hcomp_id_transport_left C hh1,
      s2_hcomp_id_transport_right C _ hh2,
      s2_hcomp_id_transport_left C hqαR α]
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id,
    s2_hcomp_id_vcomp C, s2_hcomp_vcomp_id C, s2_hcomp_id_eqToHom₂ C,
    s2_hcomp_eqToHom₂_id C, s2_id_hcomp_eq C, s2_hcomp_id_right_eq C]
  rw [← C.hcomp_id aL qα,
      ← C.hcomp_id fγ qγR,
      s2_hcomp_assoc_eq C (C.id₂ aL) (C.id₂ qα) α,
      s2_hcomp_assoc_eq C (C.id₂ aL) β (C.id₂ qγR),
      s2_hcomp_assoc_eq C γ (C.id₂ fγ) (C.id₂ qγR)]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]

theorem whiskerR_comp {Δ : DiagData} {a b c d : Δ.Obj}
    {H₁ H₂ : Diag1Cell Δ c d} (η : Diag2Cell H₁ H₂)
    (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    vcomp (eqToHom₁ (Diag1Cell.comp_assoc H₂ G F)) (whiskerR (whiskerR η G) F) =
    vcomp (whiskerR η (G.comp F)) (eqToHom₁ (Diag1Cell.comp_assoc H₁ G F)) := by
  refine ext (fun z => by
    change ((eqToHom₁ (Diag1Cell.comp_assoc H₂ G F)).app z).vcomp (((η.app z).whiskerR (G.app z)).whiskerR (F.app z)) =
      ((η.app z).whiskerR ((G.app z).comp (F.app z))).vcomp ((eqToHom₁ (Diag1Cell.comp_assoc H₁ G F)).app z)
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H₂ G F) z rfl,
        eqToHom₁_app_defeq (Diag1Cell.comp_assoc H₁ G F) z rfl]
    exact (Strict2PsNat.id_vcomp _).trans (Strict2PsNat.vcomp_id _).symm) ?_
  intro z' z k x
  obtain ⟨oL1, oL2, oL3, hL⟩ := diag_vcomp_nat_app (eqToHom₁ (Diag1Cell.comp_assoc H₂ G F)) (whiskerR (whiskerR η G) F) k x
  obtain ⟨peL, hEL⟩ := eqToHom₁_nat_app (Diag1Cell.comp_assoc H₂ G F) k x
  obtain ⟨L1, L2, L3, hWL1⟩ := diag_whiskerR_nat_app (whiskerR η G) F k x
  obtain ⟨Lb1, Lb2, Lb3, hWL2⟩ := diag_whiskerR_nat_app η G k ((F.app z).mapObj x)
  obtain ⟨oR1, oR2, oR3, hR⟩ := diag_vcomp_nat_app (whiskerR η (G.comp F)) (eqToHom₁ (Diag1Cell.comp_assoc H₁ G F)) k x
  obtain ⟨peR, hER⟩ := eqToHom₁_nat_app (Diag1Cell.comp_assoc H₁ G F) k x
  obtain ⟨R1, R2, R3, hWR⟩ := diag_whiskerR_nat_app η (G.comp F) k x
  have hh1 : ((eqToHom₁ (Diag1Cell.comp_assoc H₂ G F)).app z').app ((Δ.D a k).mapObj x) = (Δ.K d z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H₂ G F) z' rfl]; rfl
  have hh2 : (Δ.D d k).mapHom (((eqToHom₁ (Diag1Cell.comp_assoc H₁ G F)).app z).app x) = (Δ.K d z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H₁ G F) z rfl]; exact (Δ.D d k).map_id₁ _
  have hqαR : (H₂.app z').mapHom (((G.comp F).nat k).app x) =
      (Δ.K d z').comp₁ ((H₂.app z').mapHom ((G.app z').mapHom ((F.nat k).app x)))
        ((H₂.app z').mapHom ((G.nat k).app ((F.app z).mapObj x))) :=
    (H₂.app z').map_comp₁ _ _
  have hNI : (η.app z').natInv (((G.comp F).nat k).app x) =
      (Δ.K d z').vcomp ((Δ.K d z').eqToHom₂ _)
        ((Δ.K d z').vcomp ((Δ.K d z').hcomp ((η.app z').natInv ((G.app z').mapHom ((F.nat k).app x))) ((Δ.K d z').id₂ ((H₁.app z').mapHom ((G.nat k).app ((F.app z).mapObj x)))))
          ((Δ.K d z').vcomp ((Δ.K d z').eqToHom₂ _)
            ((Δ.K d z').vcomp ((Δ.K d z').hcomp ((Δ.K d z').id₂ ((H₂.app z').mapHom ((G.app z').mapHom ((F.nat k).app x)))) ((η.app z').natInv ((G.nat k).app ((F.app z).mapObj x))))
              ((Δ.K d z').eqToHom₂ _)))) :=
    s2_psnat_natInv_comp (η.app z') ((G.app z').mapHom ((F.nat k).app x)) ((G.nat k).app ((F.app z).mapObj x))
  have hfbL : (((H₁.comp G).nat k).app ((F.app z).mapObj x)) =
      (Δ.K d z').comp₁ ((H₁.app z').mapHom ((G.nat k).app ((F.app z).mapObj x)))
        ((H₁.nat k).app ((G.app z).mapObj ((F.app z).mapObj x))) := rfl
  have hqγR : ((H₁.nat k).app (((G.comp F).app z).mapObj x)) =
      ((H₁.nat k).app ((G.app z).mapObj ((F.app z).mapObj x))) := rfl
  have hWrap : ((η.whiskerR G).app z').natInv ((F.nat k).app x) =
      (Δ.K d z').vcomp ((Δ.K d z').eqToHom₂ rfl)
        ((Δ.K d z').vcomp ((η.app z').natInv ((G.app z').mapHom ((F.nat k).app x))) ((Δ.K d z').eqToHom₂ rfl)) := by
    change (η.app z').natInv ((G.app z').mapHom ((F.nat k).app x)) =
      (Δ.K d z').vcomp ((Δ.K d z').id₂ _)
        ((Δ.K d z').vcomp ((η.app z').natInv ((G.app z').mapHom ((F.nat k).app x))) ((Δ.K d z').id₂ _))
    rw [(Δ.K d z').vcomp_id, (Δ.K d z').id_vcomp]
  rw [hWrap] at hWL1
  rw [hL, hEL, hWL1, hWL2, hR, hER, hWR]
  erw [hNI]
  exact s2_diag_three_chain_R (Δ.K d z')
    ((η.nat k).app ((G.app z).mapObj ((F.app z).mapObj x)))
    ((η.app z').natInv ((G.nat k).app ((F.app z).mapObj x)))
    ((η.app z').natInv ((G.app z').mapHom ((F.nat k).app x)))
    hh1 hh2 hqαR hqγR hfbL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem whisker_mid {Δ : DiagData} {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) {G₁ G₂ : Diag1Cell Δ b c} (θ : Diag2Cell G₁ G₂)
    (F : Diag1Cell Δ a b) :
    vcomp (eqToHom₁ (Diag1Cell.comp_assoc H G₂ F)) (whiskerR (whiskerL H θ) F) =
    vcomp (whiskerL H (whiskerR θ F)) (eqToHom₁ (Diag1Cell.comp_assoc H G₁ F)) := by
  refine ext (fun z => by
    change ((eqToHom₁ (Diag1Cell.comp_assoc H G₂ F)).app z).vcomp (((θ.app z).whiskerL (H.app z)).whiskerR (F.app z)) =
      (((θ.app z).whiskerR (F.app z)).whiskerL (H.app z)).vcomp ((eqToHom₁ (Diag1Cell.comp_assoc H G₁ F)).app z)
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G₂ F) z rfl,
        eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G₁ F) z rfl]
    exact (Strict2PsNat.id_vcomp _).trans (Strict2PsNat.vcomp_id _).symm) ?_
  intro z' z k x
  obtain ⟨oL1, oL2, oL3, hL⟩ := diag_vcomp_nat_app (eqToHom₁ (Diag1Cell.comp_assoc H G₂ F)) (whiskerR (whiskerL H θ) F) k x
  obtain ⟨peL, hEL⟩ := eqToHom₁_nat_app (Diag1Cell.comp_assoc H G₂ F) k x
  obtain ⟨L1, L2, L3, hWL1⟩ := diag_whiskerR_nat_app (whiskerL H θ) F k x
  obtain ⟨Lb1, Lb2, Lb3, hWL2⟩ := diag_whiskerL_nat_app H θ k ((F.app z).mapObj x)
  obtain ⟨oR1, oR2, oR3, hR⟩ := diag_vcomp_nat_app (whiskerL H (whiskerR θ F)) (eqToHom₁ (Diag1Cell.comp_assoc H G₁ F)) k x
  obtain ⟨peR, hER⟩ := eqToHom₁_nat_app (Diag1Cell.comp_assoc H G₁ F) k x
  obtain ⟨R1, R2, R3, hWR1⟩ := diag_whiskerL_nat_app H (whiskerR θ F) k x
  obtain ⟨Rt1, Rt2, Rt3, hWR2⟩ := diag_whiskerR_nat_app θ F k x
  rw [hL, hEL, hWL1, hWL2, hR, hER, hWR1, hWR2]
  have hh1 : ((eqToHom₁ (Diag1Cell.comp_assoc H G₂ F)).app z').app ((Δ.D a k).mapObj x) = (Δ.K d z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G₂ F) z' rfl]; rfl
  have hh2 : (Δ.D d k).mapHom (((eqToHom₁ (Diag1Cell.comp_assoc H G₁ F)).app z).app x) = (Δ.K d z').id₁ _ := by
    rw [eqToHom₁_app_defeq (Diag1Cell.comp_assoc H G₁ F) z rfl]; exact (Δ.D d k).map_id₁ _
  have hqαR : (H.app z').mapHom (((G₂.comp F).nat k).app x) =
      (Δ.K d z').comp₁ ((H.app z').mapHom ((G₂.app z').mapHom ((F.nat k).app x)))
        ((H.app z').mapHom ((G₂.nat k).app ((F.app z).mapObj x))) :=
    (H.app z').map_comp₁ _ _
  have hfbL : (((H.comp G₁).nat k).app ((F.app z).mapObj x)) =
      (Δ.K d z').comp₁ ((H.app z').mapHom ((G₁.nat k).app ((F.app z).mapObj x)))
        ((H.nat k).app ((G₁.app z).mapObj ((F.app z).mapObj x))) := rfl
  have hqγR : ((H.nat k).app (((G₁.comp F).app z).mapObj x)) =
      ((H.nat k).app ((G₁.app z).mapObj ((F.app z).mapObj x))) := rfl
  erw [s2_psnat_whiskerL_natInv (H.app z') (θ.app z') ((F.nat k).app x),
       s2_functor_map_five_rev (H.app z') Rt1 ((θ.nat k).app ((F.app z).mapObj x)) Rt2 ((θ.app z').natInv ((F.nat k).app x)) Rt3]
  exact s2_diag_three_chain_R (Δ.K d z')
    ((H.nat k).natHom ((θ.app z).app ((F.app z).mapObj x)))
    ((H.app z').mapHom2 ((θ.nat k).app ((F.app z).mapObj x)))
    ((H.app z').mapHom2 ((θ.app z').natInv ((F.nat k).app x)))
    hh1 hh2 hqαR hqγR hfbL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Diag2Cell

/-- 3-cell `Φ : θ ⇛ η` in `diagramGray Δ`: a family of modifications `Φ.app z : θ.app z ⇛ η.app z`
compatible with the pseudonaturality witnesses `θ.nat k` and `η.nat k` (a perturbation). -/
structure Diag3Cell {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (θ η : Diag2Cell F G) where
  app : ∀ (z : Δ.I), Strict2Mod (θ.app z) (η.app z)
  pert : ∀ {z' z : Δ.I} (k : Δ.E z' z),
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    C.vcomp (C.hcomp ((app z').whiskerR (Δ.D a k)) (Strict2Mod.id (F.nat k))) (θ.nat k) =
    C.vcomp (η.nat k) (C.hcomp (Strict2Mod.id (G.nat k)) ((app z).whiskerL (Δ.D b k)))

namespace Diag3Cell

theorem ext {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ η : Diag2Cell F G} {Φ Ψ : Diag3Cell θ η}
    (h : ∀ z, Φ.app z = Ψ.app z) : Φ = Ψ := by
  have h' : Φ.app = Ψ.app := funext h
  cases Φ; cases Ψ; cases h'; rfl

theorem pert_app {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ η : Diag2Cell F G} (Φ : Diag3Cell θ η) {z' z : Δ.I} (k : Δ.E z' z)
    (x : (Δ.K a z).Obj) :
    (Δ.K b z').vcomp
      ((Δ.K b z').hcomp ((Φ.app z').app ((Δ.D a k).mapObj x)) ((Δ.K b z').id₂ ((F.nat k).app x)))
      ((θ.nat k).app x) =
    (Δ.K b z').vcomp
      ((η.nat k).app x)
      ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((Φ.app z).app x))) :=
  congrArg (fun m => m.app x) (Φ.pert k)

/-- Identity 3-cell `id_θ : θ ⇛ θ` in `diagramGray Δ`. -/
def id {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b} (θ : Diag2Cell F G) :
    Diag3Cell θ θ where
  app z := Strict2Mod.id (θ.app z)
  pert {z' z} k := Strict2Mod.ext fun x => by
    change (Δ.K b z').vcomp
        ((Δ.K b z').hcomp ((Δ.K b z').id₂ _) ((Δ.K b z').id₂ _)) ((θ.nat k).app x) =
      (Δ.K b z').vcomp ((θ.nat k).app x)
        ((Δ.K b z').hcomp ((Δ.K b z').id₂ _) ((Δ.D b k).mapHom2 ((Δ.K b z).id₂ _)))
    erw [(Δ.D b k).map_id₂, (Δ.K b z').hcomp_id, (Δ.K b z').hcomp_id,
        (Δ.K b z').id_vcomp, (Δ.K b z').vcomp_id]

/-- Vertical composition `Φ₂ • Φ₁ : θ₁ ⇛ θ₃` of 3-cells in `diagramGray Δ`. -/
def vcomp {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ₁ θ₂ θ₃ : Diag2Cell F G} (Φ₂ : Diag3Cell θ₂ θ₃) (Φ₁ : Diag3Cell θ₁ θ₂) :
    Diag3Cell θ₁ θ₃ where
  app z := (Φ₂.app z).vcomp (Φ₁.app z)
  pert {z' z} k := Strict2Mod.ext fun x => by
    change (Δ.K b z').vcomp
        ((Δ.K b z').hcomp ((Δ.K b z').vcomp ((Φ₂.app z').app _) ((Φ₁.app z').app _)) ((Δ.K b z').id₂ _))
        ((θ₁.nat k).app x) =
      (Δ.K b z').vcomp ((θ₃.nat k).app x)
        ((Δ.K b z').hcomp ((Δ.K b z').id₂ _) ((Δ.D b k).mapHom2 ((Δ.K b z).vcomp ((Φ₂.app z).app x) ((Φ₁.app z).app x))))
    erw [(Δ.D b k).map_vcomp, s2_hcomp_vcomp_id, s2_hcomp_id_vcomp,
        (Δ.K b z').vcomp_assoc, Φ₁.pert_app k x, ← (Δ.K b z').vcomp_assoc,
        Φ₂.pert_app k x, (Δ.K b z').vcomp_assoc]
    rfl

theorem s2_hcomp_eqToHom₂_natural_left (C : Strict2Cat) {a b : C.Obj}
    {f₁ f₂ g₁ g₂ : C.Hom a b} (p : f₁ = g₁) (q : f₂ = g₂) (α : C.Hom2 f₁ f₂) (β : C.Hom2 g₁ g₂)
    (h : C.vcomp (C.eqToHom₂ q) α = C.vcomp β (C.eqToHom₂ p)) :
    C.vcomp (C.eqToHom₂ q) α = C.vcomp β (C.eqToHom₂ p) := h

private theorem s2_diag3_hcomp_pert (C : Strict2Cat)
    {a0 a1 a2 a3 a4 a5 : C.Obj}
    {f0 : C.Hom a0 a1} {t1 t1' : C.Hom a1 a2} {t2 t2' : C.Hom a2 a3}
    {g0 : C.Hom a4 a2} {h0 : C.Hom a5 a3}
    {db1 db1' : C.Hom a0 a4} {db2 db2' : C.Hom a4 a5}
    {db12 db12' : C.Hom a0 a5}
    (p1 : C.comp₁ h0 db12 = C.comp₁ (C.comp₁ h0 db2) db1)
    (p2 : C.comp₁ (C.comp₁ t2 g0) db1 = C.comp₁ t2 (C.comp₁ g0 db1))
    (p3 : C.comp₁ t2 (C.comp₁ t1 f0) = C.comp₁ (C.comp₁ t2 t1) f0)
    (q1 : C.comp₁ h0 db12' = C.comp₁ (C.comp₁ h0 db2') db1')
    (q2 : C.comp₁ (C.comp₁ t2' g0) db1' = C.comp₁ t2' (C.comp₁ g0 db1'))
    (q3 : C.comp₁ t2' (C.comp₁ t1' f0) = C.comp₁ (C.comp₁ t2' t1') f0)
    (r1 : C.comp₁ db2 db1 = db12)
    (r2 : C.comp₁ db2' db1' = db12')
    (Φ₂ : C.Hom2 t2 t2') (Φ₁ : C.Hom2 t1 t1')
    (dΦ₂ : C.Hom2 db2 db2') (dΦ₁ : C.Hom2 db1 db1')
    (θ₁nat : C.Hom2 (C.comp₁ g0 db1) (C.comp₁ t1 f0))
    (η₁nat : C.Hom2 (C.comp₁ g0 db1') (C.comp₁ t1' f0))
    (θ₂nat : C.Hom2 (C.comp₁ h0 db2) (C.comp₁ t2 g0))
    (η₂nat : C.Hom2 (C.comp₁ h0 db2') (C.comp₁ t2' g0))
    (hpert1 : C.vcomp (C.hcomp Φ₁ (C.id₂ f0)) θ₁nat =
      C.vcomp η₁nat (C.hcomp (C.id₂ g0) dΦ₁))
    (hpert2 : C.vcomp (C.hcomp Φ₂ (C.id₂ g0)) θ₂nat =
      C.vcomp η₂nat (C.hcomp (C.id₂ h0) dΦ₂)) :
    C.vcomp (C.hcomp (C.hcomp Φ₂ Φ₁) (C.id₂ f0))
      (C.vcomp (C.eqToHom₂ p3)
        (C.vcomp (C.hcomp (C.id₂ t2) θ₁nat)
          (C.vcomp (C.eqToHom₂ p2)
            (C.vcomp (C.hcomp θ₂nat (C.id₂ db1)) (C.eqToHom₂ p1))))) =
    C.vcomp
      (C.vcomp (C.eqToHom₂ q3)
        (C.vcomp (C.hcomp (C.id₂ t2') η₁nat)
          (C.vcomp (C.eqToHom₂ q2)
            (C.vcomp (C.hcomp η₂nat (C.id₂ db1')) (C.eqToHom₂ q1)))))
      (C.hcomp (C.id₂ h0)
        (C.vcomp (C.eqToHom₂ r2)
          (C.vcomp (C.hcomp dΦ₂ dΦ₁) (C.eqToHom₂ r1.symm)))) := by
  subst r1; subst r2
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id, C.vcomp_assoc]
  have hstep0 : C.vcomp (C.hcomp (C.hcomp Φ₂ Φ₁) (C.id₂ f0)) (C.eqToHom₂ p3) =
      C.vcomp (C.eqToHom₂ q3) (C.hcomp Φ₂ (C.hcomp Φ₁ (C.id₂ f0))) := by
    rw [Diag2Cell.s2_hcomp_assoc_eq C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  have htop : C.vcomp (C.hcomp Φ₂ (C.hcomp Φ₁ (C.id₂ f0))) (C.hcomp (C.id₂ t2) θ₁nat) =
      C.vcomp (C.hcomp (C.id₂ t2') η₁nat) (C.hcomp Φ₂ (C.hcomp (C.id₂ g0) dΦ₁)) := by
    rw [C.interchange, C.vcomp_id, hpert1, C.interchange, C.id_vcomp]
  have hmid : C.vcomp (C.hcomp Φ₂ (C.hcomp (C.id₂ g0) dΦ₁)) (C.eqToHom₂ p2) =
      C.vcomp (C.eqToHom₂ q2) (C.hcomp (C.hcomp Φ₂ (C.id₂ g0)) dΦ₁) := by
    rw [Diag2Cell.s2_hcomp_assoc_right C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  have hbot : C.vcomp (C.hcomp (C.hcomp Φ₂ (C.id₂ g0)) dΦ₁) (C.hcomp θ₂nat (C.id₂ db1)) =
      C.vcomp (C.hcomp η₂nat (C.id₂ db1')) (C.hcomp (C.hcomp (C.id₂ h0) dΦ₂) dΦ₁) := by
    rw [C.interchange, C.vcomp_id, hpert2, C.interchange, C.id_vcomp]
  have hbot2 : C.vcomp (C.hcomp (C.hcomp (C.id₂ h0) dΦ₂) dΦ₁) (C.eqToHom₂ p1) =
      C.vcomp (C.eqToHom₂ q1) (C.hcomp (C.id₂ h0) (C.hcomp dΦ₂ dΦ₁)) := by
    rw [Diag2Cell.s2_hcomp_assoc_eq C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp Φ₂ Φ₁) _) (C.eqToHom₂ p3), hstep0, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp Φ₂ _) (C.hcomp (C.id₂ t2) _), htop, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp Φ₂ _) (C.eqToHom₂ p2), hmid, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp Φ₂ _) _) (C.hcomp θ₂nat _), hbot, C.vcomp_assoc]
  exact congrArg (C.vcomp _) hbot2

/-- Horizontal composition `Φ₂ ⋆ Φ₁` of 3-cells in `diagramGray Δ`. -/
def hcomp {Δ : DiagData} {a b : Δ.Obj} {F G H : Diag1Cell Δ a b}
    {θ₂ η₂ : Diag2Cell G H} {θ₁ η₁ : Diag2Cell F G}
    (Φ₂ : Diag3Cell θ₂ η₂) (Φ₁ : Diag3Cell θ₁ η₁) :
    Diag3Cell (θ₂.vcomp θ₁) (η₂.vcomp η₁) where
  app z := (Φ₂.app z).hcomp (Φ₁.app z)
  pert {z' z} k := Strict2Mod.ext fun x => by
    obtain ⟨p1, p2, p3, hθ⟩ := Diag2Cell.diag_vcomp_nat_app θ₂ θ₁ k x
    obtain ⟨q1, q2, q3, hη⟩ := Diag2Cell.diag_vcomp_nat_app η₂ η₁ k x
    change (Δ.K b z').vcomp ((Δ.K b z').hcomp ((Δ.K b z').hcomp ((Φ₂.app z').app ((Δ.D a k).mapObj x)) ((Φ₁.app z').app ((Δ.D a k).mapObj x))) ((Δ.K b z').id₂ ((F.nat k).app x)))
        (((θ₂.vcomp θ₁).nat k).app x) =
      (Δ.K b z').vcomp (((η₂.vcomp η₁).nat k).app x)
        ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((H.nat k).app x)) ((Δ.D b k).mapHom2 ((Δ.K b z).hcomp ((Φ₂.app z).app x) ((Φ₁.app z).app x))))
    erw [hθ, hη, (Δ.D b k).map_hcomp]
    exact s2_diag3_hcomp_pert (Δ.K b z')
      p1 p2 p3 q1 q2 q3
      ((Δ.D b k).map_comp₁ ((θ₂.app z).app x) ((θ₁.app z).app x)).symm
      ((Δ.D b k).map_comp₁ ((η₂.app z).app x) ((η₁.app z).app x)).symm
      ((Φ₂.app z').app ((Δ.D a k).mapObj x)) ((Φ₁.app z').app ((Δ.D a k).mapObj x))
      ((Δ.D b k).mapHom2 ((Φ₂.app z).app x)) ((Δ.D b k).mapHom2 ((Φ₁.app z).app x))
      ((θ₁.nat k).app x) ((η₁.nat k).app x) ((θ₂.nat k).app x) ((η₂.nat k).app x)
      (Φ₁.pert_app k x) (Φ₂.pert_app k x)

private theorem s2_diag3_whiskerL_pert (C : Strict2Cat)
    {a0 a1 a2 a3 a4 a5 : C.Obj}
    {gn1 : C.Hom a0 a1} {gf1 : C.Hom a1 a2} {gθ gη : C.Hom a2 a3}
    {gf2 : C.Hom a4 a3} {gn2 : C.Hom a5 a4}
    {gdbθ gdbη : C.Hom a1 a4} {gdcθ gdcη : C.Hom a0 a5}
    {gθf1 gηf1 gθf2 gηf2 : C.Hom a1 a3}
    (h1 : C.comp₁ gθ gf1 = gθf1) (h2 : C.comp₁ gη gf1 = gηf1)
    (h3 : C.comp₁ gf2 gdbθ = gθf2) (h4 : C.comp₁ gf2 gdbη = gηf2)
    (p1 : C.comp₁ (C.comp₁ gf2 gn2) gdcθ = C.comp₁ gf2 (C.comp₁ gn2 gdcθ))
    (p2 : C.comp₁ gf2 (C.comp₁ gdbθ gn1) = C.comp₁ gθf2 gn1)
    (p3 : C.comp₁ gθf1 gn1 = C.comp₁ gθ (C.comp₁ gf1 gn1))
    (q1 : C.comp₁ (C.comp₁ gf2 gn2) gdcη = C.comp₁ gf2 (C.comp₁ gn2 gdcη))
    (q2 : C.comp₁ gf2 (C.comp₁ gdbη gn1) = C.comp₁ gηf2 gn1)
    (q3 : C.comp₁ gηf1 gn1 = C.comp₁ gη (C.comp₁ gf1 gn1))
    (gΦ' : C.Hom2 gθ gη) (gdΦ : C.Hom2 gdbθ gdbη) (gdcΦ : C.Hom2 gdcθ gdcη)
    (gθnat : C.Hom2 gθf2 gθf1) (gηnat : C.Hom2 gηf2 gηf1)
    (gnatθ : C.Hom2 (C.comp₁ gn2 gdcθ) (C.comp₁ gdbθ gn1))
    (gnatη : C.Hom2 (C.comp₁ gn2 gdcη) (C.comp₁ gdbη gn1))
    (gΦf1 : C.Hom2 gθf1 gηf1) (gf2dΦ : C.Hom2 gθf2 gηf2)
    (hΦf1 : gΦf1 = C.vcomp (C.eqToHom₂ h2) (C.vcomp (C.hcomp gΦ' (C.id₂ gf1)) (C.eqToHom₂ h1.symm)))
    (hf2dΦ : gf2dΦ = C.vcomp (C.eqToHom₂ h4) (C.vcomp (C.hcomp (C.id₂ gf2) gdΦ) (C.eqToHom₂ h3.symm)))
    (hpert : C.vcomp gΦf1 gθnat = C.vcomp gηnat gf2dΦ)
    (hnat : C.vcomp (C.hcomp gdΦ (C.id₂ gn1)) gnatθ = C.vcomp gnatη (C.hcomp (C.id₂ gn2) gdcΦ)) :
    C.vcomp (C.hcomp gΦ' (C.id₂ (C.comp₁ gf1 gn1)))
      (C.vcomp (C.eqToHom₂ p3)
        (C.vcomp (C.hcomp gθnat (C.id₂ gn1))
          (C.vcomp (C.eqToHom₂ p2)
            (C.vcomp (C.hcomp (C.id₂ gf2) gnatθ) (C.eqToHom₂ p1))))) =
    C.vcomp
      (C.vcomp (C.eqToHom₂ q3)
        (C.vcomp (C.hcomp gηnat (C.id₂ gn1))
          (C.vcomp (C.eqToHom₂ q2)
            (C.vcomp (C.hcomp (C.id₂ gf2) gnatη) (C.eqToHom₂ q1)))))
      (C.hcomp (C.id₂ (C.comp₁ gf2 gn2)) gdcΦ) := by
  subst h1; subst h2; subst h3; subst h4; subst hΦf1; subst hf2dΦ
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id] at hpert
  have hstep1 : C.vcomp (C.hcomp gΦ' (C.id₂ (C.comp₁ gf1 gn1))) (C.eqToHom₂ p3) =
      C.vcomp (C.eqToHom₂ q3) (C.hcomp (C.hcomp gΦ' (C.id₂ gf1)) (C.id₂ gn1)) := by
    rw [← C.hcomp_id gf1 gn1, Diag2Cell.s2_hcomp_assoc_right C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  have hstep2 : C.vcomp (C.hcomp (C.hcomp gΦ' (C.id₂ gf1)) (C.id₂ gn1)) (C.hcomp gθnat (C.id₂ gn1)) =
      C.vcomp (C.hcomp gηnat (C.id₂ gn1)) (C.hcomp (C.hcomp (C.id₂ gf2) gdΦ) (C.id₂ gn1)) := by
    rw [← s2_hcomp_vcomp_id C, hpert, s2_hcomp_vcomp_id C]
  have hstep3 : C.vcomp (C.hcomp (C.hcomp (C.id₂ gf2) gdΦ) (C.id₂ gn1)) (C.eqToHom₂ p2) =
      C.vcomp (C.eqToHom₂ q2) (C.hcomp (C.id₂ gf2) (C.hcomp gdΦ (C.id₂ gn1))) := by
    rw [Diag2Cell.s2_hcomp_assoc_eq C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  have hstep4 : C.vcomp (C.hcomp (C.id₂ gf2) (C.hcomp gdΦ (C.id₂ gn1))) (C.hcomp (C.id₂ gf2) gnatθ) =
      C.vcomp (C.hcomp (C.id₂ gf2) gnatη) (C.hcomp (C.id₂ gf2) (C.hcomp (C.id₂ gn2) gdcΦ)) := by
    rw [← s2_hcomp_id_vcomp C, hnat, s2_hcomp_id_vcomp C]
  have hstep5 : C.vcomp (C.hcomp (C.id₂ gf2) (C.hcomp (C.id₂ gn2) gdcΦ)) (C.eqToHom₂ p1) =
      C.vcomp (C.eqToHom₂ q1) (C.hcomp (C.id₂ (C.comp₁ gf2 gn2)) gdcΦ) := by
    rw [← C.hcomp_id gf2 gn2, Diag2Cell.s2_hcomp_assoc_right C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp gΦ' _) (C.eqToHom₂ p3), hstep1, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp gΦ' _) _) (C.hcomp gθnat _), hstep2, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ gf2) _) _) (C.eqToHom₂ p2), hstep3, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ gf2) _) (C.hcomp (C.id₂ gf2) _), hstep4, C.vcomp_assoc]
  exact congrArg (C.vcomp _) hstep5

/-- Left whiskering `G ⋆_L Φ : G ⋆_L θ ⇛ G ⋆_L η` of a 3-cell in `diagramGray Δ`. -/
def whiskerL {Δ : DiagData} {a b c : Δ.Obj} (G : Diag1Cell Δ b c)
    {F₁ F₂ : Diag1Cell Δ a b} {θ η : Diag2Cell F₁ F₂} (Φ : Diag3Cell θ η) :
    Diag3Cell (θ.whiskerL G) (η.whiskerL G) where
  app z := (Φ.app z).whiskerL (G.app z)
  pert {z' z} k := Strict2Mod.ext fun x => by
    obtain ⟨p1, p2, p3, hθ⟩ := Diag2Cell.diag_whiskerL_nat_app G θ k x
    obtain ⟨q1, q2, q3, hη⟩ := Diag2Cell.diag_whiskerL_nat_app G η k x
    change (Δ.K c z').vcomp ((Δ.K c z').hcomp ((G.app z').mapHom2 ((Φ.app z').app ((Δ.D a k).mapObj x)))
          ((Δ.K c z').id₂ ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₁.nat k).app x)) ((G.nat k).app ((F₁.app z).mapObj x)))))
        (((θ.whiskerL G).nat k).app x) =
      (Δ.K c z').vcomp (((η.whiskerL G).nat k).app x)
        ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x)) ((G.nat k).app ((F₂.app z).mapObj x))))
          ((Δ.D c k).mapHom2 ((G.app z).mapHom2 ((Φ.app z).app x))))
    rw [hθ, hη]
    have hpertG := congrArg (G.app z').mapHom2 (Φ.pert_app k x)
    erw [(G.app z').map_vcomp, (G.app z').map_vcomp] at hpertG
    exact s2_diag3_whiskerL_pert (Δ.K c z')
      ((G.app z').map_comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((F₁.nat k).app x)).symm
      ((G.app z').map_comp₁ ((η.app z').app ((Δ.D a k).mapObj x)) ((F₁.nat k).app x)).symm
      ((G.app z').map_comp₁ ((F₂.nat k).app x) ((Δ.D b k).mapHom ((θ.app z).app x))).symm
      ((G.app z').map_comp₁ ((F₂.nat k).app x) ((Δ.D b k).mapHom ((η.app z).app x))).symm
      p1 p2 p3 q1 q2 q3
      ((G.app z').mapHom2 ((Φ.app z').app ((Δ.D a k).mapObj x)))
      ((G.app z').mapHom2 ((Δ.D b k).mapHom2 ((Φ.app z).app x)))
      ((Δ.D c k).mapHom2 ((G.app z).mapHom2 ((Φ.app z).app x)))
      ((G.app z').mapHom2 ((θ.nat k).app x))
      ((G.app z').mapHom2 ((η.nat k).app x))
      ((G.nat k).natHom ((θ.app z).app x))
      ((G.nat k).natHom ((η.app z).app x))
      ((G.app z').mapHom2 ((Δ.K b z').hcomp ((Φ.app z').app ((Δ.D a k).mapObj x)) ((Δ.K b z').id₂ ((F₁.nat k).app x))))
      ((G.app z').mapHom2 ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((F₂.nat k).app x)) ((Δ.D b k).mapHom2 ((Φ.app z).app x))))
      (by erw [(G.app z').map_hcomp, (G.app z').map_id₂])
      (by erw [(G.app z').map_hcomp, (G.app z').map_id₂]; rfl)
      hpertG
      ((G.nat k).nat_naturality ((Φ.app z).app x)).symm

private theorem s2_mod_natInv_naturality {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} (m : Strict2Mod θ η) {a b : A.Obj} (f : A.Hom a b) :
    B.vcomp (B.hcomp (m.app b) (B.id₂ (F.mapHom f))) (θ.natInv f) =
      B.vcomp (η.natInv f) (B.hcomp (B.id₂ (G.mapHom f)) (m.app a)) := by
  have h1 := congrArg (fun t => B.vcomp (η.natInv f) (B.vcomp t (θ.natInv f))) (m.naturality f)
  simp only [B.vcomp_assoc] at h1
  rw [← B.vcomp_assoc (η.natInv f) (η.natHom f), η.nat_inv_hom, B.id_vcomp,
      θ.nat_hom_inv, B.vcomp_id] at h1
  exact h1

private theorem s2_diag3_whiskerR_pert (C : Strict2Cat)
    {a0 a1 a2 a3 a4 a5 : C.Obj}
    {g1n : C.Hom a0 a1} {g1f : C.Hom a1 a2} {β' γ' : C.Hom a2 a3}
    {g2f : C.Hom a4 a3} {β'' γ'' : C.Hom a1 a4}
    {g2n : C.Hom a5 a4} {dcβ dcγ : C.Hom a0 a5}
    (p1 : C.comp₁ (C.comp₁ g2f g2n) dcβ = C.comp₁ g2f (C.comp₁ g2n dcβ))
    (p2 : C.comp₁ g2f (C.comp₁ β'' g1n) = C.comp₁ (C.comp₁ g2f β'') g1n)
    (p3 : C.comp₁ (C.comp₁ β' g1f) g1n = C.comp₁ β' (C.comp₁ g1f g1n))
    (q1 : C.comp₁ (C.comp₁ g2f g2n) dcγ = C.comp₁ g2f (C.comp₁ g2n dcγ))
    (q2 : C.comp₁ g2f (C.comp₁ γ'' g1n) = C.comp₁ (C.comp₁ g2f γ'') g1n)
    (q3 : C.comp₁ (C.comp₁ γ' g1f) g1n = C.comp₁ γ' (C.comp₁ g1f g1n))
    (Ψ' : C.Hom2 β' γ') (Ψ'' : C.Hom2 β'' γ'') (dcΨ : C.Hom2 dcβ dcγ)
    (βinv : C.Hom2 (C.comp₁ g2f β'') (C.comp₁ β' g1f))
    (γinv : C.Hom2 (C.comp₁ g2f γ'') (C.comp₁ γ' g1f))
    (βnat : C.Hom2 (C.comp₁ g2n dcβ) (C.comp₁ β'' g1n))
    (γnat : C.Hom2 (C.comp₁ g2n dcγ) (C.comp₁ γ'' g1n))
    (hinv : C.vcomp (C.hcomp Ψ' (C.id₂ g1f)) βinv = C.vcomp γinv (C.hcomp (C.id₂ g2f) Ψ''))
    (hpert : C.vcomp (C.hcomp Ψ'' (C.id₂ g1n)) βnat = C.vcomp γnat (C.hcomp (C.id₂ g2n) dcΨ)) :
    C.vcomp (C.hcomp Ψ' (C.id₂ (C.comp₁ g1f g1n)))
      (C.vcomp (C.eqToHom₂ p3)
        (C.vcomp (C.hcomp βinv (C.id₂ g1n))
          (C.vcomp (C.eqToHom₂ p2)
            (C.vcomp (C.hcomp (C.id₂ g2f) βnat) (C.eqToHom₂ p1))))) =
    C.vcomp
      (C.vcomp (C.eqToHom₂ q3)
        (C.vcomp (C.hcomp γinv (C.id₂ g1n))
          (C.vcomp (C.eqToHom₂ q2)
            (C.vcomp (C.hcomp (C.id₂ g2f) γnat) (C.eqToHom₂ q1)))))
      (C.hcomp (C.id₂ (C.comp₁ g2f g2n)) dcΨ) := by
  have hstep1 : C.vcomp (C.hcomp Ψ' (C.id₂ (C.comp₁ g1f g1n))) (C.eqToHom₂ p3) =
      C.vcomp (C.eqToHom₂ q3) (C.hcomp (C.hcomp Ψ' (C.id₂ g1f)) (C.id₂ g1n)) := by
    rw [← C.hcomp_id g1f g1n, Diag2Cell.s2_hcomp_assoc_right C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  have hstep2 : C.vcomp (C.hcomp (C.hcomp Ψ' (C.id₂ g1f)) (C.id₂ g1n)) (C.hcomp βinv (C.id₂ g1n)) =
      C.vcomp (C.hcomp γinv (C.id₂ g1n)) (C.hcomp (C.hcomp (C.id₂ g2f) Ψ'') (C.id₂ g1n)) := by
    rw [← s2_hcomp_vcomp_id C, hinv, s2_hcomp_vcomp_id C]
  have hstep3 : C.vcomp (C.hcomp (C.hcomp (C.id₂ g2f) Ψ'') (C.id₂ g1n)) (C.eqToHom₂ p2) =
      C.vcomp (C.eqToHom₂ q2) (C.hcomp (C.id₂ g2f) (C.hcomp Ψ'' (C.id₂ g1n))) := by
    rw [Diag2Cell.s2_hcomp_assoc_eq C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  have hstep4 : C.vcomp (C.hcomp (C.id₂ g2f) (C.hcomp Ψ'' (C.id₂ g1n))) (C.hcomp (C.id₂ g2f) βnat) =
      C.vcomp (C.hcomp (C.id₂ g2f) γnat) (C.hcomp (C.id₂ g2f) (C.hcomp (C.id₂ g2n) dcΨ)) := by
    rw [← s2_hcomp_id_vcomp C, hpert, s2_hcomp_id_vcomp C]
  have hstep5 : C.vcomp (C.hcomp (C.id₂ g2f) (C.hcomp (C.id₂ g2n) dcΨ)) (C.eqToHom₂ p1) =
      C.vcomp (C.eqToHom₂ q1) (C.hcomp (C.id₂ (C.comp₁ g2f g2n)) dcΨ) := by
    rw [← C.hcomp_id g2f g2n, Diag2Cell.s2_hcomp_assoc_right C]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, Strict2CatCore.eqToHom₂_refl, C.vcomp_id]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp Ψ' _) (C.eqToHom₂ p3), hstep1, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp Ψ' _) _) (C.hcomp βinv _), hstep2, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ g2f) _) _) (C.eqToHom₂ p2), hstep3, C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ g2f) _) (C.hcomp (C.id₂ g2f) _), hstep4, C.vcomp_assoc]
  exact congrArg (C.vcomp _) hstep5

/-- Right whiskering `Ψ ⋆_R F : β ⋆_R F ⇛ γ ⋆_R F` of a 3-cell in `diagramGray Δ`. -/
def whiskerR {Δ : DiagData} {a b c : Δ.Obj} {G₁ G₂ : Diag1Cell Δ b c}
    {β γ : Diag2Cell G₁ G₂} (Ψ : Diag3Cell β γ) (F : Diag1Cell Δ a b) :
    Diag3Cell (β.whiskerR F) (γ.whiskerR F) where
  app z := (Ψ.app z).whiskerR (F.app z)
  pert {z' z} k := Strict2Mod.ext fun x => by
    obtain ⟨p1, p2, p3, hβ⟩ := Diag2Cell.diag_whiskerR_nat_app β F k x
    obtain ⟨q1, q2, q3, hγ⟩ := Diag2Cell.diag_whiskerR_nat_app γ F k x
    change (Δ.K c z').vcomp ((Δ.K c z').hcomp ((Ψ.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x)))
          ((Δ.K c z').id₂ ((Δ.K c z').comp₁ ((G₁.app z').mapHom ((F.nat k).app x)) ((G₁.nat k).app ((F.app z).mapObj x)))))
        (((β.whiskerR F).nat k).app x) =
      (Δ.K c z').vcomp (((γ.whiskerR F).nat k).app x)
        ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x)) ((G₂.nat k).app ((F.app z).mapObj x))))
          ((Δ.D c k).mapHom2 ((Ψ.app z).app ((F.app z).mapObj x))))
    rw [hβ, hγ]
    exact s2_diag3_whiskerR_pert (Δ.K c z')
      p1 p2 p3 q1 q2 q3
      ((Ψ.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x)))
      ((Ψ.app z').app ((Δ.D b k).mapObj ((F.app z).mapObj x)))
      ((Δ.D c k).mapHom2 ((Ψ.app z).app ((F.app z).mapObj x)))
      ((β.app z').natInv ((F.nat k).app x))
      ((γ.app z').natInv ((F.nat k).app x))
      ((β.nat k).app ((F.app z).mapObj x))
      ((γ.nat k).app ((F.app z).mapObj x))
      (s2_mod_natInv_naturality (Ψ.app z') ((F.nat k).app x))
      (Ψ.pert_app k ((F.app z).mapObj x))

private theorem s2_inter_pert_core {A B : Strict2Cat} {G₁ G₂ : Strict2Functor A B}
    (β : Strict2PsNat G₁ G₂)
    {w x y z : A.Obj} {g₂ : A.Hom x z} {f₂ : A.Hom w x} {g₁ : A.Hom y z} {f₁ : A.Hom w y}
    (u : A.Hom2 (A.comp₁ g₂ f₂) (A.comp₁ g₁ f₁)) :
    B.vcomp (B.hcomp (β.natHom g₁) (B.id₂ (G₁.mapHom f₁)))
      (B.vcomp (B.eqToHom₂ ((B.assoc₁ (β.app z) (G₁.mapHom g₁) (G₁.mapHom f₁)).trans (congrArg (B.comp₁ (β.app z)) (G₁.map_comp₁ g₁ f₁).symm)).symm)
        (B.vcomp (B.hcomp (B.id₂ (β.app z)) (G₁.mapHom2 u))
          (B.vcomp (B.eqToHom₂ ((B.assoc₁ (β.app z) (G₁.mapHom g₂) (G₁.mapHom f₂)).trans (congrArg (B.comp₁ (β.app z)) (G₁.map_comp₁ g₂ f₂).symm)))
            (B.vcomp (B.hcomp (β.natInv g₂) (B.id₂ (G₁.mapHom f₂)))
              (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₂) (β.app x) (G₁.mapHom f₂)).symm))))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₁) (β.app y) (G₁.mapHom f₁)).symm)
      (B.vcomp (B.hcomp (B.id₂ (G₂.mapHom g₁)) (β.natInv f₁))
        (B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (β.app w)) (G₂.map_comp₁ g₁ f₁)).trans (B.assoc₁ (G₂.mapHom g₁) (G₂.mapHom f₁) (β.app w))))
          (B.vcomp (B.hcomp (G₂.mapHom2 u) (B.id₂ (β.app w)))
            (B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (β.app w)) (G₂.map_comp₁ g₂ f₂)).trans (B.assoc₁ (G₂.mapHom g₂) (G₂.mapHom f₂) (β.app w))).symm)
              (B.hcomp (B.id₂ (G₂.mapHom g₂)) (β.natHom f₂)))))) := by
  have h1 := β.nat_comp g₁ f₁
  have h2 := β.nat_comp g₂ f₂
  have hnat := β.nat_naturality u
  have h1' : B.vcomp (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₁) (β.app y) (G₁.mapHom f₁)).symm)
      (B.vcomp (B.hcomp (B.id₂ (G₂.mapHom g₁)) (β.natInv f₁))
        (B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (β.app w)) (G₂.map_comp₁ g₁ f₁)).trans (B.assoc₁ (G₂.mapHom g₁) (G₂.mapHom f₁) (β.app w))))
          (β.natHom (A.comp₁ g₁ f₁)))) =
      B.vcomp (B.hcomp (β.natHom g₁) (B.id₂ (G₁.mapHom f₁)))
        (B.eqToHom₂ ((B.assoc₁ (β.app z) (G₁.mapHom g₁) (G₁.mapHom f₁)).trans (congrArg (B.comp₁ (β.app z)) (G₁.map_comp₁ g₁ f₁).symm)).symm) := by
    have hc := congrArg (fun t =>
      B.vcomp (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₁) (β.app y) (G₁.mapHom f₁)).symm)
        (B.vcomp (B.hcomp (B.id₂ (G₂.mapHom g₁)) (β.natInv f₁))
          (B.vcomp t (B.eqToHom₂ ((B.assoc₁ (β.app z) (G₁.mapHom g₁) (G₁.mapHom f₁)).trans (congrArg (B.comp₁ (β.app z)) (G₁.map_comp₁ g₁ f₁).symm)).symm)))) h1
    simp only [B.vcomp_assoc] at hc
    rw [s2_eqToHom₂_symm_right B, B.vcomp_id,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (G₂.mapHom g₁)) (β.natInv f₁)) (B.hcomp (B.id₂ (G₂.mapHom g₁)) (β.natHom f₁)),
        ← s2_hcomp_id_vcomp B, β.nat_inv_hom, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), s2_eqToHom₂_symm_left B, B.id_vcomp] at hc
    exact hc
  have h2' : B.vcomp (β.natHom (A.comp₁ g₂ f₂))
      (B.vcomp (B.eqToHom₂ ((B.assoc₁ (β.app z) (G₁.mapHom g₂) (G₁.mapHom f₂)).trans (congrArg (B.comp₁ (β.app z)) (G₁.map_comp₁ g₂ f₂).symm)))
        (B.vcomp (B.hcomp (β.natInv g₂) (B.id₂ (G₁.mapHom f₂)))
          (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₂) (β.app x) (G₁.mapHom f₂)).symm))) =
      B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (β.app w)) (G₂.map_comp₁ g₂ f₂)).trans (B.assoc₁ (G₂.mapHom g₂) (G₂.mapHom f₂) (β.app w))).symm)
        (B.hcomp (B.id₂ (G₂.mapHom g₂)) (β.natHom f₂)) := by
    have hc := congrArg (fun t =>
      B.vcomp (B.eqToHom₂ ((congrArg (fun s => B.comp₁ s (β.app w)) (G₂.map_comp₁ g₂ f₂)).trans (B.assoc₁ (G₂.mapHom g₂) (G₂.mapHom f₂) (β.app w))).symm)
        (B.vcomp t (B.vcomp (B.hcomp (β.natInv g₂) (B.id₂ (G₁.mapHom f₂)))
          (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₂) (β.app x) (G₁.mapHom f₂)).symm)))) h2
    simp only [B.vcomp_assoc] at hc
    rw [← B.vcomp_assoc (B.eqToHom₂ _) (B.eqToHom₂ _), s2_eqToHom₂_symm_left B, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (β.natHom g₂) (B.id₂ (G₁.mapHom f₂))),
        ← s2_hcomp_vcomp_id B, β.nat_hom_inv, B.hcomp_id, B.id_vcomp,
        s2_eqToHom₂_symm_right B, B.vcomp_id] at hc
    exact hc
  have hA := congrArg (fun t =>
    B.vcomp (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₁) (β.app y) (G₁.mapHom f₁)).symm)
      (B.vcomp (B.hcomp (B.id₂ (G₂.mapHom g₁)) (β.natInv f₁))
        (B.vcomp (B.eqToHom₂ ((congrArg (fun s => B.comp₁ s (β.app w)) (G₂.map_comp₁ g₁ f₁)).trans (B.assoc₁ (G₂.mapHom g₁) (G₂.mapHom f₁) (β.app w))))
          (B.vcomp t
            (B.vcomp (B.eqToHom₂ ((B.assoc₁ (β.app z) (G₁.mapHom g₂) (G₁.mapHom f₂)).trans (congrArg (B.comp₁ (β.app z)) (G₁.map_comp₁ g₂ f₂).symm)))
              (B.vcomp (B.hcomp (β.natInv g₂) (B.id₂ (G₁.mapHom f₂)))
                (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₂) (β.app x) (G₁.mapHom f₂)).symm))))))) hnat
  simp only [B.vcomp_assoc] at hA
  rw [← B.vcomp_assoc (B.eqToHom₂ ((congrArg (fun s => B.comp₁ s (β.app w)) (G₂.map_comp₁ g₁ f₁)).trans (B.assoc₁ (G₂.mapHom g₁) (G₂.mapHom f₁) (β.app w)))) (β.natHom (A.comp₁ g₁ f₁)),
      ← B.vcomp_assoc (B.hcomp (B.id₂ (G₂.mapHom g₁)) (β.natInv f₁)),
      ← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (G₂.mapHom g₁) (β.app y) (G₁.mapHom f₁)).symm),
      h1'] at hA
  rw [h2'] at hA
  simp only [B.vcomp_assoc] at hA
  exact hA

/-- Pure `Strict2Cat` grid-reassociation helper for `Diag3Cell.inter.pert`, keeping
`isDefEq` completely abstract over `C : Strict2Cat` to avoid heartbeat blowup. -/
private theorem s2_diag_inter_pert (C : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : C.Obj}
    {g₁f₁ : C.Hom x4 x8} {g₁n₁ : C.Hom x1 x4}
    {g₁f₂ : C.Hom x5 x9} {g₁n₂ : C.Hom x2 x5}
    {g₂f₁ : C.Hom x6 x10} {g₂n₁ : C.Hom x3 x6}
    {g₂f₂ : C.Hom x7 x11} {g₂n₂ : C.Hom x0 x7}
    {β₁' : C.Hom x4 x6} {β₂' : C.Hom x5 x7} {βy' : C.Hom x8 x10} {βz' : C.Hom x9 x11}
    {g₁α' : C.Hom x8 x9} {g₂α' : C.Hom x10 x11}
    {g₁dbα : C.Hom x4 x5} {g₂dbα : C.Hom x6 x7}
    {dcg₁α : C.Hom x1 x2} {dcg₂α : C.Hom x3 x0}
    {dcβ₁ : C.Hom x1 x3} {dcβ₂ : C.Hom x2 x0}
    {dc_src dc_tgt : C.Hom x1 x0}
    {g₁c₁ : C.Hom x4 x9} {g₁c₂ : C.Hom x4 x9}
    {g₂c₁ : C.Hom x6 x11} {g₂c₂ : C.Hom x6 x11}
    {g₁k₁ : C.Hom x1 x8} {g₂k₂ : C.Hom x0 x11}
    {mSrcR1 mSrcR2 : C.Hom x2 x11} {mSrcL1 mSrcL2 : C.Hom x1 x9}
    {mTgtL1 mTgtL2 : C.Hom x3 x11} {mTgtR1 mTgtR2 : C.Hom x1 x10}
    (hg₁c₁ : g₁c₁ = C.comp₁ g₁α' g₁f₁) (hg₁c₂ : g₁c₂ = C.comp₁ g₁f₂ g₁dbα)
    (hg₂c₁ : g₂c₁ = C.comp₁ g₂α' g₂f₁) (hg₂c₂ : g₂c₂ = C.comp₁ g₂f₂ g₂dbα)
    (hg₁k₁ : g₁k₁ = C.comp₁ g₁f₁ g₁n₁) (hg₂k₂ : g₂k₂ = C.comp₁ g₂f₂ g₂n₂)
    (hdc1 : dc_src = C.comp₁ dcβ₂ dcg₁α) (hdc2 : dc_tgt = C.comp₁ dcg₂α dcβ₁)
    (natHom_α' : C.Hom2 (C.comp₁ βz' g₁α') (C.comp₁ g₂α' βy'))
    (G₁'_αnat : C.Hom2 g₁c₂ g₁c₁)
    (G₁nat_α : C.Hom2 (C.comp₁ g₁n₂ dcg₁α) (C.comp₁ g₁dbα g₁n₁))
    (β'_natInv_F₂ : C.Hom2 (C.comp₁ g₂f₂ β₂') (C.comp₁ βz' g₁f₂))
    (βnat_F₂ : C.Hom2 (C.comp₁ g₂n₂ dcβ₂) (C.comp₁ β₂' g₁n₂))
    (G₂'_αnat : C.Hom2 g₂c₂ g₂c₁)
    (G₂nat_α : C.Hom2 (C.comp₁ g₂n₂ dcg₂α) (C.comp₁ g₂dbα g₂n₁))
    (β'_natInv_F₁ : C.Hom2 (C.comp₁ g₂f₁ β₁') (C.comp₁ βy' g₁f₁))
    (βnat_F₁ : C.Hom2 (C.comp₁ g₂n₁ dcβ₁) (C.comp₁ β₁' g₁n₁))
    (β'_natHom_Dbα : C.Hom2 (C.comp₁ β₂' g₁dbα) (C.comp₁ g₂dbα β₁'))
    (Dc_β_α : C.Hom2 dc_src dc_tgt)
    (a1 : C.comp₁ g₂k₂ dc_src = C.comp₁ mSrcR1 dcg₁α) (a2 : C.comp₁ mSrcR2 dcg₁α = C.comp₁ βz' mSrcL1) (a3 : C.comp₁ βz' mSrcL2 = C.comp₁ (C.comp₁ βz' g₁α') g₁k₁)
    (b1 : mSrcR1 = C.comp₁ g₂f₂ (C.comp₁ g₂n₂ dcβ₂)) (b2 : C.comp₁ g₂f₂ (C.comp₁ β₂' g₁n₂) = C.comp₁ (C.comp₁ g₂f₂ β₂') g₁n₂) (b3 : C.comp₁ (C.comp₁ βz' g₁f₂) g₁n₂ = mSrcR2)
    (c1 : mSrcL1 = C.comp₁ g₁f₂ (C.comp₁ g₁n₂ dcg₁α)) (c2 : C.comp₁ g₁f₂ (C.comp₁ g₁dbα g₁n₁) = C.comp₁ g₁c₂ g₁n₁) (c3 : C.comp₁ g₁c₁ g₁n₁ = mSrcL2)
    (d1 : C.comp₁ g₂k₂ dc_tgt = C.comp₁ mTgtL1 dcβ₁) (d2 : C.comp₁ mTgtL2 dcβ₁ = C.comp₁ g₂α' mTgtR1) (d3 : C.comp₁ g₂α' mTgtR2 = C.comp₁ (C.comp₁ g₂α' βy') g₁k₁)
    (e1 : mTgtL1 = C.comp₁ g₂f₂ (C.comp₁ g₂n₂ dcg₂α)) (e2 : C.comp₁ g₂f₂ (C.comp₁ g₂dbα g₂n₁) = C.comp₁ g₂c₂ g₂n₁) (e3 : C.comp₁ g₂c₁ g₂n₁ = mTgtL2)
    (q1 : mTgtR1 = C.comp₁ g₂f₁ (C.comp₁ g₂n₁ dcβ₁)) (q2 : C.comp₁ g₂f₁ (C.comp₁ β₁' g₁n₁) = C.comp₁ (C.comp₁ g₂f₁ β₁') g₁n₁) (q3 : C.comp₁ (C.comp₁ βy' g₁f₁) g₁n₁ = mTgtR2)
    (hCore :
      C.vcomp (C.hcomp natHom_α' (C.id₂ g₁f₁))
        (C.vcomp (C.eqToHom₂ ((C.assoc₁ βz' g₁α' g₁f₁).trans (congrArg (C.comp₁ βz') hg₁c₁.symm)).symm)
          (C.vcomp (C.hcomp (C.id₂ βz') G₁'_αnat)
            (C.vcomp (C.eqToHom₂ ((C.assoc₁ βz' g₁f₂ g₁dbα).trans (congrArg (C.comp₁ βz') hg₁c₂.symm)))
              (C.vcomp (C.hcomp β'_natInv_F₂ (C.id₂ g₁dbα))
                (C.eqToHom₂ (C.assoc₁ g₂f₂ β₂' g₁dbα).symm))))) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ g₂α' βy' g₁f₁).symm)
        (C.vcomp (C.hcomp (C.id₂ g₂α') β'_natInv_F₁)
          (C.vcomp (C.eqToHom₂ ((congrArg (fun t => C.comp₁ t β₁') hg₂c₁).trans (C.assoc₁ g₂α' g₂f₁ β₁')))
            (C.vcomp (C.hcomp G₂'_αnat (C.id₂ β₁'))
              (C.vcomp (C.eqToHom₂ ((congrArg (fun t => C.comp₁ t β₁') hg₂c₂).trans (C.assoc₁ g₂f₂ g₂dbα β₁')).symm)
                (C.hcomp (C.id₂ g₂f₂) β'_natHom_Dbα))))))
    (hNat :
      C.vcomp (C.eqToHom₂ (C.assoc₁ g₂dbα β₁' g₁n₁))
        (C.vcomp (C.hcomp β'_natHom_Dbα (C.id₂ g₁n₁))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ β₂' g₁dbα g₁n₁).symm)
            (C.vcomp (C.hcomp (C.id₂ β₂') G₁nat_α)
              (C.vcomp (C.eqToHom₂ (C.assoc₁ β₂' g₁n₂ dcg₁α))
                (C.hcomp βnat_F₂ (C.id₂ dcg₁α)))))) =
      C.vcomp (C.hcomp (C.id₂ g₂dbα) βnat_F₁)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ g₂dbα g₂n₁ dcβ₁))
          (C.vcomp (C.hcomp G₂nat_α (C.id₂ dcβ₁))
            (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ g₂n₂) hdc2).trans (C.assoc₁ g₂n₂ dcg₂α dcβ₁).symm))
              (C.vcomp (C.hcomp (C.id₂ g₂n₂) Dc_β_α)
                (C.eqToHom₂ ((C.assoc₁ g₂n₂ dcβ₂ dcg₁α).trans (congrArg (C.comp₁ g₂n₂) hdc1.symm)))))))) :
    C.vcomp (C.hcomp natHom_α' (C.id₂ g₁k₁))
      (C.vcomp (C.eqToHom₂ a3)
        (C.vcomp (C.hcomp (C.id₂ βz')
          (C.vcomp (C.eqToHom₂ c3)
            (C.vcomp (C.hcomp G₁'_αnat (C.id₂ g₁n₁))
              (C.vcomp (C.eqToHom₂ c2)
                (C.vcomp (C.hcomp (C.id₂ g₁f₂) G₁nat_α)
                  (C.eqToHom₂ c1))))))
          (C.vcomp (C.eqToHom₂ a2)
            (C.vcomp (C.hcomp
              (C.vcomp (C.eqToHom₂ b3)
                (C.vcomp (C.hcomp β'_natInv_F₂ (C.id₂ g₁n₂))
                  (C.vcomp (C.eqToHom₂ b2)
                    (C.vcomp (C.hcomp (C.id₂ g₂f₂) βnat_F₂)
                      (C.eqToHom₂ b1)))))
              (C.id₂ dcg₁α))
              (C.eqToHom₂ a1))))) =
    C.vcomp
      (C.vcomp (C.eqToHom₂ d3)
        (C.vcomp (C.hcomp (C.id₂ g₂α')
          (C.vcomp (C.eqToHom₂ q3)
            (C.vcomp (C.hcomp β'_natInv_F₁ (C.id₂ g₁n₁))
              (C.vcomp (C.eqToHom₂ q2)
                (C.vcomp (C.hcomp (C.id₂ g₂f₁) βnat_F₁)
                  (C.eqToHom₂ q1))))))
          (C.vcomp (C.eqToHom₂ d2)
            (C.vcomp (C.hcomp
              (C.vcomp (C.eqToHom₂ e3)
                (C.vcomp (C.hcomp G₂'_αnat (C.id₂ g₂n₁))
                  (C.vcomp (C.eqToHom₂ e2)
                    (C.vcomp (C.hcomp (C.id₂ g₂f₂) G₂nat_α)
                      (C.eqToHom₂ e1)))))
              (C.id₂ dcβ₁))
              (C.eqToHom₂ d1)))))
      (C.hcomp (C.id₂ g₂k₂) Dc_β_α) := by
  subst hg₁c₁; subst hg₁c₂; subst hg₂c₁; subst hg₂c₂; subst hg₁k₁; subst hg₂k₂; subst hdc1; subst hdc2
  simp only [s2_hcomp_id_vcomp C, s2_hcomp_vcomp_id C, s2_hcomp_id_eqToHom₂ C,
    s2_hcomp_eqToHom₂_id C, C.vcomp_assoc]
  -- Step 1: normalize top of LHS so `hCore` applies
  rw [← C.hcomp_id g₁f₁ g₁n₁,
      Diag2Cell.s2_hcomp_assoc_right C natHom_α' (C.id₂ g₁f₁) (C.id₂ g₁n₁),
      Diag2Cell.s2_hcomp_assoc_right C (C.id₂ βz') G₁'_αnat (C.id₂ g₁n₁),
      Diag2Cell.s2_hcomp_assoc_right C (C.id₂ βz') (C.id₂ g₁f₂) G₁nat_α,
      Diag2Cell.s2_hcomp_assoc_eq C β'_natInv_F₂ (C.id₂ g₁n₂) (C.id₂ dcg₁α),
      C.hcomp_id g₁n₂ dcg₁α, C.hcomp_id βz' g₁f₂]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp]
  -- Swap `id (βz' ∘ g₁f₂) ⋆ G₁nat_α` past `β'_natInv_F₂ ⋆ id (g₁n₂ ∘ dcg₁α)`
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ βz' g₁f₂)) G₁nat_α),
      ← Diag2Cell.s2_hcomp_swap C β'_natInv_F₂ G₁nat_α, C.vcomp_assoc,
      ← C.hcomp_id g₁dbα g₁n₁,
      Diag2Cell.s2_hcomp_assoc_right C β'_natInv_F₂ (C.id₂ g₁dbα) (C.id₂ g₁n₁)]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  -- Step 2: normalize top of RHS
  rw [Diag2Cell.s2_hcomp_assoc_right C (C.id₂ g₂α') β'_natInv_F₁ (C.id₂ g₁n₁),
      Diag2Cell.s2_hcomp_assoc_eq C G₂'_αnat (C.id₂ g₂n₁) (C.id₂ dcβ₁),
      C.hcomp_id g₂n₁ dcβ₁,
      Diag2Cell.s2_hcomp_assoc_right C (C.id₂ g₂α') (C.id₂ g₂f₁) βnat_F₁,
      C.hcomp_id g₂α' g₂f₁]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp]
  -- Swap `id (g₂α' ∘ g₂f₁) ⋆ βnat_F₁` past `G₂'_αnat ⋆ id (g₂n₁ ∘ dcβ₁)`
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ g₂α' g₂f₁)) βnat_F₁),
      ← Diag2Cell.s2_hcomp_swap C G₂'_αnat βnat_F₁, C.vcomp_assoc,
      ← C.hcomp_id β₁' g₁n₁,
      Diag2Cell.s2_hcomp_assoc_right C G₂'_αnat (C.id₂ β₁') (C.id₂ g₁n₁)]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  -- Step 3: apply `hCore` whiskered by `id₂ g₁n₁` on LHS
  have hCoreW := congrArg (fun t => C.hcomp t (C.id₂ g₁n₁)) hCore
  simp only [s2_hcomp_vcomp_id C, s2_hcomp_eqToHom₂_id C] at hCoreW
  repeat erw [s2_eqToHom₂_vcomp_assoc C] at hCoreW
  repeat erw [s2_eqToHom₂_vcomp_left C] at hCoreW
  have hSplit6 : ∀ {u w : C.Hom x1 x11} (h : u = w)
      (h1 : u = C.comp₁ (C.comp₁ g₂f₂ (C.comp₁ β₂' g₁dbα)) g₁n₁)
      (h2 : C.comp₁ (C.comp₁ g₂f₂ (C.comp₁ β₂' g₁dbα)) g₁n₁ = w),
      C.eqToHom₂ h = C.vcomp (C.eqToHom₂ h2) (C.eqToHom₂ h1) := fun h h1 h2 => by
    rw [s2_eqToHom₂_vcomp_left C]
  have hMid1 : C.comp₁ (C.comp₁ g₂f₂ β₂') (C.comp₁ g₁dbα g₁n₁) =
      C.comp₁ (C.comp₁ g₂f₂ (C.comp₁ β₂' g₁dbα)) g₁n₁ := by
    rw [← C.assoc₁, C.assoc₁ g₂f₂]
  have hMid2 : C.comp₁ (C.comp₁ g₂f₂ (C.comp₁ β₂' g₁dbα)) g₁n₁ =
      C.comp₁ (C.comp₁ (C.comp₁ g₂f₂ β₂') g₁dbα) g₁n₁ :=
    congrArg (fun t => C.comp₁ t g₁n₁) (C.assoc₁ g₂f₂ β₂' g₁dbα).symm
  have hShift : ∀ {f0 f1 f2 f3 f4 f5 f6 f7 f8 : C.Hom x1 x11}
      (a0 : C.Hom2 f7 f8) (a1 : C.Hom2 f6 f7) (a2 : C.Hom2 f5 f6) (a3 : C.Hom2 f4 f5)
      (a4 : C.Hom2 f3 f4) (a5 : C.Hom2 f2 f3) (a6 : C.Hom2 f1 f2)
      (rest : C.Hom2 f0 f1),
      C.vcomp a0 (C.vcomp a1 (C.vcomp a2 (C.vcomp a3 (C.vcomp a4 (C.vcomp a5 (C.vcomp a6 rest)))))) =
      C.vcomp a0 (C.vcomp (C.vcomp a1 (C.vcomp a2 (C.vcomp a3 (C.vcomp a4 (C.vcomp a5 a6))))) rest) := by
    intro _ _ _ _ _ _ _ _ _ a0 a1 a2 a3 a4 a5 a6 rest
    simp only [C.vcomp_assoc]
  rw [hSplit6 _ hMid1 hMid2, C.vcomp_assoc (C.eqToHom₂ hMid2)]
  rw [hShift]
  erw [hCoreW]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  -- First 2 blocks now match identically on LHS and RHS!
  congr 1; congr 1; congr 1; congr 1
  -- Step 4: reassociate remaining tail into `id₂ g₂f₂ ⋆ (...)` and close with `hNat`!
  rw [Diag2Cell.s2_hcomp_assoc_eq C (C.id₂ g₂f₂) β'_natHom_Dbα (C.id₂ g₁n₁),
      ← C.hcomp_id g₂f₂ β₂',
      Diag2Cell.s2_hcomp_assoc_eq C (C.id₂ g₂f₂) (C.id₂ β₂') G₁nat_α,
      Diag2Cell.s2_hcomp_assoc_eq C (C.id₂ g₂f₂) βnat_F₂ (C.id₂ dcg₁α),
      ← C.hcomp_id g₂f₂ g₂dbα,
      Diag2Cell.s2_hcomp_assoc_eq C (C.id₂ g₂f₂) (C.id₂ g₂dbα) βnat_F₁,
      Diag2Cell.s2_hcomp_assoc_eq C (C.id₂ g₂f₂) G₂nat_α (C.id₂ dcβ₁),
      ← C.hcomp_id g₂f₂ g₂n₂,
      Diag2Cell.s2_hcomp_assoc_eq C (C.id₂ g₂f₂) (C.id₂ g₂n₂) Dc_β_α]
  simp only [C.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc C]
  repeat erw [s2_eqToHom₂_vcomp_left C]
  have hNatW := congrArg (fun t => C.hcomp (C.id₂ g₂f₂) t) hNat
  simp only [s2_hcomp_id_vcomp C, s2_hcomp_id_eqToHom₂ C] at hNatW
  repeat erw [s2_eqToHom₂_vcomp_assoc C] at hNatW
  repeat erw [s2_eqToHom₂_vcomp_left C] at hNatW
  have hL : C.comp₁ g₂f₂ (C.comp₁ g₂dbα (C.comp₁ β₁' g₁n₁)) =
      C.comp₁ (C.comp₁ (C.comp₁ g₂f₂ g₂dbα) β₁') g₁n₁ := by
    rw [← C.assoc₁, ← C.assoc₁]
  have hR : C.comp₁ (C.comp₁ g₂f₂ g₂n₂) (C.comp₁ dcβ₂ dcg₁α) =
      C.comp₁ g₂f₂ (C.comp₁ (C.comp₁ g₂n₂ dcβ₂) dcg₁α) := by
    rw [C.assoc₁, ← C.assoc₁ g₂n₂]
  have hFin := congrArg (fun t => C.vcomp (C.eqToHom₂ hL) (C.vcomp t (C.eqToHom₂ hR))) hNatW
  simp only [C.vcomp_assoc] at hFin
  repeat erw [s2_eqToHom₂_vcomp_assoc C] at hFin
  repeat erw [s2_eqToHom₂_vcomp_left C] at hFin
  exact hFin

/-- Canonical forward Gray interchanger `Σ_{β, α}` in `diagramGray Δ`. -/
def inter {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} {F₁ F₂ : Diag1Cell Δ a b}
    (β : Diag2Cell G₁ G₂) (α : Diag2Cell F₁ F₂) :
    Diag3Cell ((β.whiskerR F₂).vcomp (α.whiskerL G₁))
              ((α.whiskerL G₂).vcomp (β.whiskerR F₁)) where
  app z := Strict2Mod.inter (β.app z) (α.app z)
  pert {z' z} k := Strict2Mod.ext fun x => by
    obtain ⟨a1, a2, a3, hSrc⟩ := Diag2Cell.diag_vcomp_nat_app (β.whiskerR F₂) (α.whiskerL G₁) k x
    obtain ⟨b1, b2, b3, hSrcR⟩ := Diag2Cell.diag_whiskerR_nat_app β F₂ k x
    obtain ⟨c1, c2, c3, hSrcL⟩ := Diag2Cell.diag_whiskerL_nat_app G₁ α k x
    obtain ⟨d1, d2, d3, hTgt⟩ := Diag2Cell.diag_vcomp_nat_app (α.whiskerL G₂) (β.whiskerR F₁) k x
    obtain ⟨e1, e2, e3, hTgtL⟩ := Diag2Cell.diag_whiskerL_nat_app G₂ α k x
    obtain ⟨q1, q2, q3, hTgtR⟩ := Diag2Cell.diag_whiskerR_nat_app β F₁ k x
    have hCore := s2_inter_pert_core (β.app z') ((α.nat k).app x)
    have hNat := (β.nat k).naturality ((α.app z).app x)
    dsimp only [Strict2PsNat.vcomp, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR, Strict2Functor.comp] at hNat
    simp only [s2_hcomp_id_vcomp (Δ.K c z'), s2_hcomp_id_eqToHom₂ (Δ.K c z'), (Δ.K c z').vcomp_assoc] at hNat
    repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K c z')] at hNat
    repeat erw [s2_eqToHom₂_vcomp_left (Δ.K c z')] at hNat
    change (Δ.K c z').vcomp ((Δ.K c z').hcomp ((β.app z').natHom ((α.app z').app ((Δ.D a k).mapObj x)))
          ((Δ.K c z').id₂ ((Δ.K c z').comp₁ ((G₁.app z').mapHom ((F₁.nat k).app x)) ((G₁.nat k).app ((F₁.app z).mapObj x)))))
        ((((β.whiskerR F₂).vcomp (α.whiskerL G₁)).nat k).app x) =
      (Δ.K c z').vcomp ((((α.whiskerL G₂).vcomp (β.whiskerR F₁)).nat k).app x)
        ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F₂.nat k).app x)) ((G₂.nat k).app ((F₂.app z).mapObj x))))
          ((Δ.D c k).mapHom2 ((β.app z).natHom ((α.app z).app x))))
    rw [hSrc, hSrcR, hSrcL, hTgt, hTgtL, hTgtR]
    exact s2_diag_inter_pert (Δ.K c z')
      ((G₁.app z').map_comp₁ ((α.app z').app ((Δ.D a k).mapObj x)) ((F₁.nat k).app x))
      ((G₁.app z').map_comp₁ ((F₂.nat k).app x) ((Δ.D b k).mapHom ((α.app z).app x)))
      ((G₂.app z').map_comp₁ ((α.app z').app ((Δ.D a k).mapObj x)) ((F₁.nat k).app x))
      ((G₂.app z').map_comp₁ ((F₂.nat k).app x) ((Δ.D b k).mapHom ((α.app z).app x)))
      rfl rfl
      ((Δ.D c k).map_comp₁ ((β.app z).app ((F₂.app z).mapObj x)) ((G₁.app z).mapHom ((α.app z).app x)))
      ((Δ.D c k).map_comp₁ ((G₂.app z).mapHom ((α.app z).app x)) ((β.app z).app ((F₁.app z).mapObj x)))
      ((β.app z').natHom ((α.app z').app ((Δ.D a k).mapObj x)))
      ((G₁.app z').mapHom2 ((α.nat k).app x))
      ((G₁.nat k).natHom ((α.app z).app x))
      ((β.app z').natInv ((F₂.nat k).app x))
      ((β.nat k).app ((F₂.app z).mapObj x))
      ((G₂.app z').mapHom2 ((α.nat k).app x))
      ((G₂.nat k).natHom ((α.app z).app x))
      ((β.app z').natInv ((F₁.nat k).app x))
      ((β.nat k).app ((F₁.app z).mapObj x))
      ((β.app z').natHom ((Δ.D b k).mapHom ((α.app z).app x)))
      ((Δ.D c k).mapHom2 ((β.app z).natHom ((α.app z).app x)))
      a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e3 q1 q2 q3
      hCore hNat

private theorem s2_diag3_interInv_pert (C : Strict2Cat)
    {a b c d : C.Obj} {f1 : C.Hom a b} {u1 u2 : C.Hom b d}
    {f2 : C.Hom c d} {v1 v2 : C.Hom a c}
    (h1 : C.Hom2 u1 u2) (h1i : C.Hom2 u2 u1)
    (h2 : C.Hom2 v1 v2) (h2i : C.Hom2 v2 v1)
    (p1 : C.Hom2 (C.comp₁ f2 v1) (C.comp₁ u1 f1))
    (p2 : C.Hom2 (C.comp₁ f2 v2) (C.comp₁ u2 f1))
    (hi1 : C.vcomp h1i h1 = C.id₂ u1)
    (hi2 : C.vcomp h2 h2i = C.id₂ v2)
    (hp : C.vcomp (C.hcomp h1 (C.id₂ f1)) p1 = C.vcomp p2 (C.hcomp (C.id₂ f2) h2)) :
    C.vcomp (C.hcomp h1i (C.id₂ f1)) p2 = C.vcomp p1 (C.hcomp (C.id₂ f2) h2i) := by
  have hL := congrArg (fun t =>
    C.vcomp (C.hcomp h1i (C.id₂ f1)) (C.vcomp t (C.hcomp (C.id₂ f2) h2i))) hp
  simp only [C.vcomp_assoc] at hL
  rw [← C.vcomp_assoc (C.hcomp h1i _) (C.hcomp h1 _), ← s2_hcomp_vcomp_id C, hi1, C.hcomp_id, C.id_vcomp] at hL
  rw [← s2_hcomp_id_vcomp C, hi2, C.hcomp_id, C.vcomp_id] at hL
  exact hL.symm

/-- Canonical inverse Gray interchanger `Σ⁻¹_{β, α}` in `diagramGray Δ`. -/
def interInv {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} {F₁ F₂ : Diag1Cell Δ a b}
    (β : Diag2Cell G₁ G₂) (α : Diag2Cell F₁ F₂) :
    Diag3Cell ((α.whiskerL G₂).vcomp (β.whiskerR F₁))
              ((β.whiskerR F₂).vcomp (α.whiskerL G₁)) where
  app z := Strict2Mod.interInv (β.app z) (α.app z)
  pert {z' z} k := Strict2Mod.ext fun x =>
    s2_diag3_interInv_pert (Δ.K c z')
      ((β.app z').natHom ((α.app z').app ((Δ.D a k).mapObj x)))
      ((β.app z').natInv ((α.app z').app ((Δ.D a k).mapObj x)))
      ((Δ.D c k).mapHom2 ((β.app z).natHom ((α.app z).app x)))
      ((Δ.D c k).mapHom2 ((β.app z).natInv ((α.app z).app x)))
      ((((β.whiskerR F₂).vcomp (α.whiskerL G₁)).nat k).app x)
      ((((α.whiskerL G₂).vcomp (β.whiskerR F₁)).nat k).app x)
      ((β.app z').nat_inv_hom ((α.app z').app ((Δ.D a k).mapObj x)))
      (by rw [← (Δ.D c k).map_vcomp, (β.app z).nat_hom_inv, (Δ.D c k).map_id₂])
      ((inter β α).pert_app k x)

end Diag3Cell

/-- Hom strict 2-category `diagramHom2Cat Δ a b` of 1-cells, 2-cells, and 3-cells in `diagramGray Δ`. -/
private def diagramHom2CatCore (Δ : DiagData) (a b : Δ.Obj) : Strict2CatCore where
  Obj := Diag1Cell Δ a b
  Hom F G := Diag2Cell F G
  Hom2 θ η := Diag3Cell θ η
  id₁ F := Diag2Cell.id F
  comp₁ θ₂ θ₁ := Diag2Cell.vcomp θ₂ θ₁
  id₂ θ := Diag3Cell.id θ
  vcomp Φ₂ Φ₁ := Diag3Cell.vcomp Φ₂ Φ₁
  hcomp Φ₂ Φ₁ := Diag3Cell.hcomp Φ₂ Φ₁
  vcomp_assoc Φ₃ Φ₂ Φ₁ := Diag3Cell.ext fun z => (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp_assoc (Φ₃.app z) (Φ₂.app z) (Φ₁.app z)
  id_vcomp Φ := Diag3Cell.ext fun z => (PsNat2Cat (Δ.K a z) (Δ.K b z)).id_vcomp (Φ.app z)
  vcomp_id Φ := Diag3Cell.ext fun z => (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp_id (Φ.app z)
  interchange Φ₂ Φ₁ Ψ₂ Ψ₁ := Diag3Cell.ext fun z => (PsNat2Cat (Δ.K a z) (Δ.K b z)).interchange (Φ₂.app z) (Φ₁.app z) (Ψ₂.app z) (Ψ₁.app z)
  hcomp_id θ₂ θ₁ := Diag3Cell.ext fun z => (PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp_id (θ₂.app z) (θ₁.app z)
  id_comp₁ θ := Diag2Cell.id_vcomp θ
  comp₁_id θ := Diag2Cell.vcomp_id θ
  assoc₁ θ₃ θ₂ θ₁ := Diag2Cell.vcomp_assoc θ₃ θ₂ θ₁

private theorem diagramHom2CatCore_eqToHom₂_app (Δ : DiagData) (a b : Δ.Obj)
    {F G : Diag1Cell Δ a b} {θ η : Diag2Cell F G} (p : θ = η) (z : Δ.I) :
    ((diagramHom2CatCore Δ a b).eqToHom₂ p).app z =
      (PsNat2Cat (Δ.K a z) (Δ.K b z)).eqToHom₂ (congrArg (fun t => t.app z) p) := by
  cases p; rfl

/-- Hom strict 2-category `diagramHom2Cat Δ a b`. -/
def diagramHom2Cat (Δ : DiagData) (a b : Δ.Obj) : Strict2Cat where
  toStrict2CatCore := diagramHom2CatCore Δ a b
  id_hcomp {F G θ η} Φ := Diag3Cell.ext fun z => by
    change (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp
        (((diagramHom2CatCore Δ a b).eqToHom₂ (Diag2Cell.id_vcomp η)).app z)
        ((PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp ((PsNat2Cat (Δ.K a z) (Δ.K b z)).id₂ _) (Φ.app z)) =
      (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp (Φ.app z)
        (((diagramHom2CatCore Δ a b).eqToHom₂ (Diag2Cell.id_vcomp θ)).app z)
    erw [diagramHom2CatCore_eqToHom₂_app, diagramHom2CatCore_eqToHom₂_app]
    exact (PsNat2Cat (Δ.K a z) (Δ.K b z)).id_hcomp (Φ.app z)
  hcomp_id_right {F G θ η} Φ := Diag3Cell.ext fun z => by
    change (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp
        (((diagramHom2CatCore Δ a b).eqToHom₂ (Diag2Cell.vcomp_id η)).app z)
        ((PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp (Φ.app z) ((PsNat2Cat (Δ.K a z) (Δ.K b z)).id₂ _)) =
      (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp (Φ.app z)
        (((diagramHom2CatCore Δ a b).eqToHom₂ (Diag2Cell.vcomp_id θ)).app z)
    erw [diagramHom2CatCore_eqToHom₂_app, diagramHom2CatCore_eqToHom₂_app]
    exact (PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp_id_right (Φ.app z)
  hcomp_assoc {F G H K θ₃ η₃ θ₂ η₂ θ₁ η₁} Φ₃ Φ₂ Φ₁ := Diag3Cell.ext fun z => by
    change (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp
        (((diagramHom2CatCore Δ a b).eqToHom₂ (Diag2Cell.vcomp_assoc η₃ η₂ η₁)).app z)
        ((PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp ((PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp (Φ₃.app z) (Φ₂.app z)) (Φ₁.app z)) =
      (PsNat2Cat (Δ.K a z) (Δ.K b z)).vcomp
        ((PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp (Φ₃.app z) ((PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp (Φ₂.app z) (Φ₁.app z)))
        (((diagramHom2CatCore Δ a b).eqToHom₂ (Diag2Cell.vcomp_assoc θ₃ θ₂ θ₁)).app z)
    erw [diagramHom2CatCore_eqToHom₂_app, diagramHom2CatCore_eqToHom₂_app]
    exact (PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp_assoc (Φ₃.app z) (Φ₂.app z) (Φ₁.app z)

private theorem diagramHom2Cat_eqToHom₂_app (Δ : DiagData) (a b : Δ.Obj)
    {F G : Diag1Cell Δ a b} {θ η : Diag2Cell F G} (p : θ = η) (z : Δ.I) :
    ((diagramHom2Cat Δ a b).eqToHom₂ p).app z =
      (PsNat2Cat (Δ.K a z) (Δ.K b z)).eqToHom₂ (congrArg (fun t => t.app z) p) := by
  cases p; rfl

private theorem diagramHom2Cat_eqToHom₁_app (Δ : DiagData) (a b : Δ.Obj)
    {F G : Diag1Cell Δ a b} (h : F = G) (z : Δ.I) (hdef : F.app z = G.app z) :
    ((diagramHom2Cat Δ a b).eqToHom₁ h).app z =
      (PsNat2Cat (Δ.K a z) (Δ.K b z)).eqToHom₁ hdef := by
  cases h; rfl

private theorem diag_eqToHom₁_eq (Δ : DiagData) {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} (h : F = G) :
    Diag2Cell.eqToHom₁ h = (diagramHom2Cat Δ a b).eqToHom₁ h := by
  cases h; rfl

private theorem diag_id_whiskerL₂ (Δ : DiagData) {a b : Δ.Obj}
    {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂) :
    Diag2Cell.vcomp ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.id_comp F₂))
      (Diag2Cell.whiskerL (Diag1Cell.id Δ b) θ) =
    Diag2Cell.vcomp θ ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.id_comp F₁)) := by
  rw [← diag_eqToHom₁_eq, ← diag_eqToHom₁_eq]; exact Diag2Cell.id_whiskerL θ

private theorem diag_whiskerR_id₂ (Δ : DiagData) {a b : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ a b} (η : Diag2Cell G₁ G₂) :
    Diag2Cell.vcomp ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.comp_id G₂))
      (Diag2Cell.whiskerR η (Diag1Cell.id Δ a)) =
    Diag2Cell.vcomp η ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.comp_id G₁)) := by
  rw [← diag_eqToHom₁_eq, ← diag_eqToHom₁_eq]; exact Diag2Cell.whiskerR_id1 η

private theorem diag_comp_whiskerL₂ (Δ : DiagData) {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b}
    (θ : Diag2Cell F₁ F₂) :
    Diag2Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G F₂))
      (Diag2Cell.whiskerL (H.comp G) θ) =
    Diag2Cell.vcomp (Diag2Cell.whiskerL H (Diag2Cell.whiskerL G θ))
      ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G F₁)) := by
  rw [← diag_eqToHom₁_eq, ← diag_eqToHom₁_eq]; exact Diag2Cell.comp_whiskerL H G θ

private theorem diag_whiskerR_comp₂ (Δ : DiagData) {a b c d : Δ.Obj}
    {H₁ H₂ : Diag1Cell Δ c d} (η : Diag2Cell H₁ H₂)
    (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    Diag2Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₂ G F))
      (Diag2Cell.whiskerR (Diag2Cell.whiskerR η G) F) =
    Diag2Cell.vcomp (Diag2Cell.whiskerR η (G.comp F))
      ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₁ G F)) := by
  rw [← diag_eqToHom₁_eq, ← diag_eqToHom₁_eq]; exact Diag2Cell.whiskerR_comp η G F

private theorem diag_whisker_mid₂ (Δ : DiagData) {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) {G₁ G₂ : Diag1Cell Δ b c} (θ : Diag2Cell G₁ G₂)
    (F : Diag1Cell Δ a b) :
    Diag2Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₂ F))
      (Diag2Cell.whiskerR (Diag2Cell.whiskerL H θ) F) =
    Diag2Cell.vcomp (Diag2Cell.whiskerL H (Diag2Cell.whiskerR θ F))
      ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₁ F)) := by
  rw [← diag_eqToHom₁_eq, ← diag_eqToHom₁_eq]; exact Diag2Cell.whisker_mid H θ F

private theorem diag_whiskerL₃_hcomp (Δ : DiagData) {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ F₃ : Diag1Cell Δ a b}
    {θ₂ η₂ : Diag2Cell F₂ F₃} {θ₁ η₁ : Diag2Cell F₁ F₂}
    (Ψ : Diag3Cell θ₂ η₂) (Φ : Diag3Cell θ₁ η₁) :
    (diagramHom2Cat Δ a c).vcomp
        ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerL_vcomp G η₂ η₁))
        (Diag3Cell.whiskerL G (Diag3Cell.hcomp Ψ Φ)) =
      (diagramHom2Cat Δ a c).vcomp
        (Diag3Cell.hcomp (Diag3Cell.whiskerL G Ψ) (Diag3Cell.whiskerL G Φ))
        ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerL_vcomp G θ₂ θ₁)) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat (Δ.K a z) (Δ.K c z)).vcomp
        (((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerL_vcomp G η₂ η₁)).app z)
        ((indexedGrayCore (fun i => Δ.K i z)).whiskerL₃ (G.app z) ((PsNat2Cat (Δ.K a z) (Δ.K b z)).hcomp (Ψ.app z) (Φ.app z))) =
      (PsNat2Cat (Δ.K a z) (Δ.K c z)).vcomp
        ((PsNat2Cat (Δ.K a z) (Δ.K c z)).hcomp
          ((indexedGrayCore (fun i => Δ.K i z)).whiskerL₃ (G.app z) (Ψ.app z))
          ((indexedGrayCore (fun i => Δ.K i z)).whiskerL₃ (G.app z) (Φ.app z)))
        (((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerL_vcomp G θ₂ θ₁)).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    exact (indexedGrayCore (fun i => Δ.K i z)).whiskerL₃_hcomp (G.app z) (Ψ.app z) (Φ.app z)

private theorem diag_whiskerR₃_hcomp (Δ : DiagData) {a b c : Δ.Obj}
    {G₁ G₂ G₃ : Diag1Cell Δ b c} {θ₂ η₂ : Diag2Cell G₂ G₃} {θ₁ η₁ : Diag2Cell G₁ G₂}
    (Ψ : Diag3Cell θ₂ η₂) (Φ : Diag3Cell θ₁ η₁) (F : Diag1Cell Δ a b) :
    (diagramHom2Cat Δ a c).vcomp
        ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_vcomp η₂ η₁ F))
        (Diag3Cell.whiskerR (Diag3Cell.hcomp Ψ Φ) F) =
      (diagramHom2Cat Δ a c).vcomp
        (Diag3Cell.hcomp (Diag3Cell.whiskerR Ψ F) (Diag3Cell.whiskerR Φ F))
        ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_vcomp θ₂ θ₁ F)) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat (Δ.K a z) (Δ.K c z)).vcomp
        (((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_vcomp η₂ η₁ F)).app z)
        ((indexedGrayCore (fun i => Δ.K i z)).whiskerR₃ ((PsNat2Cat (Δ.K b z) (Δ.K c z)).hcomp (Ψ.app z) (Φ.app z)) (F.app z)) =
      (PsNat2Cat (Δ.K a z) (Δ.K c z)).vcomp
        ((PsNat2Cat (Δ.K a z) (Δ.K c z)).hcomp
          ((indexedGrayCore (fun i => Δ.K i z)).whiskerR₃ (Ψ.app z) (F.app z))
          ((indexedGrayCore (fun i => Δ.K i z)).whiskerR₃ (Φ.app z) (F.app z)))
        (((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_vcomp θ₂ θ₁ F)).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    exact (indexedGrayCore (fun i => Δ.K i z)).whiskerR₃_hcomp (Ψ.app z) (Φ.app z) (F.app z)

private theorem PsNat2Cat_vcomp_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ θ₃ : Strict2PsNat F G} (Φ₂ : Strict2Mod θ₂ θ₃) (Φ₁ : Strict2Mod θ₁ θ₂) (x : A.Obj) :
    ((PsNat2Cat A B).vcomp Φ₂ Φ₁).app x = B.vcomp (Φ₂.app x) (Φ₁.app x) := rfl

private theorem PsNat2Cat_whiskerL_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (η : Strict2PsNat G H) {θ₁ θ₂ : Strict2PsNat F G} (Φ : Strict2Mod θ₁ θ₂) (x : A.Obj) :
    ((PsNat2Cat A B).whiskerL η Φ).app x = B.hcomp (B.id₂ (η.app x)) (Φ.app x) := rfl

private theorem PsNat2Cat_whiskerR_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {η₁ η₂ : Strict2PsNat G H} (Ψ : Strict2Mod η₁ η₂) (θ : Strict2PsNat F G) (x : A.Obj) :
    ((PsNat2Cat A B).whiskerR Ψ θ).app x = B.hcomp (Ψ.app x) (B.id₂ (θ.app x)) := rfl

private theorem s2_eqToHom₁_conj_id (C : Strict2Cat) {a b : C.Obj} {f g : C.Hom a b}
    (u : C.Hom b b) (v : C.Hom a a) (hu : u = C.id₁ b) (hv : v = C.id₁ a)
    (α : C.Hom2 f g) (p : C.comp₁ u g = C.comp₁ g v) (q : C.comp₁ u f = C.comp₁ f v) :
    C.vcomp (C.eqToHom₂ p) (C.hcomp (C.id₂ u) α) =
      C.vcomp (C.hcomp α (C.id₂ v)) (C.eqToHom₂ q) := by
  subst hu; subst hv; exact s2_id_hcomp_conj C α

private theorem diag_id_whiskerL₃ (Δ : DiagData) {a b : Δ.Obj}
    {F₁ F₂ : Diag1Cell Δ a b} {θ₁ θ₂ : Diag2Cell F₁ F₂} (Φ : Diag3Cell θ₁ θ₂) :
    (diagramHom2Cat Δ a b).vcomp
        ((diagramHom2Cat Δ a b).eqToHom₂ (diag_id_whiskerL₂ Δ θ₂))
        ((diagramHom2Cat Δ a b).whiskerL ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.id_comp F₂))
          (Diag3Cell.whiskerL (Diag1Cell.id Δ b) Φ)) =
      (diagramHom2Cat Δ a b).vcomp
        ((diagramHom2Cat Δ a b).whiskerR Φ ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.id_comp F₁)))
        ((diagramHom2Cat Δ a b).eqToHom₂ (diag_id_whiskerL₂ Δ θ₁)) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a b).eqToHom₂ (diag_id_whiskerL₂ Δ θ₂)).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.id_comp F₂)).app z)
          ((Φ.app z).whiskerL (Strict2Functor.id (Δ.K b z)))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR (Φ.app z) (((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.id_comp F₁)).app z))
        (((diagramHom2Cat Δ a b).eqToHom₂ (diag_id_whiskerL₂ Δ θ₁)).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ a b (Diag1Cell.id_comp F₂) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ a b (Diag1Cell.id_comp F₁) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact s2_eqToHom₁_conj_id (Δ.K b z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((Φ.app z).app x) _ _

private theorem diag_whiskerR_id₃ (Δ : DiagData) {a b : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ a b} {η₁ η₂ : Diag2Cell G₁ G₂} (Ψ : Diag3Cell η₁ η₂) :
    (diagramHom2Cat Δ a b).vcomp
        ((diagramHom2Cat Δ a b).eqToHom₂ (diag_whiskerR_id₂ Δ η₂))
        ((diagramHom2Cat Δ a b).whiskerL ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.comp_id G₂))
          (Diag3Cell.whiskerR Ψ (Diag1Cell.id Δ a))) =
      (diagramHom2Cat Δ a b).vcomp
        ((diagramHom2Cat Δ a b).whiskerR Ψ ((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.comp_id G₁)))
        ((diagramHom2Cat Δ a b).eqToHom₂ (diag_whiskerR_id₂ Δ η₁)) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a b).eqToHom₂ (diag_whiskerR_id₂ Δ η₂)).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.comp_id G₂)).app z)
          ((Ψ.app z).whiskerR (Strict2Functor.id (Δ.K a z)))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR (Ψ.app z) (((diagramHom2Cat Δ a b).eqToHom₁ (Diag1Cell.comp_id G₁)).app z))
        (((diagramHom2Cat Δ a b).eqToHom₂ (diag_whiskerR_id₂ Δ η₁)).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ a b (Diag1Cell.comp_id G₂) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ a b (Diag1Cell.comp_id G₁) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact s2_eqToHom₁_conj_id (Δ.K b z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((Ψ.app z).app x) _ _

private theorem diag_comp_whiskerL₃ (Δ : DiagData) {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) (G : Diag1Cell Δ b c)
    {F₁ F₂ : Diag1Cell Δ a b} {θ₁ θ₂ : Diag2Cell F₁ F₂} (Φ : Diag3Cell θ₁ θ₂) :
    (diagramHom2Cat Δ a d).vcomp
        ((diagramHom2Cat Δ a d).eqToHom₂ (diag_comp_whiskerL₂ Δ H G θ₂))
        ((diagramHom2Cat Δ a d).whiskerL ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G F₂))
          (Diag3Cell.whiskerL (Diag1Cell.comp H G) Φ)) =
      (diagramHom2Cat Δ a d).vcomp
        ((diagramHom2Cat Δ a d).whiskerR (Diag3Cell.whiskerL H (Diag3Cell.whiskerL G Φ))
          ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G F₁)))
        ((diagramHom2Cat Δ a d).eqToHom₂ (diag_comp_whiskerL₂ Δ H G θ₁)) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a d).eqToHom₂ (diag_comp_whiskerL₂ Δ H G θ₂)).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G F₂)).app z)
          ((Φ.app z).whiskerL ((H.app z).comp (G.app z)))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR (((Φ.app z).whiskerL (G.app z)).whiskerL (H.app z))
          (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G F₁)).app z))
        (((diagramHom2Cat Δ a d).eqToHom₂ (diag_comp_whiskerL₂ Δ H G θ₁)).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H G F₂) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H G F₁) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact s2_eqToHom₁_conj_id (Δ.K d z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((H.app z).mapHom2 ((G.app z).mapHom2 ((Φ.app z).app x))) _ _

private theorem diag_whiskerR_comp₃ (Δ : DiagData) {a b c d : Δ.Obj}
    {H₁ H₂ : Diag1Cell Δ c d} {γ₁ γ₂ : Diag2Cell H₁ H₂} (Θ : Diag3Cell γ₁ γ₂)
    (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    (diagramHom2Cat Δ a d).vcomp
        ((diagramHom2Cat Δ a d).eqToHom₂ (diag_whiskerR_comp₂ Δ γ₂ G F))
        ((diagramHom2Cat Δ a d).whiskerL ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₂ G F))
          (Diag3Cell.whiskerR (Diag3Cell.whiskerR Θ G) F)) =
      (diagramHom2Cat Δ a d).vcomp
        ((diagramHom2Cat Δ a d).whiskerR (Diag3Cell.whiskerR Θ (Diag1Cell.comp G F))
          ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₁ G F)))
        ((diagramHom2Cat Δ a d).eqToHom₂ (diag_whiskerR_comp₂ Δ γ₁ G F)) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a d).eqToHom₂ (diag_whiskerR_comp₂ Δ γ₂ G F)).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₂ G F)).app z)
          (((Θ.app z).whiskerR (G.app z)).whiskerR (F.app z))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR ((Θ.app z).whiskerR ((G.app z).comp (F.app z)))
          (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₁ G F)).app z))
        (((diagramHom2Cat Δ a d).eqToHom₂ (diag_whiskerR_comp₂ Δ γ₁ G F)).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H₂ G F) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H₁ G F) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact s2_eqToHom₁_conj_id (Δ.K d z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((Θ.app z).app ((G.app z).mapObj ((F.app z).mapObj x))) _ _

private theorem diag_whisker_mid₃ (Δ : DiagData) {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) {G₁ G₂ : Diag1Cell Δ b c} {β₁ β₂ : Diag2Cell G₁ G₂}
    (Ψ : Diag3Cell β₁ β₂) (F : Diag1Cell Δ a b) :
    (diagramHom2Cat Δ a d).vcomp
        ((diagramHom2Cat Δ a d).eqToHom₂ (diag_whisker_mid₂ Δ H β₂ F))
        ((diagramHom2Cat Δ a d).whiskerL ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₂ F))
          (Diag3Cell.whiskerR (Diag3Cell.whiskerL H Ψ) F)) =
      (diagramHom2Cat Δ a d).vcomp
        ((diagramHom2Cat Δ a d).whiskerR (Diag3Cell.whiskerL H (Diag3Cell.whiskerR Ψ F))
          ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₁ F)))
        ((diagramHom2Cat Δ a d).eqToHom₂ (diag_whisker_mid₂ Δ H β₁ F)) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a d).eqToHom₂ (diag_whisker_mid₂ Δ H β₂ F)).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₂ F)).app z)
          (((Ψ.app z).whiskerL (H.app z)).whiskerR (F.app z))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR (((Ψ.app z).whiskerR (F.app z)).whiskerL (H.app z))
          (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₁ F)).app z))
        (((diagramHom2Cat Δ a d).eqToHom₂ (diag_whisker_mid₂ Δ H β₁ F)).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H G₂ F) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H G₁ F) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact s2_eqToHom₁_conj_id (Δ.K d z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((H.app z).mapHom2 ((Ψ.app z).app ((F.app z).mapObj x))) _ _

/-- Underlying `GrayCore` of `diagramGray Δ`. -/
def diagramGrayCore (Δ : DiagData) : GrayCore where
  Obj := Δ.Obj
  hom a b := diagramHom2Cat Δ a b
  id₁ a := Diag1Cell.id Δ a
  comp₁ := fun {_ _ _} G F => Diag1Cell.comp G F
  id_comp₁ := fun {_ _} F => Diag1Cell.id_comp F
  comp₁_id := fun {_ _} F => Diag1Cell.comp_id F
  assoc₁ := fun {_ _ _ _} H G F => Diag1Cell.comp_assoc H G F
  whiskerL₂ := fun {_ _ _} G {_ _} θ => Diag2Cell.whiskerL G θ
  whiskerR₂ := fun {_ _ _} {_ _} η F => Diag2Cell.whiskerR η F
  whiskerL₃ := fun {_ _ _} G {_ _ _ _} Φ => Diag3Cell.whiskerL G Φ
  whiskerR₃ := fun {_ _ _} {_ _ _ _} Ψ F => Diag3Cell.whiskerR Ψ F
  whiskerL₂_id := fun {_ _ _} G F => Diag2Cell.whiskerL_id G F
  whiskerL₂_comp := fun {_ _ _} G {_ _ _} θ₂ θ₁ => Diag2Cell.whiskerL_vcomp G θ₂ θ₁
  whiskerL₃_id := fun {_ _ _} G {_ _} θ => Diag3Cell.ext fun z =>
    (indexedGrayCore (fun a => Δ.K a z)).whiskerL₃_id (G.app z) (θ.app z)
  whiskerL₃_vcomp := fun {_ _ _} G {_ _ _ _ _} Φ₂ Φ₁ => Diag3Cell.ext fun z =>
    (indexedGrayCore (fun a => Δ.K a z)).whiskerL₃_vcomp (G.app z) (Φ₂.app z) (Φ₁.app z)
  whiskerL₃_hcomp := fun {_ _ _} G {_ _ _ _ _ _ _} Ψ Φ => diag_whiskerL₃_hcomp Δ G Ψ Φ
  whiskerR₂_id := fun {_ _ _} G F => Diag2Cell.whiskerR_id G F
  whiskerR₂_comp := fun {_ _ _} {_ _ _} η₂ η₁ F => Diag2Cell.whiskerR_vcomp η₂ η₁ F
  whiskerR₃_id := fun {_ _ _} {_ _} η F => Diag3Cell.ext fun z =>
    (indexedGrayCore (fun a => Δ.K a z)).whiskerR₃_id (η.app z) (F.app z)
  whiskerR₃_vcomp := fun {_ _ _} {_ _ _ _ _} Ψ₂ Ψ₁ F => Diag3Cell.ext fun z =>
    (indexedGrayCore (fun a => Δ.K a z)).whiskerR₃_vcomp (Ψ₂.app z) (Ψ₁.app z) (F.app z)
  whiskerR₃_hcomp := fun {_ _ _} {_ _ _ _ _ _ _} Ψ Φ F => diag_whiskerR₃_hcomp Δ Ψ Φ F
  id_whiskerL₂ := fun {_ _} {_ _} θ => diag_id_whiskerL₂ Δ θ
  whiskerR_id₂ := fun {_ _} {_ _} η => diag_whiskerR_id₂ Δ η
  comp_whiskerL₂ := fun {_ _ _ _} H G {_ _} θ => diag_comp_whiskerL₂ Δ H G θ
  whiskerR_comp₂ := fun {_ _ _ _} {_ _} η G F => diag_whiskerR_comp₂ Δ η G F
  whisker_mid₂ := fun {_ _ _ _} H {_ _} θ F => diag_whisker_mid₂ Δ H θ F
  id_whiskerL₃ := fun {_ _} {_ _ _ _} Φ => diag_id_whiskerL₃ Δ Φ
  whiskerR_id₃ := fun {_ _} {_ _ _ _} Ψ => diag_whiskerR_id₃ Δ Ψ
  comp_whiskerL₃ := fun {_ _ _ _} H G {_ _ _ _} Φ => diag_comp_whiskerL₃ Δ H G Φ
  whiskerR_comp₃ := fun {_ _ _ _} {_ _ _ _} Θ G F => diag_whiskerR_comp₃ Δ Θ G F
  whisker_mid₃ := fun {_ _ _ _} H {_ _ _ _} Ψ F => diag_whisker_mid₃ Δ H Ψ F

private theorem diag_inter_id_left (Δ : DiagData) {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b} (α : Diag2Cell F₁ F₂)
    (pTgt : Diag2Cell.vcomp (Diag2Cell.whiskerL G α) (Diag2Cell.whiskerR (Diag2Cell.id G) F₁) = Diag2Cell.whiskerL G α)
    (pSrc : Diag2Cell.vcomp (Diag2Cell.whiskerR (Diag2Cell.id G) F₂) (Diag2Cell.whiskerL G α) = Diag2Cell.whiskerL G α) :
    Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ pTgt) (Diag3Cell.inter (Diag2Cell.id G) α) =
      (diagramHom2Cat Δ a c).eqToHom₂ pSrc :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a c).eqToHom₂ pTgt).app z)
        (Strict2Mod.inter (Strict2PsNat.id (G.app z)) (α.app z)) =
      ((diagramHom2Cat Δ a c).eqToHom₂ pSrc).app z
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    exact (indexedGray (fun i => Δ.K i z)).inter_id_left (G.app z) (α.app z)

private theorem diag_inter_id_right (Δ : DiagData) {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} (β : Diag2Cell G₁ G₂) (F : Diag1Cell Δ a b)
    (pTgt : Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ (Diag2Cell.id F)) (Diag2Cell.whiskerR β F) = Diag2Cell.whiskerR β F)
    (pSrc : Diag2Cell.vcomp (Diag2Cell.whiskerR β F) (Diag2Cell.whiskerL G₁ (Diag2Cell.id F)) = Diag2Cell.whiskerR β F) :
    Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ pTgt) (Diag3Cell.inter β (Diag2Cell.id F)) =
      (diagramHom2Cat Δ a c).eqToHom₂ pSrc :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a c).eqToHom₂ pTgt).app z)
        (Strict2Mod.inter (β.app z) (Strict2PsNat.id (F.app z))) =
      ((diagramHom2Cat Δ a c).eqToHom₂ pSrc).app z
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    exact (indexedGray (fun i => Δ.K i z)).inter_id_right (β.app z) (F.app z)

private theorem diag_inter_comp_left (Δ : DiagData) {a b c : Δ.Obj}
    {G₁ G₂ G₃ : Diag1Cell Δ b c} {F₁ F₂ : Diag1Cell Δ a b}
    (β₂ : Diag2Cell G₂ G₃) (β₁ : Diag2Cell G₁ G₂) (α : Diag2Cell F₁ F₂)
    (pTgt : Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerL G₃ α) (Diag2Cell.whiskerR β₂ F₁)) (Diag2Cell.whiskerR β₁ F₁) =
            Diag2Cell.vcomp (Diag2Cell.whiskerL G₃ α) (Diag2Cell.whiskerR (Diag2Cell.vcomp β₂ β₁) F₁))
    (pMid : Diag2Cell.vcomp (Diag2Cell.whiskerR β₂ F₂) (Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ α) (Diag2Cell.whiskerR β₁ F₁)) =
            Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerR β₂ F₂) (Diag2Cell.whiskerL G₂ α)) (Diag2Cell.whiskerR β₁ F₁))
    (pSrc : Diag2Cell.vcomp (Diag2Cell.whiskerR (Diag2Cell.vcomp β₂ β₁) F₂) (Diag2Cell.whiskerL G₁ α) =
            Diag2Cell.vcomp (Diag2Cell.whiskerR β₂ F₂) (Diag2Cell.vcomp (Diag2Cell.whiskerR β₁ F₂) (Diag2Cell.whiskerL G₁ α))) :
    Diag3Cell.inter (Diag2Cell.vcomp β₂ β₁) α =
      Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ pTgt)
        (Diag3Cell.vcomp ((diagramHom2Cat Δ a c).whiskerR (Diag3Cell.inter β₂ α) (Diag2Cell.whiskerR β₁ F₁))
          (Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ pMid)
            (Diag3Cell.vcomp ((diagramHom2Cat Δ a c).whiskerL (Diag2Cell.whiskerR β₂ F₂) (Diag3Cell.inter β₁ α))
              ((diagramHom2Cat Δ a c).eqToHom₂ pSrc)))) :=
  Diag3Cell.ext fun z => by
    change Strict2Mod.inter ((β₂.app z).vcomp (β₁.app z)) (α.app z) =
      (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a c).eqToHom₂ pTgt).app z)
        ((PsNat2Cat _ _).vcomp ((PsNat2Cat _ _).whiskerR (Strict2Mod.inter (β₂.app z) (α.app z)) ((β₁.app z).whiskerR (F₁.app z)))
          ((PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a c).eqToHom₂ pMid).app z)
            ((PsNat2Cat _ _).vcomp ((PsNat2Cat _ _).whiskerL ((β₂.app z).whiskerR (F₂.app z)) (Strict2Mod.inter (β₁.app z) (α.app z)))
              (((diagramHom2Cat Δ a c).eqToHom₂ pSrc).app z))))
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    exact (indexedGray (fun i => Δ.K i z)).inter_comp_left (β₂.app z) (β₁.app z) (α.app z)

private theorem diag_inter_comp_right (Δ : DiagData) {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} {F₁ F₂ F₃ : Diag1Cell Δ a b}
    (β : Diag2Cell G₁ G₂) (α₂ : Diag2Cell F₂ F₃) (α₁ : Diag2Cell F₁ F₂)
    (pTgt : Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ α₂) (Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ α₁) (Diag2Cell.whiskerR β F₁)) =
            Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ (Diag2Cell.vcomp α₂ α₁)) (Diag2Cell.whiskerR β F₁))
    (pMid : Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ α₂) (Diag2Cell.whiskerR β F₂)) (Diag2Cell.whiskerL G₁ α₁) =
            Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ α₂) (Diag2Cell.vcomp (Diag2Cell.whiskerR β F₂) (Diag2Cell.whiskerL G₁ α₁)))
    (pSrc : Diag2Cell.vcomp (Diag2Cell.whiskerR β F₃) (Diag2Cell.whiskerL G₁ (Diag2Cell.vcomp α₂ α₁)) =
            Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerR β F₃) (Diag2Cell.whiskerL G₁ α₂)) (Diag2Cell.whiskerL G₁ α₁)) :
    Diag3Cell.inter β (Diag2Cell.vcomp α₂ α₁) =
      Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ pTgt)
        (Diag3Cell.vcomp ((diagramHom2Cat Δ a c).whiskerL (Diag2Cell.whiskerL G₂ α₂) (Diag3Cell.inter β α₁))
          (Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ pMid)
            (Diag3Cell.vcomp ((diagramHom2Cat Δ a c).whiskerR (Diag3Cell.inter β α₂) (Diag2Cell.whiskerL G₁ α₁))
              ((diagramHom2Cat Δ a c).eqToHom₂ pSrc)))) :=
  Diag3Cell.ext fun z => by
    change Strict2Mod.inter (β.app z) ((α₂.app z).vcomp (α₁.app z)) =
      (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a c).eqToHom₂ pTgt).app z)
        ((PsNat2Cat _ _).vcomp ((PsNat2Cat _ _).whiskerL ((α₂.app z).whiskerL (G₂.app z)) (Strict2Mod.inter (β.app z) (α₁.app z)))
          ((PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a c).eqToHom₂ pMid).app z)
            ((PsNat2Cat _ _).vcomp ((PsNat2Cat _ _).whiskerR (Strict2Mod.inter (β.app z) (α₂.app z)) ((α₁.app z).whiskerL (G₁.app z)))
              (((diagramHom2Cat Δ a c).eqToHom₂ pSrc).app z))))
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    exact (indexedGray (fun i => Δ.K i z)).inter_comp_right (β.app z) (α₂.app z) (α₁.app z)

private theorem s2_eqToHom₁_conj_id_wrap (C : Strict2Cat) {a b : C.Obj} {f f' g g' : C.Hom a b}
    (u : C.Hom b b) (v : C.Hom a a) (hu : u = C.id₁ b) (hv : v = C.id₁ a)
    (hf : f = f') (hg : g = g') (α : C.Hom2 f' g')
    (p : C.comp₁ u g = C.comp₁ g' v) (q : C.comp₁ u f = C.comp₁ f' v) :
    C.vcomp (C.eqToHom₂ p) (C.hcomp (C.id₂ u) (C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp α (C.eqToHom₂ hf)))) =
      C.vcomp (C.hcomp α (C.id₂ v)) (C.eqToHom₂ q) := by
  subst hu; subst hv; subst hf; subst hg
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]
  exact s2_id_hcomp_conj C α

private theorem diag_inter_whiskerL (Δ : DiagData) {a b c d : Δ.Obj}
    (H : Diag1Cell Δ c d) {G₁ G₂ : Diag1Cell Δ b c} {F₁ F₂ : Diag1Cell Δ a b}
    (β : Diag2Cell G₁ G₂) (α : Diag2Cell F₁ F₂)
    (pTgt : Diag2Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₂ F₂))
              (Diag2Cell.vcomp (Diag2Cell.whiskerL (H.comp G₂) α) (Diag2Cell.whiskerR (Diag2Cell.whiskerL H β) F₁)) =
            Diag2Cell.vcomp (Diag2Cell.whiskerL H (Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ α) (Diag2Cell.whiskerR β F₁)))
              ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₁ F₁)))
    (pSrc : Diag2Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₂ F₂))
              (Diag2Cell.vcomp (Diag2Cell.whiskerR (Diag2Cell.whiskerL H β) F₂) (Diag2Cell.whiskerL (H.comp G₁) α)) =
            Diag2Cell.vcomp (Diag2Cell.whiskerL H (Diag2Cell.vcomp (Diag2Cell.whiskerR β F₂) (Diag2Cell.whiskerL G₁ α)))
              ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₁ F₁))) :
    Diag3Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₂ pTgt)
        ((diagramHom2Cat Δ a d).whiskerL ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₂ F₂))
          (Diag3Cell.inter (Diag2Cell.whiskerL H β) α)) =
      Diag3Cell.vcomp
        ((diagramHom2Cat Δ a d).whiskerR (Diag3Cell.whiskerL H (Diag3Cell.inter β α))
          ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₁ F₁)))
        ((diagramHom2Cat Δ a d).eqToHom₂ pSrc) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a d).eqToHom₂ pTgt).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₂ F₂)).app z)
          (Strict2Mod.inter ((β.app z).whiskerL (H.app z)) (α.app z))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR ((Strict2Mod.inter (β.app z) (α.app z)).whiskerL (H.app z))
          (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H G₁ F₁)).app z))
        (((diagramHom2Cat Δ a d).eqToHom₂ pSrc).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H G₂ F₂) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H G₁ F₁) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    dsimp only [Strict2Mod.whiskerL, Strict2Mod.inter]
    erw [Diag2Cell.s2_psnat_whiskerL_natHom (H.app z) (β.app z) ((α.app z).app x)]
    exact s2_eqToHom₁_conj_id_wrap (Δ.K d z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((H.app z).map_comp₁ ((β.app z).app ((F₂.app z).mapObj x)) ((G₁.app z).mapHom ((α.app z).app x))).symm
      ((H.app z).map_comp₁ ((G₂.app z).mapHom ((α.app z).app x)) ((β.app z).app ((F₁.app z).mapObj x))).symm
      ((H.app z).mapHom2 ((β.app z).natHom ((α.app z).app x))) _ _

private theorem diag_inter_whiskerR (Δ : DiagData) {z₀ a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} {F₁ F₂ : Diag1Cell Δ a b}
    (β : Diag2Cell G₁ G₂) (α : Diag2Cell F₁ F₂) (E : Diag1Cell Δ z₀ a)
    (pTgt : Diag2Cell.vcomp ((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₂ F₂ E))
              (Diag2Cell.whiskerR (Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ α) (Diag2Cell.whiskerR β F₁)) E) =
            Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerL G₂ (Diag2Cell.whiskerR α E)) (Diag2Cell.whiskerR β (F₁.comp E)))
              ((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₁ F₁ E)))
    (pSrc : Diag2Cell.vcomp ((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₂ F₂ E))
              (Diag2Cell.whiskerR (Diag2Cell.vcomp (Diag2Cell.whiskerR β F₂) (Diag2Cell.whiskerL G₁ α)) E) =
            Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerR β (F₂.comp E)) (Diag2Cell.whiskerL G₁ (Diag2Cell.whiskerR α E)))
              ((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₁ F₁ E))) :
    Diag3Cell.vcomp ((diagramHom2Cat Δ z₀ c).eqToHom₂ pTgt)
        ((diagramHom2Cat Δ z₀ c).whiskerL ((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₂ F₂ E))
          (Diag3Cell.whiskerR (Diag3Cell.inter β α) E)) =
      Diag3Cell.vcomp
        ((diagramHom2Cat Δ z₀ c).whiskerR (Diag3Cell.inter β (Diag2Cell.whiskerR α E))
          ((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₁ F₁ E)))
        ((diagramHom2Cat Δ z₀ c).eqToHom₂ pSrc) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ z₀ c).eqToHom₂ pTgt).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₂ F₂ E)).app z)
          ((Strict2Mod.inter (β.app z) (α.app z)).whiskerR (E.app z))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR (Strict2Mod.inter (β.app z) ((α.app z).whiskerR (E.app z)))
          (((diagramHom2Cat Δ z₀ c).eqToHom₁ (Diag1Cell.comp_assoc G₁ F₁ E)).app z))
        (((diagramHom2Cat Δ z₀ c).eqToHom₂ pSrc).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ z₀ c (Diag1Cell.comp_assoc G₂ F₂ E) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ z₀ c (Diag1Cell.comp_assoc G₁ F₁ E) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact s2_eqToHom₁_conj_id (Δ.K c z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((β.app z).natHom ((α.app z).app ((E.app z).mapObj x))) _ _

private theorem diag_inter_whiskerMid (Δ : DiagData) {a b c d : Δ.Obj}
    {H₁ H₂ : Diag1Cell Δ c d} (γ : Diag2Cell H₁ H₂) (G : Diag1Cell Δ b c)
    {F₁ F₂ : Diag1Cell Δ a b} (α : Diag2Cell F₁ F₂)
    (pTgt : Diag2Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₂ G F₂))
              (Diag2Cell.vcomp (Diag2Cell.whiskerL (H₂.comp G) α) (Diag2Cell.whiskerR (Diag2Cell.whiskerR γ G) F₁)) =
            Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerL H₂ (Diag2Cell.whiskerL G α)) (Diag2Cell.whiskerR γ (G.comp F₁)))
              ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₁ G F₁)))
    (pSrc : Diag2Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₂ G F₂))
              (Diag2Cell.vcomp (Diag2Cell.whiskerR (Diag2Cell.whiskerR γ G) F₂) (Diag2Cell.whiskerL (H₁.comp G) α)) =
            Diag2Cell.vcomp (Diag2Cell.vcomp (Diag2Cell.whiskerR γ (G.comp F₂)) (Diag2Cell.whiskerL H₁ (Diag2Cell.whiskerL G α)))
              ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₁ G F₁))) :
    Diag3Cell.vcomp ((diagramHom2Cat Δ a d).eqToHom₂ pTgt)
        ((diagramHom2Cat Δ a d).whiskerL ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₂ G F₂))
          (Diag3Cell.inter (Diag2Cell.whiskerR γ G) α)) =
      Diag3Cell.vcomp
        ((diagramHom2Cat Δ a d).whiskerR (Diag3Cell.inter γ (Diag2Cell.whiskerL G α))
          ((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₁ G F₁)))
        ((diagramHom2Cat Δ a d).eqToHom₂ pSrc) :=
  Diag3Cell.ext fun z => by
    change (PsNat2Cat _ _).vcomp (((diagramHom2Cat Δ a d).eqToHom₂ pTgt).app z)
        ((PsNat2Cat _ _).whiskerL (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₂ G F₂)).app z)
          (Strict2Mod.inter ((γ.app z).whiskerR (G.app z)) (α.app z))) =
      (PsNat2Cat _ _).vcomp
        ((PsNat2Cat _ _).whiskerR (Strict2Mod.inter (γ.app z) ((α.app z).whiskerL (G.app z)))
          (((diagramHom2Cat Δ a d).eqToHom₁ (Diag1Cell.comp_assoc H₁ G F₁)).app z))
        (((diagramHom2Cat Δ a d).eqToHom₂ pSrc).app z)
    rw [diagramHom2Cat_eqToHom₂_app, diagramHom2Cat_eqToHom₂_app]
    have h1 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H₂ G F₂) z rfl
    have h2 := diagramHom2Cat_eqToHom₁_app Δ a d (Diag1Cell.comp_assoc H₁ G F₁) z rfl
    refine Strict2Mod.ext fun x => ?_
    erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_whiskerL_app, PsNat2Cat_whiskerR_app,
        PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
    exact s2_eqToHom₁_conj_id (Δ.K d z) _ _ (congrArg (fun t => t.app x) h1) (congrArg (fun t => t.app x) h2)
      ((γ.app z).natHom ((G.app z).mapHom ((α.app z).app x))) _ _

private theorem diagramGray_G7 (Δ : DiagData) {a b c d : (diagramGrayCore Δ).Obj}
    (h : ((diagramGrayCore Δ).hom c d).Obj) {g g' : ((diagramGrayCore Δ).hom b c).Obj}
    {f f' : ((diagramGrayCore Δ).hom a b).Obj}
    (β : ((diagramGrayCore Δ).hom b c).Hom g g') (α : ((diagramGrayCore Δ).hom a b).Hom f f') :
    ((diagramGrayCore Δ).hom a d).vcomp
      (((diagramGrayCore Δ).hom a d).eqToHom₂ ((diagramGrayCore Δ).interTgt_whiskerL h β α))
      (((diagramGrayCore Δ).hom a d).whiskerL ((diagramGrayCore Δ).eqToHom₂ ((diagramGrayCore Δ).assoc₁ h g' f'))
        (Diag3Cell.inter ((diagramGrayCore Δ).whiskerL₂ h β) α)) =
    ((diagramGrayCore Δ).hom a d).vcomp
      (((diagramGrayCore Δ).hom a d).whiskerR ((diagramGrayCore Δ).whiskerL₃ h (Diag3Cell.inter β α))
        ((diagramGrayCore Δ).eqToHom₂ ((diagramGrayCore Δ).assoc₁ h g f)))
      (((diagramGrayCore Δ).hom a d).eqToHom₂ ((diagramGrayCore Δ).interSrc_whiskerL h β α)) :=
  diag_inter_whiskerL Δ h β α ((diagramGrayCore Δ).interTgt_whiskerL h β α) ((diagramGrayCore Δ).interSrc_whiskerL h β α)

private theorem diagramGray_G8 (Δ : DiagData) {z a b c : (diagramGrayCore Δ).Obj}
    {g g' : ((diagramGrayCore Δ).hom b c).Obj} {f f' : ((diagramGrayCore Δ).hom a b).Obj}
    (β : ((diagramGrayCore Δ).hom b c).Hom g g') (α : ((diagramGrayCore Δ).hom a b).Hom f f')
    (e : ((diagramGrayCore Δ).hom z a).Obj) :
    ((diagramGrayCore Δ).hom z c).vcomp
      (((diagramGrayCore Δ).hom z c).eqToHom₂ ((diagramGrayCore Δ).interTgt_whiskerR β α e))
      (((diagramGrayCore Δ).hom z c).whiskerL ((diagramGrayCore Δ).eqToHom₂ ((diagramGrayCore Δ).assoc₁ g' f' e))
        ((diagramGrayCore Δ).whiskerR₃ (Diag3Cell.inter β α) e)) =
    ((diagramGrayCore Δ).hom z c).vcomp
      (((diagramGrayCore Δ).hom z c).whiskerR (Diag3Cell.inter β ((diagramGrayCore Δ).whiskerR₂ α e))
        ((diagramGrayCore Δ).eqToHom₂ ((diagramGrayCore Δ).assoc₁ g f e)))
      (((diagramGrayCore Δ).hom z c).eqToHom₂ ((diagramGrayCore Δ).interSrc_whiskerR β α e)) :=
  diag_inter_whiskerR Δ β α e ((diagramGrayCore Δ).interTgt_whiskerR β α e) ((diagramGrayCore Δ).interSrc_whiskerR β α e)

private theorem diagramGray_G9 (Δ : DiagData) {a b c d : (diagramGrayCore Δ).Obj}
    {h h' : ((diagramGrayCore Δ).hom c d).Obj} (γ : ((diagramGrayCore Δ).hom c d).Hom h h')
    (g : ((diagramGrayCore Δ).hom b c).Obj) {f f' : ((diagramGrayCore Δ).hom a b).Obj}
    (α : ((diagramGrayCore Δ).hom a b).Hom f f') :
    ((diagramGrayCore Δ).hom a d).vcomp
      (((diagramGrayCore Δ).hom a d).eqToHom₂ ((diagramGrayCore Δ).interTgt_whiskerMid γ g α))
      (((diagramGrayCore Δ).hom a d).whiskerL ((diagramGrayCore Δ).eqToHom₂ ((diagramGrayCore Δ).assoc₁ h' g f'))
        (Diag3Cell.inter ((diagramGrayCore Δ).whiskerR₂ γ g) α)) =
    ((diagramGrayCore Δ).hom a d).vcomp
      (((diagramGrayCore Δ).hom a d).whiskerR (Diag3Cell.inter γ ((diagramGrayCore Δ).whiskerL₂ g α))
        ((diagramGrayCore Δ).eqToHom₂ ((diagramGrayCore Δ).assoc₁ h g f)))
      (((diagramGrayCore Δ).hom a d).eqToHom₂ ((diagramGrayCore Δ).interSrc_whiskerMid γ g α)) :=
  diag_inter_whiskerMid Δ γ g α ((diagramGrayCore Δ).interTgt_whiskerMid γ g α) ((diagramGrayCore Δ).interSrc_whiskerMid γ g α)

/-- The `Type 0` diagram Gray-category `diagramGray Δ` of strict 2-category-valued presheaves
with pseudonaturality squares along `Δ.E` and all nine Gray-category axioms **(G1)–(G9)**. -/
def diagramGray (Δ : DiagData) : GrayCategory where
  toGrayCore := diagramGrayCore Δ
  inter := fun {_ _ _ _ _ _ _} β α => Diag3Cell.inter β α
  interInv := fun {_ _ _ _ _ _ _} β α => Diag3Cell.interInv β α
  inter_inv_comp := fun {_ _ _ _ _ _ _} β α => Diag3Cell.ext fun z =>
    (indexedGray (fun a => Δ.K a z)).inter_inv_comp (β.app z) (α.app z)
  inter_comp_inv := fun {_ _ _ _ _ _ _} β α => Diag3Cell.ext fun z =>
    (indexedGray (fun a => Δ.K a z)).inter_comp_inv (β.app z) (α.app z)
  inter_natural := fun {_ _ _ _ _ _ _ _ _ _ _} Ψ Φ => Diag3Cell.ext fun z =>
    (indexedGray (fun a => Δ.K a z)).inter_natural (Ψ.app z) (Φ.app z)
  inter_id_left := fun {_ _ _} G {_ _} α => diag_inter_id_left Δ G α
    ((diagramGrayCore Δ).interTgt_id_left G α) ((diagramGrayCore Δ).interSrc_id_left G α)
  inter_id_right := fun {_ _ _ _ _} β F => diag_inter_id_right Δ β F
    ((diagramGrayCore Δ).interTgt_id_right β F) ((diagramGrayCore Δ).interSrc_id_right β F)
  inter_comp_left := fun {_ _ _ _ _ _ _ _} β₂ β₁ α => diag_inter_comp_left Δ β₂ β₁ α
    ((diagramGrayCore Δ).interTgt_comp_left β₂ β₁ α)
    ((diagramGrayCore Δ).interMid_comp_left β₂ β₁ α)
    ((diagramGrayCore Δ).interSrc_comp_left β₂ β₁ α)
  inter_comp_right := fun {_ _ _ _ _ _ _ _} β α₂ α₁ => diag_inter_comp_right Δ β α₂ α₁
    ((diagramGrayCore Δ).interTgt_comp_right β α₂ α₁)
    ((diagramGrayCore Δ).interMid_comp_right β α₂ α₁)
    ((diagramGrayCore Δ).interSrc_comp_right β α₂ α₁)
  inter_whiskerL := fun {_ _ _ _} H {_ _ _ _} β α => diagramGray_G7 Δ H β α
  inter_whiskerR := fun {_ _ _ _ _ _ _ _} β α E => diagramGray_G8 Δ β α E
  inter_whiskerMid := fun {_ _ _ _ _ _} γ G {_ _} α => diagramGray_G9 Δ γ G α

end DiagramGray

/-! ## 4. Pullback & 2-Cell Sub-Gray-Category Constructions (`pullbackGray`, `sub2Gray`) -/

section PullbackAndSub2Gray

/-- Transport a 1-cell in a `Strict2Cat` along endpoint equalities (reduces definitionally on `rfl`). -/
def s2TransportHom (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b) (f : C.Hom a b) : C.Hom a' b' :=
  ha ▸ hb ▸ f

/-- Transport a 2-cell in a `Strict2Cat` along endpoint equalities (reduces definitionally on `rfl`). -/
def s2TransportHom2 (C : Strict2Cat) {a a' b b' : C.Obj}
    (ha : a' = a) (hb : b' = b) {f g : C.Hom a b} (Φ : C.Hom2 f g) :
    C.Hom2 (s2TransportHom C ha hb f) (s2TransportHom C ha hb g) := by
  cases ha; cases hb; exact Φ

/-- Strict 1-cell monoid structure over `G.Obj` equipped with a strict homomorphism into `G.Hom₁`. -/
structure GrayPullbackData (G : GrayCategory) where
  Hom₁ : G.Obj → G.Obj → Type
  id₁ : ∀ (a : G.Obj), Hom₁ a a
  comp₁ : ∀ {a b c : G.Obj}, Hom₁ b c → Hom₁ a b → Hom₁ a c
  id_comp₁ : ∀ {a b : G.Obj} (p : Hom₁ a b), comp₁ (id₁ b) p = p
  comp₁_id : ∀ {a b : G.Obj} (p : Hom₁ a b), comp₁ p (id₁ a) = p
  assoc₁ : ∀ {a b c d : G.Obj} (r : Hom₁ c d) (q : Hom₁ b c) (p : Hom₁ a b),
    comp₁ (comp₁ r q) p = comp₁ r (comp₁ q p)
  eval : ∀ {a b : G.Obj}, Hom₁ a b → G.Hom₁ a b
  eval_id : ∀ (a : G.Obj), eval (id₁ a) = G.id₁ a
  eval_comp : ∀ {a b c : G.Obj} (q : Hom₁ b c) (p : Hom₁ a b),
    eval (comp₁ q p) = G.comp₁ (eval q) (eval p)

private def pullbackHom2CatCore (G : GrayCategory) (D : GrayPullbackData G)
    (a b : G.Obj) : Strict2CatCore where
  Obj := D.Hom₁ a b
  Hom p q := G.Hom₂ (D.eval p) (D.eval q)
  Hom2 α β := G.Hom₃ α β
  id₁ p := (G.hom a b).id₁ (D.eval p)
  comp₁ β α := (G.hom a b).comp₁ β α
  id₂ α := (G.hom a b).id₂ α
  vcomp Ψ Φ := (G.hom a b).vcomp Ψ Φ
  hcomp Ψ Φ := (G.hom a b).hcomp Ψ Φ
  id_comp₁ α := (G.hom a b).id_comp₁ α
  comp₁_id α := (G.hom a b).comp₁_id α
  assoc₁ γ β α := (G.hom a b).assoc₁ γ β α
  id_vcomp Φ := (G.hom a b).id_vcomp Φ
  vcomp_id Φ := (G.hom a b).vcomp_id Φ
  vcomp_assoc Θ Ψ Φ := (G.hom a b).vcomp_assoc Θ Ψ Φ
  hcomp_id β α := (G.hom a b).hcomp_id β α
  interchange Ψ₂ Φ₂ Ψ₁ Φ₁ := (G.hom a b).interchange Ψ₂ Φ₂ Ψ₁ Φ₁

private theorem pullbackHom2CatCore_eqToHom₁ (G : GrayCategory) (D : GrayPullbackData G)
    {a b : G.Obj} {p q : D.Hom₁ a b} (h : p = q) :
    (pullbackHom2CatCore G D a b).eqToHom₁ h = (G.hom a b).eqToHom₁ (congrArg D.eval h) := by
  cases h; rfl

private theorem pullbackHom2CatCore_eqToHom₂ (G : GrayCategory) (D : GrayPullbackData G)
    {a b : G.Obj} {p q : D.Hom₁ a b} {α β : G.Hom₂ (D.eval p) (D.eval q)} (h : α = β) :
    (pullbackHom2CatCore G D a b).eqToHom₂ h = (G.hom a b).eqToHom₂ h := by
  cases h; rfl

private theorem pb_whisker_eq_bridge (G : GrayCategory) (D : GrayPullbackData G)
    {a b : G.Obj} {p₁ p₂ q₁ q₂ : D.Hom₁ a b}
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α₁ α₂ : G.Hom₂ (D.eval p₁) (D.eval q₁)}
    {β₁ β₂ : G.Hom₂ (D.eval p₂) (D.eval q₂)}
    (Φ : G.Hom₃ α₁ α₂) (Ψ : G.Hom₃ β₁ β₂)
    (h₁ : (G.hom a b).comp₁ ((pullbackHom2CatCore G D a b).eqToHom₁ hq) α₁ =
          (G.hom a b).comp₁ β₁ ((pullbackHom2CatCore G D a b).eqToHom₁ hp))
    (h₂ : (G.hom a b).comp₁ ((pullbackHom2CatCore G D a b).eqToHom₁ hq) α₂ =
          (G.hom a b).comp₁ β₂ ((pullbackHom2CatCore G D a b).eqToHom₁ hp))
    (H : (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (by subst hp; subst hq; exact h₂))
           ((G.hom a b).whiskerL ((G.hom a b).eqToHom₁ (congrArg D.eval hq)) Φ) =
         (G.hom a b).vcomp ((G.hom a b).whiskerR Ψ ((G.hom a b).eqToHom₁ (congrArg D.eval hp)))
           ((G.hom a b).eqToHom₂ (by subst hp; subst hq; exact h₁))) :
    (pullbackHom2CatCore G D a b).vcomp ((pullbackHom2CatCore G D a b).eqToHom₂ h₂)
      ((pullbackHom2CatCore G D a b).whiskerL ((pullbackHom2CatCore G D a b).eqToHom₁ hq) Φ) =
    (pullbackHom2CatCore G D a b).vcomp
      ((pullbackHom2CatCore G D a b).whiskerR Ψ ((pullbackHom2CatCore G D a b).eqToHom₁ hp))
      ((pullbackHom2CatCore G D a b).eqToHom₂ h₁) := by
  subst hp; subst hq
  change (G.hom a b).vcomp ((pullbackHom2CatCore G D a b).eqToHom₂ h₂) _ =
    (G.hom a b).vcomp _ ((pullbackHom2CatCore G D a b).eqToHom₂ h₁)
  rw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
  exact H

private def pullbackHom2Cat (G : GrayCategory) (D : GrayPullbackData G)
    (a b : G.Obj) : Strict2Cat where
  toStrict2CatCore := pullbackHom2CatCore G D a b
  id_hcomp Φ := by
    change (G.hom a b).vcomp ((pullbackHom2CatCore G D a b).eqToHom₂ _) _ =
      (G.hom a b).vcomp _ ((pullbackHom2CatCore G D a b).eqToHom₂ _)
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact (G.hom a b).id_hcomp Φ
  hcomp_id_right Φ := by
    change (G.hom a b).vcomp ((pullbackHom2CatCore G D a b).eqToHom₂ _) _ =
      (G.hom a b).vcomp _ ((pullbackHom2CatCore G D a b).eqToHom₂ _)
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact (G.hom a b).hcomp_id_right Φ
  hcomp_assoc Θ Ψ Φ := by
    change (G.hom a b).vcomp ((pullbackHom2CatCore G D a b).eqToHom₂ _) _ =
      (G.hom a b).vcomp _ ((pullbackHom2CatCore G D a b).eqToHom₂ _)
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact (G.hom a b).hcomp_assoc Θ Ψ Φ

private theorem pb_whiskerL₂_id (G : GrayCategory) {a b c : G.Obj}
    {g : G.Hom₁ b c} {f : G.Hom₁ a b} {gf : G.Hom₁ a c} (hgf : gf = G.comp₁ g f) :
    s2TransportHom (G.hom a c) hgf hgf (G.whiskerL₂ g ((G.hom a b).id₁ f)) = (G.hom a c).id₁ gf := by
  subst hgf; exact G.whiskerL₂_id g f

private theorem pb_whiskerL₂_comp (G : GrayCategory) {a b c : G.Obj}
    {g : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂)
    {gf₁ gf₂ gf₃ : G.Hom₁ a c}
    (h1 : gf₁ = G.comp₁ g f₁) (h2 : gf₂ = G.comp₁ g f₂) (h3 : gf₃ = G.comp₁ g f₃) :
    s2TransportHom (G.hom a c) h1 h3 (G.whiskerL₂ g ((G.hom a b).comp₁ α₂ α₁)) =
      (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h2 h3 (G.whiskerL₂ g α₂))
                        (s2TransportHom (G.hom a c) h1 h2 (G.whiskerL₂ g α₁)) := by
  subst h1; subst h2; subst h3; exact G.whiskerL₂_comp g α₂ α₁

private theorem pb_whiskerL₃_id (G : GrayCategory) {a b c : G.Obj}
    {g : G.Hom₁ b c} {f f' : G.Hom₁ a b} (α : G.Hom₂ f f')
    {gf gf' : G.Hom₁ a c} (h1 : gf = G.comp₁ g f) (h2 : gf' = G.comp₁ g f') :
    s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerL₃ g ((G.hom a b).id₂ α)) =
      (G.hom a c).id₂ (s2TransportHom (G.hom a c) h1 h2 (G.whiskerL₂ g α)) := by
  subst h1; subst h2; exact G.whiskerL₃_id g α

private theorem pb_whiskerL₃_vcomp (G : GrayCategory) {a b c : G.Obj}
    {g : G.Hom₁ b c} {f f' : G.Hom₁ a b} {α₁ α₂ α₃ : G.Hom₂ f f'}
    (Φ₂ : G.Hom₃ α₂ α₃) (Φ₁ : G.Hom₃ α₁ α₂)
    {gf gf' : G.Hom₁ a c} (h1 : gf = G.comp₁ g f) (h2 : gf' = G.comp₁ g f') :
    s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerL₃ g ((G.hom a b).vcomp Φ₂ Φ₁)) =
      (G.hom a c).vcomp (s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerL₃ g Φ₂))
                        (s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerL₃ g Φ₁)) := by
  subst h1; subst h2; exact G.whiskerL₃_vcomp g Φ₂ Φ₁

private theorem pb_whiskerL₃_hcomp (G : GrayCategory) {a b c : G.Obj}
    {g : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ f₂ f₃} {α₁ α₂ : G.Hom₂ f₁ f₂}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂)
    {gf₁ gf₂ gf₃ : G.Hom₁ a c}
    (h1 : gf₁ = G.comp₁ g f₁) (h2 : gf₂ = G.comp₁ g f₂) (h3 : gf₃ = G.comp₁ g f₃) :
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (pb_whiskerL₂_comp G β₂ α₂ h1 h2 h3))
      (s2TransportHom2 (G.hom a c) h1 h3 (G.whiskerL₃ g ((G.hom a b).hcomp Ψ Φ))) =
    (G.hom a c).vcomp
      ((G.hom a c).hcomp (s2TransportHom2 (G.hom a c) h2 h3 (G.whiskerL₃ g Ψ))
                         (s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerL₃ g Φ)))
      ((G.hom a c).eqToHom₂ (pb_whiskerL₂_comp G β₁ α₁ h1 h2 h3)) := by
  subst h1; subst h2; subst h3; exact G.whiskerL₃_hcomp g Ψ Φ

private theorem pb_whiskerR₂_id (G : GrayCategory) {a b c : G.Obj}
    {g : G.Hom₁ b c} {f : G.Hom₁ a b} {gf : G.Hom₁ a c} (hgf : gf = G.comp₁ g f) :
    s2TransportHom (G.hom a c) hgf hgf (G.whiskerR₂ ((G.hom b c).id₁ g) f) = (G.hom a c).id₁ gf := by
  subst hgf; exact G.whiskerR₂_id g f

private theorem pb_whiskerR₂_comp (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) {f : G.Hom₁ a b}
    {g1f g2f g3f : G.Hom₁ a c}
    (h1 : g1f = G.comp₁ g₁ f) (h2 : g2f = G.comp₁ g₂ f) (h3 : g3f = G.comp₁ g₃ f) :
    s2TransportHom (G.hom a c) h1 h3 (G.whiskerR₂ ((G.hom b c).comp₁ β₂ β₁) f) =
      (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h2 h3 (G.whiskerR₂ β₂ f))
                        (s2TransportHom (G.hom a c) h1 h2 (G.whiskerR₂ β₁ f)) := by
  subst h1; subst h2; subst h3; exact G.whiskerR₂_comp β₂ β₁ f

private theorem pb_whiskerR₃_id (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') {f : G.Hom₁ a b}
    {gf g'f : G.Hom₁ a c} (h1 : gf = G.comp₁ g f) (h2 : g'f = G.comp₁ g' f) :
    s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerR₃ ((G.hom b c).id₂ β) f) =
      (G.hom a c).id₂ (s2TransportHom (G.hom a c) h1 h2 (G.whiskerR₂ β f)) := by
  subst h1; subst h2; exact G.whiskerR₃_id β f

private theorem pb_whiskerR₃_vcomp (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {β₁ β₂ β₃ : G.Hom₂ g g'}
    (Ψ₂ : G.Hom₃ β₂ β₃) (Ψ₁ : G.Hom₃ β₁ β₂) {f : G.Hom₁ a b}
    {gf g'f : G.Hom₁ a c} (h1 : gf = G.comp₁ g f) (h2 : g'f = G.comp₁ g' f) :
    s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerR₃ ((G.hom b c).vcomp Ψ₂ Ψ₁) f) =
      (G.hom a c).vcomp (s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerR₃ Ψ₂ f))
                        (s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerR₃ Ψ₁ f)) := by
  subst h1; subst h2; exact G.whiskerR₃_vcomp Ψ₂ Ψ₁ f

private theorem pb_whiskerR₃_hcomp (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₂ g₃} {α₁ α₂ : G.Hom₂ g₁ g₂}
    (Ψ : G.Hom₃ β₁ β₂) (Φ : G.Hom₃ α₁ α₂) {f : G.Hom₁ a b}
    {g1f g2f g3f : G.Hom₁ a c}
    (h1 : g1f = G.comp₁ g₁ f) (h2 : g2f = G.comp₁ g₂ f) (h3 : g3f = G.comp₁ g₃ f) :
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (pb_whiskerR₂_comp G β₂ α₂ h1 h2 h3))
      (s2TransportHom2 (G.hom a c) h1 h3 (G.whiskerR₃ ((G.hom b c).hcomp Ψ Φ) f)) =
    (G.hom a c).vcomp
      ((G.hom a c).hcomp (s2TransportHom2 (G.hom a c) h2 h3 (G.whiskerR₃ Ψ f))
                         (s2TransportHom2 (G.hom a c) h1 h2 (G.whiskerR₃ Φ f)))
      ((G.hom a c).eqToHom₂ (pb_whiskerR₂_comp G β₁ α₁ h1 h2 h3)) := by
  subst h1; subst h2; subst h3; exact G.whiskerR₃_hcomp Ψ Φ f

private theorem pb_id_whiskerL₂ (G : GrayCategory) {a b : G.Obj}
    {idb : G.Hom₁ b b} (hid : idb = G.id₁ b)
    {f f' : G.Hom₁ a b} (α : G.Hom₂ f f')
    {idf idf' : G.Hom₁ a b} (h1 : idf = G.comp₁ idb f) (h2 : idf' = G.comp₁ idb f')
    (he1 : idf = f) (he2 : idf' = f') :
    (G.hom a b).comp₁ ((G.hom a b).eqToHom₁ he2)
      (s2TransportHom (G.hom a b) h1 h2 (G.whiskerL₂ idb α)) =
    (G.hom a b).comp₁ α ((G.hom a b).eqToHom₁ he1) := by
  subst hid; subst h1; subst h2; exact G.id_whiskerL₂ α

private theorem pb_whiskerR_id₂ (G : GrayCategory) {a b : G.Obj}
    {ida : G.Hom₁ a a} (hid : ida = G.id₁ a)
    {g g' : G.Hom₁ a b} (β : G.Hom₂ g g')
    {gid g'id : G.Hom₁ a b} (h1 : gid = G.comp₁ g ida) (h2 : g'id = G.comp₁ g' ida)
    (he1 : gid = g) (he2 : g'id = g') :
    (G.hom a b).comp₁ ((G.hom a b).eqToHom₁ he2)
      (s2TransportHom (G.hom a b) h1 h2 (G.whiskerR₂ β ida)) =
    (G.hom a b).comp₁ β ((G.hom a b).eqToHom₁ he1) := by
  subst hid; subst h1; subst h2; exact G.whiskerR_id₂ β

private theorem pb_comp_whiskerL₂ (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f f' : G.Hom₁ a b} (α : G.Hom₂ f f')
    {hg : G.Hom₁ b d} (hhg : hg = G.comp₁ h g)
    {gf gf' : G.Hom₁ a c} (hgf : gf = G.comp₁ g f) (hgf' : gf' = G.comp₁ g f')
    {hg_f hg_f' h_gf h_gf' : G.Hom₁ a d}
    (h1 : hg_f = G.comp₁ hg f) (h2 : hg_f' = G.comp₁ hg f')
    (h3 : h_gf = G.comp₁ h gf) (h4 : h_gf' = G.comp₁ h gf')
    (ha1 : hg_f = h_gf) (ha2 : hg_f' = h_gf') :
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ ha2)
      (s2TransportHom (G.hom a d) h1 h2 (G.whiskerL₂ hg α)) =
    (G.hom a d).comp₁
      (s2TransportHom (G.hom a d) h3 h4 (G.whiskerL₂ h (s2TransportHom (G.hom a c) hgf hgf' (G.whiskerL₂ g α))))
      ((G.hom a d).eqToHom₁ ha1) := by
  subst hhg; subst hgf; subst hgf'; subst h1; subst h2; subst h3; subst h4
  exact G.comp_whiskerL₂ h g α

private theorem pb_whiskerR_comp₂ (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gf : G.Hom₁ a c} (hgf : gf = G.comp₁ g f)
    {hg h'g : G.Hom₁ b d} (hhg : hg = G.comp₁ h g) (hh'g : h'g = G.comp₁ h' g)
    {hg_f h'g_f h_gf h'_gf : G.Hom₁ a d}
    (h1 : hg_f = G.comp₁ hg f) (h2 : h'g_f = G.comp₁ h'g f)
    (h3 : h_gf = G.comp₁ h gf) (h4 : h'_gf = G.comp₁ h' gf)
    (ha1 : hg_f = h_gf) (ha2 : h'g_f = h'_gf) :
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ ha2)
      (s2TransportHom (G.hom a d) h1 h2 (G.whiskerR₂ (s2TransportHom (G.hom b d) hhg hh'g (G.whiskerR₂ γ g)) f)) =
    (G.hom a d).comp₁
      (s2TransportHom (G.hom a d) h3 h4 (G.whiskerR₂ γ gf))
      ((G.hom a d).eqToHom₁ ha1) := by
  subst hgf; subst hhg; subst hh'g; subst h1; subst h2; subst h3; subst h4
  exact G.whiskerR_comp₂ γ g f

private theorem pb_whisker_mid₂ (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') {f : G.Hom₁ a b}
    {hg hg' : G.Hom₁ b d} (hhg : hg = G.comp₁ h g) (hhg' : hg' = G.comp₁ h g')
    {gf g'f : G.Hom₁ a c} (hgf : gf = G.comp₁ g f) (hg'f : g'f = G.comp₁ g' f)
    {hg_f hg'_f h_gf h_g'f : G.Hom₁ a d}
    (h1 : hg_f = G.comp₁ hg f) (h2 : hg'_f = G.comp₁ hg' f)
    (h3 : h_gf = G.comp₁ h gf) (h4 : h_g'f = G.comp₁ h g'f)
    (ha1 : hg_f = h_gf) (ha2 : hg'_f = h_g'f) :
    (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ ha2)
      (s2TransportHom (G.hom a d) h1 h2 (G.whiskerR₂ (s2TransportHom (G.hom b d) hhg hhg' (G.whiskerL₂ h β)) f)) =
    (G.hom a d).comp₁
      (s2TransportHom (G.hom a d) h3 h4 (G.whiskerL₂ h (s2TransportHom (G.hom a c) hgf hg'f (G.whiskerR₂ β f))))
      ((G.hom a d).eqToHom₁ ha1) := by
  subst hhg; subst hhg'; subst hgf; subst hg'f; subst h1; subst h2; subst h3; subst h4
  exact G.whisker_mid₂ h β f

private theorem pb_id_whiskerL₃ (G : GrayCategory) {a b : G.Obj}
    {idb : G.Hom₁ b b} (hid : idb = G.id₁ b)
    {f f' : G.Hom₁ a b} {α α' : G.Hom₂ f f'} (Φ : G.Hom₃ α α')
    {idf idf' : G.Hom₁ a b} (h1 : idf = G.comp₁ idb f) (h2 : idf' = G.comp₁ idb f')
    (he1 : idf = f) (he2 : idf' = f') :
    (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (pb_id_whiskerL₂ G hid α' h1 h2 he1 he2))
      ((G.hom a b).whiskerL ((G.hom a b).eqToHom₁ he2)
        (s2TransportHom2 (G.hom a b) h1 h2 (G.whiskerL₃ idb Φ))) =
    (G.hom a b).vcomp ((G.hom a b).whiskerR Φ ((G.hom a b).eqToHom₁ he1))
      ((G.hom a b).eqToHom₂ (pb_id_whiskerL₂ G hid α h1 h2 he1 he2)) := by
  subst hid; subst h1; subst h2; exact G.id_whiskerL₃ Φ

private theorem pb_whiskerR_id₃ (G : GrayCategory) {a b : G.Obj}
    {ida : G.Hom₁ a a} (hid : ida = G.id₁ a)
    {g g' : G.Hom₁ a b} {β β' : G.Hom₂ g g'} (Ψ : G.Hom₃ β β')
    {gid g'id : G.Hom₁ a b} (h1 : gid = G.comp₁ g ida) (h2 : g'id = G.comp₁ g' ida)
    (he1 : gid = g) (he2 : g'id = g') :
    (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (pb_whiskerR_id₂ G hid β' h1 h2 he1 he2))
      ((G.hom a b).whiskerL ((G.hom a b).eqToHom₁ he2)
        (s2TransportHom2 (G.hom a b) h1 h2 (G.whiskerR₃ Ψ ida))) =
    (G.hom a b).vcomp ((G.hom a b).whiskerR Ψ ((G.hom a b).eqToHom₁ he1))
      ((G.hom a b).eqToHom₂ (pb_whiskerR_id₂ G hid β h1 h2 he1 he2)) := by
  subst hid; subst h1; subst h2; exact G.whiskerR_id₃ Ψ

private theorem pb_comp_whiskerL₃ (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    {α α' : G.Hom₂ f f'} (Φ : G.Hom₃ α α')
    {hg : G.Hom₁ b d} (hhg : hg = G.comp₁ h g)
    {gf gf' : G.Hom₁ a c} (hgf : gf = G.comp₁ g f) (hgf' : gf' = G.comp₁ g f')
    {hg_f hg_f' h_gf h_gf' : G.Hom₁ a d}
    (h1 : hg_f = G.comp₁ hg f) (h2 : hg_f' = G.comp₁ hg f')
    (h3 : h_gf = G.comp₁ h gf) (h4 : h_gf' = G.comp₁ h gf')
    (ha1 : hg_f = h_gf) (ha2 : hg_f' = h_gf') :
    (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (pb_comp_whiskerL₂ G α' hhg hgf hgf' h1 h2 h3 h4 ha1 ha2))
      ((G.hom a d).whiskerL ((G.hom a d).eqToHom₁ ha2)
        (s2TransportHom2 (G.hom a d) h1 h2 (G.whiskerL₃ hg Φ))) =
    (G.hom a d).vcomp
      ((G.hom a d).whiskerR
        (s2TransportHom2 (G.hom a d) h3 h4 (G.whiskerL₃ h (s2TransportHom2 (G.hom a c) hgf hgf' (G.whiskerL₃ g Φ))))
        ((G.hom a d).eqToHom₁ ha1))
      ((G.hom a d).eqToHom₂ (pb_comp_whiskerL₂ G α hhg hgf hgf' h1 h2 h3 h4 ha1 ha2)) := by
  subst hhg; subst hgf; subst hgf'; subst h1; subst h2; subst h3; subst h4
  exact G.comp_whiskerL₃ h g Φ

private theorem pb_whiskerR_comp₃ (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} {γ γ' : G.Hom₂ h h'} (Θ : G.Hom₃ γ γ')
    {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gf : G.Hom₁ a c} (hgf : gf = G.comp₁ g f)
    {hg h'g : G.Hom₁ b d} (hhg : hg = G.comp₁ h g) (hh'g : h'g = G.comp₁ h' g)
    {hg_f h'g_f h_gf h'_gf : G.Hom₁ a d}
    (h1 : hg_f = G.comp₁ hg f) (h2 : h'g_f = G.comp₁ h'g f)
    (h3 : h_gf = G.comp₁ h gf) (h4 : h'_gf = G.comp₁ h' gf)
    (ha1 : hg_f = h_gf) (ha2 : h'g_f = h'_gf) :
    (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (pb_whiskerR_comp₂ G γ' hgf hhg hh'g h1 h2 h3 h4 ha1 ha2))
      ((G.hom a d).whiskerL ((G.hom a d).eqToHom₁ ha2)
        (s2TransportHom2 (G.hom a d) h1 h2 (G.whiskerR₃ (s2TransportHom2 (G.hom b d) hhg hh'g (G.whiskerR₃ Θ g)) f))) =
    (G.hom a d).vcomp
      ((G.hom a d).whiskerR (s2TransportHom2 (G.hom a d) h3 h4 (G.whiskerR₃ Θ gf))
        ((G.hom a d).eqToHom₁ ha1))
      ((G.hom a d).eqToHom₂ (pb_whiskerR_comp₂ G γ hgf hhg hh'g h1 h2 h3 h4 ha1 ha2)) := by
  subst hgf; subst hhg; subst hh'g; subst h1; subst h2; subst h3; subst h4
  exact G.whiskerR_comp₃ Θ g f

private theorem pb_whisker_mid₃ (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g g' : G.Hom₁ b c} {β β' : G.Hom₂ g g'} (Ψ : G.Hom₃ β β')
    {f : G.Hom₁ a b}
    {hg hg' : G.Hom₁ b d} (hhg : hg = G.comp₁ h g) (hhg' : hg' = G.comp₁ h g')
    {gf g'f : G.Hom₁ a c} (hgf : gf = G.comp₁ g f) (hg'f : g'f = G.comp₁ g' f)
    {hg_f hg'_f h_gf h_g'f : G.Hom₁ a d}
    (h1 : hg_f = G.comp₁ hg f) (h2 : hg'_f = G.comp₁ hg' f)
    (h3 : h_gf = G.comp₁ h gf) (h4 : h_g'f = G.comp₁ h g'f)
    (ha1 : hg_f = h_gf) (ha2 : hg'_f = h_g'f) :
    (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (pb_whisker_mid₂ G β' hhg hhg' hgf hg'f h1 h2 h3 h4 ha1 ha2))
      ((G.hom a d).whiskerL ((G.hom a d).eqToHom₁ ha2)
        (s2TransportHom2 (G.hom a d) h1 h2 (G.whiskerR₃ (s2TransportHom2 (G.hom b d) hhg hhg' (G.whiskerL₃ h Ψ)) f))) =
    (G.hom a d).vcomp
      ((G.hom a d).whiskerR
        (s2TransportHom2 (G.hom a d) h3 h4 (G.whiskerL₃ h (s2TransportHom2 (G.hom a c) hgf hg'f (G.whiskerR₃ Ψ f))))
        ((G.hom a d).eqToHom₁ ha1))
      ((G.hom a d).eqToHom₂ (pb_whisker_mid₂ G β hhg hhg' hgf hg'f h1 h2 h3 h4 ha1 ha2)) := by
  subst hhg; subst hhg'; subst hgf; subst hg'f; subst h1; subst h2; subst h3; subst h4
  exact G.whisker_mid₃ h Ψ f

private def pullbackGrayCore (G : GrayCategory) (D : GrayPullbackData G) : GrayCore where
  Obj := G.Obj
  hom a b := pullbackHom2Cat G D a b
  id₁ a := D.id₁ a
  comp₁ q p := D.comp₁ q p
  id_comp₁ p := D.id_comp₁ p
  comp₁_id p := D.comp₁_id p
  assoc₁ r q p := D.assoc₁ r q p
  whiskerL₂ {a b c} q {p p'} α :=
    s2TransportHom (G.hom a c) (D.eval_comp q p) (D.eval_comp q p') (G.whiskerL₂ (D.eval q) α)
  whiskerR₂ {a b c} {q q'} β p :=
    s2TransportHom (G.hom a c) (D.eval_comp q p) (D.eval_comp q' p) (G.whiskerR₂ β (D.eval p))
  whiskerL₃ {a b c} q {p p'} {_ _} Φ :=
    s2TransportHom2 (G.hom a c) (D.eval_comp q p) (D.eval_comp q p') (G.whiskerL₃ (D.eval q) Φ)
  whiskerR₃ {a b c} {q q'} {_ _} Ψ p :=
    s2TransportHom2 (G.hom a c) (D.eval_comp q p) (D.eval_comp q' p) (G.whiskerR₃ Ψ (D.eval p))
  whiskerL₂_id q p := pb_whiskerL₂_id G (D.eval_comp q p)
  whiskerL₂_comp := fun {_ _ _} q {_ _ _} α₂ α₁ =>
    pb_whiskerL₂_comp G α₂ α₁ (D.eval_comp q _) (D.eval_comp q _) (D.eval_comp q _)
  whiskerL₃_id := fun {_ _ _} q {_ _} α =>
    pb_whiskerL₃_id G α (D.eval_comp q _) (D.eval_comp q _)
  whiskerL₃_vcomp := fun {_ _ _} q {_ _ _ _ _} Φ₂ Φ₁ =>
    pb_whiskerL₃_vcomp G Φ₂ Φ₁ (D.eval_comp q _) (D.eval_comp q _)
  whiskerL₃_hcomp := fun {_ _ _} q {_ _ _ _ _ _ _} Ψ Φ => by
    change (G.hom _ _).vcomp ((pullbackHom2CatCore G D _ _).eqToHom₂ _) _ =
      (G.hom _ _).vcomp _ ((pullbackHom2CatCore G D _ _).eqToHom₂ _)
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact pb_whiskerL₃_hcomp G Ψ Φ (D.eval_comp q _) (D.eval_comp q _) (D.eval_comp q _)
  whiskerR₂_id q p := pb_whiskerR₂_id G (D.eval_comp q p)
  whiskerR₂_comp β₂ β₁ p := pb_whiskerR₂_comp G β₂ β₁ (D.eval_comp _ p) (D.eval_comp _ p) (D.eval_comp _ p)
  whiskerR₃_id β p := pb_whiskerR₃_id G β (D.eval_comp _ p) (D.eval_comp _ p)
  whiskerR₃_vcomp Ψ₂ Ψ₁ p := pb_whiskerR₃_vcomp G Ψ₂ Ψ₁ (D.eval_comp _ p) (D.eval_comp _ p)
  whiskerR₃_hcomp Ψ Φ p := by
    change (G.hom _ _).vcomp ((pullbackHom2CatCore G D _ _).eqToHom₂ _) _ =
      (G.hom _ _).vcomp _ ((pullbackHom2CatCore G D _ _).eqToHom₂ _)
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact pb_whiskerR₃_hcomp G Ψ Φ (D.eval_comp _ p) (D.eval_comp _ p) (D.eval_comp _ p)
  id_whiskerL₂ {a b} {p p'} α := by
    change (G.hom a b).comp₁ ((pullbackHom2CatCore G D a b).eqToHom₁ (D.id_comp₁ p')) _ =
      (G.hom a b).comp₁ α ((pullbackHom2CatCore G D a b).eqToHom₁ (D.id_comp₁ p))
    erw [pullbackHom2CatCore_eqToHom₁, pullbackHom2CatCore_eqToHom₁]
    exact pb_id_whiskerL₂ G (D.eval_id b) α (D.eval_comp (D.id₁ b) p) (D.eval_comp (D.id₁ b) p')
      (congrArg D.eval (D.id_comp₁ p)) (congrArg D.eval (D.id_comp₁ p'))
  whiskerR_id₂ {a b} {q q'} β := by
    change (G.hom a b).comp₁ ((pullbackHom2CatCore G D a b).eqToHom₁ (D.comp₁_id q')) _ =
      (G.hom a b).comp₁ β ((pullbackHom2CatCore G D a b).eqToHom₁ (D.comp₁_id q))
    erw [pullbackHom2CatCore_eqToHom₁, pullbackHom2CatCore_eqToHom₁]
    exact pb_whiskerR_id₂ G (D.eval_id a) β (D.eval_comp q (D.id₁ a)) (D.eval_comp q' (D.id₁ a))
      (congrArg D.eval (D.comp₁_id q)) (congrArg D.eval (D.comp₁_id q'))
  comp_whiskerL₂ {a b c d} r q {p p'} α := by
    change (G.hom a d).comp₁ ((pullbackHom2CatCore G D a d).eqToHom₁ (D.assoc₁ r q p')) _ =
      (G.hom a d).comp₁ _ ((pullbackHom2CatCore G D a d).eqToHom₁ (D.assoc₁ r q p))
    erw [pullbackHom2CatCore_eqToHom₁, pullbackHom2CatCore_eqToHom₁]
    exact pb_comp_whiskerL₂ G α (D.eval_comp r q) (D.eval_comp q p) (D.eval_comp q p')
      (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r q) p')
      (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r (D.comp₁ q p'))
      (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r q p'))
  whiskerR_comp₂ {a b c d} {r r'} γ q p := by
    change (G.hom a d).comp₁ ((pullbackHom2CatCore G D a d).eqToHom₁ (D.assoc₁ r' q p)) _ =
      (G.hom a d).comp₁ _ ((pullbackHom2CatCore G D a d).eqToHom₁ (D.assoc₁ r q p))
    erw [pullbackHom2CatCore_eqToHom₁, pullbackHom2CatCore_eqToHom₁]
    exact pb_whiskerR_comp₂ G γ (D.eval_comp q p) (D.eval_comp r q) (D.eval_comp r' q)
      (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r' q) p)
      (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r' (D.comp₁ q p))
      (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r' q p))
  whisker_mid₂ {a b c d} r {q q'} β p := by
    change (G.hom a d).comp₁ ((pullbackHom2CatCore G D a d).eqToHom₁ (D.assoc₁ r q' p)) _ =
      (G.hom a d).comp₁ _ ((pullbackHom2CatCore G D a d).eqToHom₁ (D.assoc₁ r q p))
    erw [pullbackHom2CatCore_eqToHom₁, pullbackHom2CatCore_eqToHom₁]
    exact pb_whisker_mid₂ G β (D.eval_comp r q) (D.eval_comp r q') (D.eval_comp q p) (D.eval_comp q' p)
      (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r q') p)
      (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r (D.comp₁ q' p))
      (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r q' p))
  id_whiskerL₃ {a b} {p p'} {_ _} Φ :=
    pb_whisker_eq_bridge G D (D.id_comp₁ p) (D.id_comp₁ p') _ _ _ _
      (pb_id_whiskerL₃ G (D.eval_id b) Φ (D.eval_comp (D.id₁ b) p) (D.eval_comp (D.id₁ b) p')
        (congrArg D.eval (D.id_comp₁ p)) (congrArg D.eval (D.id_comp₁ p')))
  whiskerR_id₃ {a b} {q q'} {_ _} Ψ :=
    pb_whisker_eq_bridge G D (D.comp₁_id q) (D.comp₁_id q') _ _ _ _
      (pb_whiskerR_id₃ G (D.eval_id a) Ψ (D.eval_comp q (D.id₁ a)) (D.eval_comp q' (D.id₁ a))
        (congrArg D.eval (D.comp₁_id q)) (congrArg D.eval (D.comp₁_id q')))
  comp_whiskerL₃ {a b c d} r q {p p'} {_ _} Φ :=
    pb_whisker_eq_bridge G D (D.assoc₁ r q p) (D.assoc₁ r q p') _ _ _ _
      (pb_comp_whiskerL₃ G Φ (D.eval_comp r q) (D.eval_comp q p) (D.eval_comp q p')
        (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r q) p')
        (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r (D.comp₁ q p'))
        (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r q p')))
  whiskerR_comp₃ {a b c d} {r r'} {_ _} Θ q p :=
    pb_whisker_eq_bridge G D (D.assoc₁ r q p) (D.assoc₁ r' q p) _ _ _ _
      (pb_whiskerR_comp₃ G Θ (D.eval_comp q p) (D.eval_comp r q) (D.eval_comp r' q)
        (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r' q) p)
        (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r' (D.comp₁ q p))
        (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r' q p)))
  whisker_mid₃ {a b c d} r {q q'} {_ _} Ψ p :=
    pb_whisker_eq_bridge G D (D.assoc₁ r q p) (D.assoc₁ r q' p) _ _ _ _
      (pb_whisker_mid₃ G Ψ (D.eval_comp r q) (D.eval_comp r q') (D.eval_comp q p) (D.eval_comp q' p)
        (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r q') p)
        (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r (D.comp₁ q' p))
        (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r q' p)))

private def pb_inter_raw (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b} (β : G.Hom₂ g g') (α : G.Hom₂ f f')
    {gf gf' g'f g'f' : G.Hom₁ a c}
    (h00 : gf = G.comp₁ g f) (h01 : gf' = G.comp₁ g f')
    (h10 : g'f = G.comp₁ g' f) (h11 : g'f' = G.comp₁ g' f') :
    G.Hom₃ ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h01 h11 (G.whiskerR₂ β f'))
                              (s2TransportHom (G.hom a c) h00 h01 (G.whiskerL₂ g α)))
           ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h10 h11 (G.whiskerL₂ g' α))
                              (s2TransportHom (G.hom a c) h00 h10 (G.whiskerR₂ β f))) := by
  subst h00; subst h01; subst h10; subst h11; exact G.inter β α

private def pb_interInv_raw (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b} (β : G.Hom₂ g g') (α : G.Hom₂ f f')
    {gf gf' g'f g'f' : G.Hom₁ a c}
    (h00 : gf = G.comp₁ g f) (h01 : gf' = G.comp₁ g f')
    (h10 : g'f = G.comp₁ g' f) (h11 : g'f' = G.comp₁ g' f') :
    G.Hom₃ ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h10 h11 (G.whiskerL₂ g' α))
                              (s2TransportHom (G.hom a c) h00 h10 (G.whiskerR₂ β f)))
           ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h01 h11 (G.whiskerR₂ β f'))
                              (s2TransportHom (G.hom a c) h00 h01 (G.whiskerL₂ g α))) := by
  subst h00; subst h01; subst h10; subst h11; exact G.interInv β α

private theorem pb_inter_inv_comp (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b} (β : G.Hom₂ g g') (α : G.Hom₂ f f')
    {gf gf' g'f g'f' : G.Hom₁ a c}
    (h00 : gf = G.comp₁ g f) (h01 : gf' = G.comp₁ g f')
    (h10 : g'f = G.comp₁ g' f) (h11 : g'f' = G.comp₁ g' f') :
    (G.hom a c).vcomp (pb_interInv_raw G β α h00 h01 h10 h11) (pb_inter_raw G β α h00 h01 h10 h11) =
      (G.hom a c).id₂ _ := by
  subst h00; subst h01; subst h10; subst h11; exact G.inter_inv_comp β α

private theorem pb_inter_comp_inv (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b} (β : G.Hom₂ g g') (α : G.Hom₂ f f')
    {gf gf' g'f g'f' : G.Hom₁ a c}
    (h00 : gf = G.comp₁ g f) (h01 : gf' = G.comp₁ g f')
    (h10 : g'f = G.comp₁ g' f) (h11 : g'f' = G.comp₁ g' f') :
    (G.hom a c).vcomp (pb_inter_raw G β α h00 h01 h10 h11) (pb_interInv_raw G β α h00 h01 h10 h11) =
      (G.hom a c).id₂ _ := by
  subst h00; subst h01; subst h10; subst h11; exact G.inter_comp_inv β α

private theorem pb_inter_natural (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    {β β' : G.Hom₂ g g'} {α α' : G.Hom₂ f f'} (Ψ : G.Hom₃ β β') (Φ : G.Hom₃ α α')
    {gf gf' g'f g'f' : G.Hom₁ a c}
    (h00 : gf = G.comp₁ g f) (h01 : gf' = G.comp₁ g f')
    (h10 : g'f = G.comp₁ g' f) (h11 : g'f' = G.comp₁ g' f') :
    (G.hom a c).vcomp
      ((G.hom a c).hcomp (s2TransportHom2 (G.hom a c) h10 h11 (G.whiskerL₃ g' Φ))
                         (s2TransportHom2 (G.hom a c) h00 h10 (G.whiskerR₃ Ψ f)))
      (pb_inter_raw G β α h00 h01 h10 h11) =
    (G.hom a c).vcomp (pb_inter_raw G β' α' h00 h01 h10 h11)
      ((G.hom a c).hcomp (s2TransportHom2 (G.hom a c) h01 h11 (G.whiskerR₃ Ψ f'))
                         (s2TransportHom2 (G.hom a c) h00 h01 (G.whiskerL₃ g Φ))) := by
  subst h00; subst h01; subst h10; subst h11; exact G.inter_natural Ψ Φ

private theorem pb_inter_id_left (G : GrayCategory) {a b c : G.Obj}
    {g : G.Hom₁ b c} {f f' : G.Hom₁ a b} (α : G.Hom₂ f f')
    {gf gf' : G.Hom₁ a c} (h0 : gf = G.comp₁ g f) (h1 : gf' = G.comp₁ g f')
    (pTgt : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h0 h1 (G.whiskerL₂ g α))
                              (s2TransportHom (G.hom a c) h0 h0 (G.whiskerR₂ ((G.hom b c).id₁ g) f)) =
            s2TransportHom (G.hom a c) h0 h1 (G.whiskerL₂ g α))
    (pSrc : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h1 h1 (G.whiskerR₂ ((G.hom b c).id₁ g) f'))
                              (s2TransportHom (G.hom a c) h0 h1 (G.whiskerL₂ g α)) =
            s2TransportHom (G.hom a c) h0 h1 (G.whiskerL₂ g α)) :
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ pTgt)
      (pb_inter_raw G ((G.hom b c).id₁ g) α h0 h1 h0 h1) =
    (G.hom a c).eqToHom₂ pSrc := by
  subst h0; subst h1; exact G.inter_id_left g α

private theorem pb_inter_id_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} (β : G.Hom₂ g g') {f : G.Hom₁ a b}
    {gf g'f : G.Hom₁ a c} (h0 : gf = G.comp₁ g f) (h1 : g'f = G.comp₁ g' f)
    (pTgt : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h1 h1 (G.whiskerL₂ g' ((G.hom a b).id₁ f)))
                              (s2TransportHom (G.hom a c) h0 h1 (G.whiskerR₂ β f)) =
            s2TransportHom (G.hom a c) h0 h1 (G.whiskerR₂ β f))
    (pSrc : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h0 h1 (G.whiskerR₂ β f))
                              (s2TransportHom (G.hom a c) h0 h0 (G.whiskerL₂ g ((G.hom a b).id₁ f))) =
            s2TransportHom (G.hom a c) h0 h1 (G.whiskerR₂ β f)) :
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ pTgt)
      (pb_inter_raw G β ((G.hom a b).id₁ f) h0 h0 h1 h1) =
    (G.hom a c).eqToHom₂ pSrc := by
  subst h0; subst h1; exact G.inter_id_right β f

private theorem pb_inter_comp_left (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (α : G.Hom₂ f f')
    {g1f g1f' g2f g2f' g3f g3f' : G.Hom₁ a c}
    (h10 : g1f = G.comp₁ g₁ f) (h11 : g1f' = G.comp₁ g₁ f')
    (h20 : g2f = G.comp₁ g₂ f) (h21 : g2f' = G.comp₁ g₂ f')
    (h30 : g3f = G.comp₁ g₃ f) (h31 : g3f' = G.comp₁ g₃ f')
    (pTgt : (G.hom a c).comp₁
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h30 h31 (G.whiskerL₂ g₃ α))
                                 (s2TransportHom (G.hom a c) h20 h30 (G.whiskerR₂ β₂ f)))
              (s2TransportHom (G.hom a c) h10 h20 (G.whiskerR₂ β₁ f)) =
            (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h30 h31 (G.whiskerL₂ g₃ α))
              (s2TransportHom (G.hom a c) h10 h30 (G.whiskerR₂ ((G.hom b c).comp₁ β₂ β₁) f)))
    (pMid : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h21 h31 (G.whiskerR₂ β₂ f'))
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h20 h21 (G.whiskerL₂ g₂ α))
                                 (s2TransportHom (G.hom a c) h10 h20 (G.whiskerR₂ β₁ f))) =
            (G.hom a c).comp₁
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h21 h31 (G.whiskerR₂ β₂ f'))
                                 (s2TransportHom (G.hom a c) h20 h21 (G.whiskerL₂ g₂ α)))
              (s2TransportHom (G.hom a c) h10 h20 (G.whiskerR₂ β₁ f)))
    (pSrc : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h11 h31 (G.whiskerR₂ ((G.hom b c).comp₁ β₂ β₁) f'))
              (s2TransportHom (G.hom a c) h10 h11 (G.whiskerL₂ g₁ α)) =
            (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h21 h31 (G.whiskerR₂ β₂ f'))
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h11 h21 (G.whiskerR₂ β₁ f'))
                                 (s2TransportHom (G.hom a c) h10 h11 (G.whiskerL₂ g₁ α)))) :
    pb_inter_raw G ((G.hom b c).comp₁ β₂ β₁) α h10 h11 h30 h31 =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ pTgt)
        ((G.hom a c).vcomp
          ((G.hom a c).whiskerR (pb_inter_raw G β₂ α h20 h21 h30 h31)
            (s2TransportHom (G.hom a c) h10 h20 (G.whiskerR₂ β₁ f)))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ pMid)
            ((G.hom a c).vcomp
              ((G.hom a c).whiskerL (s2TransportHom (G.hom a c) h21 h31 (G.whiskerR₂ β₂ f'))
                (pb_inter_raw G β₁ α h10 h11 h20 h21))
              ((G.hom a c).eqToHom₂ pSrc)))) := by
  subst h10; subst h11; subst h20; subst h21; subst h30; subst h31
  exact G.inter_comp_left β₂ β₁ α

private theorem pb_inter_comp_right (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂)
    {gf1 gf2 gf3 g'f1 g'f2 g'f3 : G.Hom₁ a c}
    (h01 : gf1 = G.comp₁ g f₁) (h02 : gf2 = G.comp₁ g f₂) (h03 : gf3 = G.comp₁ g f₃)
    (h11 : g'f1 = G.comp₁ g' f₁) (h12 : g'f2 = G.comp₁ g' f₂) (h13 : g'f3 = G.comp₁ g' f₃)
    (pTgt : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h12 h13 (G.whiskerL₂ g' α₂))
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h11 h12 (G.whiskerL₂ g' α₁))
                                 (s2TransportHom (G.hom a c) h01 h11 (G.whiskerR₂ β f₁))) =
            (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h11 h13 (G.whiskerL₂ g' ((G.hom a b).comp₁ α₂ α₁)))
              (s2TransportHom (G.hom a c) h01 h11 (G.whiskerR₂ β f₁)))
    (pMid : (G.hom a c).comp₁
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h12 h13 (G.whiskerL₂ g' α₂))
                                 (s2TransportHom (G.hom a c) h02 h12 (G.whiskerR₂ β f₂)))
              (s2TransportHom (G.hom a c) h01 h02 (G.whiskerL₂ g α₁)) =
            (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h12 h13 (G.whiskerL₂ g' α₂))
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h02 h12 (G.whiskerR₂ β f₂))
                                 (s2TransportHom (G.hom a c) h01 h02 (G.whiskerL₂ g α₁))))
    (pSrc : (G.hom a c).comp₁ (s2TransportHom (G.hom a c) h03 h13 (G.whiskerR₂ β f₃))
              (s2TransportHom (G.hom a c) h01 h03 (G.whiskerL₂ g ((G.hom a b).comp₁ α₂ α₁))) =
            (G.hom a c).comp₁
              ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h03 h13 (G.whiskerR₂ β f₃))
                                 (s2TransportHom (G.hom a c) h02 h03 (G.whiskerL₂ g α₂)))
              (s2TransportHom (G.hom a c) h01 h02 (G.whiskerL₂ g α₁))) :
    pb_inter_raw G β ((G.hom a b).comp₁ α₂ α₁) h01 h03 h11 h13 =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ pTgt)
        ((G.hom a c).vcomp
          ((G.hom a c).whiskerL (s2TransportHom (G.hom a c) h12 h13 (G.whiskerL₂ g' α₂))
            (pb_inter_raw G β α₁ h01 h02 h11 h12))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ pMid)
            ((G.hom a c).vcomp
              ((G.hom a c).whiskerR (pb_inter_raw G β α₂ h02 h03 h12 h13)
                (s2TransportHom (G.hom a c) h01 h02 (G.whiskerL₂ g α₁)))
              ((G.hom a c).eqToHom₂ pSrc)))) := by
  subst h01; subst h02; subst h03; subst h11; subst h12; subst h13
  exact G.inter_comp_right β α₂ α₁

private theorem pb_inter_whiskerL (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f')
    {hg hg' : G.Hom₁ b d} (hhg : hg = G.comp₁ h g) (hhg' : hg' = G.comp₁ h g')
    {gf gf' g'f g'f' : G.Hom₁ a c}
    (h00 : gf = G.comp₁ g f) (h01 : gf' = G.comp₁ g f')
    (h10 : g'f = G.comp₁ g' f) (h11 : g'f' = G.comp₁ g' f')
    {h_gf h_gf' h_g'f h_g'f' : G.Hom₁ a d}
    (hr00 : h_gf = G.comp₁ h gf) (hr01 : h_gf' = G.comp₁ h gf')
    (hr10 : h_g'f = G.comp₁ h g'f) (hr11 : h_g'f' = G.comp₁ h g'f')
    {hg_f hg_f' hg'_f hg'_f' : G.Hom₁ a d}
    (hl00 : hg_f = G.comp₁ hg f) (hl01 : hg_f' = G.comp₁ hg f')
    (hl10 : hg'_f = G.comp₁ hg' f) (hl11 : hg'_f' = G.comp₁ hg' f')
    (ha00 : hg_f = h_gf) (ha11 : hg'_f' = h_g'f')
    (pTgt : (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ ha11)
              ((G.hom a d).comp₁ (s2TransportHom (G.hom a d) hl10 hl11 (G.whiskerL₂ hg' α))
                                 (s2TransportHom (G.hom a d) hl00 hl10 (G.whiskerR₂ (s2TransportHom (G.hom b d) hhg hhg' (G.whiskerL₂ h β)) f))) =
            (G.hom a d).comp₁
              (s2TransportHom (G.hom a d) hr00 hr11
                (G.whiskerL₂ h ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h10 h11 (G.whiskerL₂ g' α))
                                                  (s2TransportHom (G.hom a c) h00 h10 (G.whiskerR₂ β f)))))
              ((G.hom a d).eqToHom₁ ha00))
    (pSrc : (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ ha11)
              ((G.hom a d).comp₁ (s2TransportHom (G.hom a d) hl01 hl11 (G.whiskerR₂ (s2TransportHom (G.hom b d) hhg hhg' (G.whiskerL₂ h β)) f'))
                                 (s2TransportHom (G.hom a d) hl00 hl01 (G.whiskerL₂ hg α))) =
            (G.hom a d).comp₁
              (s2TransportHom (G.hom a d) hr00 hr11
                (G.whiskerL₂ h ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h01 h11 (G.whiskerR₂ β f'))
                                                  (s2TransportHom (G.hom a c) h00 h01 (G.whiskerL₂ g α)))))
              ((G.hom a d).eqToHom₁ ha00)) :
    (G.hom a d).vcomp ((G.hom a d).eqToHom₂ pTgt)
      ((G.hom a d).whiskerL ((G.hom a d).eqToHom₁ ha11)
        (pb_inter_raw G (s2TransportHom (G.hom b d) hhg hhg' (G.whiskerL₂ h β)) α hl00 hl01 hl10 hl11)) =
    (G.hom a d).vcomp
      ((G.hom a d).whiskerR
        (s2TransportHom2 (G.hom a d) hr00 hr11 (G.whiskerL₃ h (pb_inter_raw G β α h00 h01 h10 h11)))
        ((G.hom a d).eqToHom₁ ha00))
      ((G.hom a d).eqToHom₂ pSrc) := by
  subst hhg; subst hhg'; subst h00; subst h01; subst h10; subst h11
  subst hr00; subst hr01; subst hr10; subst hr11
  subst hl00; subst hl01; subst hl10; subst hl11
  exact G.inter_whiskerL h β α

private theorem pb_inter_whiskerR (G : GrayCategory) {z a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β : G.Hom₂ g g') (α : G.Hom₂ f f') {e : G.Hom₁ z a}
    {fe f'e : G.Hom₁ z b} (hfe : fe = G.comp₁ f e) (hf'e : f'e = G.comp₁ f' e)
    {gf gf' g'f g'f' : G.Hom₁ a c}
    (h00 : gf = G.comp₁ g f) (h01 : gf' = G.comp₁ g f')
    (h10 : g'f = G.comp₁ g' f) (h11 : g'f' = G.comp₁ g' f')
    {gf_e gf'_e g'f_e g'f'_e : G.Hom₁ z c}
    (hl00 : gf_e = G.comp₁ gf e) (hl01 : gf'_e = G.comp₁ gf' e)
    (hl10 : g'f_e = G.comp₁ g'f e) (hl11 : g'f'_e = G.comp₁ g'f' e)
    {g_fe g_f'e g'_fe g'_f'e : G.Hom₁ z c}
    (hr00 : g_fe = G.comp₁ g fe) (hr01 : g_f'e = G.comp₁ g f'e)
    (hr10 : g'_fe = G.comp₁ g' fe) (hr11 : g'_f'e = G.comp₁ g' f'e)
    (ha00 : gf_e = g_fe) (ha11 : g'f'_e = g'_f'e)
    (pTgt : (G.hom z c).comp₁ ((G.hom z c).eqToHom₁ ha11)
              (s2TransportHom (G.hom z c) hl00 hl11
                (G.whiskerR₂ ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h10 h11 (G.whiskerL₂ g' α))
                                                (s2TransportHom (G.hom a c) h00 h10 (G.whiskerR₂ β f))) e)) =
            (G.hom z c).comp₁
              ((G.hom z c).comp₁ (s2TransportHom (G.hom z c) hr10 hr11 (G.whiskerL₂ g' (s2TransportHom (G.hom z b) hfe hf'e (G.whiskerR₂ α e))))
                                 (s2TransportHom (G.hom z c) hr00 hr10 (G.whiskerR₂ β fe)))
              ((G.hom z c).eqToHom₁ ha00))
    (pSrc : (G.hom z c).comp₁ ((G.hom z c).eqToHom₁ ha11)
              (s2TransportHom (G.hom z c) hl00 hl11
                (G.whiskerR₂ ((G.hom a c).comp₁ (s2TransportHom (G.hom a c) h01 h11 (G.whiskerR₂ β f'))
                                                (s2TransportHom (G.hom a c) h00 h01 (G.whiskerL₂ g α))) e)) =
            (G.hom z c).comp₁
              ((G.hom z c).comp₁ (s2TransportHom (G.hom z c) hr01 hr11 (G.whiskerR₂ β f'e))
                                 (s2TransportHom (G.hom z c) hr00 hr01 (G.whiskerL₂ g (s2TransportHom (G.hom z b) hfe hf'e (G.whiskerR₂ α e)))))
              ((G.hom z c).eqToHom₁ ha00)) :
    (G.hom z c).vcomp ((G.hom z c).eqToHom₂ pTgt)
      ((G.hom z c).whiskerL ((G.hom z c).eqToHom₁ ha11)
        (s2TransportHom2 (G.hom z c) hl00 hl11 (G.whiskerR₃ (pb_inter_raw G β α h00 h01 h10 h11) e))) =
    (G.hom z c).vcomp
      ((G.hom z c).whiskerR
        (pb_inter_raw G β (s2TransportHom (G.hom z b) hfe hf'e (G.whiskerR₂ α e)) hr00 hr01 hr10 hr11)
        ((G.hom z c).eqToHom₁ ha00))
      ((G.hom z c).eqToHom₂ pSrc) := by
  subst hfe; subst hf'e; subst h00; subst h01; subst h10; subst h11
  subst hl00; subst hl01; subst hl10; subst hl11
  subst hr00; subst hr01; subst hr10; subst hr11
  exact G.inter_whiskerR β α e

private theorem pb_inter_whiskerMid (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (γ : G.Hom₂ h h') {g : G.Hom₁ b c}
    {f f' : G.Hom₁ a b} (α : G.Hom₂ f f')
    {hg h'g : G.Hom₁ b d} (hhg : hg = G.comp₁ h g) (hh'g : h'g = G.comp₁ h' g)
    {gf gf' : G.Hom₁ a c} (hgf : gf = G.comp₁ g f) (hgf' : gf' = G.comp₁ g f')
    {hg_f hg_f' h'g_f h'g_f' : G.Hom₁ a d}
    (hl00 : hg_f = G.comp₁ hg f) (hl01 : hg_f' = G.comp₁ hg f')
    (hl10 : h'g_f = G.comp₁ h'g f) (hl11 : h'g_f' = G.comp₁ h'g f')
    {h_gf h_gf' h'_gf h'_gf' : G.Hom₁ a d}
    (hr00 : h_gf = G.comp₁ h gf) (hr01 : h_gf' = G.comp₁ h gf')
    (hr10 : h'_gf = G.comp₁ h' gf) (hr11 : h'_gf' = G.comp₁ h' gf')
    (ha00 : hg_f = h_gf) (ha11 : h'g_f' = h'_gf')
    (pTgt : (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ ha11)
              ((G.hom a d).comp₁ (s2TransportHom (G.hom a d) hl10 hl11 (G.whiskerL₂ h'g α))
                                 (s2TransportHom (G.hom a d) hl00 hl10 (G.whiskerR₂ (s2TransportHom (G.hom b d) hhg hh'g (G.whiskerR₂ γ g)) f))) =
            (G.hom a d).comp₁
              ((G.hom a d).comp₁ (s2TransportHom (G.hom a d) hr10 hr11 (G.whiskerL₂ h' (s2TransportHom (G.hom a c) hgf hgf' (G.whiskerL₂ g α))))
                                 (s2TransportHom (G.hom a d) hr00 hr10 (G.whiskerR₂ γ gf)))
              ((G.hom a d).eqToHom₁ ha00))
    (pSrc : (G.hom a d).comp₁ ((G.hom a d).eqToHom₁ ha11)
              ((G.hom a d).comp₁ (s2TransportHom (G.hom a d) hl01 hl11 (G.whiskerR₂ (s2TransportHom (G.hom b d) hhg hh'g (G.whiskerR₂ γ g)) f'))
                                 (s2TransportHom (G.hom a d) hl00 hl01 (G.whiskerL₂ hg α))) =
            (G.hom a d).comp₁
              ((G.hom a d).comp₁ (s2TransportHom (G.hom a d) hr01 hr11 (G.whiskerR₂ γ gf'))
                                 (s2TransportHom (G.hom a d) hr00 hr01 (G.whiskerL₂ h (s2TransportHom (G.hom a c) hgf hgf' (G.whiskerL₂ g α)))))
              ((G.hom a d).eqToHom₁ ha00)) :
    (G.hom a d).vcomp ((G.hom a d).eqToHom₂ pTgt)
      ((G.hom a d).whiskerL ((G.hom a d).eqToHom₁ ha11)
        (pb_inter_raw G (s2TransportHom (G.hom b d) hhg hh'g (G.whiskerR₂ γ g)) α hl00 hl01 hl10 hl11)) =
    (G.hom a d).vcomp
      ((G.hom a d).whiskerR
        (pb_inter_raw G γ (s2TransportHom (G.hom a c) hgf hgf' (G.whiskerL₂ g α)) hr00 hr01 hr10 hr11)
        ((G.hom a d).eqToHom₁ ha00))
      ((G.hom a d).eqToHom₂ pSrc) := by
  subst hhg; subst hh'g; subst hgf; subst hgf'
  subst hl00; subst hl01; subst hl10; subst hl11
  subst hr00; subst hr01; subst hr10; subst hr11
  exact G.inter_whiskerMid γ g α

/-- Pull back a `GrayCategory` along a strict 1-cell monoid homomorphism `D : GrayPullbackData G`. -/
def pullbackGray (G : GrayCategory) (D : GrayPullbackData G) : GrayCategory where
  toGrayCore := pullbackGrayCore G D
  inter {a b c} {q q'} {p p'} β α :=
    pb_inter_raw G β α (D.eval_comp q p) (D.eval_comp q p') (D.eval_comp q' p) (D.eval_comp q' p')
  interInv {a b c} {q q'} {p p'} β α :=
    pb_interInv_raw G β α (D.eval_comp q p) (D.eval_comp q p') (D.eval_comp q' p) (D.eval_comp q' p')
  inter_inv_comp {a b c} {q q'} {p p'} β α :=
    pb_inter_inv_comp G β α (D.eval_comp q p) (D.eval_comp q p') (D.eval_comp q' p) (D.eval_comp q' p')
  inter_comp_inv {a b c} {q q'} {p p'} β α :=
    pb_inter_comp_inv G β α (D.eval_comp q p) (D.eval_comp q p') (D.eval_comp q' p) (D.eval_comp q' p')
  inter_natural {a b c} {q q'} {p p'} {_ _ _ _} Ψ Φ :=
    pb_inter_natural G Ψ Φ (D.eval_comp q p) (D.eval_comp q p') (D.eval_comp q' p) (D.eval_comp q' p')
  inter_id_left {a b c} q {p p'} α := by
    change (G.hom a c).vcomp ((pullbackHom2CatCore G D a c).eqToHom₂ _) _ =
      (pullbackHom2CatCore G D a c).eqToHom₂ _
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact pb_inter_id_left G α (D.eval_comp q p) (D.eval_comp q p') _ _
  inter_id_right {a b c} {q q'} β p := by
    change (G.hom a c).vcomp ((pullbackHom2CatCore G D a c).eqToHom₂ _) _ =
      (pullbackHom2CatCore G D a c).eqToHom₂ _
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact pb_inter_id_right G β (D.eval_comp q p) (D.eval_comp q' p) _ _
  inter_comp_left {a b c} {q₁ q₂ q₃} {p p'} β₂ β₁ α := by
    change _ = (G.hom a c).vcomp ((pullbackHom2CatCore G D a c).eqToHom₂ _)
      ((G.hom a c).vcomp _ ((G.hom a c).vcomp ((pullbackHom2CatCore G D a c).eqToHom₂ _)
        ((G.hom a c).vcomp _ ((pullbackHom2CatCore G D a c).eqToHom₂ _))))
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact pb_inter_comp_left G β₂ β₁ α
      (D.eval_comp q₁ p) (D.eval_comp q₁ p') (D.eval_comp q₂ p) (D.eval_comp q₂ p')
      (D.eval_comp q₃ p) (D.eval_comp q₃ p') _ _ _
  inter_comp_right {a b c} {q q'} {p₁ p₂ p₃} β α₂ α₁ := by
    change _ = (G.hom a c).vcomp ((pullbackHom2CatCore G D a c).eqToHom₂ _)
      ((G.hom a c).vcomp _ ((G.hom a c).vcomp ((pullbackHom2CatCore G D a c).eqToHom₂ _)
        ((G.hom a c).vcomp _ ((pullbackHom2CatCore G D a c).eqToHom₂ _))))
    erw [pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂, pullbackHom2CatCore_eqToHom₂]
    exact pb_inter_comp_right G β α₂ α₁
      (D.eval_comp q p₁) (D.eval_comp q p₂) (D.eval_comp q p₃)
      (D.eval_comp q' p₁) (D.eval_comp q' p₂) (D.eval_comp q' p₃) _ _ _
  inter_whiskerL {a b c d : G.Obj} (r : D.Hom₁ c d) {q q' : D.Hom₁ b c} {p p' : D.Hom₁ a b} β α :=
    pb_whisker_eq_bridge G D (D.assoc₁ r q p) (D.assoc₁ r q' p') _ _ _ _
      (pb_inter_whiskerL G β α (D.eval_comp r q) (D.eval_comp r q')
        (D.eval_comp q p) (D.eval_comp q p') (D.eval_comp q' p) (D.eval_comp q' p')
        (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r (D.comp₁ q p'))
        (D.eval_comp r (D.comp₁ q' p)) (D.eval_comp r (D.comp₁ q' p'))
        (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r q) p')
        (D.eval_comp (D.comp₁ r q') p) (D.eval_comp (D.comp₁ r q') p')
        (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r q' p')) _ _)
  inter_whiskerR {z a b c : G.Obj} {q q' : D.Hom₁ b c} {p p' : D.Hom₁ a b} β α (e : D.Hom₁ z a) :=
    pb_whisker_eq_bridge G D (D.assoc₁ q p e) (D.assoc₁ q' p' e) _ _ _ _
      (pb_inter_whiskerR G β α (D.eval_comp p e) (D.eval_comp p' e)
        (D.eval_comp q p) (D.eval_comp q p') (D.eval_comp q' p) (D.eval_comp q' p')
        (D.eval_comp (D.comp₁ q p) e) (D.eval_comp (D.comp₁ q p') e)
        (D.eval_comp (D.comp₁ q' p) e) (D.eval_comp (D.comp₁ q' p') e)
        (D.eval_comp q (D.comp₁ p e)) (D.eval_comp q (D.comp₁ p' e))
        (D.eval_comp q' (D.comp₁ p e)) (D.eval_comp q' (D.comp₁ p' e))
        (congrArg D.eval (D.assoc₁ q p e)) (congrArg D.eval (D.assoc₁ q' p' e)) _ _)
  inter_whiskerMid {a b c d : G.Obj} {r r' : D.Hom₁ c d} γ (q : D.Hom₁ b c) {p p' : D.Hom₁ a b} α :=
    pb_whisker_eq_bridge G D (D.assoc₁ r q p) (D.assoc₁ r' q p') _ _ _ _
      (pb_inter_whiskerMid G γ α (D.eval_comp r q) (D.eval_comp r' q)
        (D.eval_comp q p) (D.eval_comp q p')
        (D.eval_comp (D.comp₁ r q) p) (D.eval_comp (D.comp₁ r q) p')
        (D.eval_comp (D.comp₁ r' q) p) (D.eval_comp (D.comp₁ r' q) p')
        (D.eval_comp r (D.comp₁ q p)) (D.eval_comp r (D.comp₁ q p'))
        (D.eval_comp r' (D.comp₁ q p)) (D.eval_comp r' (D.comp₁ q p'))
        (congrArg D.eval (D.assoc₁ r q p)) (congrArg D.eval (D.assoc₁ r' q p')) _ _)

/-- A 2-cell predicate on a `GrayCategory` closed under identities, vertical composition,
and left/right whiskering by 1-cells (induces a locally full-on-3-cells sub-Gray-category). -/
structure GraySub2Pred (G : GrayCategory) where
  P : ∀ {a b : G.Obj} {f g : G.Hom₁ a b}, G.Hom₂ f g → Prop
  P_id : ∀ {a b : G.Obj} (f : G.Hom₁ a b), P ((G.hom a b).id₁ f)
  P_comp : ∀ {a b : G.Obj} {f g h : G.Hom₁ a b} {β : G.Hom₂ g h} {α : G.Hom₂ f g},
    P β → P α → P ((G.hom a b).comp₁ β α)
  P_whiskerL : ∀ {a b c : G.Obj} (g : G.Hom₁ b c) {f f' : G.Hom₁ a b} {α : G.Hom₂ f f'},
    P α → P (G.whiskerL₂ g α)
  P_whiskerR : ∀ {a b c : G.Obj} {g g' : G.Hom₁ b c} {β : G.Hom₂ g g'} (f : G.Hom₁ a b),
    P β → P (G.whiskerR₂ β f)

private def sub2Hom2CatCore (G : GrayCategory) (S : GraySub2Pred G)
    (a b : G.Obj) : Strict2CatCore where
  Obj := G.Hom₁ a b
  Hom f g := { α : G.Hom₂ f g // S.P α }
  Hom2 α β := G.Hom₃ α.val β.val
  id₁ f := ⟨(G.hom a b).id₁ f, S.P_id f⟩
  comp₁ β α := ⟨(G.hom a b).comp₁ β.val α.val, S.P_comp β.property α.property⟩
  id₂ α := (G.hom a b).id₂ α.val
  vcomp Ψ Φ := (G.hom a b).vcomp Ψ Φ
  hcomp Ψ Φ := (G.hom a b).hcomp Ψ Φ
  id_comp₁ α := Subtype.ext ((G.hom a b).id_comp₁ α.val)
  comp₁_id α := Subtype.ext ((G.hom a b).comp₁_id α.val)
  assoc₁ γ β α := Subtype.ext ((G.hom a b).assoc₁ γ.val β.val α.val)
  id_vcomp Φ := (G.hom a b).id_vcomp Φ
  vcomp_id Φ := (G.hom a b).vcomp_id Φ
  vcomp_assoc Θ Ψ Φ := (G.hom a b).vcomp_assoc Θ Ψ Φ
  hcomp_id β α := (G.hom a b).hcomp_id β.val α.val
  interchange Ψ₂ Φ₂ Ψ₁ Φ₁ := (G.hom a b).interchange Ψ₂ Φ₂ Ψ₁ Φ₁

private theorem sub2Hom2CatCore_eqToHom₁_val (G : GrayCategory) (S : GraySub2Pred G)
    {a b : G.Obj} {f g : G.Hom₁ a b} (h : f = g) :
    ((sub2Hom2CatCore G S a b).eqToHom₁ h).val = (G.hom a b).eqToHom₁ h := by
  cases h; rfl

private theorem sub2Hom2CatCore_eqToHom₂ (G : GrayCategory) (S : GraySub2Pred G)
    {a b : G.Obj} {f g : G.Hom₁ a b}
    {α β : { x : G.Hom₂ f g // S.P x }} (h : α = β) :
    (sub2Hom2CatCore G S a b).eqToHom₂ h = (G.hom a b).eqToHom₂ (congrArg Subtype.val h) := by
  cases h; rfl

private theorem sub2_vcomp_eqToHom₂_bridge (G : GrayCategory) (S : GraySub2Pred G)
    {a b : G.Obj} {f g : G.Hom₁ a b}
    {α β γ δ : { x : G.Hom₂ f g // S.P x }}
    (h₁ : β = γ) (h₂ : α = δ)
    (Φ : G.Hom₃ α.val β.val) (Ψ : G.Hom₃ δ.val γ.val)
    (H : (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (congrArg Subtype.val h₁)) Φ =
         (G.hom a b).vcomp Ψ ((G.hom a b).eqToHom₂ (congrArg Subtype.val h₂))) :
    (sub2Hom2CatCore G S a b).vcomp ((sub2Hom2CatCore G S a b).eqToHom₂ h₁) Φ =
      (sub2Hom2CatCore G S a b).vcomp Ψ ((sub2Hom2CatCore G S a b).eqToHom₂ h₂) := by
  cases h₁; cases h₂; exact H

private theorem sub2_whisker_eq_bridge (G : GrayCategory) (S : GraySub2Pred G)
    {a b : G.Obj} {f₁ f₂ g₁ g₂ : G.Hom₁ a b}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α₁ α₂ : { x : G.Hom₂ f₁ g₁ // S.P x }}
    {β₁ β₂ : { x : G.Hom₂ f₂ g₂ // S.P x }}
    (Φ : G.Hom₃ α₁.val α₂.val) (Ψ : G.Hom₃ β₁.val β₂.val)
    (h₁ : (sub2Hom2CatCore G S a b).comp₁ ((sub2Hom2CatCore G S a b).eqToHom₁ hg) α₁ =
          (sub2Hom2CatCore G S a b).comp₁ β₁ ((sub2Hom2CatCore G S a b).eqToHom₁ hf))
    (h₂ : (sub2Hom2CatCore G S a b).comp₁ ((sub2Hom2CatCore G S a b).eqToHom₁ hg) α₂ =
          (sub2Hom2CatCore G S a b).comp₁ β₂ ((sub2Hom2CatCore G S a b).eqToHom₁ hf))
    (H : (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (by subst hf; subst hg; exact congrArg Subtype.val h₂))
           ((G.hom a b).whiskerL ((G.hom a b).eqToHom₁ hg) Φ) =
         (G.hom a b).vcomp ((G.hom a b).whiskerR Ψ ((G.hom a b).eqToHom₁ hf))
           ((G.hom a b).eqToHom₂ (by subst hf; subst hg; exact congrArg Subtype.val h₁))) :
    (sub2Hom2CatCore G S a b).vcomp ((sub2Hom2CatCore G S a b).eqToHom₂ h₂)
      ((sub2Hom2CatCore G S a b).whiskerL ((sub2Hom2CatCore G S a b).eqToHom₁ hg) Φ) =
    (sub2Hom2CatCore G S a b).vcomp
      ((sub2Hom2CatCore G S a b).whiskerR Ψ ((sub2Hom2CatCore G S a b).eqToHom₁ hf))
      ((sub2Hom2CatCore G S a b).eqToHom₂ h₁) := by
  subst hf; subst hg; exact sub2_vcomp_eqToHom₂_bridge G S h₂ h₁ _ _ H

private theorem sub2_inter_id_bridge (G : GrayCategory) (S : GraySub2Pred G)
    {a b : G.Obj} {f g : G.Hom₁ a b}
    {α β γ : { x : G.Hom₂ f g // S.P x }}
    (h₁ : β = γ) (h₂ : α = γ) (Φ : G.Hom₃ α.val β.val)
    (H : (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (congrArg Subtype.val h₁)) Φ =
         (G.hom a b).eqToHom₂ (congrArg Subtype.val h₂)) :
    (sub2Hom2CatCore G S a b).vcomp ((sub2Hom2CatCore G S a b).eqToHom₂ h₁) Φ =
      (sub2Hom2CatCore G S a b).eqToHom₂ h₂ := by
  cases h₁; cases h₂; exact H

private theorem sub2_inter_comp_bridge (G : GrayCategory) (S : GraySub2Pred G)
    {a b : G.Obj} {f g : G.Hom₁ a b}
    {α₀ α₁ α₂ α₃ α₄ α₅ : { x : G.Hom₂ f g // S.P x }}
    (h₁ : α₀ = α₁) (h₂ : α₂ = α₃) (h₃ : α₄ = α₅)
    (Φ : G.Hom₃ α₀.val α₅.val) (Ψ₁ : G.Hom₃ α₁.val α₂.val) (Ψ₂ : G.Hom₃ α₃.val α₄.val)
    (H : Φ = (G.hom a b).vcomp ((G.hom a b).eqToHom₂ (congrArg Subtype.val h₃))
               ((G.hom a b).vcomp Ψ₂ ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ (congrArg Subtype.val h₂))
                 ((G.hom a b).vcomp Ψ₁ ((G.hom a b).eqToHom₂ (congrArg Subtype.val h₁)))))) :
    Φ = (sub2Hom2CatCore G S a b).vcomp ((sub2Hom2CatCore G S a b).eqToHom₂ h₃)
          ((sub2Hom2CatCore G S a b).vcomp Ψ₂ ((sub2Hom2CatCore G S a b).vcomp ((sub2Hom2CatCore G S a b).eqToHom₂ h₂)
            ((sub2Hom2CatCore G S a b).vcomp Ψ₁ ((sub2Hom2CatCore G S a b).eqToHom₂ h₁)))) := by
  cases h₁; cases h₂; cases h₃; exact H

private def sub2Hom2Cat (G : GrayCategory) (S : GraySub2Pred G)
    (a b : G.Obj) : Strict2Cat where
  toStrict2CatCore := sub2Hom2CatCore G S a b
  id_hcomp Φ := sub2_vcomp_eqToHom₂_bridge G S _ _ _ _ ((G.hom a b).id_hcomp Φ)
  hcomp_id_right Φ := sub2_vcomp_eqToHom₂_bridge G S _ _ _ _ ((G.hom a b).hcomp_id_right Φ)
  hcomp_assoc Θ Ψ Φ := sub2_vcomp_eqToHom₂_bridge G S _ _ _ _ ((G.hom a b).hcomp_assoc Θ Ψ Φ)

private def sub2GrayCore (G : GrayCategory) (S : GraySub2Pred G) : GrayCore where
  Obj := G.Obj
  hom a b := sub2Hom2Cat G S a b
  id₁ a := G.id₁ a
  comp₁ g f := G.comp₁ g f
  id_comp₁ f := G.id_comp₁ f
  comp₁_id f := G.comp₁_id f
  assoc₁ h g f := G.assoc₁ h g f
  whiskerL₂ := fun {_ _ _} g {_ _} α => ⟨G.whiskerL₂ g α.val, S.P_whiskerL g α.property⟩
  whiskerR₂ := fun {_ _ _ _ _} β f => ⟨G.whiskerR₂ β.val f, S.P_whiskerR f β.property⟩
  whiskerL₃ := fun {_ _ _} g {_ _ _ _} Φ => G.whiskerL₃ g Φ
  whiskerR₃ := fun {_ _ _ _ _ _ _} Ψ f => G.whiskerR₃ Ψ f
  whiskerL₂_id g f := Subtype.ext (G.whiskerL₂_id g f)
  whiskerL₂_comp := fun {_ _ _} g {_ _ _} α₂ α₁ => Subtype.ext (G.whiskerL₂_comp g α₂.val α₁.val)
  whiskerL₃_id := fun {_ _ _} g {_ _} α => G.whiskerL₃_id g α.val
  whiskerL₃_vcomp := fun {_ _ _} g {_ _ _ _ _} Φ₂ Φ₁ => G.whiskerL₃_vcomp g Φ₂ Φ₁
  whiskerL₃_hcomp := fun {_ _ _} g {_ _ _ _ _ _ _} Ψ Φ =>
    sub2_vcomp_eqToHom₂_bridge G S _ _ _ _ (G.whiskerL₃_hcomp g Ψ Φ)
  whiskerR₂_id g f := Subtype.ext (G.whiskerR₂_id g f)
  whiskerR₂_comp β₂ β₁ f := Subtype.ext (G.whiskerR₂_comp β₂.val β₁.val f)
  whiskerR₃_id β f := G.whiskerR₃_id β.val f
  whiskerR₃_vcomp Ψ₂ Ψ₁ f := G.whiskerR₃_vcomp Ψ₂ Ψ₁ f
  whiskerR₃_hcomp Ψ Φ f :=
    sub2_vcomp_eqToHom₂_bridge G S _ _ _ _ (G.whiskerR₃_hcomp Ψ Φ f)
  id_whiskerL₂ {a b} {f f'} α := Subtype.ext <| by
    change (G.hom a b).comp₁ ((sub2Hom2CatCore G S a b).eqToHom₁ (G.id_comp₁ f')).val _ =
      (G.hom a b).comp₁ α.val ((sub2Hom2CatCore G S a b).eqToHom₁ (G.id_comp₁ f)).val
    erw [sub2Hom2CatCore_eqToHom₁_val, sub2Hom2CatCore_eqToHom₁_val]
    exact G.id_whiskerL₂ α.val
  whiskerR_id₂ {a b} {g g'} β := Subtype.ext <| by
    change (G.hom a b).comp₁ ((sub2Hom2CatCore G S a b).eqToHom₁ (G.comp₁_id g')).val _ =
      (G.hom a b).comp₁ β.val ((sub2Hom2CatCore G S a b).eqToHom₁ (G.comp₁_id g)).val
    erw [sub2Hom2CatCore_eqToHom₁_val, sub2Hom2CatCore_eqToHom₁_val]
    exact G.whiskerR_id₂ β.val
  comp_whiskerL₂ {a b c d} h g {f f'} α := Subtype.ext <| by
    change (G.hom a d).comp₁ ((sub2Hom2CatCore G S a d).eqToHom₁ (G.assoc₁ h g f')).val _ =
      (G.hom a d).comp₁ _ ((sub2Hom2CatCore G S a d).eqToHom₁ (G.assoc₁ h g f)).val
    erw [sub2Hom2CatCore_eqToHom₁_val, sub2Hom2CatCore_eqToHom₁_val]
    exact G.comp_whiskerL₂ h g α.val
  whiskerR_comp₂ {a b c d} {h h'} γ g f := Subtype.ext <| by
    change (G.hom a d).comp₁ ((sub2Hom2CatCore G S a d).eqToHom₁ (G.assoc₁ h' g f)).val _ =
      (G.hom a d).comp₁ _ ((sub2Hom2CatCore G S a d).eqToHom₁ (G.assoc₁ h g f)).val
    erw [sub2Hom2CatCore_eqToHom₁_val, sub2Hom2CatCore_eqToHom₁_val]
    exact G.whiskerR_comp₂ γ.val g f
  whisker_mid₂ {a b c d} h {g g'} β f := Subtype.ext <| by
    change (G.hom a d).comp₁ ((sub2Hom2CatCore G S a d).eqToHom₁ (G.assoc₁ h g' f)).val _ =
      (G.hom a d).comp₁ _ ((sub2Hom2CatCore G S a d).eqToHom₁ (G.assoc₁ h g f)).val
    erw [sub2Hom2CatCore_eqToHom₁_val, sub2Hom2CatCore_eqToHom₁_val]
    exact G.whisker_mid₂ h β.val f
  id_whiskerL₃ {a b} {f f'} {_ _} Φ :=
    sub2_whisker_eq_bridge G S (G.id_comp₁ f) (G.id_comp₁ f') _ _ _ _ (G.id_whiskerL₃ Φ)
  whiskerR_id₃ {a b} {g g'} {_ _} Ψ :=
    sub2_whisker_eq_bridge G S (G.comp₁_id g) (G.comp₁_id g') _ _ _ _ (G.whiskerR_id₃ Ψ)
  comp_whiskerL₃ {a b c d} h g {f f'} {_ _} Φ :=
    sub2_whisker_eq_bridge G S (G.assoc₁ h g f) (G.assoc₁ h g f') _ _ _ _ (G.comp_whiskerL₃ h g Φ)
  whiskerR_comp₃ {a b c d} {h h'} {_ _} Θ g f :=
    sub2_whisker_eq_bridge G S (G.assoc₁ h g f) (G.assoc₁ h' g f) _ _ _ _ (G.whiskerR_comp₃ Θ g f)
  whisker_mid₃ {a b c d} h {g g'} {_ _} Ψ f :=
    sub2_whisker_eq_bridge G S (G.assoc₁ h g f) (G.assoc₁ h g' f) _ _ _ _ (G.whisker_mid₃ h Ψ f)

/-- Restrict a `GrayCategory` to a closed 2-cell predicate `S : GraySub2Pred G`, keeping all
objects, 1-cells, and 3-cells between surviving 2-cells. -/
def sub2Gray (G : GrayCategory) (S : GraySub2Pred G) : GrayCategory where
  toGrayCore := sub2GrayCore G S
  inter {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      (β : { x : G.Hom₂ g g' // S.P x }) (α : { x : G.Hom₂ f f' // S.P x }) :=
    G.inter β.val α.val
  interInv {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      (β : { x : G.Hom₂ g g' // S.P x }) (α : { x : G.Hom₂ f f' // S.P x }) :=
    G.interInv β.val α.val
  inter_inv_comp {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      (β : { x : G.Hom₂ g g' // S.P x }) (α : { x : G.Hom₂ f f' // S.P x }) :=
    G.inter_inv_comp β.val α.val
  inter_comp_inv {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      (β : { x : G.Hom₂ g g' // S.P x }) (α : { x : G.Hom₂ f f' // S.P x }) :=
    G.inter_comp_inv β.val α.val
  inter_natural {a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      {_ _ : { x : G.Hom₂ g g' // S.P x }} {_ _ : { x : G.Hom₂ f f' // S.P x }}
      Ψ Φ := G.inter_natural Ψ Φ
  inter_id_left {a b c : G.Obj} (g : G.Hom₁ b c) {f f' : G.Hom₁ a b}
      (α : { x : G.Hom₂ f f' // S.P x }) :=
    sub2_inter_id_bridge G S _ _ _ (G.inter_id_left g α.val)
  inter_id_right {a b c : G.Obj} {g g' : G.Hom₁ b c}
      (β : { x : G.Hom₂ g g' // S.P x }) (f : G.Hom₁ a b) :=
    sub2_inter_id_bridge G S _ _ _ (G.inter_id_right β.val f)
  inter_comp_left {a b c : G.Obj} {g₁ g₂ g₃ : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      (β₂ : { x : G.Hom₂ g₂ g₃ // S.P x }) (β₁ : { x : G.Hom₂ g₁ g₂ // S.P x })
      (α : { x : G.Hom₂ f f' // S.P x }) :=
    sub2_inter_comp_bridge G S (a := a) (b := c)
      (GrayCore.interSrc_comp_left (sub2GrayCore G S) β₂ β₁ α)
      (GrayCore.interMid_comp_left (sub2GrayCore G S) β₂ β₁ α)
      (GrayCore.interTgt_comp_left (sub2GrayCore G S) β₂ β₁ α)
      _ _ _ (G.inter_comp_left β₂.val β₁.val α.val)
  inter_comp_right {a b c : G.Obj} {g g' : G.Hom₁ b c} {f₁ f₂ f₃ : G.Hom₁ a b}
      (β : { x : G.Hom₂ g g' // S.P x })
      (α₂ : { x : G.Hom₂ f₂ f₃ // S.P x }) (α₁ : { x : G.Hom₂ f₁ f₂ // S.P x }) :=
    sub2_inter_comp_bridge G S (a := a) (b := c)
      (GrayCore.interSrc_comp_right (sub2GrayCore G S) β α₂ α₁)
      (GrayCore.interMid_comp_right (sub2GrayCore G S) β α₂ α₁)
      (GrayCore.interTgt_comp_right (sub2GrayCore G S) β α₂ α₁)
      _ _ _ (G.inter_comp_right β.val α₂.val α₁.val)
  inter_whiskerL {a b c d : G.Obj} (h : G.Hom₁ c d) {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      (β : { x : G.Hom₂ g g' // S.P x }) (α : { x : G.Hom₂ f f' // S.P x }) :=
    sub2_whisker_eq_bridge G S (G.assoc₁ h g f) (G.assoc₁ h g' f') _ _ _ _ (G.inter_whiskerL h β.val α.val)
  inter_whiskerR {z a b c : G.Obj} {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
      (β : { x : G.Hom₂ g g' // S.P x }) (α : { x : G.Hom₂ f f' // S.P x }) (e : G.Hom₁ z a) :=
    sub2_whisker_eq_bridge G S (G.assoc₁ g f e) (G.assoc₁ g' f' e) _ _ _ _ (G.inter_whiskerR β.val α.val e)
  inter_whiskerMid {a b c d : G.Obj} {h h' : G.Hom₁ c d}
      (γ : { x : G.Hom₂ h h' // S.P x }) (g : G.Hom₁ b c) {f f' : G.Hom₁ a b}
      (α : { x : G.Hom₂ f f' // S.P x }) :=
    sub2_whisker_eq_bridge G S (G.assoc₁ h g f) (G.assoc₁ h' g f') _ _ _ _ (G.inter_whiskerMid γ.val g α.val)

/-- Conjunction (intersection) of two closed 2-cell predicates on a `GrayCategory`. -/
def GraySub2Pred.and {G : GrayCategory} (S₁ S₂ : GraySub2Pred G) : GraySub2Pred G where
  P α := S₁.P α ∧ S₂.P α
  P_id := fun {_ _} f => ⟨S₁.P_id f, S₂.P_id f⟩
  P_comp := fun {_ _ _ _ _ _ _} hβ hα => ⟨S₁.P_comp hβ.1 hα.1, S₂.P_comp hβ.2 hα.2⟩
  P_whiskerL := fun {_ _ _} g {_ _ _} hα => ⟨S₁.P_whiskerL g hα.1, S₂.P_whiskerL g hα.2⟩
  P_whiskerR := fun {_ _ _ _ _ _} f hβ => ⟨S₁.P_whiskerR f hβ.1, S₂.P_whiskerR f hβ.2⟩

end PullbackAndSub2Gray

/-! ## 5. Strictification of Pseudofunctor Composition (`strictifyMapCompTo` / `From`) -/

section StrictifyMapComp

/-- Canonical invertible 2-cell `eval₁ ((p.map P).map Q) ⇛ eval₁ (p.map (Q.comp P))` in `C`. -/
def compEvalHom {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.Hom2 ((p.map P).map Q).eval₁ (p.map (Q.comp P)).eval₁ :=
  C.vcomp (evalMapInv (Q.comp P) p)
    (C.vcomp (Q.mapHom2 (evalMapHom P p)) (evalMapHom Q (p.map P)))

/-- Inverse 2-cell `eval₁ (p.map (Q.comp P)) ⇛ eval₁ ((p.map P).map Q)` in `C`. -/
def compEvalInv {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.Hom2 (p.map (Q.comp P)).eval₁ ((p.map P).map Q).eval₁ :=
  C.vcomp (evalMapInv Q (p.map P))
    (C.vcomp (Q.mapHom2 (evalMapInv P p)) (evalMapHom (Q.comp P) p))

theorem compEval_inv_hom {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.vcomp (compEvalInv Q P p) (compEvalHom Q P p) = C.id₂ ((p.map P).map Q).eval₁ := by
  unfold compEvalInv compEvalHom
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapHom (Q.comp P) p), evalMap_hom_inv (Q.comp P) p, C.id_vcomp]
  rw [← C.vcomp_assoc (Q.mapHom2 (evalMapInv P p)), ← Q.map_vcomp, evalMap_inv_hom P p,
      Q.map_id₂, C.id_vcomp, evalMap_inv_hom Q (p.map P)]

theorem compEval_hom_inv {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.vcomp (compEvalHom Q P p) (compEvalInv Q P p) = C.id₂ (p.map (Q.comp P)).eval₁ := by
  unfold compEvalInv compEvalHom
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapHom Q (p.map P)), evalMap_hom_inv Q (p.map P), C.id_vcomp]
  rw [← C.vcomp_assoc (Q.mapHom2 (evalMapHom P p)), ← Q.map_vcomp, evalMap_hom_inv P p,
      Q.map_id₂, C.id_vcomp, evalMap_inv_hom (Q.comp P) p]

theorem compEvalHom_nil {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    (x : A.Obj) :
    compEvalHom Q P (.nil : BicatPath1 A x x) = C.id₂ (C.id₁ (Q.mapObj (P.mapObj x))) := by
  unfold compEvalHom
  dsimp only [BicatPath1.map, evalMapInv, evalMapHom]
  exact (Q.comp P).mapId_inv_hom x

theorem compEvalInv_nil {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    (x : A.Obj) :
    compEvalInv Q P (.nil : BicatPath1 A x x) = C.id₂ (C.id₁ (Q.mapObj (P.mapObj x))) := by
  have h1 := compEval_inv_hom Q P (.nil : BicatPath1 A x x)
  rw [compEvalHom_nil, C.vcomp_id] at h1
  exact h1

theorem compEvalHom_natural {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} {p q : BicatPath1 A x y} (Φ : A.Hom2 p.eval₁ q.eval₁) :
    C.vcomp (compEvalHom Q P q)
      (((strictifyMap Q).comp (strictifyMap P)).mapHom2 Φ) =
    C.vcomp ((strictifyMap (Q.comp P)).mapHom2 Φ) (compEvalHom Q P p) := by
  unfold compEvalHom
  dsimp only [Strict2Functor.comp, strictifyMap, strictifyBicat, strictifyBicatCore]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapHom Q (q.map P)), evalMap_hom_inv Q (q.map P), C.id_vcomp]
  rw [← C.vcomp_assoc (Q.mapHom2 (evalMapHom P q)), ← Q.map_vcomp]
  rw [← B.vcomp_assoc (evalMapHom P q), evalMap_hom_inv P q, B.id_vcomp]
  rw [Q.map_vcomp]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (evalMapHom (Q.comp P) p), evalMap_hom_inv (Q.comp P) p, C.id_vcomp]

theorem compEvalInv_natural {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} {p q : BicatPath1 A x y} (Φ : A.Hom2 p.eval₁ q.eval₁) :
    C.vcomp (compEvalInv Q P q) ((strictifyMap (Q.comp P)).mapHom2 Φ) =
    C.vcomp (((strictifyMap Q).comp (strictifyMap P)).mapHom2 Φ) (compEvalInv Q P p) := by
  have h := congrArg (fun t => C.vcomp (compEvalInv Q P q) (C.vcomp t (compEvalInv Q P p)))
    (compEvalHom_natural Q P Φ)
  dsimp only [strictifyMap, Strict2Functor.comp, Pseudofunctor.comp] at h ⊢
  rw [C.vcomp_assoc (compEvalHom Q P q), ← C.vcomp_assoc (compEvalInv Q P q) (compEvalHom Q P q),
      compEval_inv_hom, C.id_vcomp] at h
  rw [C.vcomp_assoc _ (compEvalHom Q P p) (compEvalInv Q P p), compEval_hom_inv, C.vcomp_id] at h
  exact h.symm

private theorem evalMapHom_eqToHom2B_natural {B C : Bicategory} (Q : Pseudofunctor B C)
    {x y : B.Obj} {r₁ r₂ : BicatPath1 B x y} (hr : r₁ = r₂) :
    C.vcomp (Q.mapHom2 (eqToHom2B B (congrArg BicatPath1.eval₁ hr.symm))) (evalMapHom Q r₂) =
    C.vcomp (evalMapHom Q r₁) (eqToHom2B C (congrArg BicatPath1.eval₁ (congrArg (fun r => r.map Q) hr.symm))) := by
  cases hr
  dsimp only [eqToHom2B]
  rw [Q.map_id₂, C.id_vcomp, C.vcomp_id]

private theorem eqToHom2B_symm_trans_split {C : Bicategory} {x y : C.Obj}
    {r₁ r₂ r₃ : BicatPath1 C x y} (e1 : r₁ = r₂) (e2 : r₂ = r₃) :
    eqToHom2B C (congrArg BicatPath1.eval₁ (e1.trans e2).symm) =
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ e1.symm))
            (eqToHom2B C (congrArg BicatPath1.eval₁ e2.symm)) := by
  cases e1; cases e2; exact (C.id_vcomp _).symm

theorem compEvalHom_append {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y z : A.Obj} (q : BicatPath1 A y z) (p : BicatPath1 A x y) :
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p)))
      (C.vcomp (compEvalHom Q P (q.append p))
        (eqToHom2B C (congrArg BicatPath1.eval₁
          ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
            (BicatPath1.map_append Q (q.map P) (p.map P))).symm))) =
    C.vcomp (BicatPath1.evalCompHom C (q.map (Q.comp P)) (p.map (Q.comp P)))
      (C.vcomp (C.hcomp (compEvalHom Q P q) (compEvalHom Q P p))
        (BicatPath1.evalCompInv C ((q.map P).map Q) ((p.map P).map Q))) := by
  have hQ := evalMapHom_append Q (q.map P) (p.map P)
  have hP := evalMapHom_append P q p
  have hQP := evalMapHom_append (Q.comp P) q p
  have hmain :
      C.vcomp (Q.mapHom2 (evalMapHom P (q.append p)))
        (C.vcomp (evalMapHom Q ((q.append p).map P))
          (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁
            ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
              (BicatPath1.map_append Q (q.map P) (p.map P))).symm))
            (BicatPath1.evalCompHom C ((q.map P).map Q) ((p.map P).map Q)))) =
      C.vcomp ((Q.comp P).mapHom2 (BicatPath1.evalCompHom A q p))
        (C.vcomp ((Q.comp P).mapCompHom q.eval₁ p.eval₁)
          (C.hcomp (C.vcomp (Q.mapHom2 (evalMapHom P q)) (evalMapHom Q (q.map P)))
                   (C.vcomp (Q.mapHom2 (evalMapHom P p)) (evalMapHom Q (p.map P))))) := by
    have htrans := evalMapHom_eqToHom2B_natural Q (BicatPath1.map_append P q p)
    have hsplit := eqToHom2B_symm_trans_split (C := C)
      (congrArg (fun r => r.map Q) (BicatPath1.map_append P q p))
      (BicatPath1.map_append Q (q.map P) (p.map P))
    rw [hsplit]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (evalMapHom Q ((q.append p).map P)), ← htrans]
    simp only [C.vcomp_assoc]
    rw [← hQ]
    rw [← C.vcomp_assoc (Q.mapHom2 (evalMapHom P (q.append p))), ← Q.map_vcomp]
    rw [← C.vcomp_assoc (Q.mapHom2 _), ← Q.map_vcomp]
    rw [B.vcomp_assoc (evalMapHom P (q.append p)), ← hP]
    rw [Q.map_vcomp, Q.map_vcomp]
    simp only [C.vcomp_assoc]
    congr 1
    rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (evalMapHom P q) (evalMapHom P p))),
        Q.mapComp_natural (evalMapHom P q) (evalMapHom P p)]
    simp only [C.vcomp_assoc]
    congr 1
    congr 1
    rw [← C.interchange]
  have h1 := congrArg
    (fun t => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p)))
      (C.vcomp (evalMapInv (Q.comp P) (q.append p)) t)) hmain
  dsimp only at h1
  have hL :
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p)))
        (C.vcomp (evalMapInv (Q.comp P) (q.append p))
          (C.vcomp (Q.mapHom2 (evalMapHom P (q.append p)))
            (C.vcomp (evalMapHom Q ((q.append p).map P))
              (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁
                ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
                  (BicatPath1.map_append Q (q.map P) (p.map P))).symm))
                (BicatPath1.evalCompHom C ((q.map P).map Q) ((p.map P).map Q)))))) =
      C.vcomp
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p)))
          (C.vcomp (compEvalHom Q P (q.append p))
            (eqToHom2B C (congrArg BicatPath1.eval₁
              ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
                (BicatPath1.map_append Q (q.map P) (p.map P))).symm))))
        (BicatPath1.evalCompHom C ((q.map P).map Q) ((p.map P).map Q)) := by
    unfold compEvalHom; simp only [C.vcomp_assoc]
  have hQP_inv :
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p)))
        (C.vcomp (evalMapInv (Q.comp P) (q.append p))
          (C.vcomp ((Q.comp P).mapHom2 (BicatPath1.evalCompHom A q p))
            ((Q.comp P).mapCompHom q.eval₁ p.eval₁))) =
      C.vcomp (BicatPath1.evalCompHom C (q.map (Q.comp P)) (p.map (Q.comp P)))
        (C.hcomp (evalMapInv (Q.comp P) q) (evalMapInv (Q.comp P) p)) := by
    have h3 := congrArg
      (fun t => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p)))
        (C.vcomp (evalMapInv (Q.comp P) (q.append p))
          (C.vcomp t (C.hcomp (evalMapInv (Q.comp P) q) (evalMapInv (Q.comp P) p))))) hQP
    dsimp only at h3
    simp only [C.vcomp_assoc] at h3
    rw [C.interchange, evalMap_hom_inv (Q.comp P) q, evalMap_hom_inv (Q.comp P) p,
        C.hcomp_id, C.vcomp_id] at h3
    rw [← C.vcomp_assoc (evalMapInv (Q.comp P) (q.append p)) (evalMapHom (Q.comp P) (q.append p)),
        evalMap_inv_hom (Q.comp P) (q.append p), C.id_vcomp] at h3
    rw [← C.vcomp_assoc (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p))) (eqToHom2B C _),
        eqToHom2B_trans_symm, C.id_vcomp] at h3
    exact h3
  rw [hL] at h1
  have h4 := congrArg (fun t => C.vcomp t (BicatPath1.evalCompInv C ((q.map P).map Q) ((p.map P).map Q))) h1
  dsimp only at h4
  rw [C.vcomp_assoc, BicatPath1.evalComp_hom_inv, C.vcomp_id] at h4
  rw [h4]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (Q.mapHom2 (P.mapHom2 (BicatPath1.evalCompHom A q p))) (Q.mapHom2 (P.mapCompHom q.eval₁ p.eval₁)),
      ← C.vcomp_assoc (C.vcomp (Q.mapHom2 (P.mapHom2 (BicatPath1.evalCompHom A q p))) (Q.mapHom2 (P.mapCompHom q.eval₁ p.eval₁))) (Q.mapCompHom (P.mapHom q.eval₁) (P.mapHom p.eval₁)),
      C.vcomp_assoc (Q.mapHom2 (P.mapHom2 (BicatPath1.evalCompHom A q p)))]
  change C.vcomp (eqToHom2B C _) (C.vcomp (evalMapInv (Q.comp P) (q.append p)) (C.vcomp (C.vcomp ((Q.comp P).mapHom2 (BicatPath1.evalCompHom A q p)) ((Q.comp P).mapCompHom q.eval₁ p.eval₁)) _)) = _
  rw [← C.vcomp_assoc (evalMapInv (Q.comp P) (q.append p)) (C.vcomp ((Q.comp P).mapHom2 (BicatPath1.evalCompHom A q p)) ((Q.comp P).mapCompHom q.eval₁ p.eval₁)),
      ← C.vcomp_assoc (eqToHom2B C _) (C.vcomp (evalMapInv (Q.comp P) (q.append p)) _),
      hQP_inv]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (evalMapInv (Q.comp P) q) (evalMapInv (Q.comp P) p)), C.interchange]
  rfl

theorem compEvalInv_append {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y z : A.Obj} (q : BicatPath1 A y z) (p : BicatPath1 A x y) :
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁
        ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
          (BicatPath1.map_append Q (q.map P) (p.map P)))))
      (C.vcomp (compEvalInv Q P (q.append p))
        (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p).symm))) =
    C.vcomp (BicatPath1.evalCompHom C ((q.map P).map Q) ((p.map P).map Q))
      (C.vcomp (C.hcomp (compEvalInv Q P q) (compEvalInv Q P p))
        (BicatPath1.evalCompInv C (q.map (Q.comp P)) (p.map (Q.comp P)))) := by
  have h := compEvalHom_append Q P q p
  have h1 := congrArg
    (fun t => C.vcomp
      (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁
        ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
          (BicatPath1.map_append Q (q.map P) (p.map P)))))
        (C.vcomp (compEvalInv Q P (q.append p))
          (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p).symm))))
      (C.vcomp t
        (C.vcomp (BicatPath1.evalCompHom C ((q.map P).map Q) ((p.map P).map Q))
          (C.vcomp (C.hcomp (compEvalInv Q P q) (compEvalInv Q P p))
            (BicatPath1.evalCompInv C (q.map (Q.comp P)) (p.map (Q.comp P))))))) h
  dsimp only at h1
  -- Simplify LHS of `h1`
  have hL :
      C.vcomp
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁
          ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
            (BicatPath1.map_append Q (q.map P) (p.map P)))))
          (C.vcomp (compEvalInv Q P (q.append p))
            (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p).symm))))
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p)))
          (C.vcomp (compEvalHom Q P (q.append p))
            (eqToHom2B C (congrArg BicatPath1.eval₁
              ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
                (BicatPath1.map_append Q (q.map P) (p.map P))).symm)))) =
      C.id₂ (((q.map P).map Q).append ((p.map P).map Q)).eval₁ := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append (Q.comp P) q p).symm)),
        eqToHom2B_symm_trans, C.id_vcomp]
    rw [← C.vcomp_assoc (compEvalInv Q P (q.append p)), compEval_inv_hom, C.id_vcomp]
    exact eqToHom2B_trans_symm C _
  have hR :
      C.vcomp
        (C.vcomp (BicatPath1.evalCompHom C (q.map (Q.comp P)) (p.map (Q.comp P)))
          (C.vcomp (C.hcomp (compEvalHom Q P q) (compEvalHom Q P p))
            (BicatPath1.evalCompInv C ((q.map P).map Q) ((p.map P).map Q))))
        (C.vcomp (BicatPath1.evalCompHom C ((q.map P).map Q) ((p.map P).map Q))
          (C.vcomp (C.hcomp (compEvalInv Q P q) (compEvalInv Q P p))
            (BicatPath1.evalCompInv C (q.map (Q.comp P)) (p.map (Q.comp P))))) =
      C.id₂ ((q.map (Q.comp P)).append (p.map (Q.comp P))).eval₁ := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C _ _) (BicatPath1.evalCompHom C _ _),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (compEvalHom Q P q) (compEvalHom Q P p)),
        C.interchange, compEval_hom_inv, compEval_hom_inv, C.hcomp_id, C.id_vcomp]
    exact BicatPath1.evalComp_hom_inv C _ _
  rw [← C.vcomp_assoc (C.vcomp (eqToHom2B C _) _), hL, C.id_vcomp] at h1
  rw [hR, C.vcomp_id] at h1
  exact h1.symm

private theorem strictifyBicat_hcomp_nil_left {C : Bicategory} {x y : C.Obj}
    {p q : BicatPath1 C x y} (Φ : C.Hom2 p.eval₁ q.eval₁) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.nil : BicatPath1 C y y)) Φ = Φ := by
  have h := (strictifyBicat C).id_hcomp Φ
  dsimp only [strictifyBicat, strictifyBicatCore, Strict2CatCore.eqToHom₂] at h ⊢
  rw [C.id_vcomp, C.vcomp_id] at h
  exact h

private theorem strictifyBicat_hcomp_nil_right {C : Bicategory} {x y : C.Obj}
    {p q : BicatPath1 C x y} (Φ : C.Hom2 p.eval₁ q.eval₁) :
    (strictifyBicat C).hcomp Φ ((strictifyBicat C).id₂ (.nil : BicatPath1 C x x)) =
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm))
      (C.vcomp Φ (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil p)))) := by
  have h := (strictifyBicat C).hcomp_id_right Φ
  have hq := strictifyBicat_eqToHom₂' C (BicatPath1.append_nil q)
  have hp := strictifyBicat_eqToHom₂' C (BicatPath1.append_nil p)
  change C.vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil q)) _ = C.vcomp Φ ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil p)) at h
  rw [hq, hp] at h
  have h2 := congrArg (fun t => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm)) t) h
  dsimp only at h2
  rw [← C.vcomp_assoc, eqToHom2B_symm_trans, C.id_vcomp] at h2
  exact h2

private theorem strictifyBicat_hcomp_eqToHom2B_right {C : Bicategory} {x y z : C.Obj}
    {q₁ q₂ : BicatPath1 C y z} {p₁ p₂ : BicatPath1 C x y}
    (hq : q₁ = q₂) (hp : p₁ = p₂) :
    (strictifyBicat C).hcomp (eqToHom2B C (congrArg BicatPath1.eval₁ hq))
      (eqToHom2B C (congrArg BicatPath1.eval₁ hp)) =
    eqToHom2B C (congrArg BicatPath1.eval₁ ((congrArg (fun r => r.append p₁) hq).trans (congrArg (BicatPath1.append q₂) hp))) := by
  subst hq; subst hp
  exact (strictifyBicat C).hcomp_id q₁ p₁

private theorem compTo_nat_inv_hom {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.vcomp (C.vcomp (compEvalInv Q P p) (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))))))
      (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm)) (compEvalHom Q P p)) =
    C.id₂ ((p.map P).map Q).eval₁ := by
  rw [C.vcomp_assoc, ← C.vcomp_assoc (eqToHom2B C _), eqToHom2B_trans_symm, C.id_vcomp]
  exact compEval_inv_hom Q P p

private theorem compTo_nat_hom_inv {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm)) (compEvalHom Q P p))
      (C.vcomp (compEvalInv Q P p) (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P)))))) =
    C.id₂ ((p.map (Q.comp P)).append .nil).eval₁ := by
  rw [C.vcomp_assoc, ← C.vcomp_assoc (compEvalHom Q P p), compEval_hom_inv, C.id_vcomp]
  exact eqToHom2B_symm_trans C _

private theorem compTo_nat_naturality {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} {p q : BicatPath1 A x y} (Φ : A.Hom2 p.eval₁ q.eval₁) :
    C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (q.map (Q.comp P))).symm)) (compEvalHom Q P q))
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.nil : BicatPath1 C _ _)) (((strictifyMap Q).comp (strictifyMap P)).mapHom2 Φ)) =
    C.vcomp ((strictifyBicat C).hcomp ((strictifyMap (Q.comp P)).mapHom2 Φ) ((strictifyBicat C).id₂ (.nil : BicatPath1 C _ _)))
      (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm)) (compEvalHom Q P p)) := by
  erw [strictifyBicat_hcomp_nil_left, strictifyBicat_hcomp_nil_right]
  dsimp only [strictifyMap, Strict2Functor.comp, Pseudofunctor.comp]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp _) ?_
  rw [← C.vcomp_assoc (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))))),
      eqToHom2B_trans_symm, C.id_vcomp]
  have h := compEvalHom_natural Q P Φ
  dsimp only [strictifyMap, Strict2Functor.comp, Pseudofunctor.comp] at h
  simp only [C.vcomp_assoc] at h
  exact h

private theorem compTo_nat_id {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B) (x : A.Obj) :
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (rfl : ((BicatPath1.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) _).append .nil) = .nil)))
      (C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((.nil : BicatPath1 A x x).map (Q.comp P))).symm))
          (compEvalHom Q P (.nil : BicatPath1 A x x)))
        (eqToHom2B C (congrArg BicatPath1.eval₁ (rfl : (.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) _) = (.nil : BicatPath1 C _ _).append .nil)))) =
    C.id₂ (BicatPath1.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) _).eval₁ := by
  rw [compEvalHom_nil]
  dsimp only [BicatPath1.map, BicatPath1.append_nil, eqToHom2B]
  rw [C.id_vcomp, C.id_vcomp, C.id_vcomp]

private theorem compTo_nat_comp {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y z : A.Obj} (q : BicatPath1 A y z) (p : BicatPath1 A x y)
    (h1 : ((q.append p).map (Q.comp P)).append .nil = (q.map (Q.comp P)).append ((p.map (Q.comp P)).append .nil))
    (h2 : ((q.map P).map Q).append ((p.map P).map Q) = ((q.append p).map P).map Q) :
    let S := strictifyBicat C
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ h1))
      (C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((q.append p).map (Q.comp P))).symm))
          (compEvalHom Q P (q.append p)))
        (eqToHom2B C (congrArg BicatPath1.eval₁ h2))) =
    C.vcomp (S.hcomp (S.id₂ (q.map (Q.comp P)))
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm)) (compEvalHom Q P p)))
      (C.vcomp (S.eqToHom₂ (S.assoc₁ (q.map (Q.comp P)) (.nil : BicatPath1 C _ _) ((p.map P).map Q)))
        (S.hcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (q.map (Q.comp P))).symm)) (compEvalHom Q P q))
          (S.id₂ ((p.map P).map Q)))) := by
  intro S
  have hR1 :
      S.hcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (q.map (Q.comp P))).symm))
                (compEvalHom Q P q)) (S.id₂ ((p.map P).map Q)) =
      S.vcomp (S.hcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (q.map (Q.comp P))).symm))
                (S.id₂ ((p.map P).map Q)))
              (S.hcomp (compEvalHom Q P q) (S.id₂ ((p.map P).map Q))) := by
    rw [S.interchange, S.id_vcomp]
  have hR2 :
      S.vcomp (S.eqToHom₂ (S.assoc₁ (q.map (Q.comp P)) (.nil : BicatPath1 C _ _) ((p.map P).map Q)))
        (S.hcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (q.map (Q.comp P))).symm))
          (S.id₂ ((p.map P).map Q))) =
      S.id₂ ((q.map (Q.comp P)).append ((p.map P).map Q)) := by
    have hhe := strictifyBicat_hcomp_eqToHom2B_right (C := C)
      (BicatPath1.append_nil (q.map (Q.comp P))).symm (rfl : ((p.map P).map Q) = ((p.map P).map Q))
    change S.vcomp (S.eqToHom₂ _) _ = _
    erw [hhe, strictifyBicat_eqToHom₂']
    exact eqToHom2B_trans_symm C _
  rw [hR1]
  change _ = S.vcomp (S.hcomp (S.id₂ (q.map (Q.comp P))) (C.vcomp (eqToHom2B C _) (compEvalHom Q P p)))
    (S.vcomp (S.eqToHom₂ _) (S.vcomp _ _))
  rw [← S.vcomp_assoc (S.eqToHom₂ _), hR2, S.id_vcomp]
  rw [S.interchange, S.vcomp_id, S.id_vcomp]
  have hR3 :
      S.hcomp (compEvalHom Q P q)
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm))
          (compEvalHom Q P p)) =
      S.vcomp (S.hcomp (S.id₂ (q.map (Q.comp P)))
                (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm)))
              (S.hcomp (compEvalHom Q P q) (compEvalHom Q P p)) := by
    rw [S.interchange, S.id_vcomp]
  rw [hR3]
  have hhe2 := strictifyBicat_hcomp_eqToHom2B_right (C := C)
    (rfl : q.map (Q.comp P) = q.map (Q.comp P)) (BicatPath1.append_nil (p.map (Q.comp P))).symm
  erw [hhe2]
  change C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (compEvalHom Q P (q.append p))) (eqToHom2B C _)) =
    C.vcomp (eqToHom2B C _) (C.vcomp (BicatPath1.evalCompHom C _ _) (C.vcomp (C.hcomp (compEvalHom Q P q) (compEvalHom Q P p)) (BicatPath1.evalCompInv C _ _)))
  rw [← compEvalHom_append Q P q p]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (eqToHom2B C _), ← C.vcomp_assoc (eqToHom2B C _),
      eqToHom2B_trans, eqToHom2B_trans]

/-- Comparison pseudonatural transformation `(strictifyMap Q).comp (strictifyMap P) ⇒ strictifyMap (Q.comp P)`. -/
def strictifyMapCompTo {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    Strict2PsNat ((strictifyMap Q).comp (strictifyMap P)) (strictifyMap (Q.comp P)) where
  app x := (.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) (Q.mapObj (P.mapObj x)))
  natHom p :=
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm))
      (compEvalHom Q P p)
  natInv p :=
    C.vcomp (compEvalInv Q P p)
      (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P)))))
  nat_inv_hom p := compTo_nat_inv_hom Q P p
  nat_hom_inv p := compTo_nat_hom_inv Q P p
  nat_naturality Φ := compTo_nat_naturality Q P Φ
  nat_id x := compTo_nat_id Q P x
  nat_comp q p := by
    let h1 := (congrArg (fun r => r.append (.nil : BicatPath1 C _ _)) (BicatPath1.map_append (Q.comp P) q p)).trans
        (BicatPath1.append_assoc (q.map (Q.comp P)) (p.map (Q.comp P)) .nil)
    let h2 := ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
        (BicatPath1.map_append Q (q.map P) (p.map P))).symm
    have h := compTo_nat_comp Q P q p h1 h2
    rw [← strictifyBicat_eqToHom₂' C h1, ← strictifyBicat_eqToHom₂' C h2] at h
    exact h

private theorem compFrom_nat_inv_hom {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.vcomp (C.vcomp (compEvalHom Q P p) (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)))))
      (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm)) (compEvalInv Q P p)) =
    C.id₂ (p.map (Q.comp P)).eval₁ := by
  rw [C.vcomp_assoc, ← C.vcomp_assoc (eqToHom2B C _), eqToHom2B_trans_symm, C.id_vcomp]
  exact compEval_hom_inv Q P p

private theorem compFrom_nat_hom_inv {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm)) (compEvalInv Q P p))
      (C.vcomp (compEvalHom Q P p) (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q))))) =
    C.id₂ (((p.map P).map Q).append .nil).eval₁ := by
  rw [C.vcomp_assoc, ← C.vcomp_assoc (compEvalInv Q P p), compEval_inv_hom, C.id_vcomp]
  exact eqToHom2B_symm_trans C _

private theorem compFrom_nat_naturality {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} {p q : BicatPath1 A x y} (Φ : A.Hom2 p.eval₁ q.eval₁) :
    C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((q.map P).map Q)).symm)) (compEvalInv Q P q))
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.nil : BicatPath1 C _ _)) ((strictifyMap (Q.comp P)).mapHom2 Φ)) =
    C.vcomp ((strictifyBicat C).hcomp (((strictifyMap Q).comp (strictifyMap P)).mapHom2 Φ) ((strictifyBicat C).id₂ (.nil : BicatPath1 C _ _)))
      (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm)) (compEvalInv Q P p)) := by
  erw [strictifyBicat_hcomp_nil_left, strictifyBicat_hcomp_nil_right]
  dsimp only [strictifyMap, Strict2Functor.comp, Pseudofunctor.comp]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp _) ?_
  rw [← C.vcomp_assoc (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)))),
      eqToHom2B_trans_symm, C.id_vcomp]
  have h := compEvalInv_natural Q P Φ
  dsimp only [strictifyMap, Strict2Functor.comp, Pseudofunctor.comp] at h
  simp only [C.vcomp_assoc] at h
  exact h

private theorem compFrom_nat_id {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B) (x : A.Obj) :
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (rfl : ((BicatPath1.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) _).append .nil) = .nil)))
      (C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (((.nil : BicatPath1 A x x).map P).map Q)).symm))
          (compEvalInv Q P (.nil : BicatPath1 A x x)))
        (eqToHom2B C (congrArg BicatPath1.eval₁ (rfl : (.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) _) = (.nil : BicatPath1 C _ _).append .nil)))) =
    C.id₂ (BicatPath1.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) _).eval₁ := by
  rw [compEvalInv_nil]
  dsimp only [BicatPath1.map, BicatPath1.append_nil, eqToHom2B]
  rw [C.id_vcomp, C.id_vcomp, C.id_vcomp]

private theorem compFrom_nat_comp {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y z : A.Obj} (q : BicatPath1 A y z) (p : BicatPath1 A x y)
    (h1 : (((q.append p).map P).map Q).append .nil = ((q.map P).map Q).append (((p.map P).map Q).append .nil))
    (h2 : (q.map (Q.comp P)).append (p.map (Q.comp P)) = (q.append p).map (Q.comp P)) :
    let S := strictifyBicat C
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ h1))
      (C.vcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (((q.append p).map P).map Q)).symm))
          (compEvalInv Q P (q.append p)))
        (eqToHom2B C (congrArg BicatPath1.eval₁ h2))) =
    C.vcomp (S.hcomp (S.id₂ ((q.map P).map Q))
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm)) (compEvalInv Q P p)))
      (C.vcomp (S.eqToHom₂ (S.assoc₁ ((q.map P).map Q) (.nil : BicatPath1 C _ _) (p.map (Q.comp P))))
        (S.hcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((q.map P).map Q)).symm)) (compEvalInv Q P q))
          (S.id₂ (p.map (Q.comp P))))) := by
  intro S
  have hR1 :
      S.hcomp (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((q.map P).map Q)).symm))
                (compEvalInv Q P q)) (S.id₂ (p.map (Q.comp P))) =
      S.vcomp (S.hcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((q.map P).map Q)).symm))
                (S.id₂ (p.map (Q.comp P))))
              (S.hcomp (compEvalInv Q P q) (S.id₂ (p.map (Q.comp P)))) := by
    rw [S.interchange, S.id_vcomp]
  have hR2 :
      S.vcomp (S.eqToHom₂ (S.assoc₁ ((q.map P).map Q) (.nil : BicatPath1 C _ _) (p.map (Q.comp P))))
        (S.hcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((q.map P).map Q)).symm))
          (S.id₂ (p.map (Q.comp P)))) =
      S.id₂ (((q.map P).map Q).append (p.map (Q.comp P))) := by
    have hhe := strictifyBicat_hcomp_eqToHom2B_right (C := C)
      (BicatPath1.append_nil ((q.map P).map Q)).symm (rfl : p.map (Q.comp P) = p.map (Q.comp P))
    change S.vcomp (S.eqToHom₂ _) _ = _
    erw [hhe, strictifyBicat_eqToHom₂']
    exact eqToHom2B_trans_symm C _
  rw [hR1]
  change _ = S.vcomp (S.hcomp (S.id₂ ((q.map P).map Q)) (C.vcomp (eqToHom2B C _) (compEvalInv Q P p)))
    (S.vcomp (S.eqToHom₂ _) (S.vcomp _ _))
  rw [← S.vcomp_assoc (S.eqToHom₂ _), hR2, S.id_vcomp]
  rw [S.interchange, S.vcomp_id, S.id_vcomp]
  have hR3 :
      S.hcomp (compEvalInv Q P q)
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm))
          (compEvalInv Q P p)) =
      S.vcomp (S.hcomp (S.id₂ ((q.map P).map Q))
                (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm)))
              (S.hcomp (compEvalInv Q P q) (compEvalInv Q P p)) := by
    rw [S.interchange, S.id_vcomp]
  rw [hR3]
  have hhe2 := strictifyBicat_hcomp_eqToHom2B_right (C := C)
    (rfl : (q.map P).map Q = (q.map P).map Q) (BicatPath1.append_nil ((p.map P).map Q)).symm
  erw [hhe2]
  change C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (compEvalInv Q P (q.append p))) (eqToHom2B C _)) =
    C.vcomp (eqToHom2B C _) (C.vcomp (BicatPath1.evalCompHom C _ _) (C.vcomp (C.hcomp (compEvalInv Q P q) (compEvalInv Q P p)) (BicatPath1.evalCompInv C _ _)))
  rw [← compEvalInv_append Q P q p]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (eqToHom2B C _), ← C.vcomp_assoc (eqToHom2B C _),
      eqToHom2B_trans, eqToHom2B_trans]

/-- Inverse comparison pseudonatural transformation `strictifyMap (Q.comp P) ⇒ (strictifyMap Q).comp (strictifyMap P)`. -/
def strictifyMapCompFrom {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    Strict2PsNat (strictifyMap (Q.comp P)) ((strictifyMap Q).comp (strictifyMap P)) where
  app x := (.nil : BicatPath1 C (Q.mapObj (P.mapObj x)) (Q.mapObj (P.mapObj x)))
  natHom p :=
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm))
      (compEvalInv Q P p)
  natInv p :=
    C.vcomp (compEvalHom Q P p)
      (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q))))
  nat_inv_hom p := compFrom_nat_inv_hom Q P p
  nat_hom_inv p := compFrom_nat_hom_inv Q P p
  nat_naturality Φ := compFrom_nat_naturality Q P Φ
  nat_id x := compFrom_nat_id Q P x
  nat_comp q p := by
    let h1 := (congrArg (fun r => r.append (.nil : BicatPath1 C _ _))
        ((congrArg (fun r => r.map Q) (BicatPath1.map_append P q p)).trans
          (BicatPath1.map_append Q (q.map P) (p.map P)))).trans
        (BicatPath1.append_assoc ((q.map P).map Q) ((p.map P).map Q) .nil)
    let h2 := (BicatPath1.map_append (Q.comp P) q p).symm
    have h := compFrom_nat_comp Q P q p h1 h2
    rw [← strictifyBicat_eqToHom₂' C h1, ← strictifyBicat_eqToHom₂' C h2] at h
    exact h

end StrictifyMapComp

/-! ## 6. GPS Diagram Data, Representable 1-Cells `y₁`, and `gpsRawGray` -/

section GPSRawGray

/-- Diagram data associated to a weak GPS tricategory `T`:
objects are `T.Obj`, indexing category is `T.Obj` with edges `T.Hom₁ z' z`,
fibers are strictified hom-bicategories `strictifyBicat (T.hom z a)`,
and transition 2-functors are strictified right-composition `strictifyMap (gpsCompR T z' z a k)`. -/
def gpsDiagData (T : GPSTricategory) : DiagData where
  Obj := T.Obj
  I := T.Obj
  E z' z := T.Hom₁ z' z
  K a z := strictifyBicat (T.hom z a)
  D a {z' z} k := strictifyMap (gpsCompR T z' z a k)

/-- Left-currying then right-currying into a triple product `((T.hom a b × T.hom z a) × T.hom z' z)`. -/
def gpsFixFK (T : GPSTricategory) (z' z a b : T.Obj) (f : T.Hom₁ a b) (k : T.Hom₁ z' z) :
    Pseudofunctor (T.hom z a) (((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)) :=
  Pseudofunctor.comp
    (Pseudofunctor.fixRight ((T.hom a b).prod (T.hom z a)) (T.hom z' z) k)
    (Pseudofunctor.fixLeft (T.hom a b) (T.hom z a) f)

private theorem gpsAssocL_mapIdHom (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    (((T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))).comp
      (gpsFixFK T z' z a b f k)).mapIdHom x =
    ((gpsCompR T z' z b k).comp (gpsCompL T z a b f)).mapIdHom x := by
  dsimp only [gpsFixFK, gpsCompR, gpsCompL, Pseudofunctor.comp, Pseudofunctor.prod,
    Pseudofunctor.id, Pseudofunctor.fixLeft, Pseudofunctor.fixRight]

  have hA : (T.hom a b).vcomp ((T.hom a b).id₂ ((T.hom a b).id₁ f)) ((T.hom a b).id₂ ((T.hom a b).id₁ f)) =
      (T.hom a b).id₂ ((T.hom a b).id₁ f) := (T.hom a b).id_vcomp _
  have hX : (T.hom z a).vcomp ((T.hom z a).id₂ ((T.hom z a).id₁ x)) ((T.hom z a).id₂ ((T.hom z a).id₁ x)) =
      (T.hom z a).id₂ ((T.hom z a).id₁ x) := (T.hom z a).id_vcomp _
  have hK : (T.hom z' z).vcomp ((T.hom z' z).id₂ ((T.hom z' z).id₁ k)) ((T.hom z' z).id₂ ((T.hom z' z).id₁ k)) =
      (T.hom z' z).id₂ ((T.hom z' z).id₁ k) := (T.hom z' z).id_vcomp _
  rw [hA, hX, hK]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' z b).map_vcomp]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' z b).map_vcomp]
  congr 1
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    exact ((T.hom z b).vcomp_id _).symm
  · dsimp only [Bicategory.prod]

private theorem gpsAssocL_mapCompHom (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k : T.Hom₁ z' z) {x y w : T.Hom₁ z a}
    (γ : T.Hom₂ y w) (β : T.Hom₂ x y) :
    (((T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))).comp
      (gpsFixFK T z' z a b f k)).mapCompHom γ β =
    ((gpsCompR T z' z b k).comp (gpsCompL T z a b f)).mapCompHom γ β := by
  dsimp only [gpsFixFK, gpsCompR, gpsCompL, Pseudofunctor.comp, Pseudofunctor.prod,
    Pseudofunctor.id, Pseudofunctor.fixLeft, Pseudofunctor.fixRight]
  have hA : (T.hom a b).vcomp ((T.hom a b).leftUnitorHom ((T.hom a b).id₁ f))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ ((T.hom a b).id₁ f) ((T.hom a b).id₁ f))) =
      (T.hom a b).leftUnitorHom ((T.hom a b).id₁ f) := (T.hom a b).vcomp_id _
  have hX : (T.hom z a).vcomp ((T.hom z a).id₂ ((T.hom z a).comp₁ γ β))
      ((T.hom z a).id₂ ((T.hom z a).comp₁ γ β)) =
      (T.hom z a).id₂ ((T.hom z a).comp₁ γ β) := (T.hom z a).id_vcomp _
  have hK : (T.hom z' z).vcomp ((T.hom z' z).id₂ ((T.hom z' z).id₁ k))
      ((T.hom z' z).leftUnitorHom ((T.hom z' z).id₁ k)) =
      (T.hom z' z).leftUnitorHom ((T.hom z' z).id₁ k) := (T.hom z' z).id_vcomp _
  rw [hA, hX, hK]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' z b).map_vcomp]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' z b).map_vcomp]
  congr 1
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    exact ((T.hom z b).vcomp_id _).symm
  · dsimp only [Bicategory.prod]
    exact ((T.hom z' z).vcomp_id _).trans ((T.hom z' z).id_vcomp _).symm

private theorem gpsAssocR_mapIdHom (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    (((T.comp z' a b).comp
        (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
          (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))).comp
      (gpsFixFK T z' z a b f k)).mapIdHom x =
    ((gpsCompL T z' a b f).comp (gpsCompR T z' z a k)).mapIdHom x := by
  dsimp only [gpsFixFK, gpsCompR, gpsCompL, Pseudofunctor.comp, Pseudofunctor.prod,
    Pseudofunctor.id, Pseudofunctor.prodAssoc, Pseudofunctor.fixLeft, Pseudofunctor.fixRight]
  have hA : (T.hom a b).vcomp ((T.hom a b).id₂ (T.id₂ f)) ((T.hom a b).id₂ (T.id₂ f)) =
      (T.hom a b).id₂ (T.id₂ f) := (T.hom a b).id_vcomp _
  have hX : (T.hom z a).vcomp ((T.hom z a).id₂ (T.id₂ x)) ((T.hom z a).id₂ (T.id₂ x)) =
      (T.hom z a).id₂ (T.id₂ x) := (T.hom z a).id_vcomp _
  have hK : (T.hom z' z).vcomp ((T.hom z' z).id₂ (T.id₂ k)) ((T.hom z' z).id₂ (T.id₂ k)) =
      (T.hom z' z).id₂ (T.id₂ k) := (T.hom z' z).id_vcomp _
  simp only [hA, hX, hK]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp]
  congr 1
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
  · dsimp only [Bicategory.prod]
    rw [← (T.hom z' a).vcomp_assoc, ← (T.comp z' z a).map_vcomp, (T.hom z' a).vcomp_id]
    dsimp only [Bicategory.prod]
    rw [hX, hK]

private theorem gpsAssocR_mapCompHom (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k : T.Hom₁ z' z) {x y w : T.Hom₁ z a}
    (γ : T.Hom₂ y w) (β : T.Hom₂ x y) :
    (((T.comp z' a b).comp
        (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
          (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))).comp
      (gpsFixFK T z' z a b f k)).mapCompHom γ β =
    ((gpsCompL T z' a b f).comp (gpsCompR T z' z a k)).mapCompHom γ β := by
  dsimp only [gpsFixFK, gpsCompR, gpsCompL, Pseudofunctor.comp, Pseudofunctor.prod,
    Pseudofunctor.id, Pseudofunctor.prodAssoc, Pseudofunctor.fixLeft, Pseudofunctor.fixRight]
  have hA : (T.hom a b).vcomp ((T.hom a b).leftUnitorHom ((T.hom a b).id₁ f))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ ((T.hom a b).id₁ f) ((T.hom a b).id₁ f))) =
      (T.hom a b).leftUnitorHom ((T.hom a b).id₁ f) := (T.hom a b).vcomp_id _
  have hX : (T.hom z a).vcomp ((T.hom z a).id₂ ((T.hom z a).comp₁ γ β))
      ((T.hom z a).id₂ ((T.hom z a).comp₁ γ β)) =
      (T.hom z a).id₂ ((T.hom z a).comp₁ γ β) := (T.hom z a).id_vcomp _
  have hK : (T.hom z' z).vcomp ((T.hom z' z).id₂ ((T.hom z' z).id₁ k))
      ((T.hom z' z).leftUnitorHom ((T.hom z' z).id₁ k)) =
      (T.hom z' z).leftUnitorHom ((T.hom z' z).id₁ k) := (T.hom z' z).id_vcomp _
  rw [hA, hX, hK]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp]
  rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp]
  congr 1
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom a b).id_vcomp, (T.hom a b).vcomp_id, (T.hom a b).id_vcomp]
  · dsimp only [Bicategory.prod]
    rw [← (T.hom z' a).vcomp_assoc, ← (T.comp z' z a).map_vcomp, (T.hom z' a).vcomp_id]
    congr 1
    congr 1
    exact Prod.ext ((T.hom z a).id_vcomp _) ((T.hom z' z).vcomp_id _)

/-- Associator pseudonatural transformation
`(gpsCompR T z' z b k) ∘ (gpsCompL T z a b f) ⇒ (gpsCompL T z' a b f) ∘ (gpsCompR T z' z a k)`
obtained by whiskering `(T.assoc z' z a b).toFun` with `gpsFixFK T z' z a b f k`. -/
def gpsAssocPsNat (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k : T.Hom₁ z' z) :
    PseudonaturalTrans
      ((gpsCompR T z' z b k).comp (gpsCompL T z a b f))
      ((gpsCompL T z' a b f).comp (gpsCompR T z' z a k)) where
  app x := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).app x
  natHom β := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).natHom β
  natInv β := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).natInv β
  nat_inv_hom β := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).nat_inv_hom β
  nat_hom_inv β := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).nat_hom_inv β
  nat_naturality Φ := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).nat_naturality Φ
  nat_id x := by
    have h := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).nat_id x
    rw [gpsAssocL_mapIdHom T z' z a b f k x, gpsAssocR_mapIdHom T z' z a b f k x] at h
    exact h
  nat_comp γ β := by
    have h := ((T.assoc z' z a b).toFun.whiskerR (gpsFixFK T z' z a b f k)).nat_comp γ β
    rw [gpsAssocL_mapCompHom T z' z a b f k γ β, gpsAssocR_mapCompHom T z' z a b f k γ β] at h
    exact h

/-- Representable diagram 1-cell `y₁ T f : Diag1Cell (gpsDiagData T) a b` for `f : T.Hom₁ a b`. -/
def y₁ (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag1Cell (gpsDiagData T) a b where
  app z := strictifyMap (gpsCompL T z a b f)
  nat {z' z} k :=
    (strictifyMapCompFrom (gpsCompL T z' a b f) (gpsCompR T z' z a k)).vcomp
      ((strictifyPsNat (gpsAssocPsNat T z' z a b f k)).vcomp
        (strictifyMapCompTo (gpsCompR T z' z b k) (gpsCompL T z a b f)))

/-- Free 1-cell path in `T` (used as 1-cells of `st T`). -/
inductive Path₁ (T : GPSTricategory) : T.Obj → T.Obj → Type where
  | nil {a : T.Obj} : Path₁ T a a
  | cons {a b c : T.Obj} (f : T.Hom₁ b c) (p : Path₁ T a b) : Path₁ T a c

namespace Path₁

def append {T : GPSTricategory} {a b c : T.Obj} :
    Path₁ T b c → Path₁ T a b → Path₁ T a c
  | .nil, p => p
  | .cons f q, p => .cons f (q.append p)

theorem nil_append {T : GPSTricategory} {a b : T.Obj} (p : Path₁ T a b) :
    append .nil p = p := rfl

theorem append_nil {T : GPSTricategory} {a b : T.Obj} :
    ∀ (p : Path₁ T a b), append p .nil = p
  | .nil => rfl
  | .cons f p => congrArg (Path₁.cons f) (append_nil p)

theorem append_assoc {T : GPSTricategory} {a b c d : T.Obj} :
    ∀ (r : Path₁ T c d) (q : Path₁ T b c) (p : Path₁ T a b),
      append (append r q) p = append r (append q p)
  | .nil, _, _ => rfl
  | .cons f r, q, p => congrArg (Path₁.cons f) (append_assoc r q p)

end Path₁

/-- Evaluation of a 1-cell path `p : Path₁ T a b` into a diagram 1-cell of `gpsDiagData T`. -/
def eval1G (T : GPSTricategory) {a b : T.Obj} : Path₁ T a b → Diag1Cell (gpsDiagData T) a b
  | .nil => Diag1Cell.id (gpsDiagData T) a
  | .cons f p => Diag1Cell.comp (y₁ T f) (eval1G T p)

theorem eval1G_nil (T : GPSTricategory) (a : T.Obj) :
    eval1G T (.nil : Path₁ T a a) = (diagramGray (gpsDiagData T)).id₁ a := rfl

theorem eval1G_append (T : GPSTricategory) {a b c : T.Obj} :
    ∀ (q : Path₁ T b c) (p : Path₁ T a b),
      eval1G T (q.append p) = (diagramGray (gpsDiagData T)).comp₁ (eval1G T q) (eval1G T p)
  | .nil, p => ((diagramGray (gpsDiagData T)).id_comp₁ (eval1G T p)).symm
  | .cons f q, p => by
      change Diag1Cell.comp (y₁ T f) (eval1G T (q.append p)) =
        (diagramGray (gpsDiagData T)).comp₁ (Diag1Cell.comp (y₁ T f) (eval1G T q)) (eval1G T p)
      rw [eval1G_append T q p]
      exact ((diagramGray (gpsDiagData T)).assoc₁ (y₁ T f) (eval1G T q) (eval1G T p)).symm

/-- Pullback data along `eval1G T : Path₁ T a b → Diag1Cell (gpsDiagData T) a b`. -/
def gpsPullbackData (T : GPSTricategory) : GrayPullbackData (diagramGray (gpsDiagData T)) where
  Hom₁ := Path₁ T
  id₁ _ := .nil
  comp₁ := Path₁.append
  id_comp₁ := Path₁.nil_append
  comp₁_id := Path₁.append_nil
  assoc₁ := Path₁.append_assoc
  eval := eval1G T
  eval_id := eval1G_nil T
  eval_comp := eval1G_append T

/-- Unconstrained pullback Gray-category on `Path₁ T` (before imposing the `nat_2cell` and `nat_comp` 2-cell coherence conditions). -/
def gpsRawGray (T : GPSTricategory) : GrayCategory :=
  pullbackGray (diagramGray (gpsDiagData T)) (gpsPullbackData T)

end GPSRawGray

/-! ## 7. Abstract Cube Coherence (`CubeCoh`) for 2-Cell Sub-Gray-Categories -/

section CubeCoherence

/-- General `Strict2Mod.inter` naturality in both arguments (wrapper around `indexedGray_G2_app`). -/
theorem s2Mod_inter_natural {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    {β β' : Strict2PsNat G₁ G₂} {α α' : Strict2PsNat F₁ F₂}
    (Ψ : Strict2Mod β β') (Φ : Strict2Mod α α') :
    let P := PsNat2Cat A C
    P.vcomp (Strict2Mod.inter β' α') (P.hcomp (Ψ.whiskerR F₂) (Φ.whiskerL G₁)) =
    P.vcomp (P.hcomp (Φ.whiskerL G₂) (Ψ.whiskerR F₁)) (Strict2Mod.inter β α) := by
  refine Strict2Mod.ext fun x => ?_
  change C.vcomp (β'.natHom (α'.app x)) (C.hcomp (Ψ.app (F₂.mapObj x)) (G₁.mapHom2 (Φ.app x))) =
    C.vcomp (C.hcomp (G₂.mapHom2 (Φ.app x)) (Ψ.app (F₁.mapObj x))) (β.natHom (α.app x))
  calc
    C.vcomp (β'.natHom (α'.app x)) (C.hcomp (Ψ.app (F₂.mapObj x)) (G₁.mapHom2 (Φ.app x)))
      = C.vcomp (β'.natHom (α'.app x)) (C.vcomp (C.hcomp (Ψ.app (F₂.mapObj x)) (C.id₂ (G₁.mapHom (α'.app x)))) (C.hcomp (C.id₂ (β.app (F₂.mapObj x))) (G₁.mapHom2 (Φ.app x)))) := by
        rw [C.interchange, C.vcomp_id, C.id_vcomp]
    _ = C.vcomp (C.vcomp (β'.natHom (α'.app x)) (C.hcomp (Ψ.app (F₂.mapObj x)) (C.id₂ (G₁.mapHom (α'.app x))))) (C.hcomp (C.id₂ (β.app (F₂.mapObj x))) (G₁.mapHom2 (Φ.app x))) := (C.vcomp_assoc _ _ _).symm
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ (G₂.mapHom (α'.app x))) (Ψ.app (F₁.mapObj x))) (β.natHom (α'.app x))) (C.hcomp (C.id₂ (β.app (F₂.mapObj x))) (G₁.mapHom2 (Φ.app x))) := by
        rw [Ψ.naturality (α'.app x)]
    _ = C.vcomp (C.hcomp (C.id₂ (G₂.mapHom (α'.app x))) (Ψ.app (F₁.mapObj x))) (C.vcomp (β.natHom (α'.app x)) (C.hcomp (C.id₂ (β.app (F₂.mapObj x))) (G₁.mapHom2 (Φ.app x)))) := C.vcomp_assoc _ _ _
    _ = C.vcomp (C.hcomp (C.id₂ (G₂.mapHom (α'.app x))) (Ψ.app (F₁.mapObj x))) (C.vcomp (C.hcomp (G₂.mapHom2 (Φ.app x)) (C.id₂ (β.app (F₁.mapObj x)))) (β.natHom (α.app x))) := by
        rw [← β.nat_naturality (Φ.app x)]
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ (G₂.mapHom (α'.app x))) (Ψ.app (F₁.mapObj x))) (C.hcomp (G₂.mapHom2 (Φ.app x)) (C.id₂ (β.app (F₁.mapObj x))))) (β.natHom (α.app x)) := (C.vcomp_assoc _ _ _).symm
    _ = C.vcomp (C.hcomp (G₂.mapHom2 (Φ.app x)) (Ψ.app (F₁.mapObj x))) (β.natHom (α.app x)) := by
        rw [C.interchange, C.id_vcomp, C.vcomp_id]

theorem s2Mod_inter_id_left {A B C : Strict2Cat}
    (G : Strict2Functor B C) {F₁ F₂ : Strict2Functor A B}
    (α : Strict2PsNat F₁ F₂) :
    let P := PsNat2Cat A C
    Strict2Mod.inter (Strict2PsNat.id G) α =
    P.eqToHom₂
      ((congrArg (fun t => t.vcomp (α.whiskerL G)) (Strict2PsNat.whiskerR_id G F₂)).trans
        ((Strict2PsNat.id_vcomp (α.whiskerL G)).trans
          ((Strict2PsNat.vcomp_id (α.whiskerL G)).symm.trans
            (congrArg (Strict2PsNat.vcomp (α.whiskerL G)) (Strict2PsNat.whiskerR_id G F₁).symm)))) := by
  refine Strict2Mod.ext fun x => ?_
  erw [PsNat2Cat_eqToHom₂_app]
  rfl

theorem s2Mod_inter_id_right {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} (β : Strict2PsNat G₁ G₂) (F : Strict2Functor A B) :
    let P := PsNat2Cat A C
    Strict2Mod.inter β (Strict2PsNat.id F) =
    P.eqToHom₂
      ((congrArg (Strict2PsNat.vcomp (β.whiskerR F)) (Strict2PsNat.whiskerL_id G₁ F)).trans
        ((Strict2PsNat.vcomp_id (β.whiskerR F)).trans
          ((Strict2PsNat.id_vcomp (β.whiskerR F)).symm.trans
            (congrArg (fun t => t.vcomp (β.whiskerR F)) (Strict2PsNat.whiskerL_id G₂ F).symm)))) := by
  refine Strict2Mod.ext fun x => ?_
  erw [PsNat2Cat_eqToHom₂_app]
  exact Diag2Cell.s2_psnat_natHom_id β (F.mapObj x)

private theorem PsNat2Cat_hcomp_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {η₁ η₂ : Strict2PsNat G H} {θ₁ θ₂ : Strict2PsNat F G}
    (Ψ : Strict2Mod η₁ η₂) (Φ : Strict2Mod θ₁ θ₂) (x : A.Obj) :
    ((PsNat2Cat A B).hcomp Ψ Φ).app x = B.hcomp (Ψ.app x) (Φ.app x) := rfl

theorem s2Mod_inter_vcomp_left {A B C : Strict2Cat}
    {G₁ G₂ G₃ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    (β₂ : Strict2PsNat G₂ G₃) (β₁ : Strict2PsNat G₁ G₂) (α : Strict2PsNat F₁ F₂) :
    let P := PsNat2Cat A C
    Strict2Mod.inter (β₂.vcomp β₁) α =
    P.vcomp (P.eqToHom₂ ((Strict2PsNat.vcomp_assoc (α.whiskerL G₃) (β₂.whiskerR F₁) (β₁.whiskerR F₁)).trans
        (congrArg (Strict2PsNat.vcomp (α.whiskerL G₃)) (Strict2PsNat.whiskerR_vcomp β₂ β₁ F₁).symm)))
      (P.vcomp (P.hcomp (Strict2Mod.inter β₂ α) (Strict2Mod.id (β₁.whiskerR F₁)))
        (P.vcomp (P.eqToHom₂ (Strict2PsNat.vcomp_assoc (β₂.whiskerR F₂) (α.whiskerL G₂) (β₁.whiskerR F₁)).symm)
          (P.vcomp (P.hcomp (Strict2Mod.id (β₂.whiskerR F₂)) (Strict2Mod.inter β₁ α))
            (P.eqToHom₂ ((congrArg (fun t => t.vcomp (α.whiskerL G₁)) (Strict2PsNat.whiskerR_vcomp β₂ β₁ F₂)).trans
              (Strict2PsNat.vcomp_assoc (β₂.whiskerR F₂) (β₁.whiskerR F₂) (α.whiskerL G₁))))))) := by
  refine Strict2Mod.ext fun x => ?_
  erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app,
       PsNat2Cat_hcomp_app, PsNat2Cat_hcomp_app,
       PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
  rfl

theorem s2Mod_inter_vcomp_right {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ F₃ : Strict2Functor A B}
    (β : Strict2PsNat G₁ G₂) (α₂ : Strict2PsNat F₂ F₃) (α₁ : Strict2PsNat F₁ F₂) :
    let P := PsNat2Cat A C
    Strict2Mod.inter β (α₂.vcomp α₁) =
    P.vcomp (P.eqToHom₂ ((Strict2PsNat.vcomp_assoc (α₂.whiskerL G₂) (α₁.whiskerL G₂) (β.whiskerR F₁)).symm.trans
        (congrArg (fun t => t.vcomp (β.whiskerR F₁)) (Strict2PsNat.whiskerL_vcomp G₂ α₂ α₁).symm)))
      (P.vcomp (P.hcomp (Strict2Mod.id (α₂.whiskerL G₂)) (Strict2Mod.inter β α₁))
        (P.vcomp (P.eqToHom₂ (Strict2PsNat.vcomp_assoc (α₂.whiskerL G₂) (β.whiskerR F₂) (α₁.whiskerL G₁)))
          (P.vcomp (P.hcomp (Strict2Mod.inter β α₂) (Strict2Mod.id (α₁.whiskerL G₁)))
            (P.eqToHom₂ ((congrArg (Strict2PsNat.vcomp (β.whiskerR F₃)) (Strict2PsNat.whiskerL_vcomp G₁ α₂ α₁)).trans
              (Strict2PsNat.vcomp_assoc (β.whiskerR F₃) (α₂.whiskerL G₁) (α₁.whiskerL G₁)).symm))))) := by
  refine Strict2Mod.ext fun x => ?_
  erw [PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app, PsNat2Cat_vcomp_app,
       PsNat2Cat_hcomp_app, PsNat2Cat_hcomp_app,
       PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
  exact Diag2Cell.s2_psnat_natHom_comp β (α₂.app x) (α₁.app x)

/-- Abstract specification of a pair of transition families `(D₁, nat₁, m₁)` and `(D₂, nat₂, m₂)`
on `Δ : DiagData` from `z` to `z''`, linked by `σ : ∀ c, Strict2PsNat (D₁ c) (D₂ c)`. -/
structure CubeSpec (Δ : DiagData) (z z'' : Δ.I) where
  D₁ : ∀ c : Δ.Obj, Strict2Functor (Δ.K c z) (Δ.K c z'')
  D₂ : ∀ c : Δ.Obj, Strict2Functor (Δ.K c z) (Δ.K c z'')
  σ : ∀ c : Δ.Obj, Strict2PsNat (D₁ c) (D₂ c)
  nat₁ : ∀ {a b : Δ.Obj} (F : Diag1Cell Δ a b),
    Strict2PsNat ((D₁ b).comp (F.app z)) ((F.app z'').comp (D₁ a))
  nat₂ : ∀ {a b : Δ.Obj} (F : Diag1Cell Δ a b),
    Strict2PsNat ((D₂ b).comp (F.app z)) ((F.app z'').comp (D₂ a))
  m₁ : ∀ {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂),
    Strict2Mod ((nat₁ F₂).vcomp ((θ.app z).whiskerL (D₁ b)))
               (((θ.app z'').whiskerR (D₁ a)).vcomp (nat₁ F₁))
  m₂ : ∀ {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂),
    Strict2Mod ((nat₂ F₂).vcomp ((θ.app z).whiskerL (D₂ b)))
               (((θ.app z'').whiskerR (D₂ a)).vcomp (nat₂ F₁))

/-- Type of the prism modification `φ F` linking `nat₂ F • (σ b ▷ F_z)` and `(σ a ◁ F_{z''}) • nat₁ F`. -/
abbrev CubePhi {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} (F : Diag1Cell Δ a b) : Type :=
  Strict2Mod
    ((S.nat₂ F).vcomp ((S.σ b).whiskerR (F.app z)))
    (((S.σ a).whiskerL (F.app z'')).vcomp (S.nat₁ F))

/-- The 6-face cube coherence equation in `PsNat2Cat (Δ.K a z) (Δ.K b z'')` for a diagram 2-cell `θ`. -/
def CubeCoh {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    (φ₁ : CubePhi S F₁) (φ₂ : CubePhi S F₂) (θ : Diag2Cell F₁ F₂) : Prop :=
  let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
  P.vcomp (P.hcomp (P.id₂ ((S.σ a).whiskerL (F₂.app z''))) (S.m₁ θ))
    (P.vcomp (P.eqToHom₂ (P.assoc₁ ((S.σ a).whiskerL (F₂.app z'')) (S.nat₁ F₂) ((θ.app z).whiskerL (S.D₁ b))))
      (P.vcomp (P.hcomp φ₂ (P.id₂ ((θ.app z).whiskerL (S.D₁ b))))
        (P.eqToHom₂ (P.assoc₁ (S.nat₂ F₂) ((S.σ b).whiskerR (F₂.app z)) ((θ.app z).whiskerL (S.D₁ b))).symm))) =
  P.vcomp (P.eqToHom₂ (P.assoc₁ ((S.σ a).whiskerL (F₂.app z'')) ((θ.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₁)))
    (P.vcomp (P.hcomp (Strict2Mod.inter (θ.app z'') (S.σ a)) (P.id₂ (S.nat₁ F₁)))
      (P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₂ a)) ((S.σ a).whiskerL (F₁.app z'')) (S.nat₁ F₁)).symm)
        (P.vcomp (P.hcomp (P.id₂ ((θ.app z'').whiskerR (S.D₂ a))) φ₁)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₂ a)) (S.nat₂ F₁) ((S.σ b).whiskerR (F₁.app z))))
            (P.vcomp (P.hcomp (S.m₂ θ) (P.id₂ ((S.σ b).whiskerR (F₁.app z))))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ (S.nat₂ F₂) ((θ.app z).whiskerL (S.D₂ b)) ((S.σ b).whiskerR (F₁.app z))).symm)
                (P.hcomp (P.id₂ (S.nat₂ F₂)) (Strict2Mod.inter (S.σ b) (θ.app z)))))))))

/-- Transport of `CubeCoh` along equalities of diagram 1-cells (used for `pullbackGray` whiskering). -/
theorem CubeCoh_transport {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} {F₁ F₁' F₂ F₂' : Diag1Cell Δ a b}
    (h₁ : F₁' = F₁) (h₂ : F₂' = F₂)
    (φ₁ : CubePhi S F₁) (φ₂ : CubePhi S F₂)
    (φ₁' : CubePhi S F₁') (φ₂' : CubePhi S F₂')
    (hφ₁ : h₁ ▸ φ₁' = φ₁) (hφ₂ : h₂ ▸ φ₂' = φ₂)
    (θ : Diag2Cell F₁ F₂)
    (hθ : CubeCoh S φ₁ φ₂ θ) :
    CubeCoh S φ₁' φ₂' (s2TransportHom ((diagramGray Δ).hom a b) h₁ h₂ θ) := by
  cases h₁; cases h₂; cases hφ₁; cases hφ₂
  exact hθ

/-- Closure of `CubeCoh` under `Diag2Cell.id`. -/
theorem CubeCoh_id {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} (F : Diag1Cell Δ a b) (φ : CubePhi S F)
    (hm1 : S.m₁ (Diag2Cell.id F) =
      (PsNat2Cat (Δ.K a z) (Δ.K b z'')).eqToHom₂
        ((congrArg (Strict2PsNat.vcomp (S.nat₁ F)) (Strict2PsNat.whiskerL_id (S.D₁ b) (F.app z))).trans
          ((Strict2PsNat.vcomp_id (S.nat₁ F)).trans
            ((Strict2PsNat.id_vcomp (S.nat₁ F)).symm.trans
              (congrArg (fun t => t.vcomp (S.nat₁ F)) (Strict2PsNat.whiskerR_id (F.app z'') (S.D₁ a)).symm)))))
    (hm2 : S.m₂ (Diag2Cell.id F) =
      (PsNat2Cat (Δ.K a z) (Δ.K b z'')).eqToHom₂
        ((congrArg (Strict2PsNat.vcomp (S.nat₂ F)) (Strict2PsNat.whiskerL_id (S.D₂ b) (F.app z))).trans
          ((Strict2PsNat.vcomp_id (S.nat₂ F)).trans
            ((Strict2PsNat.id_vcomp (S.nat₂ F)).symm.trans
              (congrArg (fun t => t.vcomp (S.nat₂ F)) (Strict2PsNat.whiskerR_id (F.app z'') (S.D₂ a)).symm))))) :
    CubeCoh S φ φ (Diag2Cell.id F) := by
  unfold CubeCoh
  intro P
  rw [hm1, hm2]
  have hcore : ∀ {u w v y : P.Obj} {n2 : P.Hom w y} {n1 : P.Hom u v}
      {sa : P.Hom v y} {sb : P.Hom u w} {tz : P.Hom u u} {tz' : P.Hom v v}
      {d2tz : P.Hom w w} {d2tz' : P.Hom y y}
      (htz : tz = P.id₁ u) (htz' : tz' = P.id₁ v) (hd2tz : d2tz = P.id₁ w) (hd2tz' : d2tz' = P.id₁ y)
      (φ : P.Hom2 (P.comp₁ n2 sb) (P.comp₁ sa n1))
      (pm1 : P.comp₁ n1 tz = P.comp₁ tz' n1) (pm2 : P.comp₁ n2 d2tz = P.comp₁ d2tz' n2)
      (piA : P.comp₁ d2tz' sa = P.comp₁ sa tz') (piB : P.comp₁ sb tz = P.comp₁ d2tz sb),
      P.vcomp (P.hcomp (P.id₂ sa) (P.eqToHom₂ pm1))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa n1 tz))
          (P.vcomp (P.hcomp φ (P.id₂ tz)) (P.eqToHom₂ (P.assoc₁ n2 sb tz).symm))) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ sa tz' n1))
        (P.vcomp (P.hcomp (P.eqToHom₂ piA) (P.id₂ n1))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' sa n1).symm)
            (P.vcomp (P.hcomp (P.id₂ d2tz') φ)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' n2 sb))
                (P.vcomp (P.hcomp (P.eqToHom₂ pm2) (P.id₂ sb))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ n2 d2tz sb).symm)
                    (P.hcomp (P.id₂ n2) (P.eqToHom₂ piB)))))))) := by
    intro u w v y n2 n1 sa sb tz tz' d2tz d2tz' htz htz' hd2tz hd2tz' φ pm1 pm2 piA piB
    subst htz; subst htz'; subst hd2tz; subst hd2tz'
    rw [s2_hcomp_id_eqToHom₂ P, s2_hcomp_eqToHom₂_id P, s2_hcomp_eqToHom₂_id P, s2_hcomp_id_eqToHom₂ P]
    have hconj := s2_id_hcomp_conj P φ
    have hconj' : P.hcomp (P.id₂ (P.id₁ y)) φ =
        P.vcomp (P.eqToHom₂ ((P.id_comp₁ _).trans (P.comp₁_id _).symm).symm)
          (P.vcomp (P.hcomp φ (P.id₂ (P.id₁ u)))
            (P.eqToHom₂ ((P.id_comp₁ _).trans (P.comp₁_id _).symm))) := by
      have hc := congrArg (fun t => P.vcomp (P.eqToHom₂ ((P.id_comp₁ _).trans (P.comp₁_id _).symm).symm) t) hconj
      rw [← P.vcomp_assoc, s2_eqToHom₂_symm_left, P.id_vcomp] at hc
      exact hc
    rw [hconj']
    simp only [P.vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_assoc P]
    repeat rw [s2_eqToHom₂_vcomp_left P]
  have hiA : Strict2Mod.inter ((Diag2Cell.id F).app z'') (S.σ a) = P.eqToHom₂ _ := s2Mod_inter_id_left (F.app z'') (S.σ a)
  have hiB : Strict2Mod.inter (S.σ b) ((Diag2Cell.id F).app z) = P.eqToHom₂ _ := s2Mod_inter_id_right (S.σ b) (F.app z)
  rw [hiA, hiB]
  exact hcore (Strict2PsNat.whiskerL_id (S.D₁ b) (F.app z)) (Strict2PsNat.whiskerR_id (F.app z'') (S.D₁ a))
    (Strict2PsNat.whiskerL_id (S.D₂ b) (F.app z)) (Strict2PsNat.whiskerR_id (F.app z'') (S.D₂ a)) φ _ _ _ _

theorem s2_hcomp_assoc_R (P : Strict2Cat) {a b c d : P.Obj}
    {h₁ h₂ : P.Hom c d} {g₁ g₂ : P.Hom b c} {f₁ f₂ : P.Hom a b}
    (γ : P.Hom2 h₁ h₂) (β : P.Hom2 g₁ g₂) (α : P.Hom2 f₁ f₂) :
    P.hcomp γ (P.hcomp β α) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ h₂ g₂ f₂))
      (P.vcomp (P.hcomp (P.hcomp γ β) α) (P.eqToHom₂ (P.assoc₁ h₁ g₁ f₁).symm)) := by
  have h := P.hcomp_assoc γ β α
  have hc := congrArg (fun t => P.vcomp t (P.eqToHom₂ (P.assoc₁ h₁ g₁ f₁).symm)) h.symm
  rw [P.vcomp_assoc, s2_eqToHom₂_symm_right, P.vcomp_id, P.vcomp_assoc] at hc
  exact hc

theorem s2_hcomp_assoc_L (P : Strict2Cat) {a b c d : P.Obj}
    {h₁ h₂ : P.Hom c d} {g₁ g₂ : P.Hom b c} {f₁ f₂ : P.Hom a b}
    (γ : P.Hom2 h₁ h₂) (β : P.Hom2 g₁ g₂) (α : P.Hom2 f₁ f₂) :
    P.hcomp (P.hcomp γ β) α =
    P.vcomp (P.eqToHom₂ (P.assoc₁ h₂ g₂ f₂).symm)
      (P.vcomp (P.hcomp γ (P.hcomp β α)) (P.eqToHom₂ (P.assoc₁ h₁ g₁ f₁))) := by
  have h := P.hcomp_assoc γ β α
  have hc := congrArg (fun t => P.vcomp (P.eqToHom₂ (P.assoc₁ h₂ g₂ f₂).symm) t) h
  rw [← P.vcomp_assoc, s2_eqToHom₂_symm_left, P.id_vcomp] at hc
  exact hc

theorem s2_hcomp_slide (P : Strict2Cat) {a b c : P.Obj}
    {g₁ g₂ : P.Hom b c} {f₁ f₂ : P.Hom a b}
    (β : P.Hom2 g₁ g₂) (α : P.Hom2 f₁ f₂) :
    P.vcomp (P.hcomp β (P.id₂ f₂)) (P.hcomp (P.id₂ g₁) α) =
    P.vcomp (P.hcomp (P.id₂ g₂) α) (P.hcomp β (P.id₂ f₁)) := by
  calc
    P.vcomp (P.hcomp β (P.id₂ f₂)) (P.hcomp (P.id₂ g₁) α)
      = P.hcomp (P.vcomp β (P.id₂ g₁)) (P.vcomp (P.id₂ f₂) α) := P.interchange β (P.id₂ g₁) (P.id₂ f₂) α
    _ = P.hcomp (P.vcomp (P.id₂ g₂) β) (P.vcomp α (P.id₂ f₁)) := by rw [P.vcomp_id, P.id_vcomp, P.id_vcomp, P.vcomp_id]
    _ = P.vcomp (P.hcomp (P.id₂ g₂) α) (P.hcomp β (P.id₂ f₁)) := (P.interchange (P.id₂ g₂) β α (P.id₂ f₁)).symm

theorem s2_hcomp_eq_right (P : Strict2Cat) {a b c : P.Obj}
    {g₁ g₂ : P.Hom b c} (β : P.Hom2 g₁ g₂) {f₁ f₂ : P.Hom a b} (h : f₁ = f₂) :
    P.hcomp β (P.id₂ f₁) =
    P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ g₂) h.symm))
      (P.vcomp (P.hcomp β (P.id₂ f₂)) (P.eqToHom₂ (congrArg (P.comp₁ g₁) h))) := by
  cases h; simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp, P.vcomp_id]

theorem s2_hcomp_eq_left (P : Strict2Cat) {a b c : P.Obj}
    {g₁ g₂ : P.Hom b c} (h : g₁ = g₂) {f₁ f₂ : P.Hom a b} (α : P.Hom2 f₁ f₂) :
    P.hcomp (P.id₂ g₁) α =
    P.vcomp (P.eqToHom₂ (congrArg (fun t => P.comp₁ t f₂) h.symm))
      (P.vcomp (P.hcomp (P.id₂ g₂) α) (P.eqToHom₂ (congrArg (fun t => P.comp₁ t f₁) h))) := by
  cases h; simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp, P.vcomp_id]

/-- Tail reassociation helper for `cube_vcomp_core`. -/
private theorem cube_vcomp_reassoc (P : Strict2Cat)
    {u1 u2 u3 w1 w2 w3 v1 v2 v3 y1 y2 y3 : P.Obj}
    {n23 : P.Hom w3 y3} {n22 : P.Hom w2 y2} {n21 : P.Hom w1 y1}
    {n11 : P.Hom u1 v1}
    {sa3 : P.Hom v3 y3} {sa2 : P.Hom v2 y2} {sa1 : P.Hom v1 y1}
    {sb3 : P.Hom u3 w3} {sb2 : P.Hom u2 w2} {sb1 : P.Hom u1 w1}
    {t2z : P.Hom u2 u3} {t1z : P.Hom u1 u2}
    {t2z' : P.Hom v2 v3} {t1z' : P.Hom v1 v2}
    {d2_t2z : P.Hom w2 w3} {d2_t1z : P.Hom w1 w2}
    {d2_t2z' : P.Hom y2 y3} {d2_t1z' : P.Hom y1 y2}
    (φ1 : P.Hom2 (P.comp₁ n21 sb1) (P.comp₁ sa1 n11))
    (m2_2 : P.Hom2 (P.comp₁ n23 d2_t2z) (P.comp₁ d2_t2z' n22))
    (m2_1 : P.Hom2 (P.comp₁ n22 d2_t1z) (P.comp₁ d2_t1z' n21))
    (iA2 : P.Hom2 (P.comp₁ d2_t2z' sa2) (P.comp₁ sa3 t2z'))
    (iA1 : P.Hom2 (P.comp₁ d2_t1z' sa1) (P.comp₁ sa2 t1z'))
    (iB2 : P.Hom2 (P.comp₁ sb3 t2z) (P.comp₁ d2_t2z sb2))
    (iB1 : P.Hom2 (P.comp₁ sb2 t1z) (P.comp₁ d2_t1z sb1))
    (h0 : P.comp₁ (P.comp₁ sa3 t2z') (P.comp₁ t1z' n11) = P.comp₁ sa3 (P.comp₁ (P.comp₁ t2z' t1z') n11))
    (h1 : P.comp₁ d2_t2z' (P.comp₁ (P.comp₁ sa2 t1z') n11) = P.comp₁ (P.comp₁ d2_t2z' sa2) (P.comp₁ t1z' n11))
    (h2 : P.comp₁ d2_t2z' (P.comp₁ d2_t1z' (P.comp₁ sa1 n11)) = P.comp₁ d2_t2z' (P.comp₁ (P.comp₁ d2_t1z' sa1) n11))
    (h3 : P.comp₁ d2_t2z' (P.comp₁ (P.comp₁ d2_t1z' n21) sb1) = P.comp₁ d2_t2z' (P.comp₁ d2_t1z' (P.comp₁ n21 sb1)))
    (h4 : P.comp₁ (P.comp₁ d2_t2z' n22) (P.comp₁ d2_t1z sb1) = P.comp₁ d2_t2z' (P.comp₁ (P.comp₁ n22 d2_t1z) sb1))
    (h5 : P.comp₁ (P.comp₁ n23 (P.comp₁ d2_t2z sb2)) t1z = P.comp₁ (P.comp₁ n23 d2_t2z) (P.comp₁ sb2 t1z))
    (h6 : P.comp₁ n23 (P.comp₁ sb3 (P.comp₁ t2z t1z)) = P.comp₁ (P.comp₁ n23 (P.comp₁ sb3 t2z)) t1z)
    (r0 : P.comp₁ (P.comp₁ (P.comp₁ sa3 t2z') t1z') n11 = P.comp₁ sa3 (P.comp₁ (P.comp₁ t2z' t1z') n11))
    (r1 : P.comp₁ (P.comp₁ d2_t2z' (P.comp₁ sa2 t1z')) n11 = P.comp₁ (P.comp₁ (P.comp₁ d2_t2z' sa2) t1z') n11)
    (r2 : P.comp₁ (P.comp₁ d2_t2z' d2_t1z') (P.comp₁ sa1 n11) = P.comp₁ (P.comp₁ d2_t2z' (P.comp₁ d2_t1z' sa1)) n11)
    (r3 : P.comp₁ (P.comp₁ d2_t2z' (P.comp₁ d2_t1z' n21)) sb1 = P.comp₁ (P.comp₁ d2_t2z' d2_t1z') (P.comp₁ n21 sb1))
    (r4 : P.comp₁ (P.comp₁ (P.comp₁ d2_t2z' n22) d2_t1z) sb1 = P.comp₁ (P.comp₁ d2_t2z' (P.comp₁ n22 d2_t1z)) sb1)
    (r5 : P.comp₁ n23 (P.comp₁ d2_t2z (P.comp₁ d2_t1z sb1)) = P.comp₁ (P.comp₁ (P.comp₁ n23 d2_t2z) d2_t1z) sb1)
    (r6 : P.comp₁ n23 (P.comp₁ (P.comp₁ d2_t2z sb2) t1z) = P.comp₁ n23 (P.comp₁ d2_t2z (P.comp₁ sb2 t1z)))
    (r7 : P.comp₁ n23 (P.comp₁ sb3 (P.comp₁ t2z t1z)) = P.comp₁ n23 (P.comp₁ (P.comp₁ sb3 t2z) t1z)) :
    P.vcomp (P.eqToHom₂ h0)
      (P.vcomp (P.hcomp iA2 (P.id₂ (P.comp₁ t1z' n11)))
        (P.vcomp (P.eqToHom₂ h1)
          (P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp iA1 (P.id₂ n11)))
            (P.vcomp (P.eqToHom₂ h2)
              (P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ d2_t1z') φ1))
                (P.vcomp (P.eqToHom₂ h3)
                  (P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp m2_1 (P.id₂ sb1)))
                    (P.vcomp (P.eqToHom₂ h4)
                      (P.vcomp (P.hcomp m2_2 (P.id₂ (P.comp₁ d2_t1z sb1)))
                        (P.vcomp (P.hcomp (P.id₂ (P.comp₁ n23 d2_t2z)) iB1)
                          (P.vcomp (P.eqToHom₂ h5)
                            (P.vcomp (P.hcomp (P.hcomp (P.id₂ n23) iB2) (P.id₂ t1z)) (P.eqToHom₂ h6))))))))))))) =
    P.vcomp (P.eqToHom₂ r0)
      (P.vcomp (P.hcomp (P.hcomp iA2 (P.id₂ t1z')) (P.id₂ n11))
        (P.vcomp (P.eqToHom₂ r1)
          (P.vcomp (P.hcomp (P.hcomp (P.id₂ d2_t2z') iA1) (P.id₂ n11))
            (P.vcomp (P.eqToHom₂ r2)
              (P.vcomp (P.hcomp (P.id₂ (P.comp₁ d2_t2z' d2_t1z')) φ1)
                (P.vcomp (P.eqToHom₂ r3)
                  (P.vcomp (P.hcomp (P.hcomp (P.id₂ d2_t2z') m2_1) (P.id₂ sb1))
                    (P.vcomp (P.eqToHom₂ r4)
                      (P.vcomp (P.hcomp (P.hcomp m2_2 (P.id₂ d2_t1z)) (P.id₂ sb1))
                        (P.vcomp (P.eqToHom₂ r5)
                          (P.vcomp (P.hcomp (P.id₂ n23) (P.hcomp (P.id₂ d2_t2z) iB1))
                            (P.vcomp (P.eqToHom₂ r6)
                              (P.vcomp (P.hcomp (P.id₂ n23) (P.hcomp iB2 (P.id₂ t1z))) (P.eqToHom₂ r7)))))))))))))) := by
  rw [← P.hcomp_id t1z' n11, s2_hcomp_assoc_R P iA2 (P.id₂ t1z') (P.id₂ n11)]
  rw [s2_hcomp_assoc_R P (P.id₂ d2_t2z') iA1 (P.id₂ n11)]
  rw [s2_hcomp_assoc_R P (P.id₂ d2_t2z') (P.id₂ d2_t1z') φ1, P.hcomp_id d2_t2z' d2_t1z']
  rw [s2_hcomp_assoc_R P (P.id₂ d2_t2z') m2_1 (P.id₂ sb1)]
  rw [← P.hcomp_id d2_t1z sb1, s2_hcomp_assoc_R P m2_2 (P.id₂ d2_t1z) (P.id₂ sb1)]
  rw [← P.hcomp_id n23 d2_t2z, s2_hcomp_assoc_L P (P.id₂ n23) (P.id₂ d2_t2z) iB1]
  rw [s2_hcomp_assoc_L P (P.id₂ n23) iB2 (P.id₂ t1z)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_left]

/-- Abstract vertical-pasting lemma for `CubeCoh` in any `Strict2Cat P`. -/
private theorem cube_vcomp_core (P : Strict2Cat)
    {u1 u2 u3 w1 w2 w3 v1 v2 v3 y1 y2 y3 : P.Obj}
    {n23 : P.Hom w3 y3} {n22 : P.Hom w2 y2} {n21 : P.Hom w1 y1}
    {n13 : P.Hom u3 v3} {n12 : P.Hom u2 v2} {n11 : P.Hom u1 v1}
    {sa3 : P.Hom v3 y3} {sa2 : P.Hom v2 y2} {sa1 : P.Hom v1 y1}
    {sb3 : P.Hom u3 w3} {sb2 : P.Hom u2 w2} {sb1 : P.Hom u1 w1}
    {t2z : P.Hom u2 u3} {t1z : P.Hom u1 u2}
    {t2z' : P.Hom v2 v3} {t1z' : P.Hom v1 v2}
    {d2_t2z : P.Hom w2 w3} {d2_t1z : P.Hom w1 w2}
    {d2_t2z' : P.Hom y2 y3} {d2_t1z' : P.Hom y1 y2}
    (φ1 : P.Hom2 (P.comp₁ n21 sb1) (P.comp₁ sa1 n11))
    (φ2 : P.Hom2 (P.comp₁ n22 sb2) (P.comp₁ sa2 n12))
    (φ3 : P.Hom2 (P.comp₁ n23 sb3) (P.comp₁ sa3 n13))
    (m1_2 : P.Hom2 (P.comp₁ n13 t2z) (P.comp₁ t2z' n12))
    (m1_1 : P.Hom2 (P.comp₁ n12 t1z) (P.comp₁ t1z' n11))
    (m2_2 : P.Hom2 (P.comp₁ n23 d2_t2z) (P.comp₁ d2_t2z' n22))
    (m2_1 : P.Hom2 (P.comp₁ n22 d2_t1z) (P.comp₁ d2_t1z' n21))
    (iA2 : P.Hom2 (P.comp₁ d2_t2z' sa2) (P.comp₁ sa3 t2z'))
    (iA1 : P.Hom2 (P.comp₁ d2_t1z' sa1) (P.comp₁ sa2 t1z'))
    (iB2 : P.Hom2 (P.comp₁ sb3 t2z) (P.comp₁ d2_t2z sb2))
    (iB1 : P.Hom2 (P.comp₁ sb2 t1z) (P.comp₁ d2_t1z sb1))
    (h2 : P.vcomp (P.hcomp (P.id₂ sa3) m1_2)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 n13 t2z))
              (P.vcomp (P.hcomp φ3 (P.id₂ t2z))
                (P.eqToHom₂ (P.assoc₁ n23 sb3 t2z).symm))) =
          P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 t2z' n12))
            (P.vcomp (P.hcomp iA2 (P.id₂ n12))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' sa2 n12).symm)
                (P.vcomp (P.hcomp (P.id₂ d2_t2z') φ2)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 sb2))
                    (P.vcomp (P.hcomp m2_2 (P.id₂ sb2))
                      (P.vcomp (P.eqToHom₂ (P.assoc₁ n23 d2_t2z sb2).symm)
                        (P.hcomp (P.id₂ n23) iB2))))))))
    (h1 : P.vcomp (P.hcomp (P.id₂ sa2) m1_1)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 t1z))
              (P.vcomp (P.hcomp φ2 (P.id₂ t1z))
                (P.eqToHom₂ (P.assoc₁ n22 sb2 t1z).symm))) =
          P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 t1z' n11))
            (P.vcomp (P.hcomp iA1 (P.id₂ n11))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t1z' sa1 n11).symm)
                (P.vcomp (P.hcomp (P.id₂ d2_t1z') φ1)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t1z' n21 sb1))
                    (P.vcomp (P.hcomp m2_1 (P.id₂ sb1))
                      (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2_t1z sb1).symm)
                        (P.hcomp (P.id₂ n22) iB1)))))))) :
    let m1 := P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' t1z' n11).symm)
                (P.vcomp (P.hcomp (P.id₂ t2z') m1_1)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' n12 t1z))
                    (P.vcomp (P.hcomp m1_2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ n13 t2z t1z).symm))))
    let m2 := P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' d2_t1z' n21).symm)
                (P.vcomp (P.hcomp (P.id₂ d2_t2z') m2_1)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 d2_t1z))
                    (P.vcomp (P.hcomp m2_2 (P.id₂ d2_t1z)) (P.eqToHom₂ (P.assoc₁ n23 d2_t2z d2_t1z).symm))))
    let iA := P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 t2z' t1z'))
                (P.vcomp (P.hcomp iA2 (P.id₂ t1z'))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' sa2 t1z').symm)
                    (P.vcomp (P.hcomp (P.id₂ d2_t2z') iA1) (P.eqToHom₂ (P.assoc₁ d2_t2z' d2_t1z' sa1)))))
    let iB := P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z d2_t1z sb1).symm)
                (P.vcomp (P.hcomp (P.id₂ d2_t2z) iB1)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z sb2 t1z))
                    (P.vcomp (P.hcomp iB2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ sb3 t2z t1z).symm))))
    P.vcomp (P.hcomp (P.id₂ sa3) m1)
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 n13 (P.comp₁ t2z t1z)))
        (P.vcomp (P.hcomp φ3 (P.id₂ (P.comp₁ t2z t1z)))
          (P.eqToHom₂ (P.assoc₁ n23 sb3 (P.comp₁ t2z t1z)).symm))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 (P.comp₁ t2z' t1z') n11))
      (P.vcomp (P.hcomp iA (P.id₂ n11))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ d2_t2z' d2_t1z') sa1 n11).symm)
          (P.vcomp (P.hcomp (P.id₂ (P.comp₁ d2_t2z' d2_t1z')) φ1)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ d2_t2z' d2_t1z') n21 sb1))
              (P.vcomp (P.hcomp m2 (P.id₂ sb1))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ n23 (P.comp₁ d2_t2z d2_t1z) sb1).symm)
                  (P.hcomp (P.id₂ n23) iB))))))) := by
  dsimp only
  simp only [s2_hcomp_id_vcomp, s2_hcomp_vcomp_id, s2_hcomp_id_eqToHom₂, s2_hcomp_eqToHom₂_id, P.vcomp_assoc]
  have h2R := congrArg (fun z => P.hcomp z (P.id₂ t1z)) h2
  simp only [s2_hcomp_vcomp_id, s2_hcomp_eqToHom₂_id] at h2R
  have h1L := congrArg (fun z => P.hcomp (P.id₂ d2_t2z') z) h1
  simp only [s2_hcomp_id_vcomp, s2_hcomp_id_eqToHom₂] at h1L
  have hslideA :
      P.vcomp (P.hcomp (P.id₂ (P.comp₁ sa3 t2z')) m1_1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ sa3 t2z') n12 t1z))
          (P.hcomp (P.hcomp iA2 (P.id₂ n12)) (P.id₂ t1z))) =
      P.vcomp (P.hcomp iA2 (P.id₂ (P.comp₁ t1z' n11)))
        (P.vcomp (P.hcomp (P.id₂ (P.comp₁ d2_t2z' sa2)) m1_1)
          (P.eqToHom₂ (P.assoc₁ (P.comp₁ d2_t2z' sa2) n12 t1z))) := by
    rw [s2_hcomp_assoc_L P iA2 (P.id₂ n12) (P.id₂ t1z), P.hcomp_id n12 t1z]
    rw [← P.vcomp_assoc (P.eqToHom₂ _), s2_eqToHom₂_symm_right, P.id_vcomp]
    rw [← P.vcomp_assoc (P.hcomp (P.id₂ (P.comp₁ sa3 t2z')) m1_1), ← s2_hcomp_slide P iA2 m1_1]
    simp only [P.vcomp_assoc]
  have hslideB :
      P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ n22) iB1))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ sb2 t1z)))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ d2_t2z' n22) sb2 t1z))
            (P.hcomp (P.hcomp m2_2 (P.id₂ sb2)) (P.id₂ t1z)))) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ d2_t1z sb1)))
        (P.vcomp (P.hcomp m2_2 (P.id₂ (P.comp₁ d2_t1z sb1)))
          (P.vcomp (P.hcomp (P.id₂ (P.comp₁ n23 d2_t2z)) iB1)
            (P.eqToHom₂ (P.assoc₁ (P.comp₁ n23 d2_t2z) sb2 t1z)))) := by
    rw [s2_hcomp_assoc_R P (P.id₂ d2_t2z') (P.id₂ n22) iB1, P.hcomp_id d2_t2z' n22]
    rw [s2_hcomp_assoc_L P m2_2 (P.id₂ sb2) (P.id₂ t1z), P.hcomp_id sb2 t1z]
    simp only [P.vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_assoc]
    have hrefl : ∀ {a b : P.Obj} {f : P.Hom a b} (h : f = f), P.eqToHom₂ h = P.id₂ f := fun _ => rfl
    rw [hrefl, P.id_vcomp]
    rw [← P.vcomp_assoc (P.hcomp (P.id₂ (P.comp₁ d2_t2z' n22)) iB1), ← s2_hcomp_slide P m2_2 iB1]
    simp only [P.vcomp_assoc]
  rw [show P.hcomp φ3 (P.id₂ (P.comp₁ t2z t1z)) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ sa3 n13) t2z t1z))
        (P.vcomp (P.hcomp (P.hcomp φ3 (P.id₂ t2z)) (P.id₂ t1z))
          (P.eqToHom₂ (P.assoc₁ (P.comp₁ n23 sb3) t2z t1z).symm)) by
    rw [← P.hcomp_id t2z t1z]; exact s2_hcomp_assoc_R P φ3 (P.id₂ t2z) (P.id₂ t1z)]
  rw [s2_hcomp_assoc_R P (P.id₂ sa3) m1_2 (P.id₂ t1z)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_left]
  have h2R_tail := congrArg (fun z => P.vcomp z (P.eqToHom₂ (congrArg (fun x => P.comp₁ x t1z) (P.assoc₁ n23 sb3 t2z)))) h2R
  simp only [P.vcomp_assoc] at h2R_tail
  rw [s2_eqToHom₂_symm_right, P.vcomp_id] at h2R_tail
  have h1L_tail := congrArg (fun z => P.vcomp z (P.eqToHom₂ (congrArg (P.comp₁ d2_t2z') (P.assoc₁ n22 sb2 t1z)))) h1L
  simp only [P.vcomp_assoc] at h1L_tail
  rw [s2_eqToHom₂_symm_right, P.vcomp_id] at h1L_tail
  have hre2R : ∀ {f0 : P.Hom u1 y3}
      (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ (P.comp₁ n23 sb3) t2z) t1z))
      (h : P.comp₁ (P.comp₁ (P.comp₁ sa3 n13) t2z) t1z = P.comp₁ (P.comp₁ sa3 (P.comp₁ n13 t2z)) t1z),
      P.vcomp (P.hcomp (P.hcomp (P.id₂ sa3) m1_2) (P.id₂ t1z))
        (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp (P.hcomp φ3 (P.id₂ t2z)) (P.id₂ t1z)) tail)) =
      P.vcomp (P.vcomp (P.hcomp (P.hcomp (P.id₂ sa3) m1_2) (P.id₂ t1z))
        (P.vcomp (P.eqToHom₂ (congrArg (fun x => P.comp₁ x t1z) (P.assoc₁ sa3 n13 t2z)))
          (P.hcomp (P.hcomp φ3 (P.id₂ t2z)) (P.id₂ t1z)))) tail := by
    intro _ tail _; simp only [P.vcomp_assoc]
  rw [hre2R]
  rw [h2R_tail]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc]
  rw [s2_hcomp_assoc_R P (P.id₂ sa3) (P.id₂ t2z') m1_1, P.hcomp_id sa3 t2z']
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc]
  rw [show P.vcomp (P.hcomp (P.id₂ (P.comp₁ sa3 t2z')) m1_1)
        (P.vcomp (P.eqToHom₂ _) (P.vcomp (P.hcomp (P.hcomp iA2 (P.id₂ n12)) (P.id₂ t1z)) _)) =
      P.vcomp (P.vcomp (P.hcomp (P.id₂ (P.comp₁ sa3 t2z')) m1_1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ sa3 t2z') n12 t1z))
          (P.hcomp (P.hcomp iA2 (P.id₂ n12)) (P.id₂ t1z)))) _ by
    simp only [P.vcomp_assoc]; rfl]
  rw [hslideA]
  rw [← P.hcomp_id d2_t2z' sa2, s2_hcomp_assoc_L P (P.id₂ d2_t2z') (P.id₂ sa2) m1_1]
  rw [s2_hcomp_assoc_L P (P.id₂ d2_t2z') φ2 (P.id₂ t1z)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc]
  rw [show P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ sa2) m1_1))
        (P.vcomp (P.eqToHom₂ _) (P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp φ2 (P.id₂ t1z))) _)) =
      P.vcomp (P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ sa2) m1_1))
        (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ d2_t2z') (P.assoc₁ sa2 n12 t1z)))
          (P.hcomp (P.id₂ d2_t2z') (P.hcomp φ2 (P.id₂ t1z))))) _ by
    simp only [P.vcomp_assoc]; rfl]
  rw [h1L_tail]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc]
  have hreB : ∀ {f0 : P.Hom u1 y3} (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ (P.comp₁ n23 d2_t2z) sb2) t1z))
      (h : P.comp₁ (P.comp₁ (P.comp₁ d2_t2z' n22) sb2) t1z = P.comp₁ d2_t2z' (P.comp₁ n22 (P.comp₁ sb2 t1z))),
      P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ n22) iB1))
        (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp (P.hcomp m2_2 (P.id₂ sb2)) (P.id₂ t1z)) tail)) =
      P.vcomp (P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ n22) iB1))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ sb2 t1z)))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ d2_t2z' n22) sb2 t1z))
            (P.hcomp (P.hcomp m2_2 (P.id₂ sb2)) (P.id₂ t1z))))) tail := by
    intro _ tail h; simp only [P.vcomp_assoc]; rw [s2_eqToHom₂_vcomp_assoc P]
  rw [hreB, hslideB]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_left]
  exact cube_vcomp_reassoc P φ1 m2_2 m2_1 iA2 iA1 iB2 iB1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Closure of `CubeCoh` under vertical composition `Diag2Cell.vcomp`. -/
theorem CubeCoh_vcomp {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} {F₁ F₂ F₃ : Diag1Cell Δ a b}
    (φ₁ : CubePhi S F₁) (φ₂ : CubePhi S F₂) (φ₃ : CubePhi S F₃)
    (θ₂ : Diag2Cell F₂ F₃) (θ₁ : Diag2Cell F₁ F₂)
    (h₂ : CubeCoh S φ₂ φ₃ θ₂) (h₁ : CubeCoh S φ₁ φ₂ θ₁)
    (hm1 : S.m₁ (θ₂.vcomp θ₁) =
      let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
      P.vcomp (P.eqToHom₂ ((Strict2PsNat.vcomp_assoc ((θ₂.app z'').whiskerR (S.D₁ a)) ((θ₁.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₁)).symm.trans
          (congrArg (fun t => t.vcomp (S.nat₁ F₁)) (Strict2PsNat.whiskerR_vcomp (θ₂.app z'') (θ₁.app z'') (S.D₁ a)).symm)))
        (P.vcomp (P.hcomp (Strict2Mod.id ((θ₂.app z'').whiskerR (S.D₁ a))) (S.m₁ θ₁))
          (P.vcomp (P.eqToHom₂ (Strict2PsNat.vcomp_assoc ((θ₂.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₂) ((θ₁.app z).whiskerL (S.D₁ b))))
            (P.vcomp (P.hcomp (S.m₁ θ₂) (Strict2Mod.id ((θ₁.app z).whiskerL (S.D₁ b))))
              (P.eqToHom₂ ((congrArg (Strict2PsNat.vcomp (S.nat₁ F₃)) (Strict2PsNat.whiskerL_vcomp (S.D₁ b) (θ₂.app z) (θ₁.app z))).trans
                (Strict2PsNat.vcomp_assoc (S.nat₁ F₃) ((θ₂.app z).whiskerL (S.D₁ b)) ((θ₁.app z).whiskerL (S.D₁ b))).symm))))))
    (hm2 : S.m₂ (θ₂.vcomp θ₁) =
      let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
      P.vcomp (P.eqToHom₂ ((Strict2PsNat.vcomp_assoc ((θ₂.app z'').whiskerR (S.D₂ a)) ((θ₁.app z'').whiskerR (S.D₂ a)) (S.nat₂ F₁)).symm.trans
          (congrArg (fun t => t.vcomp (S.nat₂ F₁)) (Strict2PsNat.whiskerR_vcomp (θ₂.app z'') (θ₁.app z'') (S.D₂ a)).symm)))
        (P.vcomp (P.hcomp (Strict2Mod.id ((θ₂.app z'').whiskerR (S.D₂ a))) (S.m₂ θ₁))
          (P.vcomp (P.eqToHom₂ (Strict2PsNat.vcomp_assoc ((θ₂.app z'').whiskerR (S.D₂ a)) (S.nat₂ F₂) ((θ₁.app z).whiskerL (S.D₂ b))))
            (P.vcomp (P.hcomp (S.m₂ θ₂) (Strict2Mod.id ((θ₁.app z).whiskerL (S.D₂ b))))
              (P.eqToHom₂ ((congrArg (Strict2PsNat.vcomp (S.nat₂ F₃)) (Strict2PsNat.whiskerL_vcomp (S.D₂ b) (θ₂.app z) (θ₁.app z))).trans
                (Strict2PsNat.vcomp_assoc (S.nat₂ F₃) ((θ₂.app z).whiskerL (S.D₂ b)) ((θ₁.app z).whiskerL (S.D₂ b))).symm)))))) :
    CubeCoh S φ₁ φ₃ (θ₂.vcomp θ₁) := by
  unfold CubeCoh at h₁ h₂ ⊢
  intro P
  rw [hm1, hm2]
  have h₁' : P.vcomp (P.hcomp (P.id₂ ((S.σ a).whiskerL (F₂.app z''))) (S.m₁ θ₁))
      (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _))
        (P.vcomp (P.hcomp φ₂ (P.id₂ ((θ₁.app z).whiskerL (S.D₁ b))))
          (P.eqToHom₂ (P.assoc₁ _ _ _).symm))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _))
      (P.vcomp (P.hcomp (Strict2Mod.inter (θ₁.app z'') (S.σ a)) (P.id₂ (S.nat₁ F₁)))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _).symm)
          (P.vcomp (P.hcomp (P.id₂ ((θ₁.app z'').whiskerR (S.D₂ a))) φ₁)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _))
              (P.vcomp (P.hcomp (S.m₂ θ₁) (P.id₂ ((S.σ b).whiskerR (F₁.app z))))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _).symm)
                  (P.hcomp (P.id₂ (S.nat₂ F₂)) (Strict2Mod.inter (S.σ b) (θ₁.app z))))))))) := h₁
  have h₂' : P.vcomp (P.hcomp (P.id₂ ((S.σ a).whiskerL (F₃.app z''))) (S.m₁ θ₂))
      (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _))
        (P.vcomp (P.hcomp φ₃ (P.id₂ ((θ₂.app z).whiskerL (S.D₁ b))))
          (P.eqToHom₂ (P.assoc₁ _ _ _).symm))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _))
      (P.vcomp (P.hcomp (Strict2Mod.inter (θ₂.app z'') (S.σ a)) (P.id₂ (S.nat₁ F₂)))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _).symm)
          (P.vcomp (P.hcomp (P.id₂ ((θ₂.app z'').whiskerR (S.D₂ a))) φ₂)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _))
              (P.vcomp (P.hcomp (S.m₂ θ₂) (P.id₂ ((S.σ b).whiskerR (F₂.app z))))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ _ _ _).symm)
                  (P.hcomp (P.id₂ (S.nat₂ F₃)) (Strict2Mod.inter (S.σ b) (θ₂.app z))))))))) := h₂
  have hcore := cube_vcomp_core P φ₁ φ₂ φ₃ (S.m₁ θ₂) (S.m₁ θ₁) (S.m₂ θ₂) (S.m₂ θ₁)
    (Strict2Mod.inter (θ₂.app z'') (S.σ a)) (Strict2Mod.inter (θ₁.app z'') (S.σ a))
    (Strict2Mod.inter (S.σ b) (θ₂.app z)) (Strict2Mod.inter (S.σ b) (θ₁.app z)) h₂' h₁'
  have hwrap : ∀ {u1 u3 w1 w3 v1 v3 y1 y3 : P.Obj}
      {n23 : P.Hom w3 y3} {n21 : P.Hom w1 y1} {n13 : P.Hom u3 v3} {n11 : P.Hom u1 v1}
      {sa3 : P.Hom v3 y3} {sa1 : P.Hom v1 y1} {sb3 : P.Hom u3 w3} {sb1 : P.Hom u1 w1}
      {tz tz0 : P.Hom u1 u3} {tz' tz0' : P.Hom v1 v3}
      {d2tz d2tz0 : P.Hom w1 w3} {d2tz' d2tz0' : P.Hom y1 y3}
      (htz : tz = tz0) (htz' : tz' = tz0') (hd2tz : d2tz = d2tz0) (hd2tz' : d2tz' = d2tz0')
      (φ1 : P.Hom2 (P.comp₁ n21 sb1) (P.comp₁ sa1 n11))
      (φ3 : P.Hom2 (P.comp₁ n23 sb3) (P.comp₁ sa3 n13))
      (m1 : P.Hom2 (P.comp₁ n13 tz0) (P.comp₁ tz0' n11))
      (m2 : P.Hom2 (P.comp₁ n23 d2tz0) (P.comp₁ d2tz0' n21))
      (iA : P.Hom2 (P.comp₁ d2tz0' sa1) (P.comp₁ sa3 tz0'))
      (iB : P.Hom2 (P.comp₁ sb3 tz0) (P.comp₁ d2tz0 sb1)),
      P.vcomp (P.hcomp (P.id₂ sa3) m1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 n13 tz0))
          (P.vcomp (P.hcomp φ3 (P.id₂ tz0)) (P.eqToHom₂ (P.assoc₁ n23 sb3 tz0).symm))) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 tz0' n11))
        (P.vcomp (P.hcomp iA (P.id₂ n11))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz0' sa1 n11).symm)
            (P.vcomp (P.hcomp (P.id₂ d2tz0') φ1)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz0' n21 sb1))
                (P.vcomp (P.hcomp m2 (P.id₂ sb1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ n23 d2tz0 sb1).symm) (P.hcomp (P.id₂ n23) iB))))))) →
      P.vcomp (P.hcomp (P.id₂ sa3)
          (P.vcomp (P.eqToHom₂ (congrArg (fun u => P.comp₁ u n11) htz'.symm))
            (P.vcomp m1 (P.eqToHom₂ (congrArg (P.comp₁ n13) htz)))))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 n13 tz))
          (P.vcomp (P.hcomp φ3 (P.id₂ tz)) (P.eqToHom₂ (P.assoc₁ n23 sb3 tz).symm))) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 tz' n11))
        (P.vcomp (P.hcomp
            (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ sa3) htz'.symm))
              (P.vcomp iA (P.eqToHom₂ (congrArg (fun u => P.comp₁ u sa1) hd2tz'))))
            (P.id₂ n11))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' sa1 n11).symm)
            (P.vcomp (P.hcomp (P.id₂ d2tz') φ1)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' n21 sb1))
                (P.vcomp (P.hcomp
                    (P.vcomp (P.eqToHom₂ (congrArg (fun u => P.comp₁ u n21) hd2tz'.symm))
                      (P.vcomp m2 (P.eqToHom₂ (congrArg (P.comp₁ n23) hd2tz))))
                    (P.id₂ sb1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ n23 d2tz sb1).symm)
                    (P.hcomp (P.id₂ n23)
                      (P.vcomp (P.eqToHom₂ (congrArg (fun u => P.comp₁ u sb1) hd2tz.symm))
                        (P.vcomp iB (P.eqToHom₂ (congrArg (P.comp₁ sb3) htz))))))))))) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htz htz' hd2tz hd2tz' _ _ _ _ _ _ h
    subst htz; subst htz'; subst hd2tz; subst hd2tz'
    simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp, P.vcomp_id]
    exact h
  have hfin := hwrap (Strict2PsNat.whiskerL_vcomp (S.D₁ b) (θ₂.app z) (θ₁.app z))
    (Strict2PsNat.whiskerR_vcomp (θ₂.app z'') (θ₁.app z'') (S.D₁ a))
    (Strict2PsNat.whiskerL_vcomp (S.D₂ b) (θ₂.app z) (θ₁.app z))
    (Strict2PsNat.whiskerR_vcomp (θ₂.app z'') (θ₁.app z'') (S.D₂ a))
    φ₁ φ₃ _ _ _ _ hcore
  have hiA : Strict2Mod.inter ((θ₂.vcomp θ₁).app z'') (S.σ a) = _ := s2Mod_inter_vcomp_left (θ₂.app z'') (θ₁.app z'') (S.σ a)
  have hiB : Strict2Mod.inter (S.σ b) ((θ₂.vcomp θ₁).app z) = _ := s2Mod_inter_vcomp_right (S.σ b) (θ₂.app z) (θ₁.app z)
  rw [hiA, hiB]
  simp only [P.vcomp_assoc] at hfin
  repeat rw [s2_eqToHom₂_vcomp_assoc P] at hfin
  repeat rw [s2_eqToHom₂_vcomp_left P] at hfin
  exact hfin

/-- Abstract conjugation lemma for `CubeCoh`: twisting `nat₁` by `μ₁` and `nat₂` by `μ₂`
preserves `CubeCoh` whenever `μ₁` and `μ₂` commute with `m₁` and `m₂`. -/
theorem cube_conj_core (P : Strict2Cat)
    {u1 u2 w1 w2 v1 v2 y1 y2 : P.Obj}
    {n11 n11' : P.Hom u1 v1} {n12 n12' : P.Hom u2 v2}
    {n21 n21' : P.Hom w1 y1} {n22 n22' : P.Hom w2 y2}
    {sa1 : P.Hom v1 y1} {sa2 : P.Hom v2 y2}
    {sb1 : P.Hom u1 w1} {sb2 : P.Hom u2 w2}
    {tz : P.Hom u1 u2} {tz' : P.Hom v1 v2}
    {d2tz : P.Hom w1 w2} {d2tz' : P.Hom y1 y2}
    (φ1 : P.Hom2 (P.comp₁ n21 sb1) (P.comp₁ sa1 n11))
    (φ2 : P.Hom2 (P.comp₁ n22 sb2) (P.comp₁ sa2 n12))
    (m1 : P.Hom2 (P.comp₁ n12 tz) (P.comp₁ tz' n11))
    (m2 : P.Hom2 (P.comp₁ n22 d2tz) (P.comp₁ d2tz' n21))
    (m1' : P.Hom2 (P.comp₁ n12' tz) (P.comp₁ tz' n11'))
    (m2' : P.Hom2 (P.comp₁ n22' d2tz) (P.comp₁ d2tz' n21'))
    (μ1_1 : P.Hom2 n11 n11') (μ1_2 : P.Hom2 n12 n12')
    (μ2_1 : P.Hom2 n21' n21) (μ2_2 : P.Hom2 n22' n22)
    (iA : P.Hom2 (P.comp₁ d2tz' sa1) (P.comp₁ sa2 tz'))
    (iB : P.Hom2 (P.comp₁ sb2 tz) (P.comp₁ d2tz sb1))
    (hcube : P.vcomp (P.hcomp (P.id₂ sa2) m1)
               (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz))
                 (P.vcomp (P.hcomp φ2 (P.id₂ tz)) (P.eqToHom₂ (P.assoc₁ n22 sb2 tz).symm))) =
             P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 tz' n11))
               (P.vcomp (P.hcomp iA (P.id₂ n11))
                 (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' sa1 n11).symm)
                   (P.vcomp (P.hcomp (P.id₂ d2tz') φ1)
                     (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' n21 sb1))
                       (P.vcomp (P.hcomp m2 (P.id₂ sb1))
                         (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2tz sb1).symm)
                           (P.hcomp (P.id₂ n22) iB))))))))
    (hμ1 : P.vcomp m1' (P.hcomp μ1_2 (P.id₂ tz)) = P.vcomp (P.hcomp (P.id₂ tz') μ1_1) m1)
    (hμ2 : P.vcomp (P.hcomp (P.id₂ d2tz') μ2_1) m2' = P.vcomp m2 (P.hcomp μ2_2 (P.id₂ d2tz))) :
    let φ1' := P.vcomp (P.hcomp (P.id₂ sa1) μ1_1) (P.vcomp φ1 (P.hcomp μ2_1 (P.id₂ sb1)))
    let φ2' := P.vcomp (P.hcomp (P.id₂ sa2) μ1_2) (P.vcomp φ2 (P.hcomp μ2_2 (P.id₂ sb2)))
    P.vcomp (P.hcomp (P.id₂ sa2) m1')
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12' tz))
        (P.vcomp (P.hcomp φ2' (P.id₂ tz)) (P.eqToHom₂ (P.assoc₁ n22' sb2 tz).symm))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 tz' n11'))
      (P.vcomp (P.hcomp iA (P.id₂ n11'))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' sa1 n11').symm)
          (P.vcomp (P.hcomp (P.id₂ d2tz') φ1')
            (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz' n21' sb1))
              (P.vcomp (P.hcomp m2' (P.id₂ sb1))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ n22' d2tz sb1).symm)
                  (P.hcomp (P.id₂ n22') iB))))))) := by
  dsimp only
  simp only [s2_hcomp_vcomp_id, s2_hcomp_id_vcomp, P.vcomp_assoc]
  rw [s2_hcomp_assoc_L P (P.id₂ sa2) μ1_2 (P.id₂ tz)]
  simp only [P.vcomp_assoc]
  rw [← P.vcomp_assoc (P.eqToHom₂ _) (P.eqToHom₂ _), s2_eqToHom₂_symm_right, P.id_vcomp]
  rw [← P.vcomp_assoc (P.hcomp (P.id₂ sa2) m1'), ← s2_hcomp_id_vcomp P, hμ1, s2_hcomp_id_vcomp P]
  simp only [P.vcomp_assoc]
  rw [s2_hcomp_assoc_L P μ2_2 (P.id₂ sb2) (P.id₂ tz), P.hcomp_id sb2 tz]
  simp only [P.vcomp_assoc]
  rw [s2_eqToHom₂_symm_right, P.vcomp_id]
  have hmid : ∀ {f0 : P.Hom u1 y2} (tail : P.Hom2 f0 (P.comp₁ n22 (P.comp₁ sb2 tz))),
      P.vcomp (P.hcomp (P.id₂ sa2) m1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz))
          (P.vcomp (P.hcomp φ2 (P.id₂ tz))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 sb2 tz).symm) tail))) =
      P.vcomp
        (P.vcomp (P.hcomp (P.id₂ sa2) m1)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz))
            (P.vcomp (P.hcomp φ2 (P.id₂ tz)) (P.eqToHom₂ (P.assoc₁ n22 sb2 tz).symm))))
        tail := by
    intro _ tail; simp only [P.vcomp_assoc]
  rw [hmid, hcube]
  simp only [P.vcomp_assoc]
  rw [s2_hcomp_assoc_R P (P.id₂ sa2) (P.id₂ tz') μ1_1, P.hcomp_id sa2 tz']
  simp only [P.vcomp_assoc]
  rw [← P.vcomp_assoc (P.eqToHom₂ _) (P.eqToHom₂ _), s2_eqToHom₂_symm_left, P.id_vcomp]
  rw [← P.vcomp_assoc (P.hcomp (P.id₂ (P.comp₁ sa2 tz')) μ1_1), ← s2_hcomp_slide P iA μ1_1]
  rw [← P.hcomp_id d2tz' sa1, s2_hcomp_assoc_L P (P.id₂ d2tz') (P.id₂ sa1) μ1_1]
  simp only [P.vcomp_assoc]
  rw [← s2_hcomp_slide P μ2_2 iB]
  rw [← P.hcomp_id d2tz sb1, s2_hcomp_assoc_R P μ2_2 (P.id₂ d2tz) (P.id₂ sb1)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp]
  rw [← P.vcomp_assoc (P.hcomp m2 (P.id₂ sb1)) (P.hcomp (P.hcomp μ2_2 (P.id₂ d2tz)) (P.id₂ sb1)),
      ← s2_hcomp_vcomp_id P, ← hμ2, s2_hcomp_vcomp_id P]
  rw [s2_hcomp_assoc_L P (P.id₂ d2tz') μ2_1 (P.id₂ sb1)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  repeat rw [s2_eqToHom₂_vcomp_left P]
  simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp]

/-- Abstract left-whiskering pasting lemma for `CubeCoh` in any `Strict2Cat P`. -/
theorem cube_whiskerL_core (P : Strict2Cat)
    {u1 u2 u1' u2' w1 w2 w1' w2' v1 v2 y1 y2 : P.Obj}
    {gn1_1 : P.Hom u1 u1'} {gn1_2 : P.Hom u2 u2'}
    {gn2_1 : P.Hom w1 w1'} {gn2_2 : P.Hom w2 w2'}
    {fn1_1 : P.Hom u1' v1} {fn1_2 : P.Hom u2' v2}
    {fn2_1 : P.Hom w1' y1} {fn2_2 : P.Hom w2' y2}
    {sa1 : P.Hom v1 y1} {sa2 : P.Hom v2 y2}
    {sbm1 : P.Hom u1' w1'} {sbm2 : P.Hom u2' w2'}
    {sb1 : P.Hom u1 w1} {sb2 : P.Hom u2 w2}
    {t1z : P.Hom u1 u2} {t1b : P.Hom u1' u2'} {t1z' : P.Hom v1 v2}
    {t2z : P.Hom w1 w2} {t2b : P.Hom w1' w2'} {t2z' : P.Hom y1 y2}
    (φF1 : P.Hom2 (P.comp₁ fn2_1 sbm1) (P.comp₁ sa1 fn1_1))
    (φF2 : P.Hom2 (P.comp₁ fn2_2 sbm2) (P.comp₁ sa2 fn1_2))
    (φG1 : P.Hom2 (P.comp₁ gn2_1 sb1) (P.comp₁ sbm1 gn1_1))
    (φG2 : P.Hom2 (P.comp₁ gn2_2 sb2) (P.comp₁ sbm2 gn1_2))
    (m1F : P.Hom2 (P.comp₁ fn1_2 t1b) (P.comp₁ t1z' fn1_1))
    (m2F : P.Hom2 (P.comp₁ fn2_2 t2b) (P.comp₁ t2z' fn2_1))
    (iG1 : P.Hom2 (P.comp₁ gn1_2 t1z) (P.comp₁ t1b gn1_1))
    (iG2 : P.Hom2 (P.comp₁ gn2_2 t2z) (P.comp₁ t2b gn2_1))
    (iA : P.Hom2 (P.comp₁ t2z' sa1) (P.comp₁ sa2 t1z'))
    (iBm : P.Hom2 (P.comp₁ sbm2 t1b) (P.comp₁ t2b sbm1))
    (iB : P.Hom2 (P.comp₁ sb2 t1z) (P.comp₁ t2z sb1))
    (hF : P.vcomp (P.hcomp (P.id₂ sa2) m1F)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 fn1_2 t1b))
              (P.vcomp (P.hcomp φF2 (P.id₂ t1b)) (P.eqToHom₂ (P.assoc₁ fn2_2 sbm2 t1b).symm))) =
          P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 t1z' fn1_1))
            (P.vcomp (P.hcomp iA (P.id₂ fn1_1))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' sa1 fn1_1).symm)
                (P.vcomp (P.hcomp (P.id₂ t2z') φF1)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' fn2_1 sbm1))
                    (P.vcomp (P.hcomp m2F (P.id₂ sbm1))
                      (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_2 t2b sbm1).symm)
                        (P.hcomp (P.id₂ fn2_2) iBm))))))))
    (hG : P.vcomp (P.hcomp iBm (P.id₂ gn1_1))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 t1b gn1_1).symm)
              (P.vcomp (P.hcomp (P.id₂ sbm2) iG1)
                (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 gn1_2 t1z))
                  (P.vcomp (P.hcomp φG2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ gn2_2 sb2 t1z).symm))))) =
          P.vcomp (P.eqToHom₂ (P.assoc₁ t2b sbm1 gn1_1).symm)
            (P.vcomp (P.hcomp (P.id₂ t2b) φG1)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ t2b gn2_1 sb1))
                (P.vcomp (P.hcomp iG2 (P.id₂ sb1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ gn2_2 t2z sb1).symm)
                    (P.hcomp (P.id₂ gn2_2) iB)))))) :
    let φ1 := P.vcomp (P.eqToHom₂ (P.assoc₁ sa1 fn1_1 gn1_1))
                (P.vcomp (P.hcomp φF1 (P.id₂ gn1_1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_1 sbm1 gn1_1).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn2_1) φG1) (P.eqToHom₂ (P.assoc₁ fn2_1 gn2_1 sb1)))))
    let φ2 := P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 fn1_2 gn1_2))
                (P.vcomp (P.hcomp φF2 (P.id₂ gn1_2))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_2 sbm2 gn1_2).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn2_2) φG2) (P.eqToHom₂ (P.assoc₁ fn2_2 gn2_2 sb2)))))
    let m1 := P.vcomp (P.eqToHom₂ (P.assoc₁ t1z' fn1_1 gn1_1))
                (P.vcomp (P.hcomp m1F (P.id₂ gn1_1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn1_2 t1b gn1_1).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn1_2) iG1) (P.eqToHom₂ (P.assoc₁ fn1_2 gn1_2 t1z)))))
    let m2 := P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' fn2_1 gn2_1))
                (P.vcomp (P.hcomp m2F (P.id₂ gn2_1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_2 t2b gn2_1).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn2_2) iG2) (P.eqToHom₂ (P.assoc₁ fn2_2 gn2_2 t2z)))))
    P.vcomp (P.hcomp (P.id₂ sa2) m1)
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 (P.comp₁ fn1_2 gn1_2) t1z))
        (P.vcomp (P.hcomp φ2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ (P.comp₁ fn2_2 gn2_2) sb2 t1z).symm))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 t1z' (P.comp₁ fn1_1 gn1_1)))
      (P.vcomp (P.hcomp iA (P.id₂ (P.comp₁ fn1_1 gn1_1)))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' sa1 (P.comp₁ fn1_1 gn1_1)).symm)
          (P.vcomp (P.hcomp (P.id₂ t2z') φ1)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' (P.comp₁ fn2_1 gn2_1) sb1))
              (P.vcomp (P.hcomp m2 (P.id₂ sb1))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ fn2_2 gn2_2) t2z sb1).symm)
                  (P.hcomp (P.id₂ (P.comp₁ fn2_2 gn2_2)) iB))))))) := by
  dsimp only
  simp only [s2_hcomp_id_vcomp, s2_hcomp_vcomp_id, s2_hcomp_id_eqToHom₂, s2_hcomp_eqToHom₂_id, P.vcomp_assoc]
  have hFR := congrArg (fun z => P.hcomp z (P.id₂ gn1_1)) hF
  simp only [s2_hcomp_vcomp_id, s2_hcomp_eqToHom₂_id] at hFR
  have hFR_t := congrArg (fun z => P.vcomp z (P.eqToHom₂ (congrArg (fun x => P.comp₁ x gn1_1) (P.assoc₁ fn2_2 sbm2 t1b)))) hFR
  simp only [P.vcomp_assoc] at hFR_t
  rw [s2_eqToHom₂_symm_right, P.vcomp_id] at hFR_t
  have hGL := congrArg (fun z => P.hcomp (P.id₂ fn2_2) z) hG
  simp only [s2_hcomp_id_vcomp, s2_hcomp_id_eqToHom₂] at hGL
  -- Step 1: Slide `id sa2 ⋆ (id fn1_2 ⋆ iG1)` past `(φF2 ⋆ id gn1_2) ⋆ id t1z`
  rw [s2_hcomp_assoc_R P (P.id₂ sa2) (P.id₂ fn1_2) iG1, P.hcomp_id sa2 fn1_2]
  rw [s2_hcomp_assoc_L P φF2 (P.id₂ gn1_2) (P.id₂ t1z), P.hcomp_id gn1_2 t1z]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  have hre1 : ∀ {f0 : P.Hom u1 y2} (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ fn2_2 sbm2) (P.comp₁ gn1_2 t1z)))
      (h : P.comp₁ (P.comp₁ sa2 fn1_2) (P.comp₁ gn1_2 t1z) = P.comp₁ (P.comp₁ sa2 fn1_2) (P.comp₁ gn1_2 t1z)),
      P.vcomp (P.hcomp (P.id₂ (P.comp₁ sa2 fn1_2)) iG1)
        (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp φF2 (P.id₂ (P.comp₁ gn1_2 t1z))) tail)) =
      P.vcomp (P.hcomp φF2 (P.id₂ (P.comp₁ t1b gn1_1)))
        (P.vcomp (P.hcomp (P.id₂ (P.comp₁ fn2_2 sbm2)) iG1) tail) := by
    intro _ tail h; cases h; simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp]; rw [← P.vcomp_assoc, ← s2_hcomp_slide P φF2 iG1, P.vcomp_assoc]
  rw [hre1]
  -- Step 2: Apply `hFR_t` to `m1F` and `φF2`
  rw [s2_hcomp_assoc_R P (P.id₂ sa2) m1F (P.id₂ gn1_1)]
  rw [← P.hcomp_id t1b gn1_1, s2_hcomp_assoc_R P φF2 (P.id₂ t1b) (P.id₂ gn1_1)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  have hre2 : ∀ {f0 : P.Hom u1 y2} (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ (P.comp₁ fn2_2 sbm2) t1b) gn1_1))
      (h : P.comp₁ (P.comp₁ (P.comp₁ sa2 fn1_2) t1b) gn1_1 = P.comp₁ (P.comp₁ sa2 (P.comp₁ fn1_2 t1b)) gn1_1),
      P.vcomp (P.hcomp (P.hcomp (P.id₂ sa2) m1F) (P.id₂ gn1_1))
        (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp (P.hcomp φF2 (P.id₂ t1b)) (P.id₂ gn1_1)) tail)) =
      P.vcomp (P.vcomp (P.hcomp (P.hcomp (P.id₂ sa2) m1F) (P.id₂ gn1_1))
        (P.vcomp (P.eqToHom₂ (congrArg (fun x => P.comp₁ x gn1_1) (P.assoc₁ sa2 fn1_2 t1b)))
          (P.hcomp (P.hcomp φF2 (P.id₂ t1b)) (P.id₂ gn1_1)))) tail := by
    intro _ tail _; simp only [P.vcomp_assoc]
  rw [hre2, hFR_t]
  -- Step 3: Reassociate `iBm`, `iG1`, `φG2` under `id fn2_2` and apply `hGL`
  rw [s2_hcomp_assoc_L P (P.id₂ fn2_2) iBm (P.id₂ gn1_1)]
  rw [← P.hcomp_id fn2_2 sbm2, s2_hcomp_assoc_L P (P.id₂ fn2_2) (P.id₂ sbm2) iG1]
  rw [s2_hcomp_assoc_L P (P.id₂ fn2_2) φG2 (P.id₂ t1z)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  repeat rw [s2_eqToHom₂_vcomp_left P]
  have hre3 :
      P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp iBm (P.id₂ gn1_1)))
        (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ sbm2 t1b gn1_1).symm))
          (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp (P.id₂ sbm2) iG1))
            (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ sbm2 gn1_2 t1z)))
              (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp φG2 (P.id₂ t1z)))
                (P.eqToHom₂ ((P.assoc₁ fn2_2 gn2_2 (P.comp₁ sb2 t1z)).trans (congrArg (P.comp₁ fn2_2) (P.assoc₁ gn2_2 sb2 t1z).symm))))))) =
      P.vcomp
        (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp iBm (P.id₂ gn1_1)))
          (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ sbm2 t1b gn1_1).symm))
            (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp (P.id₂ sbm2) iG1))
              (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ sbm2 gn1_2 t1z)))
                (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp φG2 (P.id₂ t1z)))
                  (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ gn2_2 sb2 t1z).symm)))))))
        (P.eqToHom₂ (P.assoc₁ fn2_2 gn2_2 (P.comp₁ sb2 t1z))) := by
    simp only [P.vcomp_assoc, s2_eqToHom₂_vcomp_left P]
  rw [hre3, hGL]
  -- Step 4: Slide `(m2F ⋆ id sbm1) ⋆ id gn1_1` past `id fn2_2 ⋆ (id t2b ⋆ φG1)`
  rw [s2_hcomp_assoc_L P m2F (P.id₂ sbm1) (P.id₂ gn1_1), P.hcomp_id sbm1 gn1_1]
  rw [s2_hcomp_assoc_R P (P.id₂ fn2_2) (P.id₂ t2b) φG1, P.hcomp_id fn2_2 t2b]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  have hre4 : ∀ {f0 : P.Hom u1 y2} (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ fn2_2 t2b) (P.comp₁ gn2_1 sb1)))
      (h : P.comp₁ (P.comp₁ fn2_2 t2b) (P.comp₁ sbm1 gn1_1) = P.comp₁ (P.comp₁ fn2_2 t2b) (P.comp₁ sbm1 gn1_1)),
      P.vcomp (P.hcomp m2F (P.id₂ (P.comp₁ sbm1 gn1_1)))
        (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp (P.id₂ (P.comp₁ fn2_2 t2b)) φG1) tail)) =
      P.vcomp (P.hcomp (P.id₂ (P.comp₁ t2z' fn2_1)) φG1)
        (P.vcomp (P.hcomp m2F (P.id₂ (P.comp₁ gn2_1 sb1))) tail) := by
    intro _ tail h; cases h; simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp]; rw [← P.vcomp_assoc, s2_hcomp_slide P m2F φG1, P.vcomp_assoc]
  rw [hre4]
  -- Step 5: Normalize hcomp nesting to match RHS
  rw [s2_hcomp_assoc_L P iA (P.id₂ fn1_1) (P.id₂ gn1_1), P.hcomp_id fn1_1 gn1_1]
  rw [s2_hcomp_assoc_L P (P.id₂ t2z') φF1 (P.id₂ gn1_1)]
  rw [← P.hcomp_id t2z' fn2_1, s2_hcomp_assoc_L P (P.id₂ t2z') (P.id₂ fn2_1) φG1]
  rw [← P.hcomp_id gn2_1 sb1, s2_hcomp_assoc_R P m2F (P.id₂ gn2_1) (P.id₂ sb1)]
  rw [s2_hcomp_assoc_R P (P.id₂ fn2_2) iG2 (P.id₂ sb1)]
  rw [s2_hcomp_assoc_R P (P.id₂ fn2_2) (P.id₂ gn2_2) iB, P.hcomp_id fn2_2 gn2_2]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  repeat rw [s2_eqToHom₂_vcomp_left P]
  simp only [Strict2CatCore.eqToHom₂_refl, P.vcomp_id]

/-- Abstract right-whiskering pasting lemma for `CubeCoh` in any `Strict2Cat P`. -/
theorem cube_whiskerR_core (P : Strict2Cat)
    {u1 u2 u1' u2' w1 w2 w1' w2' v1 v2 y1 y2 : P.Obj}
    {gn1_1 : P.Hom u1 u1'} {gn1_2 : P.Hom u2 u2'}
    {gn2_1 : P.Hom w1 w1'} {gn2_2 : P.Hom w2 w2'}
    {fn1_1 : P.Hom u1' v1} {fn1_2 : P.Hom u2' v2}
    {fn2_1 : P.Hom w1' y1} {fn2_2 : P.Hom w2' y2}
    {sa1 : P.Hom v1 y1} {sa2 : P.Hom v2 y2}
    {sbm1 : P.Hom u1' w1'} {sbm2 : P.Hom u2' w2'}
    {sb1 : P.Hom u1 w1} {sb2 : P.Hom u2 w2}
    {t1z : P.Hom u1 u2} {t1b : P.Hom u1' u2'} {t1z' : P.Hom v1 v2}
    {t2z : P.Hom w1 w2} {t2b : P.Hom w1' w2'} {t2z' : P.Hom y1 y2}
    (φF1 : P.Hom2 (P.comp₁ fn2_1 sbm1) (P.comp₁ sa1 fn1_1))
    (φF2 : P.Hom2 (P.comp₁ fn2_2 sbm2) (P.comp₁ sa2 fn1_2))
    (φG1 : P.Hom2 (P.comp₁ gn2_1 sb1) (P.comp₁ sbm1 gn1_1))
    (φG2 : P.Hom2 (P.comp₁ gn2_2 sb2) (P.comp₁ sbm2 gn1_2))
    (iF1 : P.Hom2 (P.comp₁ fn1_2 t1b) (P.comp₁ t1z' fn1_1))
    (iF2 : P.Hom2 (P.comp₁ fn2_2 t2b) (P.comp₁ t2z' fn2_1))
    (m1G : P.Hom2 (P.comp₁ gn1_2 t1z) (P.comp₁ t1b gn1_1))
    (m2G : P.Hom2 (P.comp₁ gn2_2 t2z) (P.comp₁ t2b gn2_1))
    (iA : P.Hom2 (P.comp₁ t2z' sa1) (P.comp₁ sa2 t1z'))
    (iAm : P.Hom2 (P.comp₁ t2b sbm1) (P.comp₁ sbm2 t1b))
    (iB : P.Hom2 (P.comp₁ sb2 t1z) (P.comp₁ t2z sb1))
    (hG : P.vcomp (P.hcomp (P.id₂ sbm2) m1G)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 gn1_2 t1z))
              (P.vcomp (P.hcomp φG2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ gn2_2 sb2 t1z).symm))) =
          P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 t1b gn1_1))
            (P.vcomp (P.hcomp iAm (P.id₂ gn1_1))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ t2b sbm1 gn1_1).symm)
                (P.vcomp (P.hcomp (P.id₂ t2b) φG1)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ t2b gn2_1 sb1))
                    (P.vcomp (P.hcomp m2G (P.id₂ sb1))
                      (P.vcomp (P.eqToHom₂ (P.assoc₁ gn2_2 t2z sb1).symm)
                        (P.hcomp (P.id₂ gn2_2) iB))))))))
    (hF : P.vcomp (P.hcomp (P.id₂ sa2) iF1)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 fn1_2 t1b))
              (P.vcomp (P.hcomp φF2 (P.id₂ t1b))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_2 sbm2 t1b).symm)
                  (P.hcomp (P.id₂ fn2_2) iAm)))) =
          P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 t1z' fn1_1))
            (P.vcomp (P.hcomp iA (P.id₂ fn1_1))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' sa1 fn1_1).symm)
                (P.vcomp (P.hcomp (P.id₂ t2z') φF1)
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' fn2_1 sbm1))
                    (P.vcomp (P.hcomp iF2 (P.id₂ sbm1))
                      (P.eqToHom₂ (P.assoc₁ fn2_2 t2b sbm1).symm))))))) :
    let φ1 := P.vcomp (P.eqToHom₂ (P.assoc₁ sa1 fn1_1 gn1_1))
                (P.vcomp (P.hcomp φF1 (P.id₂ gn1_1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_1 sbm1 gn1_1).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn2_1) φG1) (P.eqToHom₂ (P.assoc₁ fn2_1 gn2_1 sb1)))))
    let φ2 := P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 fn1_2 gn1_2))
                (P.vcomp (P.hcomp φF2 (P.id₂ gn1_2))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_2 sbm2 gn1_2).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn2_2) φG2) (P.eqToHom₂ (P.assoc₁ fn2_2 gn2_2 sb2)))))
    let m1 := P.vcomp (P.eqToHom₂ (P.assoc₁ t1z' fn1_1 gn1_1))
                (P.vcomp (P.hcomp iF1 (P.id₂ gn1_1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn1_2 t1b gn1_1).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn1_2) m1G) (P.eqToHom₂ (P.assoc₁ fn1_2 gn1_2 t1z)))))
    let m2 := P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' fn2_1 gn2_1))
                (P.vcomp (P.hcomp iF2 (P.id₂ gn2_1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ fn2_2 t2b gn2_1).symm)
                    (P.vcomp (P.hcomp (P.id₂ fn2_2) m2G) (P.eqToHom₂ (P.assoc₁ fn2_2 gn2_2 t2z)))))
    P.vcomp (P.hcomp (P.id₂ sa2) m1)
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 (P.comp₁ fn1_2 gn1_2) t1z))
        (P.vcomp (P.hcomp φ2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ (P.comp₁ fn2_2 gn2_2) sb2 t1z).symm))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 t1z' (P.comp₁ fn1_1 gn1_1)))
      (P.vcomp (P.hcomp iA (P.id₂ (P.comp₁ fn1_1 gn1_1)))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' sa1 (P.comp₁ fn1_1 gn1_1)).symm)
          (P.vcomp (P.hcomp (P.id₂ t2z') φ1)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' (P.comp₁ fn2_1 gn2_1) sb1))
              (P.vcomp (P.hcomp m2 (P.id₂ sb1))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ fn2_2 gn2_2) t2z sb1).symm)
                  (P.hcomp (P.id₂ (P.comp₁ fn2_2 gn2_2)) iB))))))) := by
  dsimp only
  simp only [s2_hcomp_id_vcomp, s2_hcomp_vcomp_id, s2_hcomp_id_eqToHom₂, s2_hcomp_eqToHom₂_id, P.vcomp_assoc]
  have hGL := congrArg (fun z => P.hcomp (P.id₂ fn2_2) z) hG
  simp only [s2_hcomp_id_vcomp, s2_hcomp_id_eqToHom₂] at hGL
  have hFR := congrArg (fun z => P.hcomp z (P.id₂ gn1_1)) hF
  simp only [s2_hcomp_vcomp_id, s2_hcomp_eqToHom₂_id] at hFR
  -- Step 1: Slide `id sa2 ⋆ (id fn1_2 ⋆ m1G)` past `(φF2 ⋆ id gn1_2) ⋆ id t1z`
  rw [s2_hcomp_assoc_R P (P.id₂ sa2) (P.id₂ fn1_2) m1G, P.hcomp_id sa2 fn1_2]
  rw [s2_hcomp_assoc_L P φF2 (P.id₂ gn1_2) (P.id₂ t1z), P.hcomp_id gn1_2 t1z]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  have hre1 : ∀ {f0 : P.Hom u1 y2} (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ fn2_2 sbm2) (P.comp₁ gn1_2 t1z)))
      (h : P.comp₁ (P.comp₁ sa2 fn1_2) (P.comp₁ gn1_2 t1z) = P.comp₁ (P.comp₁ sa2 fn1_2) (P.comp₁ gn1_2 t1z)),
      P.vcomp (P.hcomp (P.id₂ (P.comp₁ sa2 fn1_2)) m1G)
        (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp φF2 (P.id₂ (P.comp₁ gn1_2 t1z))) tail)) =
      P.vcomp (P.hcomp φF2 (P.id₂ (P.comp₁ t1b gn1_1)))
        (P.vcomp (P.hcomp (P.id₂ (P.comp₁ fn2_2 sbm2)) m1G) tail) := by
    intro _ tail h; cases h; simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp]; rw [← P.vcomp_assoc, ← s2_hcomp_slide P φF2 m1G, P.vcomp_assoc]
  rw [hre1]
  -- Step 2: Apply `hGL` to `m1G` and `φG2`
  rw [← P.hcomp_id fn2_2 sbm2, s2_hcomp_assoc_L P (P.id₂ fn2_2) (P.id₂ sbm2) m1G]
  rw [s2_hcomp_assoc_L P (P.id₂ fn2_2) φG2 (P.id₂ t1z)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  repeat rw [s2_eqToHom₂_vcomp_left P]
  have hre2 :
      P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp (P.id₂ sbm2) m1G))
        (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ sbm2 gn1_2 t1z)))
          (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp φG2 (P.id₂ t1z)))
            (P.eqToHom₂ ((P.assoc₁ fn2_2 gn2_2 (P.comp₁ sb2 t1z)).trans (congrArg (P.comp₁ fn2_2) (P.assoc₁ gn2_2 sb2 t1z).symm))))) =
      P.vcomp
        (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp (P.id₂ sbm2) m1G))
          (P.vcomp (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ sbm2 gn1_2 t1z)))
            (P.vcomp (P.hcomp (P.id₂ fn2_2) (P.hcomp φG2 (P.id₂ t1z)))
              (P.eqToHom₂ (congrArg (P.comp₁ fn2_2) (P.assoc₁ gn2_2 sb2 t1z).symm)))))
        (P.eqToHom₂ (P.assoc₁ fn2_2 gn2_2 (P.comp₁ sb2 t1z))) := by
    simp only [P.vcomp_assoc, s2_eqToHom₂_vcomp_left P]
  rw [hre2, hGL]
  -- Step 3: Reassociate `iF1`, `φF2`, `iAm` on the left and apply `hFR`
  rw [s2_hcomp_assoc_R P (P.id₂ sa2) iF1 (P.id₂ gn1_1)]
  rw [← P.hcomp_id t1b gn1_1, s2_hcomp_assoc_R P φF2 (P.id₂ t1b) (P.id₂ gn1_1)]
  rw [s2_hcomp_assoc_R P (P.id₂ fn2_2) iAm (P.id₂ gn1_1)]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  have hre3 : ∀ {f0 : P.Hom u1 y2} (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ fn2_2 (P.comp₁ t2b sbm1)) gn1_1))
      (h1 : P.comp₁ (P.comp₁ (P.comp₁ sa2 fn1_2) t1b) gn1_1 = P.comp₁ (P.comp₁ sa2 (P.comp₁ fn1_2 t1b)) gn1_1)
      (h2 : P.comp₁ (P.comp₁ fn2_2 (P.comp₁ sbm2 t1b)) gn1_1 = P.comp₁ (P.comp₁ (P.comp₁ fn2_2 sbm2) t1b) gn1_1),
      P.vcomp (P.hcomp (P.hcomp (P.id₂ sa2) iF1) (P.id₂ gn1_1))
        (P.vcomp (P.eqToHom₂ h1)
          (P.vcomp (P.hcomp (P.hcomp φF2 (P.id₂ t1b)) (P.id₂ gn1_1))
            (P.vcomp (P.eqToHom₂ h2)
              (P.vcomp (P.hcomp (P.hcomp (P.id₂ fn2_2) iAm) (P.id₂ gn1_1)) tail)))) =
      P.vcomp
        (P.vcomp (P.hcomp (P.hcomp (P.id₂ sa2) iF1) (P.id₂ gn1_1))
          (P.vcomp (P.eqToHom₂ (congrArg (fun x => P.comp₁ x gn1_1) (P.assoc₁ sa2 fn1_2 t1b)))
            (P.vcomp (P.hcomp (P.hcomp φF2 (P.id₂ t1b)) (P.id₂ gn1_1))
              (P.vcomp (P.eqToHom₂ (congrArg (fun x => P.comp₁ x gn1_1) (P.assoc₁ fn2_2 sbm2 t1b).symm))
                (P.hcomp (P.hcomp (P.id₂ fn2_2) iAm) (P.id₂ gn1_1))))))
        tail := by
    intro _ tail _ _; simp only [P.vcomp_assoc]
  rw [hre3, hFR]
  -- Step 4: Slide `(iF2 ⋆ id sbm1) ⋆ id gn1_1` past `id fn2_2 ⋆ (id t2b ⋆ φG1)`
  rw [s2_hcomp_assoc_L P iF2 (P.id₂ sbm1) (P.id₂ gn1_1), P.hcomp_id sbm1 gn1_1]
  rw [s2_hcomp_assoc_R P (P.id₂ fn2_2) (P.id₂ t2b) φG1, P.hcomp_id fn2_2 t2b]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  have hre4 : ∀ {f0 : P.Hom u1 y2} (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ fn2_2 t2b) (P.comp₁ gn2_1 sb1)))
      (h : P.comp₁ (P.comp₁ fn2_2 t2b) (P.comp₁ sbm1 gn1_1) = P.comp₁ (P.comp₁ fn2_2 t2b) (P.comp₁ sbm1 gn1_1)),
      P.vcomp (P.hcomp iF2 (P.id₂ (P.comp₁ sbm1 gn1_1)))
        (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp (P.id₂ (P.comp₁ fn2_2 t2b)) φG1) tail)) =
      P.vcomp (P.hcomp (P.id₂ (P.comp₁ t2z' fn2_1)) φG1)
        (P.vcomp (P.hcomp iF2 (P.id₂ (P.comp₁ gn2_1 sb1))) tail) := by
    intro _ tail h; cases h; simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp]; rw [← P.vcomp_assoc, s2_hcomp_slide P iF2 φG1, P.vcomp_assoc]
  rw [hre4]
  -- Step 5: Normalize hcomp nesting to match RHS
  rw [s2_hcomp_assoc_L P iA (P.id₂ fn1_1) (P.id₂ gn1_1), P.hcomp_id fn1_1 gn1_1]
  rw [s2_hcomp_assoc_L P (P.id₂ t2z') φF1 (P.id₂ gn1_1)]
  rw [← P.hcomp_id t2z' fn2_1, s2_hcomp_assoc_L P (P.id₂ t2z') (P.id₂ fn2_1) φG1]
  rw [← P.hcomp_id gn2_1 sb1, s2_hcomp_assoc_R P iF2 (P.id₂ gn2_1) (P.id₂ sb1)]
  rw [s2_hcomp_assoc_R P (P.id₂ fn2_2) m2G (P.id₂ sb1)]
  rw [s2_hcomp_assoc_R P (P.id₂ fn2_2) (P.id₂ gn2_2) iB, P.hcomp_id fn2_2 gn2_2]
  simp only [P.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc P]
  repeat rw [s2_eqToHom₂_vcomp_left P]
  simp only [Strict2CatCore.eqToHom₂_refl, P.vcomp_id]


end CubeCoherence

end TriDHTT
