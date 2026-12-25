/-
  TriDHTT — Closing the Local Biequivalence `TriDHTT.stLocalBiequiv`
  Completes `stCounitApp`, `stCounitAdjEquiv`, `stCounitTo`, `stCounit`, and
  `def stLocalBiequiv (T : GPSTricategory) (a b : T.Obj) :
     Biequivalence (T.hom a b) (Bicategory.ofStrict2Cat ((st T).hom a b))`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Coherence.GPSLocalBiequivBinComp

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 1: Pointwise Counit 2-Cells (`stCounitApp`) and Adjoint Equivalences (`stCounitAdjEquiv`) -/

section StCounitPointwise

/-- Pointwise counit 2-cell in `(st T).hom a b` from
`.cons (((eval1G T p).app a).mapObj (T.id₁ a)) .nil` to `p`,
defined inductively on `p : Path₁ T a b` via `stLeftUnitTo` and `stBinCompTo`. -/
def stCounitApp (T : GPSTricategory) {a b : T.Obj} :
    (p : Path₁ T a b) →
      ((st T).hom a b).Hom
        (.cons (((eval1G T p).app a).mapObj (T.id₁ a)) .nil)
        p
  | .nil => stLeftUnitTo T a
  | .cons f p' =>
      ((st T).hom a b).comp₁
        ((st T).whiskerL₂ (.cons f .nil) (stCounitApp T p'))
        (stBinCompTo T f (((eval1G T p').app a).mapObj (T.id₁ a)))

/-- Pointwise adjoint equivalence witnessing that `stCounitApp T p` is an equivalence
in `(st T).hom a b`. -/
def stCounitAdjEquiv (T : GPSTricategory) {a b : T.Obj} :
    (p : Path₁ T a b) →
      BicatAdjEquiv (Bicategory.ofStrict2Cat ((st T).hom a b)) (stCounitApp T p)
  | .nil => stLeftUnit T a
  | .cons f p' =>
      BicatAdjEquiv.s2Comp (S := (st T).hom a b)
        (BicatAdjEquiv.s2MapStrict2
          (GrayCategory.whiskerLFunctor (st T) (.cons f .nil))
          (stCounitAdjEquiv T p'))
        (stBinComp T f (((eval1G T p').app a).mapObj (T.id₁ a)))

end StCounitPointwise

/-! ## Section 2a: `strictifyMap_to_single` and Inductive Formulas for `stCounitApp` -/

section StCounitHelpers

/-- Lift a 2-cell `α : f ⇒ g` in `C` to a 2-cell `.cons f .nil ⇒ .cons g .nil` in `strictifyBicat C`. -/
private def lift1 (C : Bicategory) {x y : C.Obj} {f g : C.Hom x y} (α : C.Hom2 f g) :
    (strictifyBicat C).Hom2 (.cons f .nil) (.cons g .nil) :=
  C.hcomp α (C.id₂ (C.id₁ x))

/-- Canonical 2-cell in `strictifyBicat C` from `(strictifyMap P).mapHom p = p.map P`
to `.cons (P.mapHom p.eval₁) .nil`. -/
def strictifyMap_to_single_hom {B C : Bicategory} (P : Pseudofunctor B C)
    {x y : B.Obj} (p : BicatPath1 B x y) :
    (strictifyBicat C).Hom2 ((strictifyMap P).mapHom p) (.cons (P.mapHom p.eval₁) .nil) :=
  C.vcomp (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p)

/-- Inverse 2-cell in `strictifyBicat C` from `.cons (P.mapHom p.eval₁) .nil`
to `(strictifyMap P).mapHom p = p.map P`. -/
def strictifyMap_to_single_inv {B C : Bicategory} (P : Pseudofunctor B C)
    {x y : B.Obj} (p : BicatPath1 B x y) :
    (strictifyBicat C).Hom2 (.cons (P.mapHom p.eval₁) .nil) ((strictifyMap P).mapHom p) :=
  C.vcomp (evalMapInv P p) (C.rightUnitorHom (P.mapHom p.eval₁))

theorem strictifyMap_to_single_inv_hom {B C : Bicategory} (P : Pseudofunctor B C)
    {x y : B.Obj} (p : BicatPath1 B x y) :
    (strictifyBicat C).vcomp (strictifyMap_to_single_inv P p) (strictifyMap_to_single_hom P p) =
      (strictifyBicat C).id₂ ((strictifyMap P).mapHom p) := by
  change C.vcomp (C.vcomp (evalMapInv P p) (C.rightUnitorHom (P.mapHom p.eval₁)))
      (C.vcomp (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p)) =
    C.id₂ (p.map P).eval₁
  rw [C.vcomp_assoc, ← C.vcomp_assoc (C.rightUnitorHom _), C.rightUnitor_hom_inv,
      C.id_vcomp, evalMap_inv_hom]

theorem strictifyMap_to_single_hom_inv {B C : Bicategory} (P : Pseudofunctor B C)
    {x y : B.Obj} (p : BicatPath1 B x y) :
    (strictifyBicat C).vcomp (strictifyMap_to_single_hom P p) (strictifyMap_to_single_inv P p) =
      (strictifyBicat C).id₂ (.cons (P.mapHom p.eval₁) .nil) := by
  change C.vcomp (C.vcomp (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p))
      (C.vcomp (evalMapInv P p) (C.rightUnitorHom (P.mapHom p.eval₁))) =
    C.id₂ (C.comp₁ (P.mapHom p.eval₁) (C.id₁ (P.mapObj x)))
  rw [C.vcomp_assoc, ← C.vcomp_assoc (evalMapHom P p), evalMap_hom_inv,
      C.id_vcomp, C.rightUnitor_inv_hom]

theorem strictifyMap_to_single_naturality {B C : Bicategory} (P : Pseudofunctor B C)
    {x y : B.Obj} {p q : BicatPath1 B x y} (α : (strictifyBicat B).Hom2 p q) :
    (strictifyBicat C).vcomp (strictifyMap_to_single_hom P q) ((strictifyMap P).mapHom2 α) =
      (strictifyBicat C).vcomp (lift1 C (P.mapHom2 α)) (strictifyMap_to_single_hom P p) := by
  change C.vcomp (C.vcomp (C.rightUnitorInv (P.mapHom q.eval₁)) (evalMapHom P q))
      (C.vcomp (evalMapInv P q) (C.vcomp (P.mapHom2 α) (evalMapHom P p))) =
    C.vcomp (C.hcomp (P.mapHom2 α) (C.id₂ (C.id₁ (P.mapObj x))))
      (C.vcomp (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p))
  rw [C.vcomp_assoc (C.rightUnitorInv _), ← C.vcomp_assoc (evalMapHom P q),
      evalMap_hom_inv, C.id_vcomp, ← C.vcomp_assoc, ← C.rightUnitorInv_natural (P.mapHom2 α),
      C.vcomp_assoc]

theorem strictifyMap_to_single_nil {B C : Bicategory} (P : Pseudofunctor B C) (x : B.Obj) :
    strictifyMap_to_single_hom P (.nil : BicatPath1 B x x) =
      C.vcomp (C.rightUnitorInv (P.mapHom (B.id₁ x))) (P.mapIdHom x) := rfl

private theorem bicat_assocInv_evalComp_rightUnitorInv (C : Bicategory)
    {w0 w1 w2 : C.Obj} (u : C.Hom w1 w2) (v : C.Hom w0 w1) :
    C.vcomp (C.assocInv u v (C.id₁ w0))
      (C.vcomp (BicatPath1.evalCompHom C (.cons u .nil) (.cons v .nil))
        (C.hcomp (C.rightUnitorInv u) (C.rightUnitorInv v))) =
    C.rightUnitorInv (C.comp₁ u v) := by
  -- Unfold evalCompHom on (.cons u .nil) (.cons v .nil)
  change C.vcomp (C.assocInv u v (C.id₁ w0))
      (C.vcomp (C.vcomp (C.hcomp (C.id₂ u) (C.leftUnitorHom (C.comp₁ v (C.id₁ w0))))
          (C.assocHom u (C.id₁ w1) (C.comp₁ v (C.id₁ w0))))
        (C.hcomp (C.rightUnitorInv u) (C.rightUnitorInv v))) =
    C.rightUnitorInv (C.comp₁ u v)
  -- Use C.triangle u (C.comp₁ v (C.id₁ w0))
  rw [C.vcomp_assoc (C.hcomp (C.id₂ u) _), ← C.vcomp_assoc (C.hcomp (C.id₂ u) _) (C.assocHom _ _ _),
      C.triangle u (C.comp₁ v (C.id₁ w0)),
      C.interchange, C.rightUnitor_hom_inv, C.id_vcomp]
  -- Now we have: C.vcomp (C.assocInv u v (C.id₁ w0)) (C.hcomp (C.id₂ u) (C.rightUnitorInv v)) = C.rightUnitorInv (C.comp₁ u v)
  -- Wait: use rightUnitor_comp / triangle / invertibility of rightUnitorHom:
  -- Check by composing on the left with C.rightUnitorHom (C.comp₁ u v)
  have hInv : C.vcomp (C.rightUnitorHom (C.comp₁ u v))
      (C.vcomp (C.assocInv u v (C.id₁ w0)) (C.hcomp (C.id₂ u) (C.rightUnitorInv v))) =
      C.id₂ (C.comp₁ u v) := by
    -- Wait: C.vcomp (C.rightUnitorHom (C.comp₁ u v)) (C.assocInv u v (C.id₁ w0))
    -- = C.hcomp (C.id₂ u) (C.rightUnitorHom v) by bicategory coherence!
    have hR : C.vcomp (C.rightUnitorHom (C.comp₁ u v)) (C.assocInv u v (C.id₁ w0)) =
        C.hcomp (C.id₂ u) (C.rightUnitorHom v) := by
      -- Standard bicategory lemma: rightUnitorHom (u ∘ v) = (id u ∘ rightUnitorHom v) ∘ assocHom u v (id)
      -- Let's check if Bicategory.rightUnitor_comp exists or derive it from pentagon + triangle
      have h1 := C.rightUnitor_comp u v
      -- C.vcomp (C.rightUnitorHom (C.comp₁ u v)) ...
      have h2 := congrArg (fun w => C.vcomp w (C.assocInv u v (C.id₁ w0))) h1
      rw [C.vcomp_assoc, C.assoc_hom_inv, C.vcomp_id] at h2
      exact h2.symm
    rw [← C.vcomp_assoc, hR, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id]
  have hFin := congrArg (C.vcomp (C.rightUnitorInv (C.comp₁ u v))) hInv
  rw [← C.vcomp_assoc (C.rightUnitorInv _), C.rightUnitor_inv_hom, C.id_vcomp, C.vcomp_id] at hFin
  exact hFin

private theorem s2_eqToHom₂_eq_eqToHom2B (C : Bicategory) {x y : C.Obj}
    {p q : BicatPath1 C x y} (h : p = q) :
    (strictifyBicat C).eqToHom₂ h = eqToHom2B C (congrArg BicatPath1.eval₁ h) := by
  cases h; rfl

theorem strictifyMap_to_single_append {B C : Bicategory} (P : Pseudofunctor B C)
    {x y z : B.Obj} (q : BicatPath1 B y z) (p : BicatPath1 B x y) :
    (strictifyBicat C).vcomp (strictifyMap_to_single_hom P (q.append p))
        ((strictifyBicat C).eqToHom₂ (BicatPath1.map_append P q p).symm) =
      (strictifyBicat C).vcomp
        (lift1 C (P.mapHom2 (BicatPath1.evalCompHom B q p)))
        ((strictifyBicat C).vcomp
          (lift21 C (P.mapCompHom q.eval₁ p.eval₁))
          ((strictifyBicat C).hcomp
            (strictifyMap_to_single_hom P q)
            (strictifyMap_to_single_hom P p))) := by
  have hApp := evalMapHom_append P q p
  -- Multiply hApp on the right by BicatPath1.evalCompInv C (q.map P) (p.map P)
  have hApp' :
      C.vcomp (evalMapHom P (q.append p))
        (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append P q p).symm)) =
      C.vcomp (P.mapHom2 (BicatPath1.evalCompHom B q p))
        (C.vcomp (P.mapCompHom q.eval₁ p.eval₁)
          (C.vcomp (C.hcomp (evalMapHom P q) (evalMapHom P p))
            (BicatPath1.evalCompInv C (q.map P) (p.map P)))) := by
    have h1 := congrArg (fun w => C.vcomp w (BicatPath1.evalCompInv C (q.map P) (p.map P))) hApp
    rw [C.vcomp_assoc (evalMapHom P (q.append p)),
        C.vcomp_assoc (eqToHom2B C _),
        BicatPath1.evalComp_hom_inv C (q.map P) (p.map P), C.vcomp_id] at h1
    rw [C.vcomp_assoc (P.mapHom2 _), C.vcomp_assoc (P.mapCompHom _ _)] at h1
    exact h1.symm
  -- Rewrite LHS using s2_eqToHom₂_eq_eqToHom2B and hApp'
  have hEq := s2_eqToHom₂_eq_eqToHom2B C (BicatPath1.map_append P q p).symm
  change C.vcomp (C.vcomp (C.rightUnitorInv (P.mapHom (q.append p).eval₁)) (evalMapHom P (q.append p)))
      ((strictifyBicat C).eqToHom₂ (BicatPath1.map_append P q p).symm) = _
  rw [hEq, C.vcomp_assoc, hApp']
  -- Unfold RHS in C
  change _ =
    C.vcomp (C.hcomp (P.mapHom2 (BicatPath1.evalCompHom B q p)) (C.id₂ (C.id₁ (P.mapObj x))))
      (C.vcomp
        (C.vcomp (C.hcomp (P.mapCompHom q.eval₁ p.eval₁) (C.id₂ (C.id₁ (P.mapObj x))))
          (C.assocInv (P.mapHom q.eval₁) (P.mapHom p.eval₁) (C.id₁ (P.mapObj x))))
        (C.vcomp (BicatPath1.evalCompHom C (.cons (P.mapHom q.eval₁) .nil) (.cons (P.mapHom p.eval₁) .nil))
          (C.vcomp (C.hcomp (C.vcomp (C.rightUnitorInv (P.mapHom q.eval₁)) (evalMapHom P q))
              (C.vcomp (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p)))
            (BicatPath1.evalCompInv C (q.map P) (p.map P)))))
  -- Factor C.hcomp (vcomp ...) (vcomp ...) via C.interchange
  rw [← C.interchange (C.rightUnitorInv (P.mapHom q.eval₁)) (evalMapHom P q)
        (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p),
      C.vcomp_assoc (C.hcomp (P.mapCompHom _ _) _),
      C.vcomp_assoc (C.hcomp (C.rightUnitorInv _) _),
      ← C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
      ← C.vcomp_assoc (C.assocInv _ _ _),
      bicat_assocInv_evalComp_rightUnitorInv C (P.mapHom q.eval₁) (P.mapHom p.eval₁),
      ← C.vcomp_assoc (C.hcomp (P.mapCompHom _ _) _),
      C.rightUnitorInv_natural (P.mapCompHom q.eval₁ p.eval₁),
      C.vcomp_assoc (C.rightUnitorInv (P.mapHom (B.comp₁ q.eval₁ p.eval₁))),
      ← C.vcomp_assoc (C.hcomp (P.mapHom2 _) _),
      C.rightUnitorInv_natural (P.mapHom2 (BicatPath1.evalCompHom B q p)),
      C.vcomp_assoc]

private theorem diag_s2TransportHom_app_heq {Δ : DiagData} {a b : Δ.Obj}
    {F₁ F₂ G₁ G₂ : Diag1Cell Δ a b} (h₁ : F₁ = F₂) (h₂ : G₁ = G₂)
    (θ : Diag2Cell F₂ G₂) (z : Δ.I) (k : (Δ.K a z).Obj) :
    HEq (((s2TransportHom ((diagramGray Δ).hom a b) h₁ h₂ θ).app z).app k)
      ((θ.app z).app k) := by
  cases h₁; cases h₂; exact HEq.rfl

private theorem pullbackGray_whiskerL₂_app_heq {Δ : DiagData}
    (D : GrayPullbackData (diagramGray Δ)) {a c b : Δ.Obj}
    (q : D.Hom₁ c b) {p₁ p₂ : D.Hom₁ a c}
    (θ : Diag2Cell (D.eval p₁) (D.eval p₂))
    (z : Δ.I) (k : (Δ.K a z).Obj) :
    HEq ((((pullbackGray (diagramGray Δ) D).whiskerL₂ q θ).app z).app k)
      (((D.eval q).app z).mapHom ((θ.app z).app k)) :=
  diag_s2TransportHom_app_heq (D.eval_comp q p₁) (D.eval_comp q p₂)
    (Diag2Cell.whiskerL (D.eval q) θ) z k

private theorem gpsRawGray_whiskerL₂_cons_app_eq (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) {p q : Path₁ T a c} (θ : Diag2Cell (eval1G T p) (eval1G T q))
    (z : T.Obj) (k : T.Hom₁ z a) :
    (((gpsRawGray T).whiskerL₂ (.cons f .nil) θ).app z).app k =
      ((y₁ T f).app z).mapHom ((θ.app z).app k) := by
  dsimp only [gpsRawGray]
  exact eq_of_heq (pullbackGray_whiskerL₂_app_heq (gpsPullbackData T) (.cons f .nil) θ z k)

private theorem stBinCompTo_app_eq (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (g : T.Hom₁ a c) (z : T.Obj) (k : T.Hom₁ z a) :
    ((stBinCompTo T f g).val.app z).app k = .cons (T.assoc₂ f g k) .nil :=
  eq_of_heq (diag_s2TransportHom_app_heq (Δ := gpsDiagData T) rfl
    (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)) z k)

private theorem stLeftUnitTo_app_eq (T : GPSTricategory) (a z : T.Obj) (k : T.Hom₁ z a) :
    ((stLeftUnitTo T a).val.app z).app k = .cons (T.leftUnitor₂ k) .nil :=
  eq_of_heq (diag_s2TransportHom_app_heq (Δ := gpsDiagData T) rfl
    (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag2Cell.whiskerR (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a)) z k)

private theorem st_comp₁_val {G : GrayCategory} {P : GraySub2Pred G} {a b : G.Obj}
    {p q r : (G.hom a b).Obj} (η : ((sub2Gray G P).hom a b).Hom q r)
    (θ : ((sub2Gray G P).hom a b).Hom p q) :
    (((sub2Gray G P).hom a b).comp₁ η θ).val = (G.hom a b).comp₁ η.val θ.val := rfl

private theorem st_whiskerL₂_val {G : GrayCategory} {P : GraySub2Pred G} {a c b : G.Obj}
    (q : (G.hom c b).Obj) {p₁ p₂ : (G.hom a c).Obj} (θ : ((sub2Gray G P).hom a c).Hom p₁ p₂) :
    ((sub2Gray G P).whiskerL₂ q θ).val = G.whiskerL₂ q θ.val := rfl

private theorem stCounitApp_cons_val (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c) :
    (stCounitApp T (.cons f p')).val =
      Diag2Cell.vcomp
        ((gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val)
        (stBinCompTo T f (((eval1G T p').app a).mapObj (T.id₁ a))).val := by
  have h1 := st_comp₁_val (G := gpsRawGray T) (P := (gpsNat2CellPred T).and (gpsNatCompPred T))
    ((st T).whiskerL₂ (.cons f .nil) (stCounitApp T p'))
    (stBinCompTo T f (((eval1G T p').app a).mapObj (T.id₁ a)))
  have h2 := st_whiskerL₂_val (G := gpsRawGray T) (P := (gpsNat2CellPred T).and (gpsNatCompPred T))
    (.cons f .nil) (stCounitApp T p')
  exact h1.trans (congrArg (fun w => Diag2Cell.vcomp w _) h2)

private theorem diag2Cell_vcomp_app_eq {Δ : DiagData} {a b : Δ.Obj}
    {F G H : Diag1Cell Δ a b} (η : Diag2Cell G H) (θ : Diag2Cell F G)
    (z : Δ.I) (k : (Δ.K a z).Obj) :
    ((Diag2Cell.vcomp η θ).app z).app k =
      (Δ.K b z).comp₁ ((η.app z).app k) ((θ.app z).app k) := rfl

/-- Exact 1-cell formula for `((stCounitApp T p).val.app z).app k`:
`((eval1G T p).app z).mapHom (.cons (T.leftUnitor₂ k) .nil) ∘ ((eval1G T p).nat k).app (T.id₁ a)`. -/
theorem stCounitApp_app_eq (T : GPSTricategory) {a b : T.Obj}
    (p : Path₁ T a b) (z : T.Obj) (k : T.Hom₁ z a) :
    ((stCounitApp T p).val.app z).app k =
      (strictifyBicat (T.hom z b)).comp₁
        (((eval1G T p).app z).mapHom (.cons (T.leftUnitor₂ k) .nil))
        (((eval1G T p).nat k).app (T.id₁ a)) := by
  induction p with
  | nil =>
      exact stLeftUnitTo_app_eq T a z k
  | cons f p' ih =>
      rename_i c' b'
      rw [stCounitApp_cons_val T f p']
      have hV := diag2Cell_vcomp_app_eq (Δ := gpsDiagData T)
        ((gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val)
        (stBinCompTo T f (((eval1G T p').app a).mapObj (T.id₁ a))).val z k
      rw [hV,
          gpsRawGray_whiskerL₂_cons_app_eq T f (stCounitApp T p').val z k,
          stBinCompTo_app_eq T f (((eval1G T p').app a).mapObj (T.id₁ a)) z k, ih]
      have hM := BicatPath1.map_append (gpsCompL T z c' b' f)
        (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k) .nil))
        (((eval1G T p').nat k).app (T.id₁ a))
      exact (congrArg (fun w => w.append (.cons (T.assoc₂ f (((eval1G T p').app a).mapObj (T.id₁ a)) k) .nil)) hM).trans
        (BicatPath1.append_assoc _ _ _)

private theorem bicat_assocHom_rightUnitorInv (C : Bicategory)
    {w0 w1 w2 : C.Obj} (u : C.Hom w1 w2) (v : C.Hom w0 w1) :
    C.vcomp (BicatPath1.evalCompHom C (.cons u .nil) (.cons v .nil))
      (C.hcomp (C.rightUnitorInv u) (C.rightUnitorInv v)) =
    C.vcomp (C.assocHom u v (C.id₁ w0)) (C.rightUnitorInv (C.comp₁ u v)) := by
  have h := congrArg (C.vcomp (C.assocHom u v (C.id₁ w0)))
    (bicat_assocInv_evalComp_rightUnitorInv C u v)
  rw [← C.vcomp_assoc (C.assocHom u v (C.id₁ w0)), C.assoc_hom_inv, C.id_vcomp] at h
  exact h

private theorem bicat_assocInv_evalComp_id_rightUnitorInv (C : Bicategory)
    {w0 w1 w2 : C.Obj} (u : C.Hom w1 w2) (v : C.Hom w0 w1) :
    C.vcomp (C.assocInv u v (C.id₁ w0))
      (C.vcomp (BicatPath1.evalCompHom C (.cons u .nil) (.cons v .nil))
        (C.hcomp (C.id₂ (C.comp₁ u (C.id₁ w1))) (C.rightUnitorInv v))) =
    C.vcomp (C.rightUnitorInv (C.comp₁ u v)) (C.hcomp (C.rightUnitorHom u) (C.id₂ v)) := by
  have h := congrArg
    (fun w => C.vcomp w (C.hcomp (C.rightUnitorHom u) (C.id₂ v)))
    (bicat_assocInv_evalComp_rightUnitorInv C u v)
  rw [C.vcomp_assoc (C.assocInv u v (C.id₁ w0)),
      C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
      C.interchange, C.rightUnitor_inv_hom, C.vcomp_id] at h
  exact h

/-- `strictifyPsNat η` naturality on any path `p : BicatPath1 B x y` intertwines
`strictifyMap_to_single_hom` with `lift2 C (η.natHom p.eval₁)`. -/
theorem strictifyPsNat_natHom_to_single {B C : Bicategory} {P Q : Pseudofunctor B C}
    (η : PseudonaturalTrans P Q) {x y : B.Obj} (p : BicatPath1 B x y) :
    (strictifyBicat C).vcomp
      ((strictifyBicat C).hcomp (strictifyMap_to_single_hom Q p) ((strictifyBicat C).id₂ (.cons (η.app x) .nil)))
      ((strictifyPsNat η).natHom p) =
    (strictifyBicat C).vcomp
      (lift2 C (η.natHom p.eval₁))
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons (η.app y) .nil)) (strictifyMap_to_single_hom P p)) := by
  change C.vcomp
      (C.vcomp (BicatPath1.evalCompHom C (.cons (Q.mapHom p.eval₁) .nil) (.cons (η.app x) .nil))
        (C.vcomp (C.hcomp (C.vcomp (C.rightUnitorInv (Q.mapHom p.eval₁)) (evalMapHom Q p))
            (C.id₂ (C.comp₁ (η.app x) (C.id₁ (P.mapObj x)))))
          (BicatPath1.evalCompInv C (p.map Q) (.cons (η.app x) .nil))))
      (C.vcomp (BicatPath1.evalCompHom C (p.map Q) (.cons (η.app x) .nil))
        (C.vcomp (C.hcomp (evalMapInv Q p) (C.rightUnitorInv (η.app x)))
          (C.vcomp (η.natHom p.eval₁)
            (C.vcomp (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom P p))
              (BicatPath1.evalCompInv C (.cons (η.app y) .nil) (p.map P)))))) =
    C.vcomp
      (C.vcomp (C.assocHom (Q.mapHom p.eval₁) (η.app x) (C.id₁ (P.mapObj x)))
        (C.vcomp (C.hcomp (η.natHom p.eval₁) (C.id₂ (C.id₁ (P.mapObj x))))
          (C.assocInv (η.app y) (P.mapHom p.eval₁) (C.id₁ (P.mapObj x)))))
      (C.vcomp (BicatPath1.evalCompHom C (.cons (η.app y) .nil) (.cons (P.mapHom p.eval₁) .nil))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ (η.app y) (C.id₁ (P.mapObj y))))
            (C.vcomp (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p)))
          (BicatPath1.evalCompInv C (.cons (η.app y) .nil) (p.map P))))
  -- Simplify LHS: cancel evalCompInv/evalCompHom and evalMapHom/evalMapInv
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (p.map Q) _),
      BicatPath1.evalComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.vcomp (C.rightUnitorInv (Q.mapHom p.eval₁)) (evalMapHom Q p)) _),
      C.interchange, C.id_vcomp,
      C.vcomp_assoc (C.rightUnitorInv (Q.mapHom p.eval₁)),
      evalMap_hom_inv, C.vcomp_id,
      ← C.vcomp_assoc (BicatPath1.evalCompHom C (.cons (Q.mapHom p.eval₁) .nil) _),
      bicat_assocHom_rightUnitorInv C (Q.mapHom p.eval₁) (η.app x),
      C.vcomp_assoc (C.assocHom _ _ _)]
  -- Simplify RHS: factor hcomp, apply bicat_assocInv_evalComp_id_rightUnitorInv and rightUnitorInv_natural
  rw [← C.id_vcomp (C.id₂ (C.comp₁ (η.app y) (C.id₁ (P.mapObj y)))),
      ← C.interchange (C.id₂ (C.comp₁ (η.app y) (C.id₁ (P.mapObj y))))
          (C.id₂ (C.comp₁ (η.app y) (C.id₁ (P.mapObj y))))
          (C.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p),
      C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ (η.app y) (C.id₁ (P.mapObj y)))) (C.rightUnitorInv (P.mapHom p.eval₁))),
      ← C.vcomp_assoc (BicatPath1.evalCompHom C (.cons (η.app y) .nil) _),
      ← C.vcomp_assoc (C.assocInv (η.app y) (P.mapHom p.eval₁) (C.id₁ (P.mapObj x))),
      bicat_assocInv_evalComp_id_rightUnitorInv C (η.app y) (P.mapHom p.eval₁),
      C.vcomp_assoc (C.rightUnitorInv _),
      ← C.vcomp_assoc (C.hcomp (η.natHom p.eval₁) _),
      C.rightUnitorInv_natural (η.natHom p.eval₁),
      C.vcomp_assoc (C.rightUnitorInv _),
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (η.app y)) (C.id₂ _)),
      C.interchange, C.vcomp_id, C.id_vcomp]

/-- `strictifyMapCompTo Q P` intertwines `strictifyMap_to_single_hom (Q.comp P) p` with
`(strictifyMap Q).mapHom2 (strictifyMap_to_single_hom P p)`. -/
theorem strictifyMapCompTo_natHom_to_single {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    (strictifyBicat C).vcomp
      (strictifyMap_to_single_hom (Q.comp P) p)
      ((strictifyBicat C).vcomp
        ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (p.map (Q.comp P))))
        ((strictifyMapCompTo Q P).natHom p)) =
    (strictifyMap Q).mapHom2 (strictifyMap_to_single_hom P p) := by
  have h1 : (strictifyBicat C).vcomp
      ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (p.map (Q.comp P))))
      ((strictifyMapCompTo Q P).natHom p) =
      compEvalHom Q P p := by
    rw [s2_eqToHom₂_eq_eqToHom2B C (BicatPath1.append_nil (p.map (Q.comp P)))]
    change C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P)))))
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm))
          (compEvalHom Q P p)) =
      compEvalHom Q P p
    rw [← C.vcomp_assoc, eqToHom2B_trans, eqToHom2B_refl, C.id_vcomp]
  refine (congrArg (C.vcomp (strictifyMap_to_single_hom (Q.comp P) p)) h1).trans ?_
  change C.vcomp (C.vcomp (C.rightUnitorInv (Q.mapHom (P.mapHom p.eval₁))) (evalMapHom (Q.comp P) p))
      (C.vcomp (evalMapInv (Q.comp P) p)
        (C.vcomp (Q.mapHom2 (evalMapHom P p)) (evalMapHom Q (p.map P)))) =
    C.vcomp (evalMapInv Q (.cons (P.mapHom p.eval₁) .nil))
      (C.vcomp (Q.mapHom2 (B.vcomp (B.rightUnitorInv (P.mapHom p.eval₁)) (evalMapHom P p)))
        (evalMapHom Q (p.map P)))
  rw [C.vcomp_assoc (C.rightUnitorInv _),
      ← C.vcomp_assoc (evalMapHom (Q.comp P) p), evalMap_hom_inv, C.id_vcomp,
      Q.map_vcomp, C.vcomp_assoc (Q.mapHom2 (B.rightUnitorInv _)),
      ← C.vcomp_assoc (evalMapInv Q (.cons (P.mapHom p.eval₁) .nil))]
  have hRU : C.rightUnitorInv (Q.mapHom (P.mapHom p.eval₁)) =
      C.vcomp (evalMapInv Q (.cons (P.mapHom p.eval₁) .nil))
        (Q.mapHom2 (B.rightUnitorInv (P.mapHom p.eval₁))) := by
    have hCoh : C.vcomp (Q.mapHom2 (B.rightUnitorHom (P.mapHom p.eval₁)))
        (evalMapHom Q (.cons (P.mapHom p.eval₁) .nil)) =
        C.rightUnitorHom (Q.mapHom (P.mapHom p.eval₁)) :=
      Q.map_rightUnitor (P.mapHom p.eval₁)
    have h2 := congrArg
      (fun w => C.vcomp (evalMapInv Q (.cons (P.mapHom p.eval₁) .nil))
        (C.vcomp (Q.mapHom2 (B.rightUnitorInv (P.mapHom p.eval₁)))
          (C.vcomp w (C.rightUnitorInv (Q.mapHom (P.mapHom p.eval₁)))))) hCoh
    simp only [C.vcomp_assoc] at h2
    rw [← C.vcomp_assoc (Q.mapHom2 (B.rightUnitorInv _)),
        ← Q.map_vcomp, B.rightUnitor_inv_hom, Q.map_id₂, C.id_vcomp,
        ← C.vcomp_assoc (evalMapInv Q _), evalMap_inv_hom, C.id_vcomp,
        C.rightUnitor_hom_inv, C.vcomp_id] at h2
    exact h2
  rw [hRU]

/-- `(gpsCompR₂ T z a b Φ).natHom β` equals `(gpsCompL₂ T z a b β).natInv Φ`. -/
theorem gpsCompR2_natHom_eq_gpsCompL2_natInv (T : GPSTricategory) (z a b : T.Obj)
    {f g : T.Hom₁ a b} (β : T.Hom₂ f g) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k') :
    (gpsCompR₂ T z a b Φ).natHom β = (gpsCompL₂ T z a b β).natInv Φ := rfl

/-- `(gpsCompRComp T z' z a b m k).natHom β` equals `(y2NatMod T z' z a b β m).app k`. -/
theorem gpsCompRComp_natHom_eq_y2NatMod (T : GPSTricategory) (z' z a b : T.Obj)
    (m : T.Hom₁ z' z) (k : T.Hom₁ z a) {f g : T.Hom₁ a b} (β : T.Hom₂ f g) :
    (gpsCompRComp T z' z a b m k).natHom β = (y2NatMod T z' z a b β m).app k := rfl

private theorem s2_eqToHom₂_refl_done (K : Strict2Cat) {X Y : K.Obj} {f : K.Hom X Y} :
    K.eqToHom₂ (rfl : f = f) = K.id₂ f := rfl

private theorem s2_heq_eqToHom₂_left (K : Strict2Cat) {X Y : K.Obj}
    {f g g' : K.Hom X Y} (h : g = g') (α : K.Hom2 f g) :
    HEq (K.vcomp (K.eqToHom₂ h) α) α := by
  cases h; rw [s2_eqToHom₂_refl_done, K.id_vcomp]

private theorem s2_heq_eqToHom₂_right (K : Strict2Cat) {X Y : K.Obj}
    {f f' g : K.Hom X Y} (h : f' = f) (α : K.Hom2 f g) :
    HEq (K.vcomp α (K.eqToHom₂ h)) α := by
  cases h; rw [s2_eqToHom₂_refl_done, K.vcomp_id]

private theorem s2_vcomp_heq_congr (K : Strict2Cat) {X Y : K.Obj}
    {a b c a' b' c' : K.Hom X Y}
    (f : K.Hom2 b c) (g : K.Hom2 a b)
    (f' : K.Hom2 b' c') (g' : K.Hom2 a' b')
    (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') :
    HEq (K.vcomp f g) (K.vcomp f' g') := by
  subst ha hb hc; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl

private theorem s2_hcomp_heq_congr (K : Strict2Cat) {X Y Z : K.Obj}
    {f₁ f₂ f₁' f₂' : K.Hom Y Z} {g₁ g₂ g₁' g₂' : K.Hom X Y}
    (α : K.Hom2 f₁ f₂) (β : K.Hom2 g₁ g₂)
    (α' : K.Hom2 f₁' f₂') (β' : K.Hom2 g₁' g₂')
    (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂')
    (hα : HEq α α') (hβ : HEq β β') :
    HEq (K.hcomp α β) (K.hcomp α' β') := by
  subst hf₁ hf₂ hg₁ hg₂; cases eq_of_heq hα; cases eq_of_heq hβ; exact HEq.rfl

private theorem s2_functor_mapHom2_heq_congr {A B : Strict2Cat} (F : Strict2Functor A B)
    {X Y : A.Obj} {f₁ f₂ f₁' f₂' : A.Hom X Y}
    (α : A.Hom2 f₁ f₂) (α' : A.Hom2 f₁' f₂')
    (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (hα : HEq α α') :
    HEq (F.mapHom2 α) (F.mapHom2 α') := by
  subst hf₁ hf₂; cases eq_of_heq hα; exact HEq.rfl

private theorem s2_eqToHom₂_heq_id (K : Strict2Cat) {X Y : K.Obj}
    {f g : K.Hom X Y} (h : f = g) :
    HEq (K.eqToHom₂ h) (K.id₂ f) := by
  cases h; exact HEq.rfl

private theorem s2_eqToHom₂_eqToHom₂_heq (K : Strict2Cat) {X Y : K.Obj}
    {f g f' g' : K.Hom X Y} (h₁ : f = g) (h₂ : f' = g')
    (hf : f = f') (hg : g = g') :
    HEq (K.eqToHom₂ h₁) (K.eqToHom₂ h₂) := by
  subst hf hg; cases h₁; exact HEq.rfl

private theorem cubeEdgePhiComp_app_done {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b c : Δ.Obj} {G : Diag1Cell Δ b c} {F : Diag1Cell Δ a b}
    (φG : CubePhi (cubeEdgeSpec e₁ e₂ σ) G)
    (φF : CubePhi (cubeEdgeSpec e₁ e₂ σ) F)
    (x : (Δ.K a z).Obj)
    (hMid :
      (Δ.K c z').comp₁ ((G.app z').mapHom ((F.nat e₂).app x))
          ((((cubeEdgeSpec e₁ e₂ σ).σ b).whiskerL (G.app z') |>.vcomp ((cubeEdgeSpec e₁ e₂ σ).nat₁ G)).app
            ((F.app z).mapObj x)) =
        (Δ.K c z').comp₁
          ((G.app z').mapHom
            ((((cubeEdgeSpec e₁ e₂ σ).nat₂ F).vcomp (((cubeEdgeSpec e₁ e₂ σ).σ b).whiskerR (F.app z))).app x))
          ((G.nat e₁).app ((F.app z).mapObj x))) :
    let K := Δ.K c z'
    HEq ((cubeEdgePhiComp e₁ e₂ σ φG φF).app x)
      (K.vcomp
        (K.hcomp ((G.app z').mapHom2 (φF.app x)) (K.id₂ ((G.nat e₁).app ((F.app z).mapObj x))))
        (K.vcomp (K.eqToHom₂ hMid)
          (K.hcomp (K.id₂ ((G.app z').mapHom ((F.nat e₂).app x))) (φG.app ((F.app z).mapObj x))))) := by
  let K := Δ.K c z'
  have hStrip7 : ∀ {X Y Z W : K.Obj}
      {p0 p7 : K.Hom X W}
      {a1 a2 b1 b2 : K.Hom Z W} {u : K.Hom X Z}
      {v : K.Hom Y W} {c1 c2 d1 d2 : K.Hom X Y}
      (α : K.Hom2 a1 a2) (β : K.Hom2 c1 c2)
      (m1 : K.Hom2 (K.comp₁ b2 u) p0) (m2 : K.Hom2 a2 b2) (m3 : K.Hom2 b1 a1)
      (m4 : K.Hom2 (K.comp₁ v d2) (K.comp₁ b1 u))
      (m5 : K.Hom2 c2 d2) (m6 : K.Hom2 d1 c1) (m7 : K.Hom2 p7 (K.comp₁ v d1))
      (e1 : K.comp₁ b2 u = p0) (e2 : a2 = b2) (e3 : b1 = a1) (e4 : K.comp₁ v d2 = K.comp₁ b1 u)
      (e5 : c2 = d2) (e6 : d1 = c1) (e7 : p7 = K.comp₁ v d1)
      (h2 : K.comp₁ v c2 = K.comp₁ a1 u),
      m1 = K.eqToHom₂ e1 → m2 = K.eqToHom₂ e2 → m3 = K.eqToHom₂ e3 →
      m4 = K.eqToHom₂ e4 → m5 = K.eqToHom₂ e5 → m6 = K.eqToHom₂ e6 → m7 = K.eqToHom₂ e7 →
      HEq (K.vcomp m1
        (K.vcomp (K.hcomp (K.vcomp m2 (K.vcomp α m3)) (K.id₂ u))
          (K.vcomp m4
            (K.vcomp (K.hcomp (K.id₂ v) (K.vcomp m5 (K.vcomp β m6))) m7))))
        (K.vcomp (K.hcomp α (K.id₂ u)) (K.vcomp (K.eqToHom₂ h2) (K.hcomp (K.id₂ v) β))) := by
    intro X Y Z W p0 p7 a1 a2 b1 b2 u v c1 c2 d1 d2 α β
      m1 m2 m3 m4 m5 m6 m7 e1 e2 e3 e4 e5 e6 e7 h2
      hm1 hm2 hm3 hm4 hm5 hm6 hm7
    subst hm1 hm2 hm3 hm4 hm5 hm6 hm7
    cases e1; cases e2; cases e3; cases e5; cases e6; cases e7
    simp only [s2_eqToHom₂_refl_done, K.id_vcomp, K.vcomp_id]
    exact HEq.rfl
  dsimp only [cubeEdgePhiComp, CubePhi, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
    Strict2Mod.id, Strict2Mod.whiskerL, Strict2Mod.whiskerR]
  exact hStrip7 ((G.app z').mapHom2 (φF.app x)) (φG.app ((F.app z).mapObj x))
    _ _ _ _ _ _ _
    (K.assoc₁ _ _ _) ((G.app z').map_comp₁ _ _) (((G.app z').map_comp₁ _ _).symm)
    (K.assoc₁ _ _ _).symm rfl rfl (K.assoc₁ _ _ _) hMid
    rfl rfl rfl rfl rfl rfl rfl

private theorem diag_s2TransportHom_natHom_heq {Δ : DiagData} {a b : Δ.Obj}
    {F₁ F₂ G₁ G₂ : Diag1Cell Δ a b} (h₁ : F₁ = F₂) (h₂ : G₁ = G₂)
    (θ : Diag2Cell F₂ G₂) (z : Δ.I) {x y : (Δ.K a z).Obj} (u : (Δ.K a z).Hom x y) :
    HEq (((s2TransportHom ((diagramGray Δ).hom a b) h₁ h₂ θ).app z).natHom u)
      ((θ.app z).natHom u) := by
  cases h₁; cases h₂; exact HEq.rfl

private theorem s2_psnat_whiskerL_natHom_heq {A B C : Strict2Cat}
    (G : Strict2Functor B C) {F₁ F₂ : Strict2Functor A B}
    (η : Strict2PsNat F₁ F₂) {x y : A.Obj} (u : A.Hom x y) :
    HEq ((η.whiskerL G).natHom u) (G.mapHom2 (η.natHom u)) := by
  dsimp only [Strict2PsNat.whiskerL]
  exact (s2_heq_eqToHom₂_left C _ _).trans (s2_heq_eqToHom₂_right C _ _)

private theorem pullbackGray_whiskerL₂_natHom_heq {Δ : DiagData}
    (D : GrayPullbackData (diagramGray Δ)) {a c b : Δ.Obj}
    (q : D.Hom₁ c b) {p₁ p₂ : D.Hom₁ a c}
    (θ : Diag2Cell (D.eval p₁) (D.eval p₂))
    (z : Δ.I) {x y : (Δ.K a z).Obj} (u : (Δ.K a z).Hom x y) :
    HEq ((((pullbackGray (diagramGray Δ) D).whiskerL₂ q θ).app z).natHom u)
      (((D.eval q).app z).mapHom2 ((θ.app z).natHom u)) :=
  (diag_s2TransportHom_natHom_heq (D.eval_comp q p₁) (D.eval_comp q p₂)
    (Diag2Cell.whiskerL (D.eval q) θ) z u).trans
    (s2_psnat_whiskerL_natHom_heq ((D.eval q).app z) (θ.app z) u)

private theorem gpsRawGray_whiskerL₂_cons_natHom_heq (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) {p q : Path₁ T a c} (θ : Diag2Cell (eval1G T p) (eval1G T q))
    (z : T.Obj) {k k' : T.Hom₁ z a} (u : (strictifyBicat (T.hom z a)).Hom k k') :
    HEq ((((gpsRawGray T).whiskerL₂ (.cons f .nil) θ).app z).natHom u)
      (((y₁ T f).app z).mapHom2 ((θ.app z).natHom u)) := by
  dsimp only [gpsRawGray]
  exact pullbackGray_whiskerL₂_natHom_heq (gpsPullbackData T) (.cons f .nil) θ z u

private theorem stLeftUnitTo_natHom_single (T : GPSTricategory) (a z : T.Obj)
    {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k') :
    HEq (((stLeftUnitTo T a).val.app z).natHom (.cons Φ .nil))
      (lift2 (T.hom z a) (T.leftUnitorNat Φ)) :=
  (diag_s2TransportHom_natHom_heq (Δ := gpsDiagData T) rfl
    (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag2Cell.whiskerR (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a)) z (.cons Φ .nil)).trans
    (heq_of_eq (lUnitApp_natHom_single T a z Φ))

private theorem gpsBinAssocPsNat_natHom_eq_gpsNat2CellMod (T : GPSTricategory)
    {a c b : T.Obj} (f : T.Hom₁ c b) (g : T.Hom₁ a c) (z : T.Obj)
    {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k') :
    (gpsBinAssocPsNat T z f g).natHom Φ = (gpsNat2CellMod T z a c b f Φ).app g := rfl

private theorem diag2Cell_eq_natHom_heq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {θ₁ θ₂ : Diag2Cell F G} (h : θ₁ = θ₂)
    (z : Δ.I) {x y : (Δ.K a z).Obj} (u : (Δ.K a z).Hom x y) :
    HEq ((θ₁.app z).natHom u) ((θ₂.app z).natHom u) := by
  cases h; exact HEq.rfl

private theorem diag2Cell_whiskerR_id_natHom_heq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} (θ : Diag2Cell F G) (z : Δ.I)
    {x y : (Δ.K a z).Obj} (u : (Δ.K a z).Hom x y) :
    HEq (((Diag2Cell.whiskerR θ (Diag1Cell.id Δ a)).app z).natHom u)
      ((θ.app z).natHom u) := HEq.rfl

private theorem stBinCompTo_val (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (g : T.Hom₁ a c) :
    (stBinCompTo T f g).val =
      s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) rfl
        (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)) := rfl

private theorem stBinCompTo_natHom_single_raw (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (g : T.Hom₁ a c)
    (B : Diag2Cell (eval1G T (.cons (T.comp₁ f g) .nil)) (eval1G T (.cons f (.cons g .nil))))
    (hB : B = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) rfl
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)))
    (z : T.Obj) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k') :
    HEq ((B.app z).natHom (.cons Φ .nil))
      ((gpsNat2CellPhi_y1 T z a Φ f).app g) := by
  have h1a := diag2Cell_eq_natHom_heq (Δ := gpsDiagData T) hB z (.cons Φ .nil)
  have h1b := diag_s2TransportHom_natHom_heq (Δ := gpsDiagData T) rfl
    (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)) z (.cons Φ .nil)
  have h1c := diag2Cell_whiskerR_id_natHom_heq (Δ := gpsDiagData T) (binCompRaw T f g) z (.cons Φ .nil)
  have h1 := (h1a.trans h1b).trans h1c
  have h2 : ((binCompRaw T f g).app z).natHom (.cons Φ .nil) =
      lift2 (T.hom z b) ((gpsBinAssocPsNat T z f g).natHom Φ) :=
    binCompApp_natHom_single T f g z Φ
  have h3 : (gpsNat2CellPhi_y1 T z a Φ f).app g =
      lift2 (T.hom z b) ((gpsNat2CellMod T z a c b f Φ).app g) :=
    gpsNat2CellPhi_y1_app T z a c b Φ f g
  have h23 : lift2 (T.hom z b) ((gpsBinAssocPsNat T z f g).natHom Φ) =
      lift2 (T.hom z b) ((gpsNat2CellMod T z a c b f Φ).app g) :=
    congrArg (lift2 (T.hom z b)) (gpsBinAssocPsNat_natHom_eq_gpsNat2CellMod T f g z Φ)
  exact h1.trans (heq_of_eq (h2.trans (h23.trans h3.symm)))

private theorem cubeEdgePhiId_app_heq {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂)) (a : Δ.Obj) (x : (Δ.K a z).Obj) :
    HEq ((cubeEdgePhiId e₁ e₂ σ a).app x) ((Δ.K a z').id₂ ((σ a).app x)) := by
  refine (s2_eqToHom₂_heq_id (Δ.K a z') _).trans ?_
  change HEq ((Δ.K a z').id₂ ((Δ.K a z').comp₁ ((Δ.K a z').id₁ _) ((σ a).app x))) _
  rw [(Δ.K a z').id_comp₁]

private theorem s2_psnat_vcomp_natHom_heq {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (η : Strict2PsNat G H) (θ : Strict2PsNat F G) {x y : A.Obj} (u : A.Hom x y) :
    HEq ((η.vcomp θ).natHom u)
      (B.vcomp
        (B.hcomp (η.natHom u) (B.id₂ (θ.app x)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (η.app y) (G.mapHom u) (θ.app x)).symm)
          (B.hcomp (B.id₂ (η.app y)) (θ.natHom u)))) := by
  dsimp only [Strict2PsNat.vcomp]
  exact (s2_heq_eqToHom₂_left B _ _).trans
    (s2_vcomp_heq_congr B _ _ _ _ (B.assoc₁ _ _ _) rfl rfl HEq.rfl
      (s2_vcomp_heq_congr B _ _ _ _ (B.assoc₁ _ _ _) rfl rfl HEq.rfl
        (s2_heq_eqToHom₂_right B _ _)))

private theorem diag2Cell_vcomp_natHom_heq_of_eq {Δ : DiagData} {a b : Δ.Obj}
    {F G H : Diag1Cell Δ a b} {α : Diag2Cell F H} (η : Diag2Cell G H) (θ : Diag2Cell F G)
    (h : α = Diag2Cell.vcomp η θ)
    (z : Δ.I) {x y : (Δ.K a z).Obj} (u : (Δ.K a z).Hom x y) :
    HEq ((α.app z).natHom u)
      ((Δ.K b z).vcomp
        ((Δ.K b z).hcomp ((η.app z).natHom u) ((Δ.K b z).id₂ ((θ.app z).app x)))
        ((Δ.K b z).vcomp ((Δ.K b z).eqToHom₂ ((Δ.K b z).assoc₁ ((η.app z).app y) ((G.app z).mapHom u) ((θ.app z).app x)).symm)
          ((Δ.K b z).hcomp ((Δ.K b z).id₂ ((η.app z).app y)) ((θ.app z).natHom u)))) := by
  subst h
  exact s2_psnat_vcomp_natHom_heq (η.app z) (θ.app z) u

private theorem s2_functor_map_2step {A B : Strict2Cat} (F : Strict2Functor A B)
    {X₀ X₁ X₂ X₃ : A.Obj}
    {u' : A.Hom X₂ X₃} {u : A.Hom X₁ X₃} {v : A.Hom X₁ X₂} {uv : A.Hom X₁ X₃}
    {w₁ : A.Hom X₀ X₁} {p₂ : A.Hom X₀ X₂}
    (α : A.Hom2 uv u) (β : A.Hom2 p₂ (A.comp₁ v w₁))
    (h1 : A.comp₁ u' (A.comp₁ v w₁) = A.comp₁ uv w₁)
    (h2 : B.comp₁ (F.mapHom u') (F.mapHom (A.comp₁ v w₁)) = B.comp₁ (F.mapHom uv) (F.mapHom w₁)) :
    HEq
      (F.mapHom2
        (A.vcomp
          (A.hcomp α (A.id₂ w₁))
          (A.vcomp (A.eqToHom₂ h1) (A.hcomp (A.id₂ u') β))))
      (B.vcomp
        (B.hcomp (F.mapHom2 α) (B.id₂ (F.mapHom w₁)))
        (B.vcomp (B.eqToHom₂ h2) (B.hcomp (B.id₂ (F.mapHom u')) (F.mapHom2 β)))) := by
  have hE : ∀ {P Q : A.Obj} {x₁ x₂ : A.Hom P Q} (h : x₁ = x₂),
      F.mapHom2 (A.eqToHom₂ h) = B.eqToHom₂ (congrArg F.mapHom h) := by
    intro P Q x₁ x₂ h; cases h; exact F.map_id₂ x₁
  rw [F.map_vcomp, F.map_vcomp]
  refine s2_vcomp_heq_congr B _ _ _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _) (F.map_comp₁ _ _) ?_ ?_
  · rw [F.map_hcomp, F.map_id₂]
    exact (s2_heq_eqToHom₂_left B _ _).trans (s2_heq_eqToHom₂_right B _ _)
  · refine s2_vcomp_heq_congr B _ _ _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _) (F.map_comp₁ _ _) ?_ ?_
    · rw [hE]
      exact s2_eqToHom₂_eqToHom₂_heq B _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _)
    · rw [F.map_hcomp, F.map_id₂]
      exact (s2_heq_eqToHom₂_left B _ _).trans (s2_heq_eqToHom₂_right B _ _)

private theorem s2_hcomp_vcomp_idR (K : Strict2Cat) {X Y Z : K.Obj}
    {f₁ f₂ f₃ : K.Hom Y Z} (α : K.Hom2 f₂ f₃) (β : K.Hom2 f₁ f₂) (g : K.Hom X Y) :
    K.hcomp (K.vcomp α β) (K.id₂ g) = K.vcomp (K.hcomp α (K.id₂ g)) (K.hcomp β (K.id₂ g)) := by
  rw [K.interchange, K.id_vcomp]

private theorem s2_hcomp_vcomp_idL (K : Strict2Cat) {X Y Z : K.Obj}
    (f : K.Hom Y Z) {g₁ g₂ g₃ : K.Hom X Y} (α : K.Hom2 g₂ g₃) (β : K.Hom2 g₁ g₂) :
    K.hcomp (K.id₂ f) (K.vcomp α β) = K.vcomp (K.hcomp (K.id₂ f) α) (K.hcomp (K.id₂ f) β) := by
  rw [K.interchange, K.id_vcomp]

private theorem s2_hcomp_assoc_eq (K : Strict2Cat) {f g h k : K.Obj}
    {γ₁ γ₂ : K.Hom h k} {β₁ β₂ : K.Hom g h} {α₁ α₂ : K.Hom f g}
    (Θ : K.Hom2 γ₁ γ₂) (Ψ : K.Hom2 β₁ β₂) (Φ : K.Hom2 α₁ α₂) :
    K.hcomp (K.hcomp Θ Ψ) Φ =
      K.vcomp (K.eqToHom₂ (K.assoc₁ γ₂ β₂ α₂).symm)
        (K.vcomp (K.hcomp Θ (K.hcomp Ψ Φ)) (K.eqToHom₂ (K.assoc₁ γ₁ β₁ α₁))) := by
  have h := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ γ₂ β₂ α₂).symm)) (K.hcomp_assoc Θ Ψ Φ)
  rw [← K.vcomp_assoc, s2_eqToHom₂_symm_left, K.id_vcomp] at h
  exact h

private theorem s2_hcomp_eqToHom₂_left (K : Strict2Cat) {X Y Z : K.Obj}
    {f₁ f₂ : K.Hom Y Z} (h : f₁ = f₂) (g : K.Hom X Y) :
    K.hcomp (K.eqToHom₂ h) (K.id₂ g) = K.eqToHom₂ (congrArg (fun t => K.comp₁ t g) h) := by
  cases h; exact K.hcomp_id _ _

private theorem s2_hcomp_eqToHom₂_right (K : Strict2Cat) {X Y Z : K.Obj}
    (f : K.Hom Y Z) {g₁ g₂ : K.Hom X Y} (h : g₁ = g₂) :
    K.hcomp (K.id₂ f) (K.eqToHom₂ h) = K.eqToHom₂ (congrArg (K.comp₁ f) h) := by
  cases h; exact K.hcomp_id _ _



/-- Pure `Strict2Cat` algebraic step for `stCounitApp_natHom_single`. -/
private theorem s2_counit_natHom_step (K : Strict2Cat)
    {X₀ X₁ X₂ X₃ X₄ X₅ : K.Obj}
    {u' : K.Hom X₄ X₅} {u : K.Hom X₃ X₅} {v : K.Hom X₃ X₄} {uv : K.Hom X₃ X₅}
    {w₁ : K.Hom X₁ X₃} {w₂ : K.Hom X₂ X₄} {r₁ : K.Hom X₁ X₂}
    {s₁ : K.Hom X₀ X₁}
    {p₁ : K.Hom X₂ X₅} {p₂ q₂ : K.Hom X₁ X₄} {p₃ : K.Hom X₀ X₂}
    (α : K.Hom2 uv u)
    (β : K.Hom2 p₂ q₂)
    (γ : K.Hom2 p₃ (K.comp₁ r₁ s₁))
    (h_uv : K.comp₁ u' v = uv)
    (h_p₁ : K.comp₁ u' w₂ = p₁)
    (h_p₂ : K.comp₁ w₂ r₁ = p₂)
    (h_q₂ : K.comp₁ v w₁ = q₂)
    (h_mid1 : K.comp₁ u' q₂ = K.comp₁ uv w₁)
    (h_mid2 : K.comp₁ p₁ (K.comp₁ r₁ s₁) = K.comp₁ (K.comp₁ u' p₂) s₁)
    (h_mid3 : K.comp₁ u' (K.comp₁ q₂ s₁) = K.comp₁ uv (K.comp₁ w₁ s₁))
    (h_mid4 : K.comp₁ w₂ (K.comp₁ r₁ s₁) = K.comp₁ p₂ s₁) :
    HEq
      (K.vcomp
        (K.hcomp
          (K.vcomp (K.hcomp α (K.id₂ w₁))
            (K.vcomp (K.eqToHom₂ h_mid1) (K.hcomp (K.id₂ u') β)))
          (K.id₂ s₁))
        (K.vcomp (K.eqToHom₂ h_mid2)
          (K.hcomp (K.id₂ p₁) γ)))
      (K.vcomp
        (K.hcomp α (K.id₂ (K.comp₁ w₁ s₁)))
        (K.vcomp (K.eqToHom₂ h_mid3)
          (K.hcomp (K.id₂ u')
            (K.vcomp (K.hcomp β (K.id₂ s₁))
              (K.vcomp (K.eqToHom₂ h_mid4) (K.hcomp (K.id₂ w₂) γ)))))) := by
  subst h_uv h_p₁ h_p₂ h_q₂
  rw [s2_hcomp_vcomp_idR, s2_hcomp_vcomp_idR, s2_hcomp_vcomp_idL, s2_hcomp_vcomp_idL]
  have hA1 : K.hcomp (K.hcomp α (K.id₂ w₁)) (K.id₂ s₁) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ u w₁ s₁).symm)
        (K.vcomp (K.hcomp α (K.id₂ (K.comp₁ w₁ s₁)))
          (K.eqToHom₂ (K.assoc₁ (K.comp₁ u' v) w₁ s₁))) := by
    have h := s2_hcomp_assoc_eq K α (K.id₂ w₁) (K.id₂ s₁)
    rw [K.hcomp_id] at h
    exact h
  have hA2 : K.hcomp (K.hcomp (K.id₂ u') β) (K.id₂ s₁) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ u' (K.comp₁ v w₁) s₁).symm)
        (K.vcomp (K.hcomp (K.id₂ u') (K.hcomp β (K.id₂ s₁)))
          (K.eqToHom₂ (K.assoc₁ u' (K.comp₁ w₂ r₁) s₁))) :=
    s2_hcomp_assoc_eq K (K.id₂ u') β (K.id₂ s₁)
  have hA3 : K.hcomp (K.id₂ (K.comp₁ u' w₂)) γ =
      K.vcomp (K.eqToHom₂ (K.assoc₁ u' w₂ (K.comp₁ r₁ s₁)).symm)
        (K.vcomp (K.hcomp (K.id₂ u') (K.hcomp (K.id₂ w₂) γ))
          (K.eqToHom₂ (K.assoc₁ u' w₂ p₃))) := by
    have h := s2_hcomp_assoc_eq K (K.id₂ u') (K.id₂ w₂) γ
    rw [K.hcomp_id] at h
    exact h
  rw [hA1, hA2, hA3, s2_hcomp_eqToHom₂_left, s2_hcomp_eqToHom₂_right]
  have hCollapse : ∀ {A B : K.Obj} {f₀ f₁ f₂ f₃ : K.Hom A B} (e₁ : f₂ = f₃) (e₂ : f₁ = f₂) (g : K.Hom2 f₀ f₁),
      K.vcomp (K.eqToHom₂ e₁) (K.vcomp (K.eqToHom₂ e₂) g) = K.vcomp (K.eqToHom₂ (e₂.trans e₁)) g := by
    intro A B f₀ f₁ f₂ f₃ e₁ e₂ g; cases e₁; cases e₂; rw [s2_eqToHom₂_refl_done, K.id_vcomp]
  simp only [K.vcomp_assoc, hCollapse]
  exact (s2_heq_eqToHom₂_left K _ _).trans
    (s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ _ _ _) rfl rfl HEq.rfl
      (s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ _ _ _) rfl rfl HEq.rfl
        (s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ _ _ _) rfl rfl HEq.rfl
          (s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ _ _ _) rfl rfl HEq.rfl
            (s2_heq_eqToHom₂_right K _ _)))))

private theorem stCounitApp_natHom_dom_eq (T : GPSTricategory) {a b : T.Obj}
    (p : Path₁ T a b) (z : T.Obj) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k') :
    let S := strictifyBicat (T.hom z b)
    S.comp₁ (((stCounitApp T p).val.app z).app k')
      (((eval1G T (.cons (((eval1G T p).app a).mapObj (T.id₁ a)) .nil)).app z).mapHom (.cons Φ .nil)) =
    S.comp₁ (((eval1G T p).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
      (S.comp₁ (((eval1G T p).nat k').app (T.id₁ a))
        (.cons (T.comp₂ (T.id₂ (((eval1G T p).app a).mapObj (T.id₁ a))) Φ) .nil)) :=
  (congrArg (fun w => (strictifyBicat (T.hom z b)).comp₁ w
      (.cons (T.comp₂ (T.id₂ (((eval1G T p).app a).mapObj (T.id₁ a))) Φ) .nil))
    (stCounitApp_app_eq T p z k')).trans ((strictifyBicat (T.hom z b)).assoc₁ _ _ _)

private theorem stCounitApp_natHom_cod_eq (T : GPSTricategory) {a b : T.Obj}
    (p : Path₁ T a b) (z : T.Obj) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k') :
    let S := strictifyBicat (T.hom z b)
    S.comp₁ (((eval1G T p).app z).mapHom (.cons Φ .nil))
      (((stCounitApp T p).val.app z).app k) =
    S.comp₁ (((eval1G T p).app z).mapHom (.cons Φ (.cons (T.leftUnitor₂ k) .nil)))
      (((eval1G T p).nat k).app (T.id₁ a)) :=
  (congrArg ((strictifyBicat (T.hom z b)).comp₁ (((eval1G T p).app z).mapHom (.cons Φ .nil)))
    (stCounitApp_app_eq T p z k)).trans
    (((strictifyBicat (T.hom z b)).assoc₁ _ _ _).symm.trans
      (congrArg (fun w => (strictifyBicat (T.hom z b)).comp₁ w (((eval1G T p).nat k).app (T.id₁ a)))
        (((eval1G T p).app z).map_comp₁ (.cons Φ .nil) (.cons (T.leftUnitor₂ k) .nil)).symm))

private theorem stCounitApp_natHom_single_cons_core (T : GPSTricategory) {a c' b' : T.Obj}
    (f : T.Hom₁ c' b') (p' : Path₁ T a c') (z : T.Obj) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k')
    {F M H : Diag1Cell (gpsDiagData T) a b'}
    (W : Diag2Cell M H)
    (B : Diag2Cell F M)
    (X : Diag2Cell F H)
    (hX : X = Diag2Cell.vcomp W B)
    (hF : F = eval1G T (.cons (T.comp₁ f (((eval1G T p').app a).mapObj (T.id₁ a))) .nil))
    (hM : M = eval1G T (.cons f (.cons (((eval1G T p').app a).mapObj (T.id₁ a)) .nil)))
    (hH : H = eval1G T (.cons f p'))
    (hL_full :
      let S := (gpsDiagData T).K b' z
      let Lf := (y₁ T f).app z
      HEq ((W.app z).natHom (.cons Φ .nil))
        (S.vcomp
          (S.hcomp (Lf.mapHom2 (((eval1G T p').app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ))))
            (S.id₂ (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a)))))
          (S.vcomp
            (S.eqToHom₂ (by
              have h1 := ((eval1G T p').app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
                (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
              exact (congrArg (S.comp₁ _) (Lf.map_comp₁ _ _)).trans
                ((S.assoc₁ _ _ _).symm.trans
                  (congrArg (fun w => S.comp₁ w _) ((Lf.map_comp₁ _ _).symm.trans (congrArg Lf.mapHom h1.symm))))))
            (S.hcomp (S.id₂ (Lf.mapHom (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k') .nil))))
              (Lf.mapHom2 ((gpsNat2CellPhiPath T z a Φ p').app (T.id₁ a)))))))
    (hB : HEq B (s2TransportHom ((diagramGray (gpsDiagData T)).hom a b') rfl
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T (((eval1G T p').app a).mapObj (T.id₁ a))) (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f (((eval1G T p').app a).mapObj (T.id₁ a))) (Diag1Cell.id (gpsDiagData T) a))))
    (hAppL : HEq ((W.app z).app k')
      ((strictifyBicat (T.hom z b')).comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
        (((y₁ T f).app z).mapHom (((eval1G T p').nat k').app (T.id₁ a)))))
    (hAppLk : HEq ((W.app z).app k)
      ((strictifyBicat (T.hom z b')).comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k) .nil))
        (((y₁ T f).app z).mapHom (((eval1G T p').nat k).app (T.id₁ a)))))
    (hAppR : HEq ((B.app z).app k) (BicatPath1.cons (T.assoc₂ f (((eval1G T p').app a).mapObj (T.id₁ a)) k) BicatPath1.nil))
    (hAppRk' : HEq ((B.app z).app k') (BicatPath1.cons (T.assoc₂ f (((eval1G T p').app a).mapObj (T.id₁ a)) k') BicatPath1.nil)) :
    let S := strictifyBicat (T.hom z b')
    HEq ((X.app z).natHom (.cons Φ .nil))
      (S.vcomp
        (S.hcomp (((eval1G T (.cons f p')).app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
          (S.id₂ (((eval1G T (.cons f p')).nat k).app (T.id₁ a))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := ((eval1G T (.cons f p')).app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
              (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
            exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
          (S.hcomp (S.id₂ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
            ((gpsNat2CellPhiPath T z a Φ (.cons f p')).app (T.id₁ a))))) := by
  subst hX hF hM hH
  have hR_nat := stBinCompTo_natHom_single_raw T f (((eval1G T p').app a).mapObj (T.id₁ a)) B (eq_of_heq hB) z Φ
  replace hAppL := eq_of_heq hAppL
  replace hAppLk := eq_of_heq hAppLk
  replace hAppR := eq_of_heq hAppR
  replace hAppRk' := eq_of_heq hAppRk'
  let S := strictifyBicat (T.hom z b')
  let Lf := (y₁ T f).app z
  let ep := ((eval1G T p').app a).mapObj (T.id₁ a)
  refine (s2_psnat_vcomp_natHom_heq (W.app z) (B.app z) (.cons Φ .nil)).trans ?_
  have hDomL : S.comp₁ ((W.app z).app k')
        (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)) =
      S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
        (Lf.mapHom ((strictifyBicat (T.hom z c')).comp₁ (((eval1G T p').nat k').app (T.id₁ a))
          (.cons (T.comp₂ (T.id₂ ep) Φ) .nil))) :=
    (congrArg (fun w => S.comp₁ w (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil))) hAppL).trans
      ((S.assoc₁ _ _ _).trans
        (congrArg (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
          (Lf.map_comp₁ (((eval1G T p').nat k').app (T.id₁ a)) (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)).symm))
  have hCodL : S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons Φ .nil))
        ((W.app z).app k) =
      S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons Φ (.cons (T.leftUnitor₂ k) .nil)))
        (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a))) :=
    (congrArg (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons Φ .nil))) hAppLk).trans
      ((S.assoc₁ _ _ _).symm.trans
        (congrArg (fun w => S.comp₁ w (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a))))
          (((eval1G T (.cons f p')).app z).map_comp₁ (.cons Φ .nil) (.cons (T.leftUnitor₂ k) .nil)).symm))
  have hMid1_eq : S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
        (Lf.mapHom ((strictifyBicat (T.hom z c')).comp₁ (((eval1G T p').app z).mapHom (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
          (((eval1G T p').nat k).app (T.id₁ a)))) =
      S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)))
        (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a))) :=
    (congrArg (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
      (Lf.map_comp₁ (((eval1G T p').app z).mapHom (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
        (((eval1G T p').nat k).app (T.id₁ a)))).trans
      ((S.assoc₁ _ _ _).symm.trans
        (congrArg (fun w => S.comp₁ w (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a))))
          (((eval1G T (.cons f p')).app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
            (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)).symm))
  have hMid2_eq : S.comp₁ (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
          (Lf.mapHom (((eval1G T p').nat k').app (T.id₁ a))))
        (S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)) (.cons (T.assoc₂ f ep k) .nil)) =
      S.comp₁ (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
          (Lf.mapHom ((strictifyBicat (T.hom z c')).comp₁ (((eval1G T p').nat k').app (T.id₁ a))
            (.cons (T.comp₂ (T.id₂ ep) Φ) .nil))))
        (.cons (T.assoc₂ f ep k) .nil) :=
    (S.assoc₁ _ _ _).symm.trans
      (congrArg (fun w => S.comp₁ w (.cons (T.assoc₂ f ep k) .nil))
        ((S.assoc₁ _ _ _).trans
          (congrArg (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
            (Lf.map_comp₁ (((eval1G T p').nat k').app (T.id₁ a)) (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)).symm)))
  have hMid3_eq : S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
        (S.comp₁ (Lf.mapHom ((strictifyBicat (T.hom z c')).comp₁ (((eval1G T p').app z).mapHom (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
          (((eval1G T p').nat k).app (T.id₁ a)))) (.cons (T.assoc₂ f ep k) .nil)) =
      S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)))
        (S.comp₁ (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a))) (.cons (T.assoc₂ f ep k) .nil)) :=
    (S.assoc₁ _ _ _).symm.trans
      ((congrArg (fun w => S.comp₁ w (.cons (T.assoc₂ f ep k) .nil)) hMid1_eq).trans (S.assoc₁ _ _ _))
  have hMid4_eq : S.comp₁ (Lf.mapHom (((eval1G T p').nat k').app (T.id₁ a)))
        (S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)) (.cons (T.assoc₂ f ep k) .nil)) =
      S.comp₁ (Lf.mapHom ((strictifyBicat (T.hom z c')).comp₁ (((eval1G T p').nat k').app (T.id₁ a))
          (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)))
        (.cons (T.assoc₂ f ep k) .nil) :=
    (S.assoc₁ _ _ _).symm.trans
      (congrArg (fun w => S.comp₁ w (.cons (T.assoc₂ f ep k) .nil))
        (Lf.map_comp₁ (((eval1G T p').nat k').app (T.id₁ a)) (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)).symm)
  have hSrcR : S.comp₁ ((B.app z).app k')
        (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil) =
      S.comp₁ (.cons (T.assoc₂ f ep k') .nil)
        (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil) :=
    congrArg (fun w => S.comp₁ w (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil)) hAppRk'
  have hCodR : S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil))
        ((B.app z).app k) =
      S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil))
        (.cons (T.assoc₂ f ep k) .nil) :=
    congrArg (S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil))) hAppR
  have hSrcFull : S.comp₁ ((W.app z).app k')
        (S.comp₁ ((B.app z).app k') (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil)) =
      S.comp₁ (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
        (Lf.mapHom (((eval1G T p').nat k').app (T.id₁ a))))
        (S.comp₁ (.cons (T.assoc₂ f ep k') .nil) (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil)) :=
    (congrArg (fun w => S.comp₁ w (S.comp₁ ((B.app z).app k') (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil))) hAppL).trans
      (congrArg (S.comp₁ _) hSrcR)
  have hMidL : S.comp₁ ((W.app z).app k')
        (S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)) ((B.app z).app k)) =
      S.comp₁ (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
        (Lf.mapHom (((eval1G T p').nat k').app (T.id₁ a))))
        (S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)) (.cons (T.assoc₂ f ep k) .nil)) :=
    (congrArg (fun w => S.comp₁ w (S.comp₁ (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)) ((B.app z).app k))) hAppL).trans
      (congrArg (S.comp₁ _) hCodR)
  have hMidR : S.comp₁ (S.comp₁ ((W.app z).app k')
        (Lf.mapHom (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)))
        ((B.app z).app k) =
      S.comp₁ (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))
        (Lf.mapHom ((strictifyBicat (T.hom z c')).comp₁ (((eval1G T p').nat k').app (T.id₁ a))
          (.cons (T.comp₂ (T.id₂ ep) Φ) .nil))))
        (.cons (T.assoc₂ f ep k) .nil) :=
    (congrArg (fun w => S.comp₁ w ((B.app z).app k)) hDomL).trans
      (congrArg (S.comp₁ _) hAppR)
  have hCodFull : S.comp₁ (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons Φ .nil))
        ((W.app z).app k))
        ((B.app z).app k) =
      S.comp₁ (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons Φ (.cons (T.leftUnitor₂ k) .nil)))
        (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a))))
        (.cons (T.assoc₂ f ep k) .nil) :=
    (congrArg (fun w => S.comp₁ w ((B.app z).app k)) hCodL).trans
      (congrArg (S.comp₁ _) hAppR)
  have hStep := s2_counit_natHom_step S
    (((eval1G T (.cons f p')).app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
    (Lf.mapHom2 ((gpsNat2CellPhiPath T z a Φ p').app (T.id₁ a)))
    ((gpsNat2CellPhi_y1 T z a Φ f).app ep)
    (((eval1G T (.cons f p')).app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
      (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)).symm
    rfl
    (Lf.map_comp₁ (((eval1G T p').nat k').app (T.id₁ a)) (.cons (T.comp₂ (T.id₂ ep) Φ) .nil)).symm
    (Lf.map_comp₁ (((eval1G T p').app z).mapHom (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
      (((eval1G T p').nat k).app (T.id₁ a))).symm
    hMid1_eq hMid2_eq hMid3_eq hMid4_eq
  refine HEq.trans ?_ (hStep.trans ?_)
  · refine s2_vcomp_heq_congr S _ _ _ _ hSrcFull hMidR hCodFull ?_ ?_
    · exact s2_hcomp_heq_congr S _ _ _ _ hDomL hCodL hAppR hAppR hL_full (by rw [hAppR]; exact HEq.rfl)
    · refine s2_vcomp_heq_congr S _ _ _ _ hSrcFull hMidL hMidR ?_ ?_
      · exact s2_eqToHom₂_eqToHom₂_heq S _ _ hMidL hMidR
      · exact s2_hcomp_heq_congr S _ _ _ _ hAppL hAppL hSrcR hCodR (by rw [hAppL]; exact HEq.rfl) hR_nat
  have hPhiCons := cubeEdgePhiComp_app_done (Δ := gpsDiagData T) k k'
    (fun c => strictifyPsNat (gpsCompR₂ T z a c Φ))
    (G := y₁ T f) (F := eval1G T p')
    (gpsNat2CellPhi_y1 T z a Φ f) (gpsNat2CellPhiPath T z a Φ p') (T.id₁ a)
    hMid4_eq
  have hSrcPhi :
      S.comp₁ (Lf.mapHom (((eval1G T p').nat k').app (T.id₁ a)))
        (S.comp₁ (.cons (T.assoc₂ f ep k') .nil) (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil)) =
      S.comp₁ (S.comp₁ (Lf.mapHom (((eval1G T p').nat k').app (T.id₁ a))) (.cons (T.assoc₂ f ep k') .nil))
        (.cons (T.comp₂ (T.id₂ (T.comp₁ f ep)) Φ) .nil) :=
    (S.assoc₁ _ _ _).symm
  have hCodPhi :
      S.comp₁
        (Lf.mapHom ((strictifyBicat (T.hom z c')).comp₁
          (((eval1G T p').app z).mapHom (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
          (((eval1G T p').nat k).app (T.id₁ a))))
        (.cons (T.assoc₂ f ep k) .nil) =
      S.comp₁
        (((eval1G T (.cons f p')).app z).mapHom (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
        (S.comp₁ (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a))) (.cons (T.assoc₂ f ep k) .nil)) :=
    (congrArg (fun w => S.comp₁ w (.cons (T.assoc₂ f ep k) .nil))
      (Lf.map_comp₁ (((eval1G T p').app z).mapHom (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
        (((eval1G T p').nat k).app (T.id₁ a)))).trans (S.assoc₁ _ _ _)
  have hSrcGoal := congrArg (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))) hSrcPhi
  have hCodGoal := congrArg (S.comp₁ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil))) hCodPhi
  exact s2_vcomp_heq_congr S _ _ _ _ hSrcGoal rfl rfl HEq.rfl
    (s2_vcomp_heq_congr S _ _ _ _ hSrcGoal hCodGoal rfl
      (s2_eqToHom₂_eqToHom₂_heq S _ _ hCodGoal rfl)
      (s2_hcomp_heq_congr S _ _ _ _ rfl rfl hSrcPhi hCodPhi HEq.rfl hPhiCons.symm))

private theorem stCounitApp_natHom_single_cons_hL (T : GPSTricategory) {a c' b' : T.Obj}
    (f : T.Hom₁ c' b') (p' : Path₁ T a c') (z : T.Obj) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k')
    (ih :
      let S' := strictifyBicat (T.hom z c')
      HEq (((stCounitApp T p').val.app z).natHom (.cons Φ .nil))
        (S'.vcomp
          (S'.hcomp (((eval1G T p').app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
            (S'.id₂ (((eval1G T p').nat k).app (T.id₁ a))))
          (S'.vcomp
            (S'.eqToHom₂ (by
              have h1 := ((eval1G T p').app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
                (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
              exact (S'.assoc₁ _ _ _).symm.trans (congrArg (fun w => S'.comp₁ w _) h1.symm)))
            (S'.hcomp (S'.id₂ (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
              ((gpsNat2CellPhiPath T z a Φ p').app (T.id₁ a)))))) :
    let S := (gpsDiagData T).K b' z
    let Lf := (y₁ T f).app z
    HEq ((((gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val).app z).natHom (.cons Φ .nil))
      (S.vcomp
        (S.hcomp (Lf.mapHom2 (((eval1G T p').app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ))))
          (S.id₂ (Lf.mapHom (((eval1G T p').nat k).app (T.id₁ a)))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := ((eval1G T p').app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
              (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
            exact (congrArg (S.comp₁ _) (Lf.map_comp₁ _ _)).trans
              ((S.assoc₁ _ _ _).symm.trans
                (congrArg (fun w => S.comp₁ w _) ((Lf.map_comp₁ _ _).symm.trans (congrArg Lf.mapHom h1.symm))))))
          (S.hcomp (S.id₂ (Lf.mapHom (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k') .nil))))
            (Lf.mapHom2 ((gpsNat2CellPhiPath T z a Φ p').app (T.id₁ a)))))) := by
  let S := (gpsDiagData T).K b' z
  let Lf := (y₁ T f).app z
  have hL_nat := (gpsRawGray_whiskerL₂_cons_natHom_heq T f (stCounitApp T p').val z (.cons Φ .nil)).trans
    (s2_functor_mapHom2_heq_congr Lf _ _
      (stCounitApp_natHom_dom_eq T p' z Φ) (stCounitApp_natHom_cod_eq T p' z Φ) ih)
  have hLf_comp := s2_functor_map_2step
    (A := (gpsDiagData T).K c' z) (B := (gpsDiagData T).K b' z)
    (w₁ := ((eval1G T p').nat k).app (T.id₁ a))
    Lf
    (((eval1G T p').app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
    ((gpsNat2CellPhiPath T z a Φ p').app (T.id₁ a))
    (by
      have h1 := ((eval1G T p').app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
        (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
      exact ((strictifyBicat (T.hom z c')).assoc₁ _ _ _).symm.trans
        (congrArg (fun w => (strictifyBicat (T.hom z c')).comp₁ w _) h1.symm))
    (by
      have h1 := ((eval1G T p').app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
        (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
      exact (congrArg (S.comp₁ _) (Lf.map_comp₁ _ _)).trans
        ((S.assoc₁ _ _ _).symm.trans
          (congrArg (fun w => S.comp₁ w _) ((Lf.map_comp₁ _ _).symm.trans (congrArg Lf.mapHom h1.symm)))))
  exact hL_nat.trans hLf_comp

private theorem stCounitApp_natHom_single_cons (T : GPSTricategory) {a c' b' : T.Obj}
    (f : T.Hom₁ c' b') (p' : Path₁ T a c') (z : T.Obj) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k')
    (ih :
      let S' := strictifyBicat (T.hom z c')
      HEq (((stCounitApp T p').val.app z).natHom (.cons Φ .nil))
        (S'.vcomp
          (S'.hcomp (((eval1G T p').app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
            (S'.id₂ (((eval1G T p').nat k).app (T.id₁ a))))
          (S'.vcomp
            (S'.eqToHom₂ (by
              have h1 := ((eval1G T p').app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
                (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
              exact (S'.assoc₁ _ _ _).symm.trans (congrArg (fun w => S'.comp₁ w _) h1.symm)))
            (S'.hcomp (S'.id₂ (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
              ((gpsNat2CellPhiPath T z a Φ p').app (T.id₁ a)))))) :
    let S := strictifyBicat (T.hom z b')
    HEq (((stCounitApp T (.cons f p')).val.app z).natHom (.cons Φ .nil))
      (S.vcomp
        (S.hcomp (((eval1G T (.cons f p')).app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
          (S.id₂ (((eval1G T (.cons f p')).nat k).app (T.id₁ a))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := ((eval1G T (.cons f p')).app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
              (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
            exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
          (S.hcomp (S.id₂ (((eval1G T (.cons f p')).app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
            ((gpsNat2CellPhiPath T z a Φ (.cons f p')).app (T.id₁ a))))) := by
  let Lf := (y₁ T f).app z
  let ep := ((eval1G T p').app a).mapObj (T.id₁ a)
  exact stCounitApp_natHom_single_cons_core T f p' z Φ
    ((gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val)
    (stBinCompTo T f ep).val
    (stCounitApp T (.cons f p')).val
    (stCounitApp_cons_val T f p')
    rfl rfl rfl
    (stCounitApp_natHom_single_cons_hL T f p' z Φ ih)
    (heq_of_eq (stBinCompTo_val T f ep))
    (heq_of_eq ((gpsRawGray_whiskerL₂_cons_app_eq T f (stCounitApp T p').val z k').trans
      ((congrArg Lf.mapHom (stCounitApp_app_eq T p' z k')).trans (Lf.map_comp₁ _ _))))
    (heq_of_eq ((gpsRawGray_whiskerL₂_cons_app_eq T f (stCounitApp T p').val z k).trans
      ((congrArg Lf.mapHom (stCounitApp_app_eq T p' z k)).trans (Lf.map_comp₁ _ _))))
    (heq_of_eq (stBinCompTo_app_eq T f ep z k))
    (heq_of_eq (stBinCompTo_app_eq T f ep z k'))

/-- Inductive formula for `((stCounitApp T p).val.app z).natHom (.cons Φ .nil)` in terms of
`(gpsNat2CellPhiPath T z a Φ p).app (T.id₁ a)` and `T.leftUnitorNat Φ`. -/
theorem stCounitApp_natHom_single (T : GPSTricategory) {a b : T.Obj}
    (p : Path₁ T a b) (z : T.Obj) {k k' : T.Hom₁ z a} (Φ : T.Hom₂ k k') :
    let S := strictifyBicat (T.hom z b)
    HEq (((stCounitApp T p).val.app z).natHom (.cons Φ .nil))
      (S.vcomp
        (S.hcomp (((eval1G T p).app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
          (S.id₂ (((eval1G T p).nat k).app (T.id₁ a))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := ((eval1G T p).app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
              (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
            exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
          (S.hcomp (S.id₂ (((eval1G T p).app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
            ((gpsNat2CellPhiPath T z a Φ p).app (T.id₁ a))))) := by
  induction p with
  | nil =>
      let S := strictifyBicat (T.hom z a)
      refine (stLeftUnitTo_natHom_single T a z Φ).trans ?_
      have hId : HEq (S.hcomp (lift2 (T.hom z a) (T.leftUnitorNat Φ)) (S.id₂ .nil))
          (lift2 (T.hom z a) (T.leftUnitorNat Φ)) :=
        (s2_heq_eqToHom₂_left S _ _).symm.trans
          ((heq_of_eq (S.hcomp_id_right (lift2 (T.hom z a) (T.leftUnitorNat Φ)))).trans
            (s2_heq_eqToHom₂_right S _ _))
      have hPhiNil : HEq ((gpsNat2CellPhiPath T z a Φ .nil).app (T.id₁ a))
          (S.id₂ (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)) :=
        cubeEdgePhiId_app_heq (Δ := gpsDiagData T) k k'
          (fun c => strictifyPsNat (gpsCompR₂ T z a c Φ)) a (T.id₁ a)
      have hR : HEq
          (S.vcomp
            (S.hcomp (((eval1G T .nil).app z).mapHom2 (lift2 (T.hom z a) (T.leftUnitorNat Φ)))
              (S.id₂ (((eval1G T .nil).nat k).app (T.id₁ a))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := ((eval1G T .nil).app z).map_comp₁ (.cons (T.leftUnitor₂ k') .nil)
                  (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)
                exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
              (S.hcomp (S.id₂ (((eval1G T .nil).app z).mapHom (.cons (T.leftUnitor₂ k') .nil)))
                ((gpsNat2CellPhiPath T z a Φ .nil).app (T.id₁ a)))))
          (S.hcomp (lift2 (T.hom z a) (T.leftUnitorNat Φ)) (S.id₂ .nil)) := by
        have hSrcEq :
            S.comp₁ (.cons (T.leftUnitor₂ k') .nil)
              (S.comp₁ .nil (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)) =
            S.comp₁ (.cons (T.leftUnitor₂ k') (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)) .nil :=
          (S.comp₁_id _).symm
        refine (s2_vcomp_heq_congr S _ _
          (S.hcomp (lift2 (T.hom z a) (T.leftUnitorNat Φ)) (S.id₂ .nil))
          (S.id₂ (S.comp₁ (.cons (T.leftUnitor₂ k') (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil)) .nil))
          hSrcEq rfl rfl HEq.rfl ?_).trans (heq_of_eq (S.vcomp_id _))
        refine (s2_heq_eqToHom₂_left S _ _).trans ?_
        refine (s2_hcomp_heq_congr S _ _
          (S.id₂ (.cons (T.leftUnitor₂ k') .nil))
          (S.id₂ (.cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil))
          rfl rfl rfl (S.comp₁_id _) HEq.rfl hPhiNil).trans ?_
        rw [S.hcomp_id]
      exact hId.symm.trans hR.symm
  | cons f p' ih =>
      exact stCounitApp_natHom_single_cons T f p' z Φ ih

/-! ### Section 2a-ii: Pointwise `natInv` formula for `stCounitApp` -/

private theorem cubeCompSwap_app_done {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z)
    {a b c : Δ.Obj} (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b)
    (x : (Δ.K a z).Obj) :
    let K := Δ.K c z''
    let top := ((F.nat e').whiskerL (G.app z'')).whiskerR (Δ.D a e)
    let bot := ((G.nat e).whiskerR (F.app z)).whiskerL (Δ.D c e')
    HEq ((cubeCompSwap e' e G F).app x)
      (K.hcomp (K.id₂ (top.app x))
        (K.hcomp ((G.nat e').natInv ((F.nat e).app x))
          (K.id₂ (bot.app x)))) := by
  let K := Δ.K c z''
  have hStrip2 : ∀ {X Y : K.Obj} {p0 p1 a0 a1 : K.Hom X Y}
      (m : K.Hom2 a1 a0)
      (mT : K.Hom2 a0 p0) (mS : K.Hom2 p1 a1)
      (eT : a0 = p0) (eS : p1 = a1),
      mT = K.eqToHom₂ eT → mS = K.eqToHom₂ eS →
      HEq (K.vcomp mT (K.vcomp m mS)) m := by
    intro X Y p0 p1 a0 a1 m mT mS eT eS hmT hmS
    subst hmT hmS; cases eT; cases eS
    simp only [s2_eqToHom₂_refl_done, K.id_vcomp, K.vcomp_id]; exact HEq.rfl
  dsimp only [cubeCompSwap, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
    Strict2Mod.id, Strict2Mod.interInv]
  exact hStrip2 _ _ _ _ _ rfl rfl

private theorem cubeCompPhiComp_app_done {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} {G : Diag1Cell Δ b c} {F : Diag1Cell Δ a b}
    (φG : CubePhi (cubeCompSpec e' e e₁₂ σ) G)
    (φF : CubePhi (cubeCompSpec e' e e₁₂ σ) F)
    (x : (Δ.K a z).Obj)
    (hTop :
      (Δ.K c z'').comp₁
        ((G.app z'').mapHom ((((σ a).whiskerL (F.app z'')).vcomp ((cubeCompSpec e' e e₁₂ σ).nat₁ F)).app x))
        (((cubeCompSpec e' e e₁₂ σ).nat₁ G).app ((F.app z).mapObj x)) =
      (Δ.K c z'').comp₁
        (((σ a).whiskerL ((G.app z'').comp (F.app z''))).app x)
        ((Δ.K c z'').comp₁
          ((((cubeCompSpec e' e e₁₂ σ).nat₁ F).whiskerL (G.app z'')).app x)
          ((((cubeCompSpec e' e e₁₂ σ).nat₁ G).whiskerR (F.app z)).app x)))
    (hMid :
      (Δ.K c z'').comp₁
        (((cubeCompSpec e' e e₁₂ σ).nat₂ F).whiskerL (G.app z'') |>.app x)
        ((((σ b).whiskerL (G.app z'')).vcomp ((cubeCompSpec e' e e₁₂ σ).nat₁ G)).app ((F.app z).mapObj x)) =
      (Δ.K c z'').comp₁
        ((G.app z'').mapHom ((((cubeCompSpec e' e e₁₂ σ).nat₂ F).vcomp ((σ b).whiskerR (F.app z))).app x))
        (((cubeCompSpec e' e e₁₂ σ).nat₁ G).app ((F.app z).mapObj x))) :
    let K := Δ.K c z''
    let S := cubeCompSpec e' e e₁₂ σ
    HEq ((cubeCompPhiComp e' e e₁₂ σ φG φF).app x)
      (K.vcomp
        (K.hcomp (K.id₂ (((σ a).whiskerL ((G.app z'').comp (F.app z''))).app x))
          ((cubeCompSwap e' e G F).app x))
        (K.vcomp (K.eqToHom₂ hTop)
          (K.vcomp
            (K.hcomp ((G.app z'').mapHom2 (φF.app x)) (K.id₂ ((S.nat₁ G).app ((F.app z).mapObj x))))
            (K.vcomp (K.eqToHom₂ hMid)
              (K.hcomp (K.id₂ (((S.nat₂ F).whiskerL (G.app z'')).app x)) (φG.app ((F.app z).mapObj x))))))) := by
  let K := Δ.K c z''
  have hStrip7 : ∀ {X Y Z W : K.Obj} {p0 p7 : K.Hom X W}
      {a1 a2 b1 b2 : K.Hom Z W} {u : K.Hom X Z}
      {v : K.Hom Y W} {c1 c2 d1 d2 : K.Hom X Y}
      (α : K.Hom2 a1 a2) (β : K.Hom2 c1 c2)
      (m1 : K.Hom2 (K.comp₁ b2 u) p0) (m2 : K.Hom2 a2 b2) (m3 : K.Hom2 b1 a1)
      (m4 : K.Hom2 (K.comp₁ v d2) (K.comp₁ b1 u))
      (m5 : K.Hom2 c2 d2) (m6 : K.Hom2 d1 c1) (m7 : K.Hom2 p7 (K.comp₁ v d1))
      (e1 : K.comp₁ b2 u = p0) (e2 : a2 = b2) (e3 : b1 = a1) (e4 : K.comp₁ v d2 = K.comp₁ b1 u)
      (e5 : c2 = d2) (e6 : d1 = c1) (e7 : p7 = K.comp₁ v d1)
      (h1 : K.comp₁ a2 u = p0)
      (h2 : K.comp₁ v c2 = K.comp₁ a1 u),
      m1 = K.eqToHom₂ e1 → m2 = K.eqToHom₂ e2 → m3 = K.eqToHom₂ e3 →
      m4 = K.eqToHom₂ e4 → m5 = K.eqToHom₂ e5 → m6 = K.eqToHom₂ e6 → m7 = K.eqToHom₂ e7 →
      HEq (K.vcomp m1
        (K.vcomp (K.hcomp (K.vcomp m2 (K.vcomp α m3)) (K.id₂ u))
          (K.vcomp m4
            (K.vcomp (K.hcomp (K.id₂ v) (K.vcomp m5 (K.vcomp β m6))) m7))))
        (K.vcomp (K.eqToHom₂ h1)
          (K.vcomp (K.hcomp α (K.id₂ u)) (K.vcomp (K.eqToHom₂ h2) (K.hcomp (K.id₂ v) β)))) := by
    intro X Y Z W p0 p7 a1 a2 b1 b2 u v c1 c2 d1 d2 α β
      m1 m2 m3 m4 m5 m6 m7 e1 e2 e3 e4 e5 e6 e7 h1 h2
      hm1 hm2 hm3 hm4 hm5 hm6 hm7
    subst hm1 hm2 hm3 hm4 hm5 hm6 hm7
    cases e1; cases e2; cases e3; cases e5; cases e6; cases e7
    simp only [s2_eqToHom₂_refl_done, K.id_vcomp, K.vcomp_id]
    exact HEq.rfl
  have hCongrV : ∀ {X Y : K.Obj} {p0 p1 p2 p2' : K.Hom X Y}
      (f : K.Hom2 p1 p0) (g : K.Hom2 p2 p1) (g' : K.Hom2 p2' p1),
      p2 = p2' → HEq g g' → HEq (K.vcomp f g) (K.vcomp f g') := by
    intro X Y p0 p1 p2 p2' f g g' hp hg
    subst hp; cases eq_of_heq hg; exact HEq.rfl
  dsimp only [cubeCompPhiComp, CubePhi, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
    Strict2Mod.id, Strict2Mod.whiskerL, Strict2Mod.whiskerR]
  refine hCongrV _ _ _ (K.assoc₁ _ _ _) ?_
  exact hStrip7 ((G.app z'').mapHom2 (φF.app x)) (φG.app ((F.app z).mapObj x))
    _ _ _ _ _ _ _
    (K.assoc₁ _ _ _) ((G.app z'').map_comp₁ _ _) (((G.app z'').map_comp₁ _ _).symm)
    (K.assoc₁ _ _ _).symm rfl rfl (K.assoc₁ _ _ _) hTop hMid
    rfl rfl rfl rfl rfl rfl rfl

private theorem cubeCompPhiId_app_heq {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    (a : Δ.Obj) (x : (Δ.K a z).Obj) :
    HEq ((cubeCompPhiId e' e e₁₂ σ a).app x) ((Δ.K a z'').id₂ ((σ a).app x)) := by
  refine (s2_eqToHom₂_heq_id (Δ.K a z'') _).trans ?_
  change HEq ((Δ.K a z'').id₂ ((Δ.K a z'').comp₁ ((Δ.K a z'').id₁ _) ((σ a).app x))) _
  rw [(Δ.K a z'').id_comp₁]

private theorem s2_psnat_natInv_comp_heq {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) {x y z : A.Obj} (g : A.Hom y z) (f : A.Hom x y) :
    HEq (α.natInv (A.comp₁ g f))
      (B.vcomp (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f)).symm)
          (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f)))) := by
  let lhs := α.natInv (A.comp₁ g f)
  let mid := B.vcomp (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f)))
    (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f)).symm)
      (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f)))
  let rhs := B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
        (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)))
      (B.vcomp mid
        (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app x)) (G.map_comp₁ g f)).trans
          (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app x)))))
  have hInv : lhs = rhs := by
    have hEqCancel : ∀ {X Y : B.Obj} {u v : B.Hom X Y} (e₁ : v = u) (e₂ : u = v),
        B.vcomp (B.eqToHom₂ e₁) (B.eqToHom₂ e₂) = B.id₂ u := by
      intro X Y u v e₁ e₂; cases e₁; cases e₂; rw [s2_eqToHom₂_refl_done, B.id_vcomp]
    have hComp : α.natHom (A.comp₁ g f) =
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
      rw [← B.vcomp_assoc, hEqCancel, B.id_vcomp] at hA
      have hB := congrArg (fun t => B.vcomp t (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
          (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)).symm)) hA
      rw [B.vcomp_assoc, hEqCancel, B.vcomp_id] at hB
      simp only [B.vcomp_assoc] at hB
      exact hB
    have hL := congrArg (fun t => B.vcomp lhs t) hComp
    rw [α.nat_inv_hom] at hL
    have hR := congrArg (fun t => B.vcomp t rhs) hL
    rw [B.id_vcomp] at hR
    rw [hR]
    dsimp only [rhs, mid]
    have hCancel1 :
        B.vcomp (B.hcomp (α.natHom g) (B.id₂ (F.mapHom f)))
          (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f))) = B.id₂ _ := by
      rw [B.interchange, α.nat_hom_inv, B.id_vcomp, B.hcomp_id]
    have hCancel2 :
        B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natHom f))
          (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f)) = B.id₂ _ := by
      rw [B.interchange, B.id_vcomp, α.nat_hom_inv, B.hcomp_id]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom g) (F.mapHom f)).trans
        (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ g f).symm)).symm),
      hEqCancel, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (α.natHom g) (B.id₂ (F.mapHom f))),
      hCancel1, B.id_vcomp]
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app y) (F.mapHom f))),
      hEqCancel, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom g)) (α.natHom f)),
      hCancel2, B.id_vcomp]
    rw [hEqCancel, B.vcomp_id]
  change lhs = rhs at hInv
  change HEq lhs mid
  rw [hInv]
  exact (s2_heq_eqToHom₂_left B _ _).trans (s2_heq_eqToHom₂_right B _ _)

private theorem s2_psnat_vcomp_natInv_heq {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (β : Strict2PsNat G H) (α : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y) :
    HEq ((β.vcomp α).natInv f)
      (B.vcomp (B.hcomp (B.id₂ (β.app y)) (α.natInv f))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (β.app y) (G.mapHom f) (α.app x)))
          (B.hcomp (β.natInv f) (B.id₂ (α.app x))))) :=
  (s2_heq_eqToHom₂_left B _ _).trans
    (s2_vcomp_heq_congr B _ _ _ _ (B.assoc₁ _ _ _).symm rfl rfl HEq.rfl
      (s2_vcomp_heq_congr B _ _ _ _ (B.assoc₁ _ _ _).symm rfl rfl HEq.rfl
        (s2_heq_eqToHom₂_right B _ _)))

private theorem diag_s2TransportHom_natInv_app_heq {Δ : DiagData} {a b : Δ.Obj}
    {F₁ F₂ G₁ G₂ : Diag1Cell Δ a b} (h₁ : F₁ = F₂) (h₂ : G₁ = G₂) (θ : Diag2Cell F₂ G₂)
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    HEq (((s2TransportHom ((diagramGray Δ).hom a b) h₁ h₂ θ).natInv m).app x)
      ((θ.natInv m).app x) := by
  subst h₁; subst h₂; exact HEq.rfl

private theorem diag2Cell_eq_natInv_app_heq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {θ η : Diag2Cell F G} (h : θ = η)
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    HEq ((θ.natInv m).app x) ((η.natInv m).app x) := by
  subst h; exact HEq.rfl

private theorem diag2Cell_vcomp_natInv_app_heq {Δ : DiagData} {a b : Δ.Obj}
    {F G H : Diag1Cell Δ a b} {θ₂ : Diag2Cell G H} {θ₁ : Diag2Cell F G}
    {X : Diag2Cell F H} (hX : X = Diag2Cell.vcomp θ₂ θ₁)
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    let K := Δ.K b z'
    HEq ((X.natInv m).app x)
      (K.vcomp (K.hcomp ((θ₂.natInv m).app x) (K.id₂ ((Δ.D b m).mapHom ((θ₁.app z).app x))))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ ((θ₂.app z').app ((Δ.D a m).mapObj x))
            ((G.nat m).app x) ((Δ.D b m).mapHom ((θ₁.app z).app x))).symm)
          (K.hcomp (K.id₂ ((θ₂.app z').app ((Δ.D a m).mapObj x))) ((θ₁.natInv m).app x)))) := by
  subst hX
  let K := Δ.K b z'
  dsimp only [Diag2Cell.vcomp, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id]
  simp only [PsNat2Cat_eqToHom₂_app]
  refine (s2_heq_eqToHom₂_left K _ _).trans ?_
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ _ _ _) rfl rfl HEq.rfl ?_
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ _ _ _) rfl rfl HEq.rfl ?_
  exact s2_heq_eqToHom₂_right K _ _

private theorem diag2Cell_whiskerL_natInv_app_heq {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj)
    (hMid :
      (Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.K b z').comp₁ ((F₂.nat m).app x) ((Δ.D b m).mapHom ((θ.app z).app x))))
        ((G.nat m).app ((F₁.app z).mapObj x)) =
      (Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat m).app x))
        ((Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.D b m).mapHom ((θ.app z).app x)))
          ((G.nat m).app ((F₁.app z).mapObj x)))) :
    let K := Δ.K c z'
    HEq (((Diag2Cell.whiskerL G θ).natInv m).app x)
      (K.vcomp
        (K.hcomp (K.id₂ ((G.app z').mapHom ((F₂.nat m).app x))) ((G.nat m).natInv ((θ.app z).app x)))
        (K.vcomp (K.eqToHom₂ hMid)
          (K.hcomp ((G.app z').mapHom2 ((θ.natInv m).app x)) (K.id₂ ((G.nat m).app ((F₁.app z).mapObj x)))))) := by
  let K := Δ.K c z'
  dsimp only [Diag2Cell.whiskerL, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id]
  erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
  dsimp only [Strict2Mod.interInv, Strict2Mod.whiskerL]
  refine (s2_heq_eqToHom₂_left K _ _).trans ?_
  refine s2_vcomp_heq_congr K _ _ _ _
    ((congrArg (fun w => K.comp₁ w _) ((G.app z').map_comp₁ _ _)).trans (K.assoc₁ _ _ _)).symm
    rfl rfl HEq.rfl ?_
  refine s2_vcomp_heq_congr K _ _ _ _
    ((congrArg (fun w => K.comp₁ w _) ((G.app z').map_comp₁ _ _)).trans (K.assoc₁ _ _ _)).symm
    rfl rfl (s2_eqToHom₂_eqToHom₂_heq K _ _ rfl rfl) ?_
  exact s2_heq_eqToHom₂_right K _ _

private theorem diag2Cell_whiskerL_eq_natInv_app_heq {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} (hG : G₁ = G₂)
    {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    HEq (((Diag2Cell.whiskerL G₁ θ).natInv m).app x)
      (((Diag2Cell.whiskerL G₂ θ).natInv m).app x) := by
  subst hG; exact HEq.rfl

private theorem pullbackGray_whiskerL₂_natInv_app_heq {Δ : DiagData}
    (D : GrayPullbackData (diagramGray Δ)) {a c b : Δ.Obj}
    (q : D.Hom₁ c b) {p₁ p₂ : D.Hom₁ a c}
    (θ : Diag2Cell (D.eval p₁) (D.eval p₂))
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    HEq ((((pullbackGray (diagramGray Δ) D).whiskerL₂ q θ).natInv m).app x)
      (((Diag2Cell.whiskerL (D.eval q) θ).natInv m).app x) :=
  diag_s2TransportHom_natInv_app_heq (D.eval_comp q p₁) (D.eval_comp q p₂)
    (Diag2Cell.whiskerL (D.eval q) θ) m x

private theorem gpsRawGray_whiskerL₂_cons_natInv_app_heq (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) {p₁ p₂ : Path₁ T a c}
    (θ : Diag2Cell (eval1G T p₁) (eval1G T p₂))
    {z' z : T.Obj} (m : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    HEq ((((gpsRawGray T).whiskerL₂ (.cons f .nil) θ).natInv m).app x)
      (((Diag2Cell.whiskerL (y₁ T f) θ).natInv m).app x) := by
  dsimp only [gpsRawGray]
  exact (pullbackGray_whiskerL₂_natInv_app_heq (gpsPullbackData T) (.cons f .nil) θ m x).trans
    (diag2Cell_whiskerL_eq_natInv_app_heq (Diag1Cell.comp_id (y₁ T f)) θ m x)

private theorem diag2Cell_whiskerR_id_natInv_app_heq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} (θ : Diag2Cell F G)
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    HEq (((Diag2Cell.whiskerR θ (Diag1Cell.id Δ a)).natInv m).app x)
      ((θ.natInv m).app x) := by
  let K := Δ.K b z'
  have hIdL : ∀ {X Y : K.Obj} {u v : K.Hom X Y} (α : K.Hom2 u v),
      HEq (K.hcomp (K.id₂ (K.id₁ Y)) α) α := by
    intro X Y u v α
    have h := K.id_hcomp α
    exact (s2_heq_eqToHom₂_left K _ _).symm.trans
      ((heq_of_eq h).trans (s2_heq_eqToHom₂_right K _ _))
  dsimp only [Diag2Cell.whiskerR, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id]
  erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app]
  dsimp only [Strict2Mod.inter, Strict2Mod.whiskerR, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR, Diag1Cell.id, Strict2PsNat.id, Strict2Functor.id]
  have hMapIdG : (G.app z').mapHom ((Δ.K a z').id₁ ((Δ.D a m).mapObj x)) =
      K.id₁ ((G.app z').mapObj ((Δ.D a m).mapObj x)) :=
    (G.app z').map_id₁ ((Δ.D a m).mapObj x)
  have hMapIdF : (F.app z').mapHom ((Δ.K a z').id₁ ((Δ.D a m).mapObj x)) =
      K.id₁ ((F.app z').mapObj ((Δ.D a m).mapObj x)) :=
    (F.app z').map_id₁ ((Δ.D a m).mapObj x)
  have hLeft : HEq (K.hcomp (K.id₂ ((G.app z').mapHom ((Δ.K a z').id₁ ((Δ.D a m).mapObj x)))) ((θ.natInv m).app x))
      ((θ.natInv m).app x) :=
    (s2_hcomp_heq_congr K _ _ _ _ hMapIdG hMapIdG rfl rfl (by rw [hMapIdG]; exact HEq.rfl) HEq.rfl).trans
      (hIdL ((θ.natInv m).app x))
  have hNatId : HEq ((θ.app z').natHom ((Δ.K a z').id₁ ((Δ.D a m).mapObj x)))
      (K.id₂ ((θ.app z').app ((Δ.D a m).mapObj x))) :=
    (s2_heq_eqToHom₂_right K _ _).symm.trans
      ((s2_heq_eqToHom₂_left K _ _).symm.trans (heq_of_eq ((θ.app z').nat_id ((Δ.D a m).mapObj x))))
  have hRight : HEq (K.hcomp ((θ.app z').natHom ((Δ.K a z').id₁ ((Δ.D a m).mapObj x))) (K.id₂ ((F.nat m).app x)))
      (K.id₂ (K.comp₁ ((θ.app z').app ((Δ.D a m).mapObj x)) ((F.nat m).app x))) :=
    (s2_hcomp_heq_congr K _ _ _ _
      ((congrArg (K.comp₁ _) hMapIdF).trans (K.comp₁_id _))
      ((congrArg (fun u => K.comp₁ u _) hMapIdG).trans (K.id_comp₁ _))
      rfl rfl hNatId HEq.rfl).trans (heq_of_eq (K.hcomp_id _ _))
  refine (s2_heq_eqToHom₂_left K _ _).trans ?_
  have hDomF : K.comp₁ ((θ.app z').app ((Δ.D a m).mapObj x))
      (K.comp₁ ((F.app z').mapHom ((Δ.K a z').id₁ ((Δ.D a m).mapObj x))) ((F.nat m).app x)) =
      K.comp₁ ((θ.app z').app ((Δ.D a m).mapObj x)) ((F.nat m).app x) := by
    rw [hMapIdF]; exact congrArg (K.comp₁ _) (K.id_comp₁ _)
  refine (s2_vcomp_heq_congr K _ _
    ((θ.natInv m).app x)
    (K.id₂ (K.comp₁ ((θ.app z').app ((Δ.D a m).mapObj x)) ((F.nat m).app x)))
    hDomF
    (by change K.comp₁ _ _ = _; rw [hMapIdG]; exact K.id_comp₁ _)
    (by change K.comp₁ _ _ = _; rw [hMapIdG]; exact K.id_comp₁ _)
    hLeft ?_).trans (by erw [K.vcomp_id]; exact HEq.rfl)
  refine (s2_heq_eqToHom₂_left K _ _).trans ?_
  refine (s2_vcomp_heq_congr K _ _
    (K.id₂ (K.comp₁ ((θ.app z').app ((Δ.D a m).mapObj x)) ((F.nat m).app x)))
    (K.id₂ (K.comp₁ ((θ.app z').app ((Δ.D a m).mapObj x)) ((F.nat m).app x)))
    hDomF
    (by change K.comp₁ (K.comp₁ _ _) _ = _; rw [hMapIdF, K.comp₁_id])
    (by change K.comp₁ (K.comp₁ _ _) _ = _; rw [hMapIdG]; exact congrArg (fun w => K.comp₁ w _) (K.id_comp₁ _))
    hRight ((s2_eqToHom₂_heq_id K _).trans (by rw [hDomF]))).trans (by rw [K.vcomp_id]; exact HEq.rfl)

private theorem stLeftUnitTo_natInv_app (T : GPSTricategory) (a z' z : T.Obj)
    (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    HEq (((stLeftUnitTo T a).val.natInv m).app k)
      (lift21 (T.hom z' a) (T.lamHom k m)) :=
  (diag_s2TransportHom_natInv_app_heq (Δ := gpsDiagData T) rfl
    (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag2Cell.whiskerR (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a)) m k).trans
    (diag2Cell_whiskerR_id_natInv_app_heq (Δ := gpsDiagData T) (lUnitRaw T a) m k)

private theorem stBinCompTo_natInv_app_raw (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (g : T.Hom₁ a c)
    (B : Diag2Cell (eval1G T (.cons (T.comp₁ f g) .nil)) (eval1G T (.cons f (.cons g .nil))))
    (hB : B = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) rfl
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)))
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    HEq ((B.natInv m).app k)
      ((gpsNatCompPhi_y1 T z' z a m k f).app g) := by
  have h1a := diag2Cell_eq_natInv_app_heq (Δ := gpsDiagData T) hB m k
  have h1b := diag_s2TransportHom_natInv_app_heq (Δ := gpsDiagData T) rfl
    (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)) m k
  have h1c := diag2Cell_whiskerR_id_natInv_app_heq (Δ := gpsDiagData T) (binCompRaw T f g) m k
  have h1 := (h1a.trans h1b).trans h1c
  have h2 : ((binCompRaw T f g).natInv m).app k =
      lift23 (T.hom z' b) (T.pentInv f g k m) := rfl
  have h3 : (gpsNatCompPhi_y1 T z' z a m k f).app g =
      lift23 (T.hom z' b) (T.pentInv f g k m) :=
    gpsNatCompPhi_y1_app T z' z a c b m k f g
  exact h1.trans (heq_of_eq (h2.trans h3.symm))

private theorem s2_functor_map_3step {A B : Strict2Cat} (F : Strict2Functor A B)
    {X₀ X₁ X₂ X₂' X₃ : A.Obj}
    {u₁ u₂ : A.Hom X₂ X₃} {v₁ : A.Hom X₂' X₃} {w₂ : A.Hom X₀ X₁}
    {s₂ : A.Hom X₀ X₂} {r₁ r₂ : A.Hom X₀ X₂'} {t₁ t₂ : A.Hom X₁ X₃}
    (α : A.Hom2 t₁ t₂) (β : A.Hom2 u₁ u₂) (γ : A.Hom2 r₁ r₂)
    (h1 : A.comp₁ u₂ s₂ = A.comp₁ t₁ w₂)
    (h2 : A.comp₁ v₁ r₂ = A.comp₁ u₁ s₂)
    (hB1 : B.comp₁ (F.mapHom u₂) (F.mapHom s₂) = B.comp₁ (F.mapHom t₁) (F.mapHom w₂))
    (hB2 : B.comp₁ (F.mapHom v₁) (F.mapHom r₂) = B.comp₁ (F.mapHom u₁) (F.mapHom s₂)) :
    HEq
      (F.mapHom2
        (A.vcomp (A.hcomp α (A.id₂ w₂))
          (A.vcomp (A.eqToHom₂ h1)
            (A.vcomp (A.hcomp β (A.id₂ s₂))
              (A.vcomp (A.eqToHom₂ h2)
                (A.hcomp (A.id₂ v₁) γ))))))
      (B.vcomp (B.hcomp (F.mapHom2 α) (B.id₂ (F.mapHom w₂)))
        (B.vcomp (B.eqToHom₂ hB1)
          (B.vcomp (B.hcomp (F.mapHom2 β) (B.id₂ (F.mapHom s₂)))
            (B.vcomp (B.eqToHom₂ hB2)
              (B.hcomp (B.id₂ (F.mapHom v₁)) (F.mapHom2 γ)))))) := by
  have hMapEq : ∀ {X Y : A.Obj} {f g : A.Hom X Y} (e : f = g),
      F.mapHom2 (A.eqToHom₂ e) = B.eqToHom₂ (congrArg F.mapHom e) := by
    intro X Y f g e; cases e; rw [s2_eqToHom₂_refl_done, s2_eqToHom₂_refl_done, F.map_id₂]
  have hMapH : ∀ {X Y Z : A.Obj} {g₁ g₂ : A.Hom Y Z} {f₁ f₂ : A.Hom X Y}
      (η : A.Hom2 g₁ g₂) (ξ : A.Hom2 f₁ f₂),
      HEq (F.mapHom2 (A.hcomp η ξ)) (B.hcomp (F.mapHom2 η) (F.mapHom2 ξ)) := by
    intro X Y Z g₁ g₂ f₁ f₂ η ξ
    rw [F.map_hcomp η ξ]
    exact (s2_heq_eqToHom₂_left B _ _).trans (s2_heq_eqToHom₂_right B _ _)
  rw [F.map_vcomp, F.map_vcomp, F.map_vcomp, F.map_vcomp, hMapEq, hMapEq]
  refine s2_vcomp_heq_congr B _ _ _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _) (F.map_comp₁ _ _) ?_ ?_
  · exact (hMapH α (A.id₂ w₂)).trans (by rw [F.map_id₂])
  · refine s2_vcomp_heq_congr B _ _ _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _) (F.map_comp₁ _ _)
      (s2_eqToHom₂_eqToHom₂_heq B _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _)) ?_
    refine s2_vcomp_heq_congr B _ _ _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _) (F.map_comp₁ _ _) ?_ ?_
    · exact (hMapH β (A.id₂ s₂)).trans (by rw [F.map_id₂])
    · refine s2_vcomp_heq_congr B _ _ _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _) (F.map_comp₁ _ _)
        (s2_eqToHom₂_eqToHom₂_heq B _ _ (F.map_comp₁ _ _) (F.map_comp₁ _ _)) ?_
      exact (hMapH (A.id₂ v₁) γ).trans (by rw [F.map_id₂])

private theorem s2_swap_2step (K : Strict2Cat) {X Y Z : K.Obj}
    {a0 a1 a2 : K.Hom Y Z} {b0 b1 : K.Hom X Y}
    (α : K.Hom2 a1 a2) (β : K.Hom2 a0 a1) (sw : K.Hom2 b0 b1) :
    K.vcomp (K.hcomp (K.id₂ a2) sw)
      (K.vcomp (K.hcomp α (K.id₂ b0)) (K.hcomp β (K.id₂ b0))) =
    K.vcomp (K.hcomp α (K.id₂ b1))
      (K.vcomp (K.hcomp β (K.id₂ b1)) (K.hcomp (K.id₂ a0) sw)) := by
  rw [← K.vcomp_assoc, ← Diag2Cell.s2_hcomp_swap K α sw, K.vcomp_assoc,
      ← Diag2Cell.s2_hcomp_swap K β sw, ← K.vcomp_assoc]

/-- Pure `Strict2Cat` interchange lemma for the `stCounitApp_natInv_app` induction step:
commutes `sw1` past `α₂` and `β` (all whiskered on the right by `r`) via `s2_swap_2step`. -/
private theorem s2_counit_natInv_step (K : Strict2Cat)
    {X0 X1 X2 X3 X4 X5 Y1 Y2 Y3 Y4 Y5 : K.Obj}
    {r : K.Hom X0 X1}
    {g_nm : K.Hom X1 X2} {du1_c : K.Hom X2 Y2}
    {du1 : K.Hom X1 Y1} {g_nm2 : K.Hom Y1 Y2}
    {f_m_k : K.Hom Y2 Y3} {u_ass : K.Hom Y3 X4} {u_lu : K.Hom X4 X5}
    {u_la1 u_la2 : K.Hom Y3 X5}
    {g_lu2_s : K.Hom Y2 Y5} {f_top : K.Hom Y5 X5}
    {du2 : K.Hom Y1 Y4} {g_nm_k : K.Hom Y4 Y5}
    {f_nat_km : K.Hom X3 X4} {p_g : K.Hom X2 X3}
    {b_dom : K.Hom X0 X3}
    {a_cod a_mid : K.Hom Y2 X5}
    {s_mid : K.Hom X2 Y3} {dr : K.Hom X0 Y1} {s_rhs : K.Hom X0 Y3}
    {g_nm_r : K.Hom X0 X2} {w_top : K.Hom X3 X5}
    {u_fm_gnm : K.Hom Y1 Y3} {u_lu_ass_mid : K.Hom X2 X4}
    {g1_dom : K.Hom X2 X4} {p_gnmr : K.Hom X0 X3}
    (sw2 : K.Hom2 (K.comp₁ g_lu2_s g_nm2) (K.comp₁ g_nm_k du2))
    (sw1 : K.Hom2 (K.comp₁ du1_c g_nm) (K.comp₁ g_nm2 du1))
    (α₂ : K.Hom2 a_mid a_cod)
    (β : K.Hom2 u_la1 u_la2)
    (γ₁ : K.Hom2 g1_dom u_lu_ass_mid)
    (γ₂ : K.Hom2 b_dom p_gnmr)
    (h_a_cod : K.comp₁ f_top g_lu2_s = a_cod)
    (h_a_mid : K.comp₁ u_la2 f_m_k = a_mid)
    (h_ula1 : K.comp₁ u_lu u_ass = u_la1)
    (h_s_mid : K.comp₁ f_m_k du1_c = s_mid)
    (h_dr : K.comp₁ du1 r = dr)
    (h_ufm : K.comp₁ f_m_k g_nm2 = u_fm_gnm)
    (h_s_rhs : K.comp₁ u_fm_gnm dr = s_rhs)
    (h_gnmr : K.comp₁ g_nm r = g_nm_r)
    (h_wtop : K.comp₁ u_lu f_nat_km = w_top)
    (h_ulass : K.comp₁ u_ass s_mid = u_lu_ass_mid)
    (h_g1_dom : K.comp₁ f_nat_km p_g = g1_dom)
    (h_pgnmr : K.comp₁ p_g g_nm_r = p_gnmr)
    (e1 : K.comp₁ g_lu2_s (K.comp₁ g_nm2 du1) = K.comp₁ (K.comp₁ g_lu2_s g_nm2) du1)
    (e2 : K.comp₁ (K.comp₁ a_cod du1_c) g_nm = K.comp₁ f_top (K.comp₁ g_lu2_s (K.comp₁ du1_c g_nm)))
    (e3 : K.comp₁ u_la2 s_mid = K.comp₁ a_mid du1_c)
    (e4 : K.comp₁ u_lu u_lu_ass_mid = K.comp₁ u_la1 s_mid)
    (e5 : K.comp₁ w_top p_gnmr = K.comp₁ (K.comp₁ (K.comp₁ u_lu g1_dom) g_nm) r)
    (f1 : K.comp₁ a_cod g_nm2 = K.comp₁ f_top (K.comp₁ g_lu2_s g_nm2))
    (f2 : K.comp₁ u_la2 s_rhs = K.comp₁ (K.comp₁ a_mid g_nm2) dr)
    (f3 : K.comp₁ u_lu (K.comp₁ u_ass (K.comp₁ f_m_k (K.comp₁ (K.comp₁ g_nm2 du1) r))) =
      K.comp₁ u_la1 s_rhs)
    (f4 : K.comp₁ u_lu_ass_mid g_nm_r =
      K.comp₁ u_ass (K.comp₁ f_m_k (K.comp₁ (K.comp₁ du1_c g_nm) r)))
    (f5 : K.comp₁ f_nat_km p_gnmr = K.comp₁ g1_dom g_nm_r) :
    HEq
      (K.vcomp
        (K.hcomp
          (K.vcomp
            (K.hcomp (K.id₂ f_top)
              (K.vcomp (K.hcomp sw2 (K.id₂ du1))
                (K.vcomp (K.eqToHom₂ e1) (K.hcomp (K.id₂ g_lu2_s) sw1))))
            (K.vcomp (K.eqToHom₂ e2)
              (K.hcomp
                (K.vcomp (K.hcomp α₂ (K.id₂ du1_c))
                  (K.vcomp (K.eqToHom₂ e3)
                    (K.vcomp (K.hcomp β (K.id₂ s_mid))
                      (K.vcomp (K.eqToHom₂ e4) (K.hcomp (K.id₂ u_lu) γ₁)))))
                (K.id₂ g_nm))))
          (K.id₂ r))
        (K.vcomp (K.eqToHom₂ e5)
          (K.hcomp (K.id₂ w_top) γ₂)))
      (K.vcomp
        (K.hcomp
          (K.vcomp (K.hcomp (K.id₂ f_top) sw2)
            (K.vcomp (K.eqToHom₂ f1) (K.hcomp α₂ (K.id₂ g_nm2))))
          (K.id₂ dr))
        (K.vcomp (K.eqToHom₂ f2)
          (K.vcomp (K.hcomp β (K.id₂ s_rhs))
            (K.vcomp (K.eqToHom₂ f3)
              (K.hcomp (K.id₂ u_lu)
                (K.vcomp
                  (K.hcomp (K.id₂ u_ass)
                    (K.hcomp (K.id₂ f_m_k) (K.hcomp sw1 (K.id₂ r))))
                  (K.vcomp (K.eqToHom₂ f4)
                    (K.vcomp (K.hcomp γ₁ (K.id₂ g_nm_r))
                      (K.vcomp (K.eqToHom₂ f5)
                        (K.hcomp (K.id₂ f_nat_km) γ₂)))))))))) := by
  subst h_a_cod h_a_mid h_ula1 h_s_mid h_dr h_ufm h_s_rhs h_gnmr h_wtop h_ulass h_g1_dom h_pgnmr
  have hCollapse : ∀ {A B : K.Obj} {f₀ f₁ f₂ f₃ : K.Hom A B} (e₁ : f₂ = f₃) (e₂ : f₁ = f₂) (g : K.Hom2 f₀ f₁),
      K.vcomp (K.eqToHom₂ e₁) (K.vcomp (K.eqToHom₂ e₂) g) = K.vcomp (K.eqToHom₂ (e₂.trans e₁)) g := by
    intro A B f₀ f₁ f₂ f₃ e₁ e₂ g; cases e₁; cases e₂; rw [s2_eqToHom₂_refl_done, K.id_vcomp]
  have hEqEq : ∀ {A B : K.Obj} {f₀ f₁ f₂ : K.Hom A B} (e₁ : f₁ = f₂) (e₂ : f₀ = f₁),
      K.vcomp (K.eqToHom₂ e₁) (K.eqToHom₂ e₂) = K.eqToHom₂ (e₂.trans e₁) := by
    intro A B f₀ f₁ f₂ e₁ e₂; cases e₁; cases e₂; rw [s2_eqToHom₂_refl_done, K.id_vcomp]
  have hRefl : ∀ {A B : K.Obj} {u : K.Hom A B} (e : u = u), K.eqToHom₂ e = K.id₂ u :=
    fun e => by cases e; exact s2_eqToHom₂_refl_done K
  have hIdCast : ∀ {A B C : K.Obj} {g₁ g₂ : K.Hom B C} {f₁ f₂ : K.Hom A B}
      (α : K.Hom2 g₁ g₂) (e : f₁ = f₂),
      K.hcomp α (K.id₂ f₁) =
        K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ g₂) e.symm))
          (K.vcomp (K.hcomp α (K.id₂ f₂)) (K.eqToHom₂ (congrArg (K.comp₁ g₁) e))) := by
    intro A B C g₁ g₂ f₁ f₂ α e; cases e; simp only [hRefl, K.id_vcomp, K.vcomp_id]
  have hAssocInv : ∀ {A B C D : K.Obj} {f₁ f₂ : K.Hom C D} {g₁ g₂ : K.Hom B C} {h₁ h₂ : K.Hom A B}
      (η : K.Hom2 f₁ f₂) (ξ : K.Hom2 g₁ g₂) (ζ : K.Hom2 h₁ h₂),
      K.hcomp η (K.hcomp ξ ζ) =
        K.vcomp (K.eqToHom₂ (K.assoc₁ f₂ g₂ h₂))
          (K.vcomp (K.hcomp (K.hcomp η ξ) ζ)
            (K.eqToHom₂ (K.assoc₁ f₁ g₁ h₁).symm)) := by
    intro A B C D f₁ f₂ g₁ g₂ h₁ h₂ η ξ ζ
    rw [s2_hcomp_assoc_eq K η ξ ζ]
    simp only [K.vcomp_assoc, hCollapse, hEqEq, hRefl, K.id_vcomp, K.vcomp_id]
  simp only [s2_hcomp_vcomp_idR, s2_hcomp_vcomp_idL]
  obtain ⟨_, _, hT1L⟩ : ∃ p q,
      K.hcomp (K.hcomp (K.id₂ f_top) (K.hcomp sw2 (K.id₂ du1))) (K.id₂ r) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.id₂ f_top) (K.hcomp sw2 (K.id₂ (K.comp₁ du1 r))))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [s2_hcomp_assoc_eq K (K.id₂ f_top) (K.hcomp sw2 (K.id₂ du1)) (K.id₂ r),
        s2_hcomp_assoc_eq K sw2 (K.id₂ du1) (K.id₂ r), K.hcomp_id,
        s2_hcomp_vcomp_idL, s2_hcomp_vcomp_idL,
        s2_hcomp_eqToHom₂_right, s2_hcomp_eqToHom₂_right]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hT1R⟩ : ∃ p q,
      K.hcomp (K.hcomp (K.id₂ f_top) sw2) (K.id₂ (K.comp₁ du1 r)) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.id₂ f_top) (K.hcomp sw2 (K.id₂ (K.comp₁ du1 r))))
          (K.eqToHom₂ q)) :=
    ⟨_, _, s2_hcomp_assoc_eq K (K.id₂ f_top) sw2 (K.id₂ (K.comp₁ du1 r))⟩
  obtain ⟨_, _, hSWL⟩ : ∃ p q,
      K.hcomp (K.hcomp (K.id₂ f_top) (K.hcomp (K.id₂ g_lu2_s) sw1)) (K.id₂ r) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.id₂ (K.comp₁ f_top g_lu2_s)) (K.hcomp sw1 (K.id₂ r)))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [s2_hcomp_assoc_eq K (K.id₂ f_top) (K.hcomp (K.id₂ g_lu2_s) sw1) (K.id₂ r),
        s2_hcomp_assoc_eq K (K.id₂ g_lu2_s) sw1 (K.id₂ r),
        s2_hcomp_vcomp_idL, s2_hcomp_vcomp_idL,
        s2_hcomp_eqToHom₂_right, s2_hcomp_eqToHom₂_right,
        hAssocInv (K.id₂ f_top) (K.id₂ g_lu2_s) (K.hcomp sw1 (K.id₂ r)), K.hcomp_id]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hSWR⟩ : ∃ p q,
      K.hcomp (K.id₂ u_lu)
        (K.hcomp (K.id₂ u_ass) (K.hcomp (K.id₂ f_m_k) (K.hcomp sw1 (K.id₂ r)))) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.id₂ (K.comp₁ (K.comp₁ u_lu u_ass) f_m_k)) (K.hcomp sw1 (K.id₂ r)))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [hAssocInv (K.id₂ u_lu) (K.id₂ u_ass) (K.hcomp (K.id₂ f_m_k) (K.hcomp sw1 (K.id₂ r))),
        K.hcomp_id, hAssocInv (K.id₂ (K.comp₁ u_lu u_ass)) (K.id₂ f_m_k) (K.hcomp sw1 (K.id₂ r)),
        K.hcomp_id]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hA2L⟩ : ∃ p q,
      K.hcomp (K.hcomp (K.hcomp α₂ (K.id₂ du1_c)) (K.id₂ g_nm)) (K.id₂ r) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp α₂ (K.id₂ (K.comp₁ (K.comp₁ du1_c g_nm) r)))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [s2_hcomp_assoc_eq K α₂ (K.id₂ du1_c) (K.id₂ g_nm), K.hcomp_id,
        s2_hcomp_vcomp_idR, s2_hcomp_vcomp_idR, s2_hcomp_eqToHom₂_left, s2_hcomp_eqToHom₂_left,
        s2_hcomp_assoc_eq K α₂ (K.id₂ (K.comp₁ du1_c g_nm)) (K.id₂ r), K.hcomp_id]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hA2R⟩ : ∃ p q,
      K.hcomp (K.hcomp α₂ (K.id₂ g_nm2)) (K.id₂ (K.comp₁ du1 r)) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp α₂ (K.id₂ (K.comp₁ (K.comp₁ g_nm2 du1) r)))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [s2_hcomp_assoc_eq K α₂ (K.id₂ g_nm2) (K.id₂ (K.comp₁ du1 r)), K.hcomp_id,
        hIdCast α₂ (K.assoc₁ g_nm2 du1 r).symm]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hBL⟩ : ∃ p q,
      K.hcomp (K.hcomp (K.hcomp β (K.id₂ (K.comp₁ f_m_k du1_c))) (K.id₂ g_nm)) (K.id₂ r) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.hcomp β (K.id₂ f_m_k)) (K.id₂ (K.comp₁ (K.comp₁ du1_c g_nm) r)))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [s2_hcomp_assoc_eq K β (K.id₂ (K.comp₁ f_m_k du1_c)) (K.id₂ g_nm), K.hcomp_id,
        s2_hcomp_vcomp_idR, s2_hcomp_vcomp_idR, s2_hcomp_eqToHom₂_left, s2_hcomp_eqToHom₂_left,
        s2_hcomp_assoc_eq K β (K.id₂ (K.comp₁ (K.comp₁ f_m_k du1_c) g_nm)) (K.id₂ r), K.hcomp_id,
        hIdCast β ((congrArg (fun w => K.comp₁ w r) (K.assoc₁ f_m_k du1_c g_nm)).trans
          (K.assoc₁ f_m_k (K.comp₁ du1_c g_nm) r)),
        ← K.hcomp_id f_m_k (K.comp₁ (K.comp₁ du1_c g_nm) r),
        hAssocInv β (K.id₂ f_m_k) (K.id₂ (K.comp₁ (K.comp₁ du1_c g_nm) r))]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hBR⟩ : ∃ p q,
      K.hcomp β (K.id₂ (K.comp₁ (K.comp₁ f_m_k g_nm2) (K.comp₁ du1 r))) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.hcomp β (K.id₂ f_m_k)) (K.id₂ (K.comp₁ (K.comp₁ g_nm2 du1) r)))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [hIdCast β ((K.assoc₁ f_m_k g_nm2 (K.comp₁ du1 r)).trans
          (congrArg (K.comp₁ f_m_k) (K.assoc₁ g_nm2 du1 r).symm)),
        ← K.hcomp_id f_m_k (K.comp₁ (K.comp₁ g_nm2 du1) r),
        hAssocInv β (K.id₂ f_m_k) (K.id₂ (K.comp₁ (K.comp₁ g_nm2 du1) r))]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hG1L⟩ : ∃ p q,
      K.hcomp (K.hcomp (K.hcomp (K.id₂ u_lu) γ₁) (K.id₂ g_nm)) (K.id₂ r) =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.id₂ u_lu) (K.hcomp γ₁ (K.id₂ (K.comp₁ g_nm r))))
          (K.eqToHom₂ q)) :=
    ⟨by simp [K.assoc₁], by simp [K.assoc₁], by
      rw [s2_hcomp_assoc_eq K (K.id₂ u_lu) γ₁ (K.id₂ g_nm),
        s2_hcomp_vcomp_idR, s2_hcomp_vcomp_idR, s2_hcomp_eqToHom₂_left, s2_hcomp_eqToHom₂_left,
        s2_hcomp_assoc_eq K (K.id₂ u_lu) (K.hcomp γ₁ (K.id₂ g_nm)) (K.id₂ r),
        s2_hcomp_assoc_eq K γ₁ (K.id₂ g_nm) (K.id₂ r), K.hcomp_id,
        s2_hcomp_vcomp_idL, s2_hcomp_vcomp_idL, s2_hcomp_eqToHom₂_right, s2_hcomp_eqToHom₂_right]
      simp only [K.vcomp_assoc, hCollapse, hEqEq]⟩
  obtain ⟨_, _, hG2L⟩ : ∃ p q,
      K.hcomp (K.id₂ (K.comp₁ u_lu f_nat_km)) γ₂ =
      K.vcomp (K.eqToHom₂ p)
        (K.vcomp (K.hcomp (K.id₂ u_lu) (K.hcomp (K.id₂ f_nat_km) γ₂))
          (K.eqToHom₂ q)) := by
    rw [← K.hcomp_id u_lu f_nat_km, s2_hcomp_assoc_eq K (K.id₂ u_lu) (K.id₂ f_nat_km) γ₂]
    exact ⟨_, _, rfl⟩
  rw [hT1L, hT1R, hSWL, hSWR, hA2L, hA2R, hBL, hBR, hG1L, hG2L]
  simp only [s2_hcomp_eqToHom₂_left, s2_hcomp_eqToHom₂_right,
    K.vcomp_assoc, hCollapse, hRefl, K.id_vcomp]
  have hSwap := s2_swap_2step K α₂ (K.hcomp β (K.id₂ f_m_k)) (K.hcomp sw1 (K.id₂ r))
  refine (s2_heq_eqToHom₂_left K _ _).trans ?_
  refine ((s2_heq_eqToHom₂_left K _ _).trans ?_).symm
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ u_lu f_nat_km b_dom).symm rfl rfl HEq.rfl ?_
  refine (s2_heq_eqToHom₂_left K _ _).trans ?_
  refine ((s2_heq_eqToHom₂_left K _ _).trans ?_).symm
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ (K.comp₁ f_top g_lu2_s)) (K.hcomp sw1 (K.id₂ r))),
      ← K.vcomp_assoc (K.vcomp (K.hcomp (K.id₂ (K.comp₁ f_top g_lu2_s)) (K.hcomp sw1 (K.id₂ r))) _),
      K.vcomp_assoc (K.hcomp (K.id₂ (K.comp₁ f_top g_lu2_s)) (K.hcomp sw1 (K.id₂ r))),
      hSwap, K.vcomp_assoc, K.vcomp_assoc]
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ u_lu f_nat_km b_dom) rfl rfl HEq.rfl ?_
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ u_lu f_nat_km b_dom) rfl rfl HEq.rfl ?_
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ u_lu f_nat_km b_dom) rfl rfl HEq.rfl ?_
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ u_lu f_nat_km b_dom) rfl rfl (s2_eqToHom₂_eqToHom₂_heq K _ _ rfl rfl) ?_
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ u_lu f_nat_km b_dom) rfl rfl HEq.rfl ?_
  refine s2_vcomp_heq_congr K _ _ _ _ (K.assoc₁ u_lu f_nat_km b_dom) rfl rfl (s2_eqToHom₂_eqToHom₂_heq K _ _ rfl rfl) ?_
  exact s2_heq_eqToHom₂_right K _ _

private theorem diag2Cell_eq_app_eq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {θ η : Diag2Cell F G} (h : θ = η)
    (z : Δ.I) (x : (Δ.K a z).Obj) :
    (θ.app z).app x = (η.app z).app x := by
  cases h; rfl

private theorem stCounitApp_natInv_cons_mapih (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a)
    (ih :
      let S' := strictifyBicat (T.hom z' c)
      let F' := eval1G T p'
      let D_c_m := (gpsDiagData T).D c m
      HEq (((stCounitApp T p').val.natInv m).app k)
        (S'.vcomp
          (S'.hcomp ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
            (S'.id₂ (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))
          (S'.vcomp
            (S'.eqToHom₂ (S'.assoc₁ _ _ _).symm)
            (S'.vcomp
              (S'.hcomp ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
                (S'.id₂ (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                  (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))))
              (S'.vcomp
                (S'.eqToHom₂ (by
                  have h1 := (F'.app z').map_comp₁
                    (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                    (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                  exact (S'.assoc₁ _ _ _).symm.trans (congrArg (fun w => S'.comp₁ w _) h1.symm)))
                (S'.hcomp (S'.id₂ ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                  ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))))))) :
    let S := strictifyBicat (T.hom z' b)
    let S' := strictifyBicat (T.hom z' c)
    let G := y₁ T f
    let F' := eval1G T p'
    let D_c_m := (gpsDiagData T).D c m
    HEq ((G.app z').mapHom2 (((stCounitApp T p').val.natInv m).app k))
      (S.vcomp
        (S.hcomp ((G.app z').mapHom2 ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil)))
          (S.id₂ ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := (G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
              ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
            exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
          (S.vcomp
            (S.hcomp ((G.app z').mapHom2 ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m))))
              (S.id₂ (S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
                ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (G.app z').map_comp₁
                  ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))
                  ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
                have h2 := (F'.app z').map_comp₁
                  (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                  (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                have h3 := (G.app z').map_comp₁
                  ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
                  (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
                have h4 := (G.app z').map_comp₁
                  ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                  (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))
                exact (congrArg (S.comp₁ _) (h3.trans (congrArg (S.comp₁ _) h4))).trans
                  ((S.assoc₁ _ _ _).symm.trans
                    (congrArg (fun w => S.comp₁ w _) (h1.symm.trans (congrArg ((G.app z').mapHom) h2.symm))))))
              (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))))
                ((G.app z').mapHom2 ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))))))) := by
  let S := strictifyBicat (T.hom z' b)
  let S' := strictifyBicat (T.hom z' c)
  let G := y₁ T f
  let F' := eval1G T p'
  let D_c_m := (gpsDiagData T).D c m
  have hCounit_z : ((stCounitApp T p').val.app z).app k =
      (strictifyBicat (T.hom z c)).comp₁ ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))
        ((F'.nat k).app (T.id₁ a)) :=
    stCounitApp_app_eq T p' z k
  have hSrc_ih := (congrArg (fun w => S'.comp₁ w (((eval1G T (.cons ((F'.app a).mapObj (T.id₁ a)) .nil)).nat m).app k))
    (stCounitApp_app_eq T p' z' (T.comp₁ k m))).trans (S'.assoc₁ _ _ _)
  have hTgt_ih := (congrArg (S'.comp₁ ((F'.nat m).app k)) ((congrArg D_c_m.mapHom hCounit_z).trans (D_c_m.map_comp₁ _ _))).trans (S'.assoc₁ _ _ _).symm
  have hM1 := s2_functor_mapHom2_heq_congr (G.app z') _ _ hSrc_ih hTgt_ih ih
  refine hM1.trans ?_
  have hM2 := s2_functor_map_3step (G.app z')
    ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
    ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
    ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a))
    (S'.assoc₁ _ _ _).symm
    (by
      have h1 := (F'.app z').map_comp₁
        (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
        (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
      exact (S'.assoc₁ _ _ _).symm.trans (congrArg (fun w => S'.comp₁ w _) h1.symm))
    (by
      have h1 := (G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
      have h2 := (G.app z').map_comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
        (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))
      exact (congrArg (S.comp₁ _) h2).trans ((S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
    (by
      have h1 := (G.app z').map_comp₁
        ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))
        ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
      have h2 := (F'.app z').map_comp₁
        (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
        (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
      have h3 := (G.app z').map_comp₁
        ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
        (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
      exact (congrArg (S.comp₁ _) h3).trans
        ((S.assoc₁ _ _ _).symm.trans
          (congrArg (fun w => S.comp₁ w _) (h1.symm.trans (congrArg ((G.app z').mapHom) h2.symm)))))
  refine hM2.trans ?_
  have hIdComp : (G.app z').mapHom (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
      (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))) =
      S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
        ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))) :=
    (G.app z').map_comp₁ _ _
  have s2_id_heq : ∀ {x y : S.Obj} {u v : S.Hom x y}, u = v → HEq (S.id₂ u) (S.id₂ v) := by
    intro x y u v h; subst h; exact HEq.rfl
  refine s2_vcomp_heq_congr S _ _ _ _ rfl rfl rfl HEq.rfl ?_
  refine s2_vcomp_heq_congr S _ _ _ _ rfl (congrArg (S.comp₁ _) hIdComp) rfl
    (s2_eqToHom₂_eqToHom₂_heq S _ _ (congrArg (S.comp₁ _) hIdComp) rfl) ?_
  refine s2_vcomp_heq_congr S _ _ _ _ rfl (congrArg (S.comp₁ _) hIdComp) (congrArg (S.comp₁ _) hIdComp)
    (s2_hcomp_heq_congr S _ _ _ _ rfl rfl hIdComp hIdComp HEq.rfl (s2_id_heq hIdComp)) ?_
  refine s2_vcomp_heq_congr S _ _ _ _ rfl rfl (congrArg (S.comp₁ _) hIdComp)
    (s2_eqToHom₂_eqToHom₂_heq S _ _ rfl (congrArg (S.comp₁ _) hIdComp)) HEq.rfl

private theorem s2_wfull_combine (K : Strict2Cat)
    {X0 X1 X2 X3 : K.Obj}
    {a : K.Hom X2 X3} {b1 b2 b1' b2' : K.Hom X0 X2}
    {c1 c2 c1' c2' : K.Hom X1 X3} {d : K.Hom X0 X1}
    (β : K.Hom2 b1 b2) (β' : K.Hom2 b1' b2')
    (α : K.Hom2 c1 c2) (α' : K.Hom2 c1' c2')
    (hMid : K.comp₁ c2 d = K.comp₁ a b1)
    (hMid' : K.comp₁ c2' d = K.comp₁ a b1')
    (hb1 : b1 = b1') (hb2 : b2 = b2')
    (hc1 : c1 = c1') (hc2 : c2 = c2')
    (hβ : HEq β β') (hα : HEq α α') :
    HEq
      (K.vcomp (K.hcomp (K.id₂ a) β) (K.vcomp (K.eqToHom₂ hMid) (K.hcomp α (K.id₂ d))))
      (K.vcomp (K.hcomp (K.id₂ a) β') (K.vcomp (K.eqToHom₂ hMid') (K.hcomp α' (K.id₂ d)))) := by
  subst hb1 hb2 hc1 hc2
  cases eq_of_heq hβ
  cases eq_of_heq hα
  exact HEq.rfl

private theorem stCounitApp_natInv_cons_splitG (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    let S := strictifyBicat (T.hom z' b)
    let G := y₁ T f
    let F' := eval1G T p'
    let D_b_m := (gpsDiagData T).D b m
    let D_c_m := (gpsDiagData T).D c m
    HEq ((G.nat m).natInv (((stCounitApp T p').val.app z).app k))
      (S.vcomp
        (S.hcomp ((G.nat m).natInv ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
          (S.id₂ (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))))))
        (S.vcomp
          (S.eqToHom₂ (S.assoc₁ ((G.app z').mapHom (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))
            ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k)))
            (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))))).symm)
          (S.hcomp (S.id₂ ((G.app z').mapHom (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
            ((G.nat m).natInv ((F'.nat k).app (T.id₁ a)))))) := by
  let G := y₁ T f
  let F' := eval1G T p'
  have hCounit_z : ((stCounitApp T p').val.app z).app k =
      (strictifyBicat (T.hom z c)).comp₁ ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))
        ((F'.nat k).app (T.id₁ a)) :=
    stCounitApp_app_eq T p' z k
  have hCast : HEq ((G.nat m).natInv (((stCounitApp T p').val.app z).app k))
      ((G.nat m).natInv ((strictifyBicat (T.hom z c)).comp₁
        ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)) ((F'.nat k).app (T.id₁ a)))) := by
    generalize ((stCounitApp T p').val.app z).app k = u at hCounit_z ⊢
    subst hCounit_z; exact HEq.rfl
  exact hCast.trans (s2_psnat_natInv_comp_heq (G.nat m)
    ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)) ((F'.nat k).app (T.id₁ a)))

private theorem diag2Cell_whiskerL_natInv_combine {Δ : DiagData} {a c b : Δ.Obj}
    (G : Diag1Cell Δ c b) {F₁ F₂ : Diag1Cell Δ a c} (θ : Diag2Cell F₁ F₂)
    {z' z : Δ.I} (m : Δ.E z' z) (k : (Δ.K a z).Obj)
    (K : Strict2Cat) (hK : Δ.K b z' = K)
    {X0 X1 X2 X3 : K.Obj}
    (hX0 : HEq (((Δ.D b m).comp (G.app z)).mapObj ((F₁.app z).mapObj k)) X0)
    (hX1 : HEq ((G.app z').mapObj (((Δ.D c m).comp (F₁.app z)).mapObj k)) X1)
    (hX2 : HEq (((G.app z').comp (Δ.D c m)).mapObj ((F₂.app z).mapObj k)) X2)
    (hX3 : HEq ((G.app z').mapObj (((F₂.app z').comp (Δ.D a m)).mapObj k)) X3)
    {a_hom : K.Hom X2 X3} {b1' b2' : K.Hom X0 X2} {c1' c2' : K.Hom X1 X3} {d_hom : K.Hom X0 X1}
    (β' : K.Hom2 b1' b2') (α' : K.Hom2 c1' c2')
    (hMid' : K.comp₁ c2' d_hom = K.comp₁ a_hom b1')
    (ha : HEq ((G.app z').mapHom ((F₂.nat m).app k)) a_hom)
    (hd : HEq ((G.nat m).app ((F₁.app z).mapObj k)) d_hom)
    (hb1 : HEq ((Δ.K b z').comp₁ ((G.app z').mapHom ((Δ.D c m).mapHom ((θ.app z).app k)))
        ((G.nat m).app ((F₁.app z).mapObj k))) b1')
    (hb2 : HEq ((Δ.K b z').comp₁ ((G.nat m).app ((F₂.app z).mapObj k))
        ((Δ.D b m).mapHom ((G.app z).mapHom ((θ.app z).app k)))) b2')
    (hc1 : HEq ((G.app z').mapHom ((Δ.K c z').comp₁ ((θ.app z').app ((Δ.D a m).mapObj k)) ((F₁.nat m).app k))) c1')
    (hc2 : HEq ((G.app z').mapHom ((Δ.K c z').comp₁ ((F₂.nat m).app k) ((Δ.D c m).mapHom ((θ.app z).app k)))) c2')
    (hβ : HEq ((G.nat m).natInv ((θ.app z).app k)) β')
    (hα : HEq ((G.app z').mapHom2 ((θ.natInv m).app k)) α') :
    HEq (((Diag2Cell.whiskerL G θ).natInv m).app k)
      (K.vcomp (K.hcomp (K.id₂ a_hom) β') (K.vcomp (K.eqToHom₂ hMid') (K.hcomp α' (K.id₂ d_hom)))) := by
  subst hK
  have hW := diag2Cell_whiskerL_natInv_app_heq G θ m k
    ((congrArg (fun w => (Δ.K b z').comp₁ w _) ((G.app z').map_comp₁ ((F₂.nat m).app k) ((Δ.D c m).mapHom ((θ.app z).app k)))).trans ((Δ.K b z').assoc₁ _ _ _))
  cases eq_of_heq hX0
  cases eq_of_heq hX1
  cases eq_of_heq hX2
  cases eq_of_heq hX3
  cases eq_of_heq ha
  cases eq_of_heq hd
  exact hW.trans (s2_wfull_combine (Δ.K b z') _ β' _ α' _ hMid'
    (eq_of_heq hb1) (eq_of_heq hb2) (eq_of_heq hc1) (eq_of_heq hc2) hβ hα)

private theorem eval1G_cons_nil_nat_app (T : GPSTricategory) {a c : T.Obj}
    (g : T.Hom₁ a c) {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    ((eval1G T (.cons g .nil)).nat m).app k = .cons (T.assoc₂ g k m) .nil := rfl

private theorem stCounitApp_natInv_cons_wfull (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a)
    (β' : (strictifyBicat (T.hom z' b)).Hom2
      ((strictifyBicat (T.hom z' b)).comp₁
        (((y₁ T f).app z').mapHom (((gpsDiagData T).D c m).mapHom (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))
        ((strictifyBicat (T.hom z' b)).comp₁
          (((y₁ T f).app z').mapHom (((gpsDiagData T).D c m).mapHom (((eval1G T p').nat k).app (T.id₁ a))))
          (((y₁ T f).nat m).app (T.comp₁ (((eval1G T p').app a).mapObj (T.id₁ a)) k))))
      ((strictifyBicat (T.hom z' b)).comp₁
        ((strictifyBicat (T.hom z' b)).comp₁
          (((y₁ T f).nat m).app (((eval1G T p').app z).mapObj k))
          (((gpsDiagData T).D b m).mapHom (((y₁ T f).app z).mapHom (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
        (((gpsDiagData T).D b m).mapHom (((y₁ T f).app z).mapHom (((eval1G T p').nat k).app (T.id₁ a))))))
    (α' : (strictifyBicat (T.hom z' b)).Hom2
      ((strictifyBicat (T.hom z' b)).comp₁
        (((y₁ T f).app z').mapHom (((eval1G T p').app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
        (((y₁ T f).app z').mapHom
          ((strictifyBicat (T.hom z' c)).comp₁ (((eval1G T p').nat (T.comp₁ k m)).app (T.id₁ a))
            (.cons (T.assoc₂ (((eval1G T p').app a).mapObj (T.id₁ a)) k m) .nil))))
      ((strictifyBicat (T.hom z' b)).comp₁
        (((y₁ T f).app z').mapHom
          ((strictifyBicat (T.hom z' c)).comp₁ (((eval1G T p').nat m).app k)
            (((gpsDiagData T).D c m).mapHom (((eval1G T p').app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
        (((y₁ T f).app z').mapHom (((gpsDiagData T).D c m).mapHom (((eval1G T p').nat k).app (T.id₁ a))))))
    (hβ : HEq (((y₁ T f).nat m).natInv (((stCounitApp T p').val.app z).app k)) β')
    (hα : HEq (((y₁ T f).app z').mapHom2 (((stCounitApp T p').val.natInv m).app k)) α') :
    let S := strictifyBicat (T.hom z' b)
    let G := y₁ T f
    let F' := eval1G T p'
    let ep' := (F'.app a).mapObj (T.id₁ a)
    let D_c_m := (gpsDiagData T).D c m
    HEq (((Diag2Cell.whiskerL G (stCounitApp T p').val).natInv m).app k)
      (S.vcomp
        (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat m).app k))) β')
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := (G.app z').map_comp₁ ((F'.nat m).app k)
              (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
            exact (congrArg (fun w => S.comp₁ (S.comp₁ w _) _) h1).trans
              ((S.assoc₁ _ _ _).trans (S.assoc₁ _ _ _))))
          (S.hcomp α' (S.id₂ ((G.nat m).app (T.comp₁ ep' k)))))) := by
  let S := strictifyBicat (T.hom z' b)
  let S' := strictifyBicat (T.hom z' c)
  let G := y₁ T f
  let F' := eval1G T p'
  let ep' := (F'.app a).mapObj (T.id₁ a)
  let D_b_m := (gpsDiagData T).D b m
  let D_c_m := (gpsDiagData T).D c m
  have hCounit_z : ((stCounitApp T p').val.app z).app k =
      (strictifyBicat (T.hom z c)).comp₁ ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))
        ((F'.nat k).app (T.id₁ a)) :=
    stCounitApp_app_eq T p' z k
  have hSrcEq1 : S.comp₁ ((G.app z').mapHom (D_c_m.mapHom (((stCounitApp T p').val.app z).app k)))
      ((G.nat m).app (T.comp₁ ep' k)) =
    S.comp₁ ((G.app z').mapHom (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))
      (S.comp₁ ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
        ((G.nat m).app (T.comp₁ ep' k))) :=
    (congrArg (fun w => S.comp₁ w _) ((congrArg ((G.app z').mapHom) ((congrArg D_c_m.mapHom hCounit_z).trans (D_c_m.map_comp₁ _ _))).trans ((G.app z').map_comp₁ _ _))).trans (S.assoc₁ _ _ _)
  have hTgtEq1 : S.comp₁ ((G.nat m).app ((F'.app z).mapObj k))
      (D_b_m.mapHom ((G.app z).mapHom (((stCounitApp T p').val.app z).app k))) =
    S.comp₁ (S.comp₁ ((G.nat m).app ((F'.app z).mapObj k))
        (D_b_m.mapHom ((G.app z).mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
      (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a)))) :=
    (congrArg (S.comp₁ _) ((congrArg D_b_m.mapHom ((congrArg (G.app z).mapHom hCounit_z).trans ((G.app z).map_comp₁ _ _))).trans (D_b_m.map_comp₁ _ _))).trans (S.assoc₁ _ _ _).symm
  have hSrcEq2 : (G.app z').mapHom
      (S'.comp₁ (((stCounitApp T p').val.app z').app (T.comp₁ k m))
        (((eval1G T (.cons ep' .nil)).nat m).app k)) =
    S.comp₁ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
      ((G.app z').mapHom (S'.comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
        (.cons (T.assoc₂ ep' k m) .nil))) :=
    (congrArg (G.app z').mapHom
      ((congrArg (S'.comp₁ (((stCounitApp T p').val.app z').app (T.comp₁ k m)))
          (eval1G_cons_nil_nat_app T ep' m k)).trans
        ((congrArg (fun w => S'.comp₁ w (.cons (T.assoc₂ ep' k m) .nil))
            (stCounitApp_app_eq T p' z' (T.comp₁ k m))).trans
          (S'.assoc₁ _ _ _)))).trans ((G.app z').map_comp₁ _ _)
  have hTgtEq2 : (G.app z').mapHom
      (S'.comp₁ ((F'.nat m).app k) (D_c_m.mapHom (((stCounitApp T p').val.app z).app k))) =
    S.comp₁ ((G.app z').mapHom (S'.comp₁ ((F'.nat m).app k)
        (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
      ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))) :=
    (congrArg (G.app z').mapHom ((congrArg (S'.comp₁ _) ((congrArg D_c_m.mapHom hCounit_z).trans (D_c_m.map_comp₁ _ _))).trans (S'.assoc₁ _ _ _).symm)).trans ((G.app z').map_comp₁ _ _)
  have hMid' :
      S.comp₁
        (S.comp₁ ((G.app z').mapHom (S'.comp₁ ((F'.nat m).app k)
          (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
          ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))
        ((G.nat m).app (T.comp₁ ep' k)) =
      S.comp₁ ((G.app z').mapHom ((F'.nat m).app k))
        (S.comp₁ ((G.app z').mapHom (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))
          (S.comp₁ ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
            ((G.nat m).app (T.comp₁ ep' k)))) := by
    have h1 := (G.app z').map_comp₁ ((F'.nat m).app k)
      (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
    exact (congrArg (fun w => S.comp₁ (S.comp₁ w _) _) h1).trans
      ((S.assoc₁ _ _ _).trans (S.assoc₁ _ _ _))
  exact diag2Cell_whiskerL_natInv_combine (Δ := gpsDiagData T) G (stCounitApp T p').val m k
    S rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl β' α' hMid' HEq.rfl HEq.rfl
    (heq_of_eq hSrcEq1) (heq_of_eq hTgtEq1) (heq_of_eq hSrcEq2) (heq_of_eq hTgtEq2) hβ hα

private theorem pullbackGray_whiskerL₂_natInv_of_heq {Δ : DiagData}
    (D : GrayPullbackData (diagramGray Δ)) {a c b : Δ.Obj}
    (q : D.Hom₁ c b) {p₁ p₂ : D.Hom₁ a c}
    (θ : Diag2Cell (D.eval p₁) (D.eval p₂))
    {F₁ F₂ : Diag1Cell Δ a b}
    (W : Diag2Cell F₁ F₂)
    (hF₁ : F₁ = D.eval (D.comp₁ q p₁)) (hF₂ : F₂ = D.eval (D.comp₁ q p₂))
    (hW : HEq W ((pullbackGray (diagramGray Δ) D).whiskerL₂ q θ))
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    HEq ((W.natInv m).app x) (((Diag2Cell.whiskerL (D.eval q) θ).natInv m).app x) := by
  subst hF₁; subst hF₂
  cases eq_of_heq hW
  exact pullbackGray_whiskerL₂_natInv_app_heq D q θ m x

private theorem gpsRawGray_whiskerL₂_cons_natInv_of_eq (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) {p₁ p₂ : Path₁ T a c}
    (θ : Diag2Cell (eval1G T p₁) (eval1G T p₂))
    (W : Diag2Cell (eval1G T (.cons f p₁)) (eval1G T (.cons f p₂)))
    (hW : HEq W ((gpsRawGray T).whiskerL₂ (.cons f .nil) θ))
    {z' z : T.Obj} (m : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    HEq ((W.natInv m).app x) (((Diag2Cell.whiskerL (y₁ T f) θ).natInv m).app x) :=
  (pullbackGray_whiskerL₂_natInv_of_heq (gpsPullbackData T) (.cons f .nil) θ W rfl rfl hW m x).trans
    (diag2Cell_whiskerL_eq_natInv_app_heq (Diag1Cell.comp_id (y₁ T f)) θ m x)

set_option maxHeartbeats 800000 in
private theorem stCounitApp_natInv_cons_lhs (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a)
    {F M H : Diag1Cell (gpsDiagData T) a b}
    (W : Diag2Cell M H)
    (B : Diag2Cell F M)
    (X : Diag2Cell F H)
    (hX : X = Diag2Cell.vcomp W B)
    (hF : F = eval1G T (.cons (T.comp₁ f (((eval1G T p').app a).mapObj (T.id₁ a))) .nil))
    (hM : M = eval1G T (.cons f (.cons (((eval1G T p').app a).mapObj (T.id₁ a)) .nil)))
    (hH : H = eval1G T (.cons f p'))
    (hW : HEq W ((gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val))
    (hB : HEq B (s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) rfl
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T (((eval1G T p').app a).mapObj (T.id₁ a)))
        (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f (((eval1G T p').app a).mapObj (T.id₁ a)))
        (Diag1Cell.id (gpsDiagData T) a))))
    (ih :
      let S' := strictifyBicat (T.hom z' c)
      let F' := eval1G T p'
      let D_c_m := (gpsDiagData T).D c m
      HEq (((stCounitApp T p').val.natInv m).app k)
        (S'.vcomp
          (S'.hcomp ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
            (S'.id₂ (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))
          (S'.vcomp
            (S'.eqToHom₂ (S'.assoc₁ _ _ _).symm)
            (S'.vcomp
              (S'.hcomp ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
                (S'.id₂ (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                  (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))))
              (S'.vcomp
                (S'.eqToHom₂ (by
                  have h1 := (F'.app z').map_comp₁
                    (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                    (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                  exact (S'.assoc₁ _ _ _).symm.trans (congrArg (fun w => S'.comp₁ w _) h1.symm)))
                (S'.hcomp (S'.id₂ ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                  ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))))))) :
    let S := strictifyBicat (T.hom z' b)
    let S' := strictifyBicat (T.hom z' c)
    let G := y₁ T f
    let F' := eval1G T p'
    let ep' := (F'.app a).mapObj (T.id₁ a)
    let D_b_m := (gpsDiagData T).D b m
    let D_c_m := (gpsDiagData T).D c m
    HEq ((X.natInv m).app k)
      (S.vcomp
        (S.hcomp
          (S.vcomp
            (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat m).app k)))
              (S.vcomp
                (S.hcomp ((G.nat m).natInv ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
                  (S.id₂ (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))))))
                (S.vcomp
                  (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
                  (S.hcomp (S.id₂ ((G.app z').mapHom (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
                    ((G.nat m).natInv ((F'.nat k).app (T.id₁ a)))))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (G.app z').map_comp₁ ((F'.nat m).app k)
                  (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
                exact (congrArg (fun w => S.comp₁ (S.comp₁ w _) _) h1).trans
                  ((S.assoc₁ _ _ _).trans (S.assoc₁ _ _ _))))
              (S.hcomp
                (S.vcomp
                  (S.hcomp ((G.app z').mapHom2 ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil)))
                    (S.id₂ ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))))
                  (S.vcomp
                    (S.eqToHom₂ (by
                      have h1 := (G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
                        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                      exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
                    (S.vcomp
                      (S.hcomp ((G.app z').mapHom2 ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m))))
                        (S.id₂ (S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
                          ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))))
                      (S.vcomp
                        (S.eqToHom₂ (by
                          have h1 := (G.app z').map_comp₁
                            ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))
                            ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
                          have h2 := (F'.app z').map_comp₁
                            (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                            (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                          have h3 := (G.app z').map_comp₁
                            ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
                            (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
                          have h4 := (G.app z').map_comp₁
                            ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                            (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))
                          exact (congrArg (S.comp₁ _) (h3.trans (congrArg (S.comp₁ _) h4))).trans
                            ((S.assoc₁ _ _ _).symm.trans
                              (congrArg (fun w => S.comp₁ w _) (h1.symm.trans (congrArg ((G.app z').mapHom) h2.symm))))))
                        (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))))
                          ((G.app z').mapHom2 ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a))))))))
                (S.id₂ ((G.nat m).app (T.comp₁ ep' k))))))
          (S.id₂ (D_b_m.mapHom ((G.nat k).app ep'))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := (G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
              (.cons (T.assoc₂ ep' k m) .nil)
            exact (S.assoc₁ _ _ _).trans
              ((congrArg (S.comp₁ _) ((S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm))).trans
                ((S.assoc₁ _ _ _).symm.trans (S.assoc₁ _ _ _).symm))))
          (S.hcomp (S.id₂ (S.comp₁ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
              ((G.app z').mapHom ((F'.nat (T.comp₁ k m)).app (T.id₁ a)))))
            ((gpsNatCompPhi_y1 T z' z a m k f).app ep')))) := by
  have hV := diag2Cell_vcomp_natInv_app_heq (Δ := gpsDiagData T) hX m k
  subst hF; subst hM; subst hH
  have hWeq : W = (gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val := eq_of_heq hW
  have hBeq : B = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) rfl
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T (((eval1G T p').app a).mapObj (T.id₁ a)))
        (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f (((eval1G T p').app a).mapObj (T.id₁ a)))
        (Diag1Cell.id (gpsDiagData T) a)) := eq_of_heq hB
  let S := strictifyBicat (T.hom z' b)
  let S' := strictifyBicat (T.hom z' c)
  let G := y₁ T f
  let F' := eval1G T p'
  let ep' := (F'.app a).mapObj (T.id₁ a)
  let D_b_m := (gpsDiagData T).D b m
  let D_c_m := (gpsDiagData T).D c m
  have hW_app_z' : (W.app z').app (T.comp₁ k m) =
      S.comp₁ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
        ((G.app z').mapHom ((F'.nat (T.comp₁ k m)).app (T.id₁ a))) := by
    rw [diag2Cell_eq_app_eq hWeq z' (T.comp₁ k m),
      gpsRawGray_whiskerL₂_cons_app_eq T f (stCounitApp T p').val z' (T.comp₁ k m),
      stCounitApp_app_eq T p' z' (T.comp₁ k m)]
    exact (G.app z').map_comp₁ _ _
  have hB_app_z : (B.app z).app k = (G.nat k).app ep' := by
    have hEqB : B = (stBinCompTo T f ep').val := hBeq.trans (stBinCompTo_val T f ep').symm
    exact (diag2Cell_eq_app_eq hEqB z k).trans (stBinCompTo_app_eq T f ep' z k)
  have hB_natInv : HEq ((B.natInv m).app k) ((gpsNatCompPhi_y1 T z' z a m k f).app ep') :=
    stBinCompTo_natInv_app_raw T f ep' B hBeq m k
  have hCounit_z : ((stCounitApp T p').val.app z).app k =
      (strictifyBicat (T.hom z c)).comp₁ ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))
        ((F'.nat k).app (T.id₁ a)) :=
    stCounitApp_app_eq T p' z k
  have hW1 := gpsRawGray_whiskerL₂_cons_natInv_of_eq T f (stCounitApp T p').val W hW m k
  have hW_full := hW1.trans (stCounitApp_natInv_cons_wfull T f p' m k _ _
    (stCounitApp_natInv_cons_splitG T f p' m k)
    (stCounitApp_natInv_cons_mapih T f p' m k ih))
  -- Combine `hV`, `hW_full`, `hB_natInv` into the exact LHS of `s2_counit_natInv_step`
  refine hV.trans ?_
  have hSrcW : S.comp₁ ((W.app z').app (T.comp₁ k m))
      (((eval1G T (.cons f (.cons ep' .nil))).nat m).app k) =
    S.comp₁ (S.comp₁ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
        ((G.app z').mapHom (S'.comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
          (.cons (T.assoc₂ ep' k m) .nil))))
      ((G.nat m).app (T.comp₁ ep' k)) := by
    have h1 := (G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
      (.cons (T.assoc₂ ep' k m) .nil)
    change S.comp₁ ((W.app z').app (T.comp₁ k m))
        (S.comp₁ ((G.app z').mapHom (.cons (T.assoc₂ ep' k m) .nil)) ((G.nat m).app (T.comp₁ ep' k))) = _
    exact (congrArg (fun w => S.comp₁ w _) hW_app_z').trans
      ((S.assoc₁ _ _ _).trans
        ((congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm).trans
          ((S.assoc₁ _ _ _).symm.trans
            (congrArg (fun w => S.comp₁ w _) (congrArg (S.comp₁ _) h1.symm)))))
  have hTgtW : S.comp₁ (((eval1G T (.cons f p')).nat m).app k)
      (D_b_m.mapHom ((W.app z).app k)) =
    S.comp₁ ((G.app z').mapHom ((F'.nat m).app k))
      (S.comp₁ (S.comp₁ ((G.nat m).app ((F'.app z).mapObj k))
          (D_b_m.mapHom ((G.app z).mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))))
        (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))))) := by
    have hWz : (W.app z).app k = (G.app z).mapHom (((stCounitApp T p').val.app z).app k) :=
      (diag2Cell_eq_app_eq hWeq z k).trans
        (gpsRawGray_whiskerL₂_cons_app_eq T f (stCounitApp T p').val z k)
    have hWcomp : D_b_m.mapHom ((W.app z).app k) =
        S.comp₁ (D_b_m.mapHom ((G.app z).mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))
          (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a)))) :=
      (congrArg D_b_m.mapHom (hWz.trans ((congrArg (G.app z).mapHom hCounit_z).trans ((G.app z).map_comp₁ _ _)))).trans
        (D_b_m.map_comp₁ _ _)
    exact (congrArg (S.comp₁ _) hWcomp).trans ((S.assoc₁ _ _ _).trans (congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm))
  have hDomB : S.comp₁ ((B.app z').app (T.comp₁ k m))
      (((eval1G T (.cons (T.comp₁ f ep') .nil)).nat m).app k) =
    S.comp₁ (.cons (T.assoc₂ f ep' (T.comp₁ k m)) .nil)
      (.cons (T.assoc₂ (T.comp₁ f ep') k m) .nil) := by
    have hEqB : B = (stBinCompTo T f ep').val := hBeq.trans (stBinCompTo_val T f ep').symm
    exact congrArg (fun w => S.comp₁ w _) ((diag2Cell_eq_app_eq hEqB z' (T.comp₁ k m)).trans (stBinCompTo_app_eq T f ep' z' (T.comp₁ k m)))
  have hCodB : S.comp₁ (((eval1G T (.cons f (.cons ep' .nil))).nat m).app k)
      (D_b_m.mapHom ((B.app z).app k)) =
    S.comp₁ ((G.app z').mapHom (.cons (T.assoc₂ ep' k m) .nil))
      (S.comp₁ ((G.nat m).app (T.comp₁ ep' k)) (D_b_m.mapHom ((G.nat k).app ep'))) :=
    (congrArg (S.comp₁ _) (congrArg D_b_m.mapHom hB_app_z)).trans (S.assoc₁ _ _ _)
  have hR : D_b_m.mapHom ((B.app z).app k) = D_b_m.mapHom ((G.nat k).app ep') :=
    congrArg D_b_m.mapHom hB_app_z
  have s2_id_heq : ∀ {x y : S.Obj} {u v : S.Hom x y}, u = v → HEq (S.id₂ u) (S.id₂ v) := by
    intro x y u v h; subst h; exact HEq.rfl
  have hWDomB := (congrArg (fun w => S.comp₁ w _) hW_app_z').trans (congrArg (S.comp₁ _) hDomB)
  have hWCodB := (congrArg (fun w => S.comp₁ w _) hW_app_z').trans (congrArg (S.comp₁ _) hCodB)
  have hSrcWR := (congrArg (fun w => S.comp₁ w _) hSrcW).trans (congrArg (S.comp₁ _) hR)
  have hTgtWR := (congrArg (fun w => S.comp₁ w _) hTgtW).trans (congrArg (S.comp₁ _) hR)
  refine s2_vcomp_heq_congr S _ _ _ _ hWDomB hSrcWR hTgtWR
    (s2_hcomp_heq_congr S _ _ _ _ hSrcW hTgtW hR hR hW_full (s2_id_heq hR)) ?_
  refine s2_vcomp_heq_congr S _ _ _ _ hWDomB hWCodB hSrcWR
    (s2_eqToHom₂_eqToHom₂_heq S _ _ hWCodB hSrcWR) ?_
  exact s2_hcomp_heq_congr S _ _ _ _ hW_app_z' hW_app_z' hDomB hCodB (s2_id_heq hW_app_z') hB_natInv

set_option maxHeartbeats 800000 in
private theorem stCounitApp_natInv_cons_rhs (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    let S := strictifyBicat (T.hom z' b)
    let S' := strictifyBicat (T.hom z' c)
    let G := y₁ T f
    let F' := eval1G T p'
    let Fp := eval1G T (.cons f p')
    let ep' := (F'.app a).mapObj (T.id₁ a)
    let D_b_m := (gpsDiagData T).D b m
    let D_c_m := (gpsDiagData T).D c m
    HEq
      (S.vcomp
        (S.hcomp ((Fp.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
          (S.id₂ (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a)))))
        (S.vcomp
          (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
          (S.vcomp
            (S.hcomp ((Fp.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
              (S.id₂ (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k))
                (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a))))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (Fp.app z').map_comp₁
                  (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                  (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
              (S.hcomp (S.id₂ ((Fp.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                ((gpsNatCompPhiPath T z' z a m k (.cons f p')).app (T.id₁ a)))))))
      (S.vcomp
        (S.hcomp
          (S.vcomp (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat m).app k)))
              ((G.nat m).natInv ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (G.app z').map_comp₁ ((F'.nat m).app k)
                  (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
                exact (congrArg (fun w => S.comp₁ w _) h1).trans (S.assoc₁ _ _ _)))
              (S.hcomp ((G.app z').mapHom2 ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil)))
                (S.id₂ ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k)))))))
          (S.id₂ (S.comp₁ (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))))
            (D_b_m.mapHom ((G.nat k).app ep')))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := (G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
              ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
            exact (S.assoc₁ _ _ _).symm.trans
              (congrArg (fun w => S.comp₁ w _) ((S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))))
          (S.vcomp
            (S.hcomp ((G.app z').mapHom2 ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m))))
              (S.id₂ (S.comp₁ (S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
                  ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k))))
                (S.comp₁ (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))))
                  (D_b_m.mapHom ((G.nat k).app ep'))))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (Fp.app z').map_comp₁
                  (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                  (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                exact (congrArg (S.comp₁ _) (congrArg (S.comp₁ _)
                  ((congrArg (S.comp₁ _) (S.assoc₁ _ _ _)).trans (S.assoc₁ _ _ _).symm))).trans
                  ((S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm))))
              (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))))
                (S.vcomp
                  (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))))
                    (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k))))
                      (S.hcomp ((G.nat m).natInv ((F'.nat k).app (T.id₁ a)))
                        (S.id₂ (D_b_m.mapHom ((G.nat k).app ep'))))))
                  (S.vcomp
                    (S.eqToHom₂ (by
                      have h1 := (G.app z').map_comp₁
                        ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
                        (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
                      have h2 := (G.app z').map_comp₁
                        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                        (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))
                      exact (congrArg (fun w => S.comp₁ w _) (h1.trans (congrArg (S.comp₁ _) h2))).trans
                        ((S.assoc₁ _ _ _).trans
                          (congrArg (S.comp₁ _) ((S.assoc₁ _ _ _).trans
                            (congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm))))))
                    (S.vcomp
                      (S.hcomp ((G.app z').mapHom2 ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))
                        (S.id₂ (S.comp₁ ((G.nat m).app (T.comp₁ ep' k)) (D_b_m.mapHom ((G.nat k).app ep')))))
                      (S.vcomp
                        (S.eqToHom₂ (by
                          have h1 := (G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
                            (.cons (T.assoc₂ ep' k m) .nil)
                          exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
                        (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat (T.comp₁ k m)).app (T.id₁ a))))
                          ((gpsNatCompPhi_y1 T z' z a m k f).app ep'))))))))))) := by
  let S := strictifyBicat (T.hom z' b)
  let S' := strictifyBicat (T.hom z' c)
  let G := y₁ T f
  let F' := eval1G T p'
  let Fp := eval1G T (.cons f p')
  let ep' := (F'.app a).mapObj (T.id₁ a)
  let D_b_m := (gpsDiagData T).D b m
  let D_c_m := (gpsDiagData T).D c m
  have hRHS_natInv : HEq ((Fp.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
      (S.vcomp
        (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat m).app k)))
          ((G.nat m).natInv ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := (G.app z').map_comp₁ ((F'.nat m).app k)
              (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
            exact (congrArg (fun w => S.comp₁ w _) h1).trans (S.assoc₁ _ _ _)))
          (S.hcomp ((G.app z').mapHom2 ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil)))
            (S.id₂ ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k))))))) := by
    have h1 := s2_psnat_vcomp_natInv_heq ((F'.nat m).whiskerL (G.app z')) ((G.nat m).whiskerR (F'.app z))
      (.cons (T.leftUnitor₂ k) .nil)
    refine h1.trans ?_
    have hWL : HEq (((F'.nat m).whiskerL (G.app z')).natInv (.cons (T.leftUnitor₂ k) .nil))
        ((G.app z').mapHom2 ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))) := by
      dsimp only [Strict2PsNat.whiskerL]
      exact (s2_heq_eqToHom₂_left S _ _).trans (s2_heq_eqToHom₂_right S _ _)
    have hMidL := (G.app z').map_comp₁ ((F'.nat m).app k)
      (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
    have hDomL := (G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
      ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
    refine s2_vcomp_heq_congr S _ _ _ _
      (congrArg (fun w => S.comp₁ w _) hDomL.symm) rfl rfl HEq.rfl ?_
    refine s2_vcomp_heq_congr S _ _ _ _
      (congrArg (fun w => S.comp₁ w _) hDomL.symm)
      (congrArg (fun w => S.comp₁ w _) hMidL.symm) rfl
      (s2_eqToHom₂_eqToHom₂_heq S _ _ (congrArg (fun w => S.comp₁ w _) hMidL.symm) rfl) ?_
    exact s2_hcomp_heq_congr S _ _ _ _ hDomL.symm hMidL.symm rfl rfl hWL HEq.rfl
  have hRHS_phi : HEq ((gpsNatCompPhiPath T z' z a m k (.cons f p')).app (T.id₁ a))
      (S.vcomp
        (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))))
          (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k))))
            (S.hcomp ((G.nat m).natInv ((F'.nat k).app (T.id₁ a)))
              (S.id₂ (D_b_m.mapHom ((G.nat k).app ep'))))))
        (S.vcomp
          (S.eqToHom₂ (by
            have h1 := (G.app z').map_comp₁
              ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
              (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
            have h2 := (G.app z').map_comp₁
              ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
              (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))
            exact (congrArg (fun w => S.comp₁ w _) (h1.trans (congrArg (S.comp₁ _) h2))).trans
              ((S.assoc₁ _ _ _).trans
                (congrArg (S.comp₁ _) ((S.assoc₁ _ _ _).trans
                  (congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm))))))
          (S.vcomp
            (S.hcomp ((G.app z').mapHom2 ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))
              (S.id₂ (S.comp₁ ((G.nat m).app (T.comp₁ ep' k)) (D_b_m.mapHom ((G.nat k).app ep')))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
                  (.cons (T.assoc₂ ep' k m) .nil)
                exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
              (S.hcomp (S.id₂ ((G.app z').mapHom ((F'.nat (T.comp₁ k m)).app (T.id₁ a))))
                ((gpsNatCompPhi_y1 T z' z a m k f).app ep')))))) := by
    have hPhi := cubeCompPhiComp_app_done (Δ := gpsDiagData T) m k (T.comp₁ k m)
      (fun c' => gpsCompRCompStrict T z' z a c' m k)
      (gpsNatCompPhi_y1 T z' z a m k f) (gpsNatCompPhiPath T z' z a m k p') (T.id₁ a)
      (by
        have h1 := (G.app z').map_comp₁
          ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
          (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
        exact (congrArg (fun w => S.comp₁ w _) h1).trans (S.assoc₁ _ _ _))
      (by
        have h1 := (G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
          (.cons (T.assoc₂ ep' k m) .nil)
        exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm))
    have hSwap := cubeCompSwap_app_done (Δ := gpsDiagData T) m k G F' (T.id₁ a)
    refine hPhi.trans ?_
    have hSwSrc :
        S.comp₁ ((G.app z').mapHom (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
            (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))
          (S.comp₁ ((G.nat m).app (T.comp₁ ep' k)) (D_b_m.mapHom ((G.nat k).app ep'))) =
        S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
          (S.comp₁ (S.comp₁ ((G.app z').mapHom (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
              ((G.nat m).app (T.comp₁ ep' k)))
            (D_b_m.mapHom ((G.nat k).app ep'))) :=
      (congrArg (fun w => S.comp₁ w _) ((G.app z').map_comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
          (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))).trans
        ((S.assoc₁ _ _ _).trans (congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm))
    have hSwTgt :
        S.comp₁ (S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
            ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k))))
          (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a))) =
        S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
          (S.comp₁ (S.comp₁ ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k)))
              (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a)))))
            (D_b_m.mapHom ((G.nat k).app ep'))) :=
      (congrArg (S.comp₁ _) (D_b_m.map_comp₁ ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))) ((G.nat k).app ep'))).trans
        ((S.assoc₁ _ _ _).trans (congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm))
    refine s2_vcomp_heq_congr S _ _ _ _ rfl (congrArg (S.comp₁ _) hSwSrc) (congrArg (S.comp₁ _) hSwTgt)
      (s2_hcomp_heq_congr S _ _ _ _ rfl rfl hSwSrc hSwTgt HEq.rfl hSwap) ?_
    refine s2_vcomp_heq_congr S _ _ _ _ rfl rfl (congrArg (S.comp₁ _) hSwSrc)
      (s2_eqToHom₂_eqToHom₂_heq S _ _ rfl (congrArg (S.comp₁ _) hSwSrc)) HEq.rfl
  -- Combine RHS pieces into the exact RHS of `s2_counit_natInv_step`
  have hDR : D_b_m.mapHom ((Fp.nat k).app (T.id₁ a)) =
      S.comp₁ (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))))
        (D_b_m.mapHom ((G.nat k).app ep')) :=
    D_b_m.map_comp₁ ((G.app z).mapHom ((F'.nat k).app (T.id₁ a))) ((G.nat k).app ep')
  have hNatM_dom : S.comp₁ ((Fp.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
      ((Fp.nat m).app (T.comp₁ (T.id₁ a) k)) =
    S.comp₁ ((G.app z').mapHom (S'.comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))))
      ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k))) :=
    (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _)
      ((G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))).symm)
  have hNatM_cod : S.comp₁ ((Fp.nat m).app k) (D_b_m.mapHom ((Fp.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))) =
    S.comp₁ ((G.app z').mapHom ((F'.nat m).app k))
      (S.comp₁ ((G.nat m).app ((F'.app z).mapObj k))
        (D_b_m.mapHom ((G.app z).mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil))))) :=
    S.assoc₁ _ _ _
  have hPhi_dom :
      S.comp₁ ((Fp.nat (T.comp₁ k m)).app (T.id₁ a)) (.cons (T.assoc₂ (T.comp₁ f ep') k m) .nil) =
      S.comp₁ ((G.app z').mapHom ((F'.nat (T.comp₁ k m)).app (T.id₁ a)))
        (S.comp₁ (.cons (T.assoc₂ f ep' (T.comp₁ k m)) .nil) (.cons (T.assoc₂ (T.comp₁ f ep') k m) .nil)) :=
    S.assoc₁ _ _ _
  have hPhi_cod :
      S.comp₁ ((Fp.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
        (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k)) (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a)))) =
      S.comp₁ ((G.app z').mapHom ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil)))
        (S.comp₁ ((G.app z').mapHom ((F'.nat m).app (T.comp₁ (T.id₁ a) k)))
          (S.comp₁ (S.comp₁ ((G.nat m).app ((F'.app z).mapObj (T.comp₁ (T.id₁ a) k)))
              (D_b_m.mapHom ((G.app z).mapHom ((F'.nat k).app (T.id₁ a)))))
            (D_b_m.mapHom ((G.nat k).app ep')))) :=
    (congrArg (S.comp₁ _) (congrArg (S.comp₁ _) hDR)).trans
      (congrArg (S.comp₁ _) ((S.assoc₁ _ _ _).trans (congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm)))
  have hNatM_dom_DR := (congrArg (fun w => S.comp₁ w _) hNatM_dom).trans (congrArg (S.comp₁ _) hDR)
  have hNatM_cod_DR := (congrArg (fun w => S.comp₁ w _) hNatM_cod).trans (congrArg (S.comp₁ _) hDR)
  have s2_id_heq : ∀ {x y : S.Obj} {u v : S.Hom x y}, u = v → HEq (S.id₂ u) (S.id₂ v) := by
    intro x y u v h; subst h; exact HEq.rfl
  have hId_DR := s2_id_heq hDR
  have hId_mDR := s2_id_heq (congrArg (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k))) hDR)
  refine s2_vcomp_heq_congr S _ _ _ _
    (congrArg (S.comp₁ _) hPhi_dom) hNatM_dom_DR hNatM_cod_DR
    (s2_hcomp_heq_congr S _ _ _ _ hNatM_dom hNatM_cod hDR hDR hRHS_natInv hId_DR) ?_
  refine s2_vcomp_heq_congr S _ _ _ _
    (congrArg (S.comp₁ _) hPhi_dom)
    (congrArg (S.comp₁ _) (congrArg (S.comp₁ _) hDR)) hNatM_dom_DR
    (s2_eqToHom₂_eqToHom₂_heq S _ _ (congrArg (S.comp₁ _) (congrArg (S.comp₁ _) hDR)) hNatM_dom_DR) ?_
  refine s2_vcomp_heq_congr S _ _ _ _
    (congrArg (S.comp₁ _) hPhi_dom)
    (congrArg (S.comp₁ _) (congrArg (S.comp₁ _) hDR)) (congrArg (S.comp₁ _) (congrArg (S.comp₁ _) hDR))
    (s2_hcomp_heq_congr S _ _ _ _ rfl rfl (congrArg (S.comp₁ _) hDR) (congrArg (S.comp₁ _) hDR) HEq.rfl hId_mDR) ?_
  refine s2_vcomp_heq_congr S _ _ _ _
    (congrArg (S.comp₁ _) hPhi_dom)
    (congrArg (S.comp₁ _) hPhi_cod) (congrArg (S.comp₁ _) (congrArg (S.comp₁ _) hDR))
    (s2_eqToHom₂_eqToHom₂_heq S _ _ (congrArg (S.comp₁ _) hPhi_cod) (congrArg (S.comp₁ _) (congrArg (S.comp₁ _) hDR))) ?_
  exact s2_hcomp_heq_congr S _ _ _ _ rfl rfl hPhi_dom hPhi_cod HEq.rfl hRHS_phi

set_option maxHeartbeats 800000 in
private theorem stCounitApp_natInv_app_cons_core (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a)
    {F M H : Diag1Cell (gpsDiagData T) a b}
    (W : Diag2Cell M H)
    (B : Diag2Cell F M)
    (X : Diag2Cell F H)
    (hX : X = Diag2Cell.vcomp W B)
    (hF : F = eval1G T (.cons (T.comp₁ f (((eval1G T p').app a).mapObj (T.id₁ a))) .nil))
    (hM : M = eval1G T (.cons f (.cons (((eval1G T p').app a).mapObj (T.id₁ a)) .nil)))
    (hH : H = eval1G T (.cons f p'))
    (hW : HEq W ((gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val))
    (hB : HEq B (s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) rfl
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T (((eval1G T p').app a).mapObj (T.id₁ a)))
        (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f (((eval1G T p').app a).mapObj (T.id₁ a)))
        (Diag1Cell.id (gpsDiagData T) a))))
    (ih :
      let S' := strictifyBicat (T.hom z' c)
      let F' := eval1G T p'
      let D_c_m := (gpsDiagData T).D c m
      HEq (((stCounitApp T p').val.natInv m).app k)
        (S'.vcomp
          (S'.hcomp ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
            (S'.id₂ (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))
          (S'.vcomp
            (S'.eqToHom₂ (S'.assoc₁ _ _ _).symm)
            (S'.vcomp
              (S'.hcomp ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
                (S'.id₂ (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                  (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))))
              (S'.vcomp
                (S'.eqToHom₂ (by
                  have h1 := (F'.app z').map_comp₁
                    (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                    (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                  exact (S'.assoc₁ _ _ _).symm.trans (congrArg (fun w => S'.comp₁ w _) h1.symm)))
                (S'.hcomp (S'.id₂ ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                  ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))))))) :
    let S := strictifyBicat (T.hom z' b)
    let Fp := eval1G T (.cons f p')
    let D_b_m := (gpsDiagData T).D b m
    HEq ((X.natInv m).app k)
      (S.vcomp
        (S.hcomp ((Fp.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
          (S.id₂ (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a)))))
        (S.vcomp
          (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
          (S.vcomp
            (S.hcomp ((Fp.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
              (S.id₂ (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k))
                (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a))))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (Fp.app z').map_comp₁
                  (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                  (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
              (S.hcomp (S.id₂ ((Fp.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                ((gpsNatCompPhiPath T z' z a m k (.cons f p')).app (T.id₁ a))))))) := by
  let S := strictifyBicat (T.hom z' b)
  let S' := strictifyBicat (T.hom z' c)
  let G := y₁ T f
  let F' := eval1G T p'
  let Fp := eval1G T (.cons f p')
  let ep' := (F'.app a).mapObj (T.id₁ a)
  let D_b_m := (gpsDiagData T).D b m
  let D_c_m := (gpsDiagData T).D c m
  have hLHS := stCounitApp_natInv_cons_lhs T f p' m k W B X hX hF hM hH hW hB ih
  have hRHS := stCounitApp_natInv_cons_rhs T f p' m k
  have hStep := s2_counit_natInv_step S
    ((G.nat m).natInv ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
    ((G.nat m).natInv ((F'.nat k).app (T.id₁ a)))
    ((G.app z').mapHom2 ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil)))
    ((G.app z').mapHom2 ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m))))
    ((G.app z').mapHom2 ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))
    ((gpsNatCompPhi_y1 T z' z a m k f).app ep')
    ((G.app z').map_comp₁ _ _).symm
    ((G.app z').map_comp₁ _ _).symm
    (((G.app z').map_comp₁ _ _).symm.trans (congrArg ((G.app z').mapHom) ((F'.app z').map_comp₁ (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil) (.cons (T.assoc₂ (T.id₁ a) k m) .nil)).symm))
    rfl rfl rfl rfl rfl rfl
    ((congrArg (S.comp₁ _) ((G.app z').map_comp₁ _ _).symm).trans ((G.app z').map_comp₁ _ _).symm)
    ((G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a)) (.cons (T.assoc₂ ep' k m) .nil)).symm
    rfl
    (S.assoc₁ _ _ _).symm
    (by
      have h1 := (G.app z').map_comp₁ ((F'.nat m).app k)
        (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
      exact (congrArg (fun w => S.comp₁ (S.comp₁ w _) _) h1).trans
        ((S.assoc₁ _ _ _).trans (S.assoc₁ _ _ _)))
    (by
      have h1 := (G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
      exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm))
    (by
      have h1 := (G.app z').map_comp₁
        ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))
        ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
      have h2 := (F'.app z').map_comp₁
        (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
        (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
      have h3 := (G.app z').map_comp₁
        ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
        (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
      have h4 := (G.app z').map_comp₁
        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
        (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))
      exact (congrArg (S.comp₁ _) (h3.trans (congrArg (S.comp₁ _) h4))).trans
        ((S.assoc₁ _ _ _).symm.trans
          (congrArg (fun w => S.comp₁ w _) (h1.symm.trans (congrArg ((G.app z').mapHom) h2.symm)))))
    (by
      have h1 := (G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
        (.cons (T.assoc₂ ep' k m) .nil)
      exact (S.assoc₁ _ _ _).trans
        ((congrArg (S.comp₁ _) ((S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm))).trans
          ((S.assoc₁ _ _ _).symm.trans (S.assoc₁ _ _ _).symm)))
    (by
      have h1 := (G.app z').map_comp₁ ((F'.nat m).app k)
        (D_c_m.mapHom ((F'.app z).mapHom (.cons (T.leftUnitor₂ k) .nil)))
      exact (congrArg (fun w => S.comp₁ w _) h1).trans (S.assoc₁ _ _ _))
    (by
      have h1 := (G.app z').map_comp₁ ((F'.app z').mapHom (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
      exact (S.assoc₁ _ _ _).symm.trans
        (congrArg (fun w => S.comp₁ w _) ((S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm))))
    (by
      have h1 := (Fp.app z').map_comp₁
        (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
        (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
      exact (congrArg (S.comp₁ _) (congrArg (S.comp₁ _)
        ((congrArg (S.comp₁ _) (S.assoc₁ _ _ _)).trans (S.assoc₁ _ _ _).symm))).trans
        ((S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
    (by
      have h1 := (G.app z').map_comp₁
        ((F'.app z').mapHom (.cons (T.assoc₂ (T.id₁ a) k m) .nil))
        (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k)) (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))
      have h2 := (G.app z').map_comp₁
        ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
        (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))
      exact (congrArg (fun w => S.comp₁ w _) (h1.trans (congrArg (S.comp₁ _) h2))).trans
        ((S.assoc₁ _ _ _).trans
          (congrArg (S.comp₁ _) ((S.assoc₁ _ _ _).trans
            (congrArg (S.comp₁ _) (S.assoc₁ _ _ _).symm)))))
    (by
      have h1 := (G.app z').map_comp₁ ((F'.nat (T.comp₁ k m)).app (T.id₁ a))
        (.cons (T.assoc₂ ep' k m) .nil)
      exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm))
  have hLHSStep := hLHS.trans hStep
  exact hLHSStep.trans hRHS.symm

private theorem stCounitApp_natInv_app_cons (T : GPSTricategory) {a c b : T.Obj}
    (f : T.Hom₁ c b) (p' : Path₁ T a c)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a)
    (ih :
      let S' := strictifyBicat (T.hom z' c)
      let F' := eval1G T p'
      let D_c_m := (gpsDiagData T).D c m
      HEq (((stCounitApp T p').val.natInv m).app k)
        (S'.vcomp
          (S'.hcomp ((F'.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
            (S'.id₂ (D_c_m.mapHom ((F'.nat k).app (T.id₁ a)))))
          (S'.vcomp
            (S'.eqToHom₂ (S'.assoc₁ _ _ _).symm)
            (S'.vcomp
              (S'.hcomp ((F'.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
                (S'.id₂ (S'.comp₁ ((F'.nat m).app (T.comp₁ (T.id₁ a) k))
                  (D_c_m.mapHom ((F'.nat k).app (T.id₁ a))))))
              (S'.vcomp
                (S'.eqToHom₂ (by
                  have h1 := (F'.app z').map_comp₁
                    (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                    (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                  exact (S'.assoc₁ _ _ _).symm.trans (congrArg (fun w => S'.comp₁ w _) h1.symm)))
                (S'.hcomp (S'.id₂ ((F'.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                  ((gpsNatCompPhiPath T z' z a m k p').app (T.id₁ a)))))))) :
    let S := strictifyBicat (T.hom z' b)
    let Fp := eval1G T (.cons f p')
    let D_b_m := (gpsDiagData T).D b m
    HEq (((stCounitApp T (.cons f p')).val.natInv m).app k)
      (S.vcomp
        (S.hcomp ((Fp.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
          (S.id₂ (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a)))))
        (S.vcomp
          (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
          (S.vcomp
            (S.hcomp ((Fp.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
              (S.id₂ (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k))
                (D_b_m.mapHom ((Fp.nat k).app (T.id₁ a))))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (Fp.app z').map_comp₁
                  (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                  (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
              (S.hcomp (S.id₂ ((Fp.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                ((gpsNatCompPhiPath T z' z a m k (.cons f p')).app (T.id₁ a))))))) :=
  stCounitApp_natInv_app_cons_core T f p' m k
    ((gpsRawGray T).whiskerL₂ (.cons f .nil) (stCounitApp T p').val)
    (stBinCompTo T f (((eval1G T p').app a).mapObj (T.id₁ a))).val
    (stCounitApp T (.cons f p')).val
    (stCounitApp_cons_val T f p')
    rfl rfl rfl
    HEq.rfl
    (heq_of_eq (stBinCompTo_val T f (((eval1G T p').app a).mapObj (T.id₁ a))))
    ih

/-- Pointwise formula for `((stCounitApp T p).val.natInv m).app k` for any `p : Path₁ T a b`. -/
theorem stCounitApp_natInv_app (T : GPSTricategory) {a b : T.Obj}
    (p : Path₁ T a b) {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    let S := strictifyBicat (T.hom z' b)
    let F := eval1G T p
    let D_b_m := (gpsDiagData T).D b m
    HEq (((stCounitApp T p).val.natInv m).app k)
      (S.vcomp
        (S.hcomp ((F.nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
          (S.id₂ (D_b_m.mapHom ((F.nat k).app (T.id₁ a)))))
        (S.vcomp
          (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
          (S.vcomp
            (S.hcomp ((F.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
              (S.id₂ (S.comp₁ ((F.nat m).app (T.comp₁ (T.id₁ a) k))
                (D_b_m.mapHom ((F.nat k).app (T.id₁ a))))))
            (S.vcomp
              (S.eqToHom₂ (by
                have h1 := (F.app z').map_comp₁
                  (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                  (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
              (S.hcomp (S.id₂ ((F.app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                ((gpsNatCompPhiPath T z' z a m k p).app (T.id₁ a))))))) := by
  induction p with
  | nil =>
      let S := strictifyBicat (T.hom z' a)
      have hL : HEq (((stCounitApp T .nil).val.natInv m).app k) (lift21 (T.hom z' a) (T.lamHom k m)) :=
        stLeftUnitTo_natInv_app T a z' z m k
      have hIdR : ∀ {X Y : S.Obj} {u v : S.Hom X Y} (α : S.Hom2 u v),
          HEq (S.hcomp α (S.id₂ (S.id₁ X))) α := by
        intro X Y u v α
        have h := S.hcomp_id_right α
        exact (s2_heq_eqToHom₂_left S _ _).symm.trans
          ((heq_of_eq h).trans (s2_heq_eqToHom₂_right S _ _))
      have hPhiNil : HEq ((gpsNatCompPhiPath T z' z a m k .nil).app (T.id₁ a))
          (S.id₂ (.cons (T.assoc₂ (T.id₁ a) k m) .nil)) :=
        cubeCompPhiId_app_heq (Δ := gpsDiagData T) m k (T.comp₁ k m)
          (fun c' => gpsCompRCompStrict T z' z a c' m k) a (T.id₁ a)
      have hR : HEq
          (S.vcomp
            (S.hcomp (((eval1G T .nil).nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
              (S.id₂ (((gpsDiagData T).D a m).mapHom (((eval1G T .nil).nat k).app (T.id₁ a)))))
            (S.vcomp
              (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
              (S.vcomp
                (S.hcomp (((eval1G T .nil).app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
                  (S.id₂ (S.comp₁ (((eval1G T .nil).nat m).app (T.comp₁ (T.id₁ a) k))
                    (((gpsDiagData T).D a m).mapHom (((eval1G T .nil).nat k).app (T.id₁ a))))))
                (S.vcomp
                  (S.eqToHom₂ (by
                    have h1 := ((eval1G T .nil).app z').map_comp₁
                      (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)
                      (.cons (T.assoc₂ (T.id₁ a) k m) .nil)
                    exact (S.assoc₁ _ _ _).symm.trans (congrArg (fun w => S.comp₁ w _) h1.symm)))
                  (S.hcomp (S.id₂ (((eval1G T .nil).app z').mapHom (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil)))
                    ((gpsNatCompPhiPath T z' z a m k .nil).app (T.id₁ a)))))))
          (lift21 (T.hom z' a) (T.lamHom k m)) := by
        -- Step 1 is id₂, Step 3 is id₂, Step 2 is hcomp (lift21 ...) (id₂ .nil)
        have hStep1 : HEq (((eval1G T .nil).nat m).natInv (.cons (T.leftUnitor₂ k) .nil))
            (S.id₂ (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil)) := by
          dsimp only [eval1G, Diag1Cell.id, Strict2PsNat.id]
          exact s2_eqToHom₂_heq_id S _
        have hStep3 : HEq
            (S.hcomp (S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))
              ((gpsNatCompPhiPath T z' z a m k .nil).app (T.id₁ a)))
            (S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ k m)) (.cons (T.assoc₂ (T.id₁ a) k m) .nil))) := by
          refine (s2_hcomp_heq_congr S _ _ (S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ k m)) .nil))
            (S.id₂ (.cons (T.assoc₂ (T.id₁ a) k m) .nil)) rfl rfl rfl (S.comp₁_id _) HEq.rfl hPhiNil).trans ?_
          rw [S.hcomp_id]
        refine (s2_vcomp_heq_congr S _ _
          (S.id₂ (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil))
          (lift21 (T.hom z' a) (T.lamHom k m))
          rfl rfl rfl ?_ ?_).trans (heq_of_eq (S.id_vcomp _))
        · refine (s2_hcomp_heq_congr S _ _
            (S.id₂ (.cons (T.comp₂ (T.leftUnitor₂ k) (T.id₂ m)) .nil)) (S.id₂ .nil)
            rfl rfl rfl rfl hStep1 HEq.rfl).trans ?_
          rw [S.hcomp_id, S.comp₁_id]
        · refine (s2_heq_eqToHom₂_left S _ _).trans ?_
          refine (s2_vcomp_heq_congr S _ _
            (S.hcomp (lift21 (T.hom z' a) (T.lamHom k m)) (S.id₂ .nil))
            (S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ k m)) (.cons (T.assoc₂ (T.id₁ a) k m) .nil)))
            (S.comp₁_id _).symm (S.comp₁_id _).symm (S.comp₁_id _).symm HEq.rfl ?_).trans ?_
          · exact (s2_heq_eqToHom₂_left S _ _).trans hStep3
          · exact (s2_vcomp_heq_congr S _ _ (lift21 (T.hom z' a) (T.lamHom k m))
              (S.id₂ _) rfl rfl rfl (hIdR _) HEq.rfl).trans (heq_of_eq (S.vcomp_id _))
      exact hL.trans hR.symm
  | cons f p' ih =>
      exact stCounitApp_natInv_app_cons T f p' m k ih

end StCounitHelpers

end TriDHTT
