/-
  TriDHTT — Constructive Local Biequivalences for GPS Tricategory Strictification (Final Assembly)
  Constructs:
  - Section 1: `y₂_natComp`, `y₂_st`, `y₃`, `y₃_path`, and `stToFun`.
  - Section 2: `ofStrict2Functor`, `evalAtId`, and `stInvFun`.
  - Section 3: `stUnit` (via `T.rightUnitor`).
  - Section 4: `stCounit` and `stLocalBiequiv`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSLocalBiequiv

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 1: `y₂_natComp`, `y₃`, and Forward Pseudofunctor `stToFun` -/

section Y2NatCompAndToFun

/-! ### 1a. `strictifyBicat` 4-edge conjugation & `lift2`/`lift23` helpers -/

/-- On a 1-edge path `.cons f .nil`, `compEvalHom Q P (.cons f .nil)` is the identity. -/
theorem compEvalHom_single {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (f : A.Hom x y) :
    compEvalHom Q P (.cons f .nil) =
      C.id₂ (C.comp₁ (Q.mapHom (P.mapHom f)) (C.id₁ (Q.mapObj (P.mapObj x)))) := by
  dsimp only [compEvalHom]
  rw [evalMapInv_single (Q.comp P) f, evalMapHom_single P f, evalMapHom_single Q (P.mapHom f)]
  dsimp only [Pseudofunctor.comp]
  rw [Q.map_vcomp]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (Q.mapHom2 (P.mapHom2 (A.rightUnitorHom f))),
      ← Q.map_vcomp, ← P.map_vcomp, A.rightUnitor_hom_inv, P.map_id₂, Q.map_id₂, C.id_vcomp,
      ← C.vcomp_assoc (Q.mapHom2 (B.rightUnitorHom (P.mapHom f))),
      ← Q.map_vcomp, B.rightUnitor_hom_inv, Q.map_id₂, C.id_vcomp, C.rightUnitor_inv_hom]

/-- `(Strict2Mod.inter (strictifyPsNat η) (gpsCompRCompStrict T z'' z' z c k' k)).app x`
reduces to `lift2` of `η.natHom ((gpsCompRComp ...).app x)`. -/
theorem strictifyPsNat_inter_compRComp_L {A B C D : Bicategory}
    {G₁ G₂ : Pseudofunctor B C} {F₂ : Pseudofunctor A B}
    (Q₁ : Pseudofunctor D B) (Q₂ : Pseudofunctor A D)
    (η : PseudonaturalTrans G₁ G₂)
    (θ : PseudonaturalTrans (Q₁.comp Q₂) F₂)
    (x : A.Obj) :
    (Strict2Mod.inter (strictifyPsNat η) ((strictifyPsNat θ).vcomp (strictifyMapCompTo Q₁ Q₂))).app x =
      (lift2 C (η.natHom (θ.app x)) :
        (strictifyBicat C).Hom2
          (.cons (η.app (F₂.mapObj x)) (.cons (G₁.mapHom (θ.app x)) .nil))
          (.cons (G₂.mapHom (θ.app x)) (.cons (η.app (Q₁.mapObj (Q₂.mapObj x))) .nil))) := by
  exact strictifyPsNat_inter_app η θ x

/-- `(Strict2Mod.inter ((strictifyPsNat θ).vcomp (strictifyMapCompTo Q P)) (strictifyPsNat η)).app x`
reduces to `lift2` of `θ.natHom (η.app x)`. -/
theorem strictifyPsNat_inter_compRComp_R {A B C D : Bicategory}
    {H : Pseudofunctor B D} (Q : Pseudofunctor C D) (P : Pseudofunctor B C)
    {F₁ F₂ : Pseudofunctor A B}
    (θ : PseudonaturalTrans (Q.comp P) H)
    (η : PseudonaturalTrans F₁ F₂)
    (x : A.Obj) :
    (Strict2Mod.inter ((strictifyPsNat θ).vcomp (strictifyMapCompTo Q P)) (strictifyPsNat η)).app x =
      (lift2 D (θ.natHom (η.app x)) :
        (strictifyBicat D).Hom2
          (.cons (θ.app (F₂.mapObj x)) (.cons (Q.mapHom (P.mapHom (η.app x))) .nil))
          (.cons (H.mapHom (η.app x)) (.cons (θ.app (F₁.mapObj x)) .nil))) := by
  have hNat :
      ((strictifyPsNat θ).vcomp (strictifyMapCompTo Q P)).natHom (.cons (η.app x) .nil) =
      (strictifyPsNat θ).natHom (.cons (η.app x) .nil) := by
    let S := strictifyBicat D
    have hMapNat : (strictifyMapCompTo Q P).natHom (.cons (η.app x) .nil) =
        S.id₂ (.cons (Q.mapHom (P.mapHom (η.app x))) .nil) := by
      change D.vcomp (eqToHom2B D rfl) (compEvalHom Q P (.cons (η.app x) .nil)) = _
      rw [compEvalHom_single Q P (η.app x), eqToHom2B_refl, D.id_vcomp]
    dsimp only [Strict2PsNat.vcomp]
    rw [hMapNat]
    have hEval : D.vcomp
        (BicatPath1.evalCompHom D (BicatPath1.cons (θ.app (F₂.mapObj x)) .nil) (BicatPath1.cons (Q.mapHom (P.mapHom (η.app x))) .nil))
        (D.vcomp (D.hcomp (D.id₂ (BicatPath1.cons (θ.app (F₂.mapObj x)) .nil).eval₁) (D.id₂ (BicatPath1.cons (Q.mapHom (P.mapHom (η.app x))) .nil).eval₁))
          (BicatPath1.evalCompInv D (BicatPath1.cons (θ.app (F₂.mapObj x)) .nil) (BicatPath1.cons (Q.mapHom (P.mapHom (η.app x))) .nil))) =
        D.id₂ (BicatPath1.cons (θ.app (F₂.mapObj x)) (BicatPath1.cons (Q.mapHom (P.mapHom (η.app x))) .nil)).eval₁ := by
      rw [D.hcomp_id, D.id_vcomp, BicatPath1.evalComp_hom_inv]
    have h2 : S.hcomp ((strictifyPsNat θ).natHom (.cons (η.app x) .nil)) (S.id₂ (.nil : BicatPath1 D _ _)) =
        (strictifyPsNat θ).natHom (.cons (η.app x) .nil) :=
      s2_hcomp_nil_right_2 D ((strictifyPsNat θ).natHom (.cons (η.app x) .nil))
    change D.vcomp (D.id₂ _) (D.vcomp (S.hcomp ((strictifyPsNat θ).natHom (.cons (η.app x) .nil)) (S.id₂ .nil))
      (D.vcomp (D.id₂ _) (D.vcomp (D.vcomp (BicatPath1.evalCompHom D (BicatPath1.cons (θ.app (F₂.mapObj x)) .nil) (BicatPath1.cons (Q.mapHom (P.mapHom (η.app x))) .nil))
        (D.vcomp (D.hcomp (D.id₂ (BicatPath1.cons (θ.app (F₂.mapObj x)) .nil).eval₁) (D.id₂ (BicatPath1.cons (Q.mapHom (P.mapHom (η.app x))) .nil).eval₁))
          (BicatPath1.evalCompInv D (BicatPath1.cons (θ.app (F₂.mapObj x)) .nil) (BicatPath1.cons (Q.mapHom (P.mapHom (η.app x))) .nil))))
        (D.id₂ _)))) = _
    erw [hEval, h2, D.id_vcomp, D.vcomp_id, D.vcomp_id, D.vcomp_id]
  exact hNat.trans (strictifyPsNat_inter_app θ η x)

/-- On a 2-edge path `.cons u (.cons v .nil)`, `evalMapHom Q` decomposes cleanly via `r2Hom` and `Q.mapCompHom`. -/
theorem evalMapHom_two {B C : Bicategory} (Q : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (u : B.Hom w1 w2) (v : B.Hom w0 w1) :
    evalMapHom Q (.cons u (.cons v .nil)) =
      C.vcomp (Q.mapHom2 (r2Inv B u v))
        (C.vcomp (Q.mapCompHom u v) (r2Hom C (Q.mapHom u) (Q.mapHom v))) := by
  dsimp only [evalMapHom, BicatPath1.eval₁, r2Inv, r2Hom]
  have hr := Q.map_rightUnitor v
  have h1 := congrArg (C.vcomp (Q.mapHom2 (B.rightUnitorInv v))) hr
  rw [← C.vcomp_assoc, ← Q.map_vcomp, B.rightUnitor_inv_hom, Q.map_id₂, C.id_vcomp] at h1
  have hNat := Q.mapComp_natural (B.id₂ u) (B.rightUnitorInv v)
  rw [Q.map_id₂] at hNat
  have hSplit : C.hcomp (C.id₂ (Q.mapHom u)) (C.vcomp (Q.mapHom2 (B.rightUnitorInv v)) (C.rightUnitorHom (Q.mapHom v))) =
      C.vcomp (C.hcomp (C.id₂ (Q.mapHom u)) (Q.mapHom2 (B.rightUnitorInv v)))
        (C.hcomp (C.id₂ (Q.mapHom u)) (C.rightUnitorHom (Q.mapHom v))) := by
    rw [C.interchange, C.id_vcomp]
  rw [h1, hSplit, ← C.vcomp_assoc, ← hNat, C.vcomp_assoc]

/-- On a 2-edge path `.cons u (.cons v .nil)`, `evalMapInv Q` is the inverse of `evalMapHom_two`. -/
theorem evalMapInv_two {B C : Bicategory} (Q : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (u : B.Hom w1 w2) (v : B.Hom w0 w1) :
    evalMapInv Q (.cons u (.cons v .nil)) =
      C.vcomp (r2Inv C (Q.mapHom u) (Q.mapHom v))
        (C.vcomp (Q.mapCompInv u v) (Q.mapHom2 (r2Hom B u v))) := by
  have h1 := evalMap_inv_hom Q (.cons u (.cons v .nil))
  rw [evalMapHom_two Q u v] at h1
  have h2 := congrArg (fun t => C.vcomp t (C.vcomp (r2Inv C (Q.mapHom u) (Q.mapHom v))
    (C.vcomp (Q.mapCompInv u v) (Q.mapHom2 (r2Hom B u v))))) h1
  simp only [C.vcomp_assoc, C.id_vcomp] at h2
  rw [← C.vcomp_assoc (r2Hom C (Q.mapHom u) (Q.mapHom v)), r2_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc (Q.mapCompHom u v), Q.mapComp_hom_inv, C.id_vcomp,
      ← Q.map_vcomp, r2_inv_hom, Q.map_id₂, C.vcomp_id] at h2
  exact h2

/-- `(strictifyMap Q).mapHom2 (lift2 B m)` equals `lift2 C (Q.mapCompInv • Q.mapHom2 m • Q.mapCompHom)`. -/
theorem strictifyMap_mapHom2_lift2 {B C : Bicategory} (Q : Pseudofunctor B C)
    {w0 w1 w1' w2 : B.Obj}
    {u : B.Hom w1 w2} {v : B.Hom w0 w1} {u' : B.Hom w1' w2} {v' : B.Hom w0 w1'}
    (m : B.Hom2 (B.comp₁ u v) (B.comp₁ u' v')) :
    (strictifyMap Q).mapHom2 (lift2 B m) =
      lift2 C (C.vcomp (Q.mapCompInv u' v') (C.vcomp (Q.mapHom2 m) (Q.mapCompHom u v))) := by
  dsimp only [strictifyMap]
  rw [evalMapInv_two Q u' v', evalMapHom_two Q u v, lift2_eq_rightUnitor B m, lift2_eq_rightUnitor C]
  dsimp only [r2Hom, r2Inv]
  simp only [C.vcomp_assoc]
  congr 1; congr 1
  rw [Q.map_vcomp, Q.map_vcomp]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (B.id₂ u') (B.rightUnitorHom v'))),
      ← Q.map_vcomp, B.interchange, B.id_vcomp, B.rightUnitor_hom_inv, B.hcomp_id, Q.map_id₂, C.id_vcomp]
  congr 1
  rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (B.id₂ u) (B.rightUnitorHom v))),
      ← Q.map_vcomp, B.interchange, B.id_vcomp, B.rightUnitor_hom_inv, B.hcomp_id, Q.map_id₂, C.id_vcomp]

/-- Conjugating `hcomp (lift23 C φ) (id₂ [w])` by `r4Hom`/`r3Inv`. -/
theorem r4_conj_hcomp_lift23_id (C : Bicategory)
    {w0 w1 w2 w3 w4 w5 : C.Obj}
    {a1 : C.Hom w2 w5} {a2 : C.Hom w1 w2}
    {b1 : C.Hom w4 w5} {b2 : C.Hom w3 w4} {b3 : C.Hom w1 w3}
    (w : C.Hom w0 w1)
    (φ : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3))) :
    C.vcomp (r4Hom C b1 b2 b3 w)
      (C.vcomp ((strictifyBicat C).hcomp (lift23 C φ) ((strictifyBicat C).id₂ (.cons w .nil)))
        (r3Inv C a1 a2 w)) =
      C.vcomp (C.hcomp (C.id₂ b1) (C.assocHom b2 b3 w))
        (C.vcomp (C.assocHom b1 (C.comp₁ b2 b3) w)
          (C.vcomp (C.hcomp φ (C.id₂ w)) (C.assocInv a1 a2 w))) := by
  let S := strictifyBicat C
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    lift23, r4Hom, r3Hom, r3Inv, r2Hom]
  have hStepB :
      C.vcomp (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.hcomp (C.id₂ b3) (C.rightUnitorHom w))))
        (C.vcomp
          (C.hcomp (C.id₂ b1)
            (C.vcomp
              (C.hcomp (C.id₂ b2)
                (C.vcomp (C.hcomp (C.id₂ b3) (C.leftUnitorHom (C.comp₁ w (C.id₁ w0))))
                  (C.assocHom b3 (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))))
              (C.assocHom b2 (C.comp₁ b3 (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))))
          (C.assocHom b1 (C.comp₁ b2 (C.comp₁ b3 (C.id₁ w1))) (C.comp₁ w (C.id₁ w0)))) =
      C.vcomp (C.hcomp (C.id₂ b1) (C.assocHom b2 b3 w))
        (C.vcomp (C.assocHom b1 (C.comp₁ b2 b3) w)
          (C.hcomp (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3))) (C.rightUnitorHom w))) := by
    rw [C.triangle b3 (C.comp₁ w (C.id₁ w0))]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ b1) _), C.interchange, C.id_vcomp]
    have hIn :
        C.vcomp (C.hcomp (C.id₂ b2) (C.hcomp (C.id₂ b3) (C.rightUnitorHom w)))
          (C.vcomp (C.hcomp (C.id₂ b2) (C.hcomp (C.rightUnitorHom b3) (C.id₂ (C.comp₁ w (C.id₁ w0)))))
            (C.assocHom b2 (C.comp₁ b3 (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))) =
        C.vcomp (C.assocHom b2 b3 w)
          (C.hcomp (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3)) (C.rightUnitorHom w)) := by
      rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
      exact C.assoc_natural (C.id₂ b2) (C.rightUnitorHom b3) (C.rightUnitorHom w)
    rw [hIn]
    have hSplit :
        C.hcomp (C.id₂ b1) (C.vcomp (C.assocHom b2 b3 w) (C.hcomp (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3)) (C.rightUnitorHom w))) =
        C.vcomp (C.hcomp (C.id₂ b1) (C.assocHom b2 b3 w))
          (C.hcomp (C.id₂ b1) (C.hcomp (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3)) (C.rightUnitorHom w))) := by
      rw [C.interchange, C.id_vcomp]
    rw [hSplit, C.vcomp_assoc, C.assoc_natural (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3)) (C.rightUnitorHom w)]
  have hStepA :
      C.vcomp (C.assocInv a1 (C.comp₁ a2 (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))
        (C.vcomp (C.hcomp (C.id₂ a1)
            (C.vcomp (C.assocInv a2 (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))
              (C.hcomp (C.id₂ a2) (C.leftUnitorInv (C.comp₁ w (C.id₁ w0))))))
          (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ a2) (C.rightUnitorInv w)))) =
      C.vcomp (C.hcomp (C.hcomp (C.id₂ a1) (C.rightUnitorInv a2)) (C.rightUnitorInv w))
        (C.assocInv a1 a2 w) := by
    have hF :
        C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ a2) (C.rightUnitorHom w)))
          (C.vcomp (C.hcomp (C.id₂ a1) (C.vcomp (C.hcomp (C.id₂ a2) (C.leftUnitorHom (C.comp₁ w (C.id₁ w0))))
            (C.assocHom a2 (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))))
            (C.assocHom a1 (C.comp₁ a2 (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))) =
        C.vcomp (C.assocHom a1 a2 w)
          (C.hcomp (C.hcomp (C.id₂ a1) (C.rightUnitorHom a2)) (C.rightUnitorHom w)) := by
      rw [C.triangle a2 (C.comp₁ w (C.id₁ w0)),
          ← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
      exact C.assoc_natural (C.id₂ a1) (C.rightUnitorHom a2) (C.rightUnitorHom w)
    have hInv : C.vcomp
        (C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ a2) (C.rightUnitorHom w)))
          (C.vcomp (C.hcomp (C.id₂ a1) (C.vcomp (C.hcomp (C.id₂ a2) (C.leftUnitorHom (C.comp₁ w (C.id₁ w0))))
            (C.assocHom a2 (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))))
            (C.assocHom a1 (C.comp₁ a2 (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))))
        (C.vcomp (C.assocInv a1 (C.comp₁ a2 (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))
          (C.vcomp (C.hcomp (C.id₂ a1) (C.vcomp (C.assocInv a2 (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))
            (C.hcomp (C.id₂ a2) (C.leftUnitorInv (C.comp₁ w (C.id₁ w0))))))
            (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ a2) (C.rightUnitorInv w))))) =
        C.id₂ (C.comp₁ a1 (C.comp₁ a2 w)) := by
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.assocHom a1 _ _), C.assoc_hom_inv, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ a1) (C.vcomp (C.hcomp (C.id₂ a2) (C.leftUnitorHom _)) _)),
          C.interchange, C.id_vcomp, C.vcomp_assoc,
          ← C.vcomp_assoc (C.assocHom a2 _ _), C.assoc_hom_inv, C.id_vcomp,
          C.interchange, C.id_vcomp, C.vcomp_assoc,
          ← C.vcomp_assoc (C.hcomp (C.id₂ a2) (C.leftUnitorHom _))]
      have hL : C.vcomp (C.hcomp (C.id₂ a2) (C.leftUnitorHom (C.comp₁ w (C.id₁ w0))))
          (C.hcomp (C.id₂ a2) (C.leftUnitorInv (C.comp₁ w (C.id₁ w0)))) = C.id₂ _ := by
        rw [C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
      rw [hL, C.id_vcomp, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
          C.rightUnitor_hom_inv, C.hcomp_id, C.hcomp_id]
    rw [hF] at hInv
    have hM := congrArg (C.vcomp (C.vcomp (C.hcomp (C.hcomp (C.id₂ a1) (C.rightUnitorInv a2)) (C.rightUnitorInv w))
      (C.assocInv a1 a2 w))) hInv
    rw [C.vcomp_id, ← C.vcomp_assoc, C.vcomp_assoc (C.hcomp _ _),
        ← C.vcomp_assoc (C.assocInv a1 a2 w), C.assoc_inv_hom, C.id_vcomp,
        C.interchange, C.interchange, C.id_vcomp, C.rightUnitor_inv_hom, C.rightUnitor_inv_hom,
        C.hcomp_id, C.hcomp_id, C.id_vcomp] at hM
    exact hM
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.hcomp (C.id₂ b3) (C.rightUnitorHom w)))),
      ← C.vcomp_assoc (C.vcomp (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.hcomp (C.id₂ b3) (C.rightUnitorHom w)))) _),
      C.vcomp_assoc (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.hcomp (C.id₂ b3) (C.rightUnitorHom w)))),
      hStepB, hStepA]
  simp only [C.vcomp_assoc]
  congr 1; congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3))) (C.rightUnitorHom w)),
      C.interchange, C.vcomp_id,
      ← C.vcomp_assoc (C.hcomp _ (C.rightUnitorHom w)), C.interchange, C.rightUnitor_hom_inv]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3))),
      C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.hcomp_id, C.id_vcomp,
      C.vcomp_assoc, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id]

/-- Conjugating `hcomp (id₂ [u]) (lift23 C φ)` by `r4Hom`/`r3Inv` gives `C.hcomp (C.id₂ u) φ`. -/
theorem r4_conj_hcomp_id_lift23 (C : Bicategory)
    {w0 w1 w2 w3 w4 w5 : C.Obj}
    (u : C.Hom w4 w5)
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    (φ : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3))) :
    C.vcomp (r4Hom C u b1 b2 b3)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons u .nil)) (lift23 C φ))
        (r3Inv C u a1 a2)) =
      C.hcomp (C.id₂ u) φ := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    BicatPath1.eval₁, lift23, r4Hom, r3Hom, r3Inv, r2Hom]
  have hTriR : C.vcomp (C.hcomp (C.id₂ u) (C.leftUnitorHom (C.comp₁ b1 (C.comp₁ b2 (C.comp₁ b3 (C.id₁ w0))))))
      (C.assocHom u (C.id₁ w4) (C.comp₁ b1 (C.comp₁ b2 (C.comp₁ b3 (C.id₁ w0))))) =
      C.hcomp (C.rightUnitorHom u) (C.id₂ _) := C.triangle u _
  have hTriL : C.vcomp (C.assocInv u (C.id₁ w4) (C.comp₁ a1 (C.comp₁ a2 (C.id₁ w0))))
      (C.hcomp (C.id₂ u) (C.leftUnitorInv (C.comp₁ a1 (C.comp₁ a2 (C.id₁ w0))))) =
      C.hcomp (C.rightUnitorInv u) (C.id₂ _) := by
    have h0 := C.triangle u (C.comp₁ a1 (C.comp₁ a2 (C.id₁ w0)))
    have hInv : C.vcomp (C.hcomp (C.rightUnitorHom u) (C.id₂ (C.comp₁ a1 (C.comp₁ a2 (C.id₁ w0)))))
        (C.vcomp (C.assocInv u (C.id₁ w4) (C.comp₁ a1 (C.comp₁ a2 (C.id₁ w0))))
          (C.hcomp (C.id₂ u) (C.leftUnitorInv (C.comp₁ a1 (C.comp₁ a2 (C.id₁ w0)))))) = C.id₂ _ := by
      rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom u _ _), C.assoc_hom_inv,
          C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
    have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv u) (C.id₂ _))) hInv
    rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
        C.id_vcomp, C.vcomp_id] at hFinal
    exact hFinal
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.leftUnitorHom _)), hTriR,
      ← C.vcomp_assoc (C.assocInv u (C.id₁ w4) _), hTriL,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom u) _), C.interchange, C.vcomp_id,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom u) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  congr 1
  simp only [C.vcomp_assoc, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ b2) (C.rightUnitorHom b3))),
      C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv,
      C.hcomp_id, C.hcomp_id, C.id_vcomp,
      C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id]

/-- Conjugating `hcomp (lift2 C m) (id₂ [v, w])` by `r4Hom`/`r4Inv`. -/
theorem r4_conj_hcomp_lift2_id2 (C : Bicategory)
    {w0 w1 w2 w3 w3' w4 : C.Obj}
    {u : C.Hom w3 w4} {v : C.Hom w2 w3} {u' : C.Hom w3' w4} {v' : C.Hom w2 w3'}
    (w : C.Hom w1 w2) (z : C.Hom w0 w1)
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    C.vcomp (r4Hom C u' v' w z)
      (C.vcomp ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w (.cons z .nil))))
        (r4Inv C u v w z)) =
      C.vcomp (C.assocHom u' v' (C.comp₁ w z))
        (C.vcomp (C.hcomp m (C.id₂ (C.comp₁ w z))) (C.assocInv u v (C.comp₁ w z))) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    BicatPath1.eval₁, r4Hom, r4Inv, r3Hom, r3Inv]
  rw [lift2_eq_rightUnitor]
  let W := C.comp₁ w (C.comp₁ z (C.id₁ w0))
  let W' := C.comp₁ w z
  let rW : C.Hom2 W W' := C.hcomp (C.id₂ w) (C.rightUnitorHom z)
  let rWInv : C.Hom2 W' W := C.hcomp (C.id₂ w) (C.rightUnitorInv z)
  have hrW_hi : C.vcomp rW rWInv = C.id₂ W' := by
    dsimp only [rW, rWInv]; rw [C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id]
  have hrW_ih : C.vcomp rWInv rW = C.id₂ W := by
    dsimp only [rW, rWInv]; rw [C.interchange, C.id_vcomp, C.rightUnitor_inv_hom, C.hcomp_id]
  have hStep : ∀ {m1 : C.Obj} (a : C.Hom m1 w4) (b : C.Hom w2 m1),
      C.vcomp (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) rW))
        (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom W))
          (C.assocHom b (C.id₁ w2) W)))
          (C.assocHom a (C.comp₁ b (C.id₁ w2)) W)) =
      C.vcomp (C.assocHom a b W')
        (C.hcomp (C.hcomp (C.id₂ a) (C.rightUnitorHom b)) rW) := by
    intro m1 a b
    rw [C.triangle b W, ← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ a) (C.rightUnitorHom b) rW
  have hStepInv : ∀ {m1 : C.Obj} (a : C.Hom m1 w4) (b : C.Hom w2 m1),
      C.vcomp (C.assocInv a (C.comp₁ b (C.id₁ w2)) W)
        (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.assocInv b (C.id₁ w2) W)
          (C.hcomp (C.id₂ b) (C.leftUnitorInv W))))
          (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) rWInv))) =
      C.vcomp (C.hcomp (C.hcomp (C.id₂ a) (C.rightUnitorInv b)) rWInv)
        (C.assocInv a b W') := by
    intro m1 a b
    have hF := hStep a b
    have hInv : C.vcomp
        (C.vcomp (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) rW))
          (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom W))
            (C.assocHom b (C.id₁ w2) W)))
            (C.assocHom a (C.comp₁ b (C.id₁ w2)) W)))
        (C.vcomp (C.assocInv a (C.comp₁ b (C.id₁ w2)) W)
          (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.assocInv b (C.id₁ w2) W)
            (C.hcomp (C.id₂ b) (C.leftUnitorInv W))))
            (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) rWInv)))) = C.id₂ _ := by
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.assocHom a _ _), C.assoc_hom_inv, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ a) (C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom W)) _)),
          C.interchange, C.id_vcomp, C.vcomp_assoc,
          ← C.vcomp_assoc (C.assocHom b _ _), C.assoc_hom_inv, C.id_vcomp,
          C.interchange, C.id_vcomp, C.vcomp_assoc,
          ← C.vcomp_assoc (C.hcomp (C.id₂ b) (C.leftUnitorHom W))]
      have hL : C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom W)) (C.hcomp (C.id₂ b) (C.leftUnitorInv W)) = C.id₂ _ := by
        rw [C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
      rw [hL, C.id_vcomp, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, hrW_hi, C.hcomp_id, C.hcomp_id]
    rw [hF] at hInv
    have hM := congrArg (C.vcomp (C.vcomp (C.hcomp (C.hcomp (C.id₂ a) (C.rightUnitorInv b)) rWInv)
      (C.assocInv a b W'))) hInv
    rw [C.vcomp_id, ← C.vcomp_assoc, C.vcomp_assoc (C.hcomp _ _),
        ← C.vcomp_assoc (C.assocInv a b W'), C.assoc_inv_hom, C.id_vcomp,
        C.interchange, C.interchange, C.id_vcomp, C.rightUnitor_inv_hom, hrW_ih,
        C.hcomp_id, C.hcomp_id, C.id_vcomp] at hM
    exact hM
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u') (C.hcomp (C.id₂ v') rW)),
      ← C.vcomp_assoc (C.vcomp (C.hcomp (C.id₂ u') (C.hcomp (C.id₂ v') rW)) _),
      C.vcomp_assoc (C.hcomp (C.id₂ u') (C.hcomp (C.id₂ v') rW)),
      hStep u' v', hStepInv u v]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ u') (C.rightUnitorHom v')) rW),
      C.interchange, C.vcomp_id,
      ← C.vcomp_assoc (C.hcomp _ rW), C.interchange, hrW_hi]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u') (C.rightUnitorHom v')),
      C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.id_vcomp,
      C.vcomp_assoc, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id]

/-- Conjugating `hcomp (id₂ [a1]) (hcomp (lift2 C m) (id₂ [w]))` by `r4Hom`/`r4Inv`. -/
theorem r4_conj_hcomp_id_lift2_id (C : Bicategory)
    {w0 w1 w2 w2' w3 w4 : C.Obj}
    (a1 : C.Hom w3 w4)
    {u : C.Hom w2 w3} {v : C.Hom w1 w2} {u' : C.Hom w2' w3} {v' : C.Hom w1 w2'}
    (w : C.Hom w0 w1)
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    C.vcomp (r4Hom C a1 u' v' w)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a1 .nil))
          ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w .nil))))
        (r4Inv C a1 u v w)) =
      C.hcomp (C.id₂ a1)
        (C.vcomp (C.assocHom u' v' w) (C.vcomp (C.hcomp m (C.id₂ w)) (C.assocInv u v w))) := by
  let S := strictifyBicat C
  let f : S.Hom2 (.cons u (.cons v (.cons w .nil))) (.cons u' (.cons v' (.cons w .nil))) :=
    S.hcomp (lift2 C m) (S.id₂ (.cons w .nil))
  have hTri : ∀ {p q : BicatPath1 C w0 w3} (α : S.Hom2 p q),
      S.hcomp (S.id₂ (.cons a1 .nil)) α = C.hcomp (C.id₂ a1) α := by
    intro p q α
    dsimp only [S, strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
    have hTriR : C.vcomp (C.hcomp (C.id₂ a1) (C.leftUnitorHom q.eval₁)) (C.assocHom a1 (C.id₁ w3) q.eval₁) =
        C.hcomp (C.rightUnitorHom a1) (C.id₂ q.eval₁) := C.triangle a1 q.eval₁
    have hTriL : C.vcomp (C.assocInv a1 (C.id₁ w3) p.eval₁) (C.hcomp (C.id₂ a1) (C.leftUnitorInv p.eval₁)) =
        C.hcomp (C.rightUnitorInv a1) (C.id₂ p.eval₁) := by
      have h0 := C.triangle a1 p.eval₁
      have hInv : C.vcomp (C.hcomp (C.rightUnitorHom a1) (C.id₂ p.eval₁))
          (C.vcomp (C.assocInv a1 (C.id₁ w3) p.eval₁) (C.hcomp (C.id₂ a1) (C.leftUnitorInv p.eval₁))) = C.id₂ _ := by
        rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom a1 _ _), C.assoc_hom_inv,
            C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
      have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv a1) (C.id₂ p.eval₁))) hInv
      rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
          C.id_vcomp, C.vcomp_id] at hFinal
      exact hFinal
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ a1) (C.leftUnitorHom _)), hTriR, hTriL,
        ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a1) _), C.interchange, C.vcomp_id,
        C.interchange, C.rightUnitor_hom_inv, C.vcomp_id, C.id_vcomp]
  rw [hTri f]
  dsimp only [r4Hom, r4Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  exact congrArg (C.hcomp (C.id₂ a1)) (r3_conj_hcomp_lift2_id C w m)

/-- Helper: left-whiskering in `strictifyBicat C` by a single edge `.cons a1 .nil` is `C.hcomp (C.id₂ a1)`. -/
theorem s2_hcomp_id_single (C : Bicategory) {w0 w3 w4 : C.Obj}
    (a1 : C.Hom w3 w4) {p q : BicatPath1 C w0 w3} (α : (strictifyBicat C).Hom2 p q) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a1 .nil)) α = C.hcomp (C.id₂ a1) α := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
  have hTriR : C.vcomp (C.hcomp (C.id₂ a1) (C.leftUnitorHom q.eval₁)) (C.assocHom a1 (C.id₁ w3) q.eval₁) =
      C.hcomp (C.rightUnitorHom a1) (C.id₂ q.eval₁) := C.triangle a1 q.eval₁
  have hTriL : C.vcomp (C.assocInv a1 (C.id₁ w3) p.eval₁) (C.hcomp (C.id₂ a1) (C.leftUnitorInv p.eval₁)) =
      C.hcomp (C.rightUnitorInv a1) (C.id₂ p.eval₁) := by
    have h0 := C.triangle a1 p.eval₁
    have hInv : C.vcomp (C.hcomp (C.rightUnitorHom a1) (C.id₂ p.eval₁))
        (C.vcomp (C.assocInv a1 (C.id₁ w3) p.eval₁) (C.hcomp (C.id₂ a1) (C.leftUnitorInv p.eval₁))) = C.id₂ _ := by
      rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom a1 _ _), C.assoc_hom_inv,
          C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
    have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv a1) (C.id₂ p.eval₁))) hInv
    rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
        C.id_vcomp, C.vcomp_id] at hFinal
    exact hFinal
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ a1) (C.leftUnitorHom _)), hTriR, hTriL,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a1) _), C.interchange, C.vcomp_id,
      C.interchange, C.rightUnitor_hom_inv, C.vcomp_id, C.id_vcomp]

/-- Conjugating `hcomp (id₂ [a1]) (hcomp (id₂ [c1]) (lift2 C m))` by `r4Hom`/`r4Inv`. -/
theorem r4_conj_hcomp_id_id_lift2 (C : Bicategory)
    {w0 w1 w1' w2 w3 w4 : C.Obj}
    (a1 : C.Hom w3 w4) (c1 : C.Hom w2 w3)
    {u : C.Hom w1 w2} {v : C.Hom w0 w1} {u' : C.Hom w1' w2} {v' : C.Hom w0 w1'}
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    C.vcomp (r4Hom C a1 c1 u' v')
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a1 .nil))
          ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons c1 .nil)) (lift2 C m)))
        (r4Inv C a1 c1 u v)) =
      C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ c1) m) := by
  let S := strictifyBicat C
  let f : S.Hom2 (.cons c1 (.cons u (.cons v .nil))) (.cons c1 (.cons u' (.cons v' .nil))) :=
    S.hcomp (S.id₂ (.cons c1 .nil)) (lift2 C m)
  rw [s2_hcomp_id_single C a1 f]
  dsimp only [r4Hom, r4Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  exact congrArg (C.hcomp (C.id₂ a1)) (r3_conj_hcomp_id_lift2 C c1 m)

/-- Generic bridge: lift a 7-face bicategory coherence equation in `C` to the corresponding
3-edge-to-4-edge `strictifyBicat C` equation on `lift2` / `lift23` faces. -/
theorem r4_cube_of_bicat (C : Bicategory)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : C.Obj}
    {a1 : C.Hom w7 w9} {a2 : C.Hom w2 w7} {a3 : C.Hom w1 w2} {a4 : C.Hom w0 w1}
    {b1 : C.Hom w8 w9} {b2 : C.Hom w4 w8} {b3 : C.Hom w0 w4}
    {c1 : C.Hom w3 w7} {c2 : C.Hom w4 w3} {c3 : C.Hom w1 w3}
    {d1 : C.Hom w6 w9} {d2 : C.Hom w2 w6}
    {e1 : C.Hom w5 w6} {e2 : C.Hom w0 w5} {f1 : C.Hom w5 w8}
    (m1a : C.Hom2 (C.comp₁ c1 c3) (C.comp₁ a2 a3))
    (m1b : C.Hom2 (C.comp₁ c2 b3) (C.comp₁ c3 a4))
    (φ2 : C.Hom2 (C.comp₁ b1 b2) (C.comp₁ a1 (C.comp₁ c1 c2)))
    (iA : C.Hom2 (C.comp₁ d1 d2) (C.comp₁ a1 a2))
    (φ1 : C.Hom2 (C.comp₁ e1 e2) (C.comp₁ d2 (C.comp₁ a3 a4)))
    (m2 : C.Hom2 (C.comp₁ b1 f1) (C.comp₁ d1 e1))
    (iB : C.Hom2 (C.comp₁ b2 b3) (C.comp₁ f1 e2))
    (hBicat :
      C.vcomp (C.hcomp (C.id₂ a1) (C.vcomp (C.assocHom a2 a3 a4) (C.vcomp (C.hcomp m1a (C.id₂ a4)) (C.assocInv c1 c3 a4))))
        (C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ c1) m1b))
          (C.vcomp (C.hcomp (C.id₂ a1) (C.assocHom c1 c2 b3))
            (C.vcomp (C.assocHom a1 (C.comp₁ c1 c2) b3)
              (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))))) =
      C.vcomp (C.assocHom a1 a2 (C.comp₁ a3 a4))
        (C.vcomp (C.hcomp iA (C.id₂ (C.comp₁ a3 a4)))
          (C.vcomp (C.assocInv d1 d2 (C.comp₁ a3 a4))
            (C.vcomp (C.hcomp (C.id₂ d1) φ1)
              (C.vcomp (C.assocHom d1 e1 e2)
                (C.vcomp (C.hcomp m2 (C.id₂ e2))
                  (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB)))))))) :
    let S := strictifyBicat C
    let fL1a : S.Hom2 (.cons a1 (.cons c1 (.cons c3 (.cons a4 .nil)))) (.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil)))) :=
      S.hcomp (S.id₂ (.cons a1 .nil)) (S.hcomp (lift2 C m1a) (S.id₂ (.cons a4 .nil)))
    let fL1b : S.Hom2 (.cons a1 (.cons c1 (.cons c2 (.cons b3 .nil)))) (.cons a1 (.cons c1 (.cons c3 (.cons a4 .nil)))) :=
      S.hcomp (S.id₂ (.cons a1 .nil)) (S.hcomp (S.id₂ (.cons c1 .nil)) (lift2 C m1b))
    let fL2 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons c1 (.cons c2 (.cons b3 .nil)))) :=
      S.hcomp (lift23 C φ2) (S.id₂ (.cons b3 .nil))
    let fR1 : S.Hom2 (.cons d1 (.cons d2 (.cons a3 (.cons a4 .nil)))) (.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil)))) :=
      S.hcomp (lift2 C iA) (S.id₂ (.cons a3 (.cons a4 .nil)))
    let fR2 : S.Hom2 (.cons d1 (.cons e1 (.cons e2 .nil))) (.cons d1 (.cons d2 (.cons a3 (.cons a4 .nil)))) :=
      S.hcomp (S.id₂ (.cons d1 .nil)) (lift23 C φ1)
    let fR3 : S.Hom2 (.cons b1 (.cons f1 (.cons e2 .nil))) (.cons d1 (.cons e1 (.cons e2 .nil))) :=
      S.hcomp (lift2 C m2) (S.id₂ (.cons e2 .nil))
    let fR4 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons b1 (.cons f1 (.cons e2 .nil))) :=
      S.hcomp (S.id₂ (.cons b1 .nil)) (lift2 C iB)
    S.vcomp fL1a (S.vcomp fL1b fL2) = S.vcomp fR1 (S.vcomp fR2 (S.vcomp fR3 fR4)) := by
  intro S fL1a fL1b fL2 fR1 fR2 fR3 fR4
  have hLHS :
      C.vcomp (r4Hom C a1 a2 a3 a4) (C.vcomp (C.vcomp fL1a (C.vcomp fL1b fL2)) (r3Inv C b1 b2 b3)) =
      C.vcomp (C.hcomp (C.id₂ a1) (C.vcomp (C.assocHom a2 a3 a4) (C.vcomp (C.hcomp m1a (C.id₂ a4)) (C.assocInv c1 c3 a4))))
        (C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ c1) m1b))
          (C.vcomp (C.hcomp (C.id₂ a1) (C.assocHom c1 c2 b3))
            (C.vcomp (C.assocHom a1 (C.comp₁ c1 c2) b3)
              (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))))) := by
    calc C.vcomp (r4Hom C a1 a2 a3 a4) (C.vcomp (C.vcomp fL1a (C.vcomp fL1b fL2)) (r3Inv C b1 b2 b3))
        = C.vcomp (C.vcomp (r4Hom C a1 a2 a3 a4) (C.vcomp fL1a (r4Inv C a1 c1 c3 a4)))
            (C.vcomp (C.vcomp (r4Hom C a1 c1 c3 a4) (C.vcomp fL1b (r4Inv C a1 c1 c2 b3)))
              (C.vcomp (r4Hom C a1 c1 c2 b3) (C.vcomp fL2 (r3Inv C b1 b2 b3)))) := by
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r4Inv C a1 c1 c3 a4) (r4Hom C a1 c1 c3 a4), r4_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r4Inv C a1 c1 c2 b3) (r4Hom C a1 c1 c2 b3), r4_inv_hom, C.id_vcomp]
      _ = _ := by
            rw [r4_conj_hcomp_id_lift2_id C a1 a4 m1a,
                r4_conj_hcomp_id_id_lift2 C a1 c1 m1b,
                r4_conj_hcomp_lift23_id C b3 φ2]
  have hRHS :
      C.vcomp (r4Hom C a1 a2 a3 a4)
        (C.vcomp (C.vcomp fR1 (C.vcomp fR2 (C.vcomp fR3 fR4))) (r3Inv C b1 b2 b3)) =
      C.vcomp (C.assocHom a1 a2 (C.comp₁ a3 a4))
        (C.vcomp (C.hcomp iA (C.id₂ (C.comp₁ a3 a4)))
          (C.vcomp (C.assocInv d1 d2 (C.comp₁ a3 a4))
            (C.vcomp (C.hcomp (C.id₂ d1) φ1)
              (C.vcomp (C.assocHom d1 e1 e2)
                (C.vcomp (C.hcomp m2 (C.id₂ e2))
                  (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB))))))) := by
    calc C.vcomp (r4Hom C a1 a2 a3 a4)
            (C.vcomp (C.vcomp fR1 (C.vcomp fR2 (C.vcomp fR3 fR4))) (r3Inv C b1 b2 b3))
        = C.vcomp (C.vcomp (r4Hom C a1 a2 a3 a4) (C.vcomp fR1 (r4Inv C d1 d2 a3 a4)))
            (C.vcomp (C.vcomp (r4Hom C d1 d2 a3 a4) (C.vcomp fR2 (r3Inv C d1 e1 e2)))
              (C.vcomp (C.vcomp (r3Hom C d1 e1 e2) (C.vcomp fR3 (r3Inv C b1 f1 e2)))
                (C.vcomp (r3Hom C b1 f1 e2) (C.vcomp fR4 (r3Inv C b1 b2 b3))))) := by
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r4Inv C d1 d2 a3 a4) (r4Hom C d1 d2 a3 a4), r4_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C d1 e1 e2) (r3Hom C d1 e1 e2), r3_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C b1 f1 e2) (r3Hom C b1 f1 e2), r3_inv_hom, C.id_vcomp]
      _ = _ := by
            rw [r4_conj_hcomp_lift2_id2 C a3 a4 iA,
                r4_conj_hcomp_id_lift23 C d1 φ1,
                r3_conj_hcomp_lift2_id C e2 m2,
                r3_conj_hcomp_id_lift2 C b1 iB]
            simp only [C.vcomp_assoc]
  have hEq := hLHS.trans (hBicat.trans hRHS.symm)
  have hL1 := congrArg (fun t => C.vcomp (r4Inv C a1 a2 a3 a4) (C.vcomp t (r3Hom C b1 b2 b3))) hEq
  simp only [C.vcomp_assoc] at hL1
  rw [← C.vcomp_assoc (r4Inv C a1 a2 a3 a4) (r4Hom C a1 a2 a3 a4),
      r4_inv_hom C a1 a2 a3 a4, C.id_vcomp,
      r3_inv_hom C b1 b2 b3, C.vcomp_id] at hL1
  rw [← C.vcomp_assoc (r4Inv C a1 a2 a3 a4) (r4Hom C a1 a2 a3 a4),
      r4_inv_hom C a1 a2 a3 a4, C.id_vcomp, C.vcomp_id] at hL1
  exact hL1

/-! ### Section 1b: `y₂_natComp` -/

private theorem pentInv_nat' (T : GPSTricategory) {a b c d e : T.Obj}
    {k₁ k₂ : T.Hom₁ d e} {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (δ : T.Hom₂ k₁ k₂) (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α)))) (T.pentInv k₁ h₁ g₁ f₁))
      (T.pentTgtNat δ γ β α) =
    T.vcomp₃
      (T.pentSrcNat δ γ β α)
      (T.hcomp₃ (T.pentInv k₂ h₂ g₂ f₂) (T.id₃ (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))) := by
  let B := T.hom a e
  have h : B.vcomp (B.hcomp (B.id₂ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α)))) (T.pentHom k₁ h₁ g₁ f₁)) (T.pentSrcNat δ γ β α) =
      B.vcomp (T.pentTgtNat δ γ β α) (B.hcomp (T.pentHom k₂ h₂ g₂ f₂) (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))) :=
    T.pent_nat δ γ β α
  have h1 := congrArg (fun m => B.vcomp (B.hcomp (B.id₂ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α)))) (T.pentInv k₁ h₁ g₁ f₁))
    (B.vcomp m (B.hcomp (T.pentInv k₂ h₂ g₂ f₂) (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))))) h
  have hInv1 : B.vcomp (T.pentInv k₁ h₁ g₁ f₁) (T.pentHom k₁ h₁ g₁ f₁) = B.id₂ (T.pentSrc k₁ h₁ g₁ f₁) :=
    T.pent_inv_hom k₁ h₁ g₁ f₁
  have hInv2 : B.vcomp (T.pentHom k₂ h₂ g₂ f₂) (T.pentInv k₂ h₂ g₂ f₂) = B.id₂ (T.pentTgt k₂ h₂ g₂ f₂) :=
    T.pent_hom_inv k₂ h₂ g₂ f₂
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ _) (T.pentInv k₁ h₁ g₁ f₁)),
      ← B.vcomp_assoc (B.hcomp (B.id₂ _) (T.pentInv k₁ h₁ g₁ f₁)),
      B.interchange, B.id_vcomp, hInv1, B.hcomp_id, B.id_vcomp] at h1
  rw [B.vcomp_assoc (T.pentTgtNat δ γ β α), B.interchange,
      B.id_vcomp, hInv2, B.hcomp_id, B.vcomp_id] at h1
  exact h1.symm

private def y2nc_mIdInv (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    (T.hom z' b).Hom2
      (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
      (T.comp₂ α (T.id₂ (T.comp₁ x k))) :=
  (T.comp z' a b).mapHom2
    (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
    (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k))) (g := (α, T.id₂ (T.comp₁ x k)))
    ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k))

private def y2nc_mOut (T : GPSTricategory) (z'' z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    (T.hom z'' b).Hom2
      (T.comp₂ α (T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k'))))
      (T.comp₂ α (T.id₂ (T.comp₁ x (T.comp₁ k k')))) :=
  (T.hom z'' b).vcomp
    (y2nc_mIdInv T z'' z a b α x (T.comp₁ k k'))
    ((T.comp z'' a b).mapHom2
      (a := (f, T.comp₁ x (T.comp₁ k k'))) (b := (g, T.comp₁ x (T.comp₁ k k')))
      (f := (α, T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k'))))
      (g := (α, T.comp₂ (T.id₂ x) (T.id₂ (T.comp₁ k k'))))
      ((T.hom a b).id₂ α,
        (T.comp z'' z a).mapHom2
          (a := (x, T.comp₁ k k')) (b := (x, T.comp₁ k k'))
          (f := (T.id₂ x, T.comp₂ (T.id₂ k) (T.id₂ k')))
          (g := (T.id₂ x, T.id₂ (T.comp₁ k k')))
          ((T.hom z a).id₂ (T.id₂ x), (T.comp z'' z' z).mapIdInv (k, k'))))

private theorem leftUnitorInv_id_eq_rightUnitorInv_id' (C : Bicategory) (x : C.Obj) :
    C.leftUnitorInv (C.id₁ x) = C.rightUnitorInv (C.id₁ x) := by
  have hEq := C.leftUnitor_id_eq_rightUnitor_id x
  have h1 := congrArg (fun m => C.vcomp (C.leftUnitorInv (C.id₁ x)) (C.vcomp m (C.rightUnitorInv (C.id₁ x)))) hEq
  rw [← C.vcomp_assoc (C.leftUnitorInv _), C.leftUnitor_inv_hom, C.id_vcomp,
      C.rightUnitor_hom_inv, C.vcomp_id] at h1
  exact h1.symm

/-- Target (RHS) reduction for `y2_natComp_bicat`: relates `m2` and `iB` to `y2nc_mOut` and `pentTgtNat`. -/
private theorem y2_natComp_tgt_lem (T : GPSTricategory) (z'' z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    let B := T.hom z'' b
    let b1 := T.assoc₂ g x (T.comp₁ k k')
    let b2 := T.assoc₂ (T.comp₁ g x) k k'
    let b3 := T.comp₂ (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.id₂ k')
    let d1 := T.comp₂ α (T.id₂ (T.comp₁ x (T.comp₁ k k')))
    let e1 := T.assoc₂ f x (T.comp₁ k k')
    let e2 := T.assoc₂ (T.comp₁ f x) k k'
    let f1 := T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ (T.comp₁ k k'))
    let m2 : B.Hom2 (B.comp₁ b1 f1) (B.comp₁ d1 e1) :=
      (y2NatMod T z'' z a b α (T.comp₁ k k')).app x
    let iB : B.Hom2 (B.comp₁ b2 b3) (B.comp₁ f1 e2) :=
      (gpsCompRComp T z'' z' z b k' k).natHom ((gpsCompL₂ T z a b α).app x)
    B.vcomp (B.assocHom d1 e1 e2)
      (B.vcomp (B.hcomp m2 (B.id₂ e2))
        (B.vcomp (B.assocInv b1 f1 e2) (B.hcomp (B.id₂ b1) iB))) =
    B.vcomp (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ (T.pentTgt f x k k')))
      (B.vcomp (T.pentTgtNat α (T.id₂ x) (T.id₂ k) (T.id₂ k')) (B.assocInv b1 b2 b3)) := by
  intro B b1 b2 b3 d1 e1 e2 f1 m2 iB
  let u3 := T.comp₂ α (T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k')))
  let u3Mid := T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ (T.comp₁ k k')))
  let f1Pre := T.comp₂ (T.comp₂ α (T.id₂ x)) (T.comp₂ (T.id₂ k) (T.id₂ k'))
  let mMidB : B.Hom2 f1Pre f1 :=
    (T.comp z'' z b).mapHom2
      (a := (T.comp₁ f x, T.comp₁ k k')) (b := (T.comp₁ g x, T.comp₁ k k'))
      (f := (T.comp₂ α (T.id₂ x), T.comp₂ (T.id₂ k) (T.id₂ k')))
      (g := (T.comp₂ α (T.id₂ x), T.id₂ (T.comp₁ k k')))
      ((T.hom z b).id₂ (T.comp₂ α (T.id₂ x)), (T.comp z'' z' z).mapIdInv (k, k'))
  let mMidA : B.Hom2 u3 u3Mid :=
    (T.comp z'' a b).mapHom2
      (a := (f, T.comp₁ x (T.comp₁ k k'))) (b := (g, T.comp₁ x (T.comp₁ k k')))
      (f := (α, T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k'))))
      (g := (α, T.comp₂ (T.id₂ x) (T.id₂ (T.comp₁ k k'))))
      ((T.hom a b).id₂ α,
        (T.comp z'' z a).mapHom2
          (a := (x, T.comp₁ k k')) (b := (x, T.comp₁ k k'))
          (f := (T.id₂ x, T.comp₂ (T.id₂ k) (T.id₂ k')))
          (g := (T.id₂ x, T.id₂ (T.comp₁ k k')))
          ((T.hom z a).id₂ (T.id₂ x), (T.comp z'' z' z).mapIdInv (k, k')))
  let mIdTop : B.Hom2 u3Mid d1 := y2nc_mIdInv T z'' z a b α x (T.comp₁ k k')
  let nh2 : B.Hom2 (B.comp₁ b1 f1Pre) (B.comp₁ u3 e1) :=
    (T.assoc z'' z a b).toFun.natHom
      (a := ((f, x), T.comp₁ k k')) (b := ((g, x), T.comp₁ k k'))
      ((α, T.id₂ x), T.comp₂ (T.id₂ k) (T.id₂ k'))
  let nh2' : B.Hom2 (B.comp₁ b1 f1) (B.comp₁ u3Mid e1) :=
    (T.assoc z'' z a b).toFun.natHom
      (a := ((f, x), T.comp₁ k k')) (b := ((g, x), T.comp₁ k k'))
      ((α, T.id₂ x), T.id₂ (T.comp₁ k k'))
  let nh1 : B.Hom2 (B.comp₁ b2 b3) (B.comp₁ f1Pre e2) :=
    (T.assoc z'' z' z b).toFun.natHom
      (a := ((T.comp₁ f x, k), k')) (b := ((T.comp₁ g x, k), k'))
      ((T.comp₂ α (T.id₂ x), T.id₂ k), T.id₂ k')
  have hNat : B.vcomp nh2' (B.hcomp (B.id₂ b1) mMidB) =
      B.vcomp (B.hcomp mMidA (B.id₂ e1)) nh2 := by
    have h0 := ((T.assoc z'' z a b).toFun.nat_naturality
      (a := ((f, x), T.comp₁ k k')) (b := ((g, x), T.comp₁ k k'))
      (f₁ := ((α, T.id₂ x), T.comp₂ (T.id₂ k) (T.id₂ k')))
      (f₂ := ((α, T.id₂ x), T.id₂ (T.comp₁ k k')))
      (((T.hom a b).id₂ α, (T.hom z a).id₂ (T.id₂ x)), (T.comp z'' z' z).mapIdInv (k, k'))).symm
    have hMidEq :
        (((T.comp z'' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z'' z)))).mapHom2
          (a := ((f, x), T.comp₁ k k')) (b := ((g, x), T.comp₁ k k'))
          (f := ((α, T.id₂ x), T.comp₂ (T.id₂ k) (T.id₂ k')))
          (g := ((α, T.id₂ x), T.id₂ (T.comp₁ k k')))
          (((T.hom a b).id₂ α, (T.hom z a).id₂ (T.id₂ x)), (T.comp z'' z' z).mapIdInv (k, k'))) = mMidB :=
      congrArg (fun u => (T.comp z'' z b).mapHom2
          (a := (T.comp₁ f x, T.comp₁ k k')) (b := (T.comp₁ g x, T.comp₁ k k'))
          (f := (T.comp₂ α (T.id₂ x), T.comp₂ (T.id₂ k) (T.id₂ k')))
          (g := (T.comp₂ α (T.id₂ x), T.id₂ (T.comp₁ k k')))
          (u, (T.comp z'' z' z).mapIdInv (k, k')))
        ((T.comp z a b).map_id₂ (a := (f, x)) (b := (g, x)) (α, T.id₂ x))
    rw [hMidEq] at h0
    exact h0
  have hiB_eq : iB = B.vcomp (B.hcomp mMidB (B.id₂ e2)) nh1 := rfl
  have hm2_eq : m2 = B.vcomp (B.hcomp mIdTop (B.id₂ e1)) nh2' := rfl
  rw [hiB_eq, hm2_eq]
  have hSplit1 : B.hcomp (B.id₂ b1) (B.vcomp (B.hcomp mMidB (B.id₂ e2)) nh1) =
      B.vcomp (B.hcomp (B.id₂ b1) (B.hcomp mMidB (B.id₂ e2))) (B.hcomp (B.id₂ b1) nh1) := by
    rw [B.interchange, B.id_vcomp]
  have hSplit2 : B.hcomp (B.vcomp (B.hcomp mIdTop (B.id₂ e1)) nh2') (B.id₂ e2) =
      B.vcomp (B.hcomp (B.hcomp mIdTop (B.id₂ e1)) (B.id₂ e2)) (B.hcomp nh2' (B.id₂ e2)) := by
    rw [B.interchange, B.id_vcomp]
  have hSplit3 : B.hcomp (B.vcomp (B.hcomp mMidA (B.id₂ e1)) nh2) (B.id₂ e2) =
      B.vcomp (B.hcomp (B.hcomp mMidA (B.id₂ e1)) (B.id₂ e2)) (B.hcomp nh2 (B.id₂ e2)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hSplit1, hSplit2]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv b1 f1 e2) (B.hcomp (B.id₂ b1) (B.hcomp mMidB (B.id₂ e2))),
      ← B.assocInv_natural (B.id₂ b1) mMidB (B.id₂ e2)]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp nh2' (B.id₂ e2)) (B.hcomp (B.hcomp (B.id₂ b1) mMidB) (B.id₂ e2)),
      B.interchange, B.id_vcomp, hNat, hSplit3]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp mIdTop (B.id₂ e1)) (B.id₂ e2)),
      B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.assocHom d1 e1 e2),
      ← B.assoc_natural (B.vcomp mIdTop mMidA) (B.id₂ e1) (B.id₂ e2),
      B.hcomp_id, B.vcomp_assoc]
  dsimp only [B, y2nc_mOut, GPSTricategoryData.pentTgt, GPSTricategoryData.pentTgtNat,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃,
    b1, b2, b3, d1, e1, e2, f1, u3, u3Mid, f1Pre, mMidA, mIdTop, nh2, nh1]
  simp only [(T.hom z'' b).vcomp_assoc]
  rw [(T.hom z'' b).assoc_hom_inv, (T.hom z'' b).vcomp_id]

/-- Top-face reduction for `y2_natComp_bicat`: relates `iA`, `y2nc_mOut`, and
`comp2NatL(..., assoc(z'' z' z a).natHom ((id_x, id_k), id_k'))` to `id a1 ⊗ mIdF`. -/
private theorem y2_natComp_src_top_lem (T : GPSTricategory) (z'' z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    let B := T.hom z'' b
    let a1 := T.comp₂ (T.id₂ g) (T.assoc₂ x k k')
    let a2 := T.comp₂ α (T.id₂ (T.comp₁ (T.comp₁ x k) k'))
    let d1 := T.comp₂ α (T.id₂ (T.comp₁ x (T.comp₁ k k')))
    let d2 := T.comp₂ (T.id₂ f) (T.assoc₂ x k k')
    let w0 := T.comp₂ (T.comp₂ (T.id₂ x) (T.id₂ k)) (T.id₂ k')
    let w1 := T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k'))
    let u2 := T.comp₂ α w0
    let iA : B.Hom2 (B.comp₁ d1 d2) (B.comp₁ a1 a2) :=
      (gpsCompL₂ T z'' a b α).natHom (T.assoc₂ x k k')
    let mIdF : B.Hom2 u2 a2 :=
      B.vcomp (y2nc_mIdInv T z'' z' a b α (T.comp₁ x k) k')
        ((T.comp z'' a b).mapHom2
          (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ (T.comp₁ x k) k'))
          (f := (α, w0)) (g := (α, T.comp₂ (T.id₂ (T.comp₁ x k)) (T.id₂ k')))
          ((T.hom a b).id₂ α,
            (T.comp z'' z' a).mapHom2
              (a := (T.comp₁ x k, k')) (b := (T.comp₁ x k, k'))
              (f := (T.comp₂ (T.id₂ x) (T.id₂ k), T.id₂ k'))
              (g := (T.id₂ (T.comp₁ x k), T.id₂ k'))
              ((T.comp z' z a).mapIdInv (x, k), (T.hom z'' z').id₂ (T.id₂ k'))))
    let nhA : (T.hom z'' a).Hom2 ((T.hom z'' a).comp₁ (T.assoc₂ x k k') w0)
        ((T.hom z'' a).comp₁ w1 (T.assoc₂ x k k')) :=
      (T.assoc z'' z' z a).toFun.natHom
        (a := ((x, k), k')) (b := ((x, k), k')) ((T.id₂ x, T.id₂ k), T.id₂ k')
    B.vcomp iA
      (B.vcomp (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ d2))
        (T.comp2NatL (T.assoc₂ x k k') (T.assoc₂ x k k') α w0 w1 nhA)) =
    B.hcomp (B.id₂ a1) mIdF := by
  intro B a1 a2 d1 d2 w0 w1 u2 iA mIdF nhA
  let Ha := T.hom z'' a
  let Q := T.comp z'' a b
  let ax := T.assoc₂ x k k'
  let pF : Ha.Hom2 w0 (Ha.id₁ (T.comp₁ (T.comp₁ x k) k')) :=
    Ha.vcomp ((T.comp z'' z' a).mapIdInv (T.comp₁ x k, k'))
      ((T.comp z'' z' a).mapHom2
        (a := (T.comp₁ x k, k')) (b := (T.comp₁ x k, k'))
        (f := (T.comp₂ (T.id₂ x) (T.id₂ k), T.id₂ k'))
        (g := (T.id₂ (T.comp₁ x k), T.id₂ k'))
        ((T.comp z' z a).mapIdInv (x, k), (T.hom z'' z').id₂ (T.id₂ k')))
  let pG : Ha.Hom2 w1 (Ha.id₁ (T.comp₁ x (T.comp₁ k k'))) :=
    Ha.vcomp ((T.comp z'' z a).mapIdInv (x, T.comp₁ k k'))
      ((T.comp z'' z a).mapHom2
        (a := (x, T.comp₁ k k')) (b := (x, T.comp₁ k k'))
        (f := (T.id₂ x, T.comp₂ (T.id₂ k) (T.id₂ k')))
        (g := (T.id₂ x, T.id₂ (T.comp₁ k k')))
        ((T.hom z a).id₂ (T.id₂ x), (T.comp z'' z' z).mapIdInv (k, k')))
  have hNatId_raw := (T.assoc z'' z' z a).toFun.nat_id ((x, k), k')
  have hpG_inv : Ha.vcomp pG (((T.comp z'' z a).comp (((Pseudofunctor.id (T.hom z a)).prod (T.comp z'' z' z)).comp (Pseudofunctor.prodAssoc (T.hom z a) (T.hom z' z) (T.hom z'' z')))).mapIdHom ((x, k), k')) = Ha.id₂ (Ha.id₁ _) := by
    dsimp only [pG, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc]
    rw [Ha.vcomp_assoc, ← Ha.vcomp_assoc ((T.comp z'' z a).mapHom2 _),
        ← (T.comp z'' z a).map_vcomp]
    have hPairG : ((T.hom z a).prod (T.hom z'' z)).vcomp
        (a := (x, T.comp₁ k k')) (b := (x, T.comp₁ k k'))
        (f := (T.id₂ x, T.id₂ (T.comp₁ k k')))
        (g := (T.id₂ x, T.comp₂ (T.id₂ k) (T.id₂ k')))
        (h := (T.id₂ x, T.id₂ (T.comp₁ k k')))
        ((T.hom z a).id₂ (T.id₂ x), (T.comp z'' z' z).mapIdInv (k, k'))
        ((T.hom z a).vcomp ((T.hom z a).id₂ ((T.hom z a).id₁ x)) ((T.hom z a).id₂ ((T.hom z a).id₁ x)),
          (T.hom z'' z).vcomp
            ((T.comp z'' z' z).mapHom2 (a := (k, k')) (b := (k, k'))
              (f := ((T.hom z' z).prod (T.hom z'' z')).id₁ (k, k'))
              (g := ((T.hom z' z).prod (T.hom z'' z')).id₁ (k, k'))
              ((T.hom z' z).id₂ ((T.hom z' z).id₁ k), (T.hom z'' z').id₂ ((T.hom z'' z').id₁ k')))
            ((T.comp z'' z' z).mapIdHom (k, k'))) =
        ((T.hom z a).prod (T.hom z'' z)).id₂ (a := (x, T.comp₁ k k')) (b := (x, T.comp₁ k k'))
          (T.id₂ x, T.id₂ (T.comp₁ k k')) := by
      refine Prod.ext ?_ ?_
      · dsimp only [Bicategory.prod]
        rw [(T.hom z a).id_vcomp, (T.hom z a).id_vcomp]
      · dsimp only [Bicategory.prod]
        have hMapId : (T.comp z'' z' z).mapHom2 (a := (k, k')) (b := (k, k'))
            (f := ((T.hom z' z).id₁ k, (T.hom z'' z').id₁ k'))
            (g := ((T.hom z' z).id₁ k, (T.hom z'' z').id₁ k'))
            ((T.hom z' z).id₂ ((T.hom z' z).id₁ k), (T.hom z'' z').id₂ ((T.hom z'' z').id₁ k')) =
            (T.hom z'' z).id₂ (T.comp₂ (T.id₂ k) (T.id₂ k')) :=
          (T.comp z'' z' z).map_id₂ (a := (k, k')) (b := (k, k')) ((T.hom z' z).id₁ k, (T.hom z'' z').id₁ k')
        rw [hMapId, (T.hom z'' z).id_vcomp, (T.comp z'' z' z).mapId_inv_hom]
    rw [hPairG, (T.comp z'' z a).map_id₂, Ha.id_vcomp, (T.comp z'' z a).mapId_inv_hom]
  have hpF_inv : Ha.vcomp (((T.comp z'' z' a).comp ((T.comp z' z a).prod (Pseudofunctor.id (T.hom z'' z')))).mapIdHom ((x, k), k')) pF = Ha.id₂ w0 := by
    dsimp only [pF, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id]
    rw [Ha.vcomp_assoc, ← Ha.vcomp_assoc ((T.comp z'' z' a).mapIdHom _),
        (T.comp z'' z' a).mapId_hom_inv, Ha.id_vcomp, ← (T.comp z'' z' a).map_vcomp]
    have hPairF : ((T.hom z' a).prod (T.hom z'' z')).vcomp
        (a := (T.comp₁ x k, k')) (b := (T.comp₁ x k, k'))
        (f := (T.comp₂ (T.id₂ x) (T.id₂ k), T.id₂ k'))
        (g := (T.id₂ (T.comp₁ x k), T.id₂ k'))
        (h := (T.comp₂ (T.id₂ x) (T.id₂ k), T.id₂ k'))
        ((T.comp z' z a).mapIdHom (x, k), (T.hom z'' z').id₂ (T.id₂ k'))
        ((T.comp z' z a).mapIdInv (x, k), (T.hom z'' z').id₂ (T.id₂ k')) =
        ((T.hom z' a).prod (T.hom z'' z')).id₂ (a := (T.comp₁ x k, k')) (b := (T.comp₁ x k, k'))
          (T.comp₂ (T.id₂ x) (T.id₂ k), T.id₂ k') := by
      refine Prod.ext ?_ ?_
      · dsimp only [Bicategory.prod]; exact (T.comp z' z a).mapId_hom_inv (x, k)
      · dsimp only [Bicategory.prod]; exact (T.hom z'' z').id_vcomp _
    rw [hPairF, (T.comp z'' z' a).map_id₂]
  have hHa : Ha.vcomp (Ha.hcomp pG (Ha.id₂ ax)) nhA =
      Ha.vcomp (Ha.vcomp (Ha.leftUnitorInv ax) (Ha.rightUnitorHom ax)) (Ha.hcomp (Ha.id₂ ax) pF) := by
    have h1 := congrArg (fun m => Ha.vcomp (Ha.hcomp pG (Ha.id₂ ax))
      (Ha.vcomp m (Ha.hcomp (Ha.id₂ ax) pF))) hNatId_raw
    dsimp only [Ha] at h1 hpG_inv hpF_inv ⊢
    simp only [(T.hom z'' a).vcomp_assoc] at h1
    rw [← (T.hom z'' a).vcomp_assoc ((T.hom z'' a).hcomp pG _) ((T.hom z'' a).hcomp _ _),
        (T.hom z'' a).interchange, (T.hom z'' a).id_vcomp, hpG_inv,
        (T.hom z'' a).hcomp_id, (T.hom z'' a).id_vcomp] at h1
    rw [(T.hom z'' a).interchange, (T.hom z'' a).id_vcomp, hpF_inv,
        (T.hom z'' a).hcomp_id, (T.hom z'' a).vcomp_id] at h1
    rw [(T.hom z'' a).vcomp_assoc]
    exact h1.symm
  have hmOut_eq : y2nc_mOut T z'' z' z a b α x k' k =
      Q.mapHom2 (a := (f, T.comp₁ x (T.comp₁ k k'))) (b := (g, T.comp₁ x (T.comp₁ k k')))
        (f := (α, w1)) (g := (α, Ha.id₁ _)) ((T.hom a b).id₂ α, pG) := by
    dsimp only [y2nc_mOut, y2nc_mIdInv, pG, Q]
    rw [← (T.comp z'' a b).map_vcomp]
    refine congrArg ((T.comp z'' a b).mapHom2 (a := (f, T.comp₁ x (T.comp₁ k k')))
        (b := (g, T.comp₁ x (T.comp₁ k k')))) ?_
    exact Prod.ext ((T.hom a b).id_vcomp _) rfl
  have hmIdF_eq : mIdF =
      Q.mapHom2 (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ (T.comp₁ x k) k'))
        (f := (α, w0)) (g := (α, Ha.id₁ _)) ((T.hom a b).id₂ α, pF) := by
    dsimp only [mIdF, y2nc_mIdInv, pF, Q]
    rw [← (T.comp z'' a b).map_vcomp]
    refine congrArg ((T.comp z'' a b).mapHom2 (a := (f, T.comp₁ (T.comp₁ x k) k'))
        (b := (g, T.comp₁ (T.comp₁ x k) k'))) ?_
    exact Prod.ext ((T.hom a b).id_vcomp _) rfl
  rw [hmOut_eq, hmIdF_eq]
  dsimp only [iA, gpsCompL₂, GPSTricategoryData.comp2NatL, GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃, Q]
  have hL : B.vcomp
      (B.hcomp (Q.mapHom2 (a := (f, T.comp₁ x (T.comp₁ k k'))) (b := (g, T.comp₁ x (T.comp₁ k k')))
          (f := (α, w1)) (g := (α, Ha.id₁ _)) ((T.hom a b).id₂ α, pG))
        (B.id₂ d2))
      (B.vcomp (Q.mapCompInv (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k'))) (c := (g, T.comp₁ x (T.comp₁ k k'))) (α, w1) (T.id₂ f, ax))
        (B.vcomp (Q.mapHom2 (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ x (T.comp₁ k k')))
            ((T.hom a b).vcomp ((T.hom a b).rightUnitorInv α) ((T.hom a b).leftUnitorHom α), nhA))
          (Q.mapCompHom (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ (T.comp₁ x k) k')) (c := (g, T.comp₁ x (T.comp₁ k k'))) (T.id₂ g, ax) (α, w0)))) =
      B.vcomp (Q.mapCompInv (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k'))) (c := (g, T.comp₁ x (T.comp₁ k k'))) (α, Ha.id₁ _) (T.id₂ f, ax))
        (B.vcomp (Q.mapHom2 (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ x (T.comp₁ k k')))
            ((T.hom a b).vcomp ((T.hom a b).rightUnitorInv α) ((T.hom a b).leftUnitorHom α),
             Ha.vcomp (Ha.hcomp pG (Ha.id₂ ax)) nhA))
          (Q.mapCompHom (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ (T.comp₁ x k) k')) (c := (g, T.comp₁ x (T.comp₁ k k'))) (T.id₂ g, ax) (α, w0))) := by
    have hNatInv := Q.mapCompInv_natural
      (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k'))) (c := (g, T.comp₁ x (T.comp₁ k k')))
      (g₁ := (α, w1)) (g₂ := (α, Ha.id₁ _)) (f₁ := (T.id₂ f, ax)) (f₂ := (T.id₂ f, ax))
      ((T.hom a b).id₂ α, pG) ((T.hom a b).id₂ (T.id₂ f), Ha.id₂ ax)
    have hId : B.id₂ d2 = Q.mapHom2 (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k')))
        (f := (T.id₂ f, ax)) (g := (T.id₂ f, ax)) ((T.hom a b).id₂ (T.id₂ f), Ha.id₂ ax) :=
      (Q.map_id₂ (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k'))) (T.id₂ f, ax)).symm
    dsimp only [B, Ha] at hNatInv hId ⊢
    rw [hId, ← (T.hom z'' b).vcomp_assoc, hNatInv, (T.hom z'' b).vcomp_assoc,
        ← (T.hom z'' b).vcomp_assoc (Q.mapHom2 _), ← Q.map_vcomp]
    refine congrArg ((T.hom z'' b).vcomp _) (congrArg (fun m => (T.hom z'' b).vcomp (Q.mapHom2 m) _) ?_)
    refine Prod.ext ?_ rfl
    dsimp only [Bicategory.prod]
    rw [(T.hom a b).hcomp_id, (T.hom a b).id_vcomp]
  have hQ_hom_inv := Q.mapComp_hom_inv
    (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k'))) (c := (g, T.comp₁ x (T.comp₁ k k')))
    (α, Ha.id₁ (T.comp₁ x (T.comp₁ k k'))) (T.id₂ f, ax)
  rw [hL, hHa]
  dsimp only [B, Ha, iA, gpsCompL₂, psNatWhiskerL, fixLeft₂, Pseudofunctor.fixLeft] at hQ_hom_inv ⊢
  simp only [(T.hom z'' b).vcomp_assoc]
  rw [← (T.hom z'' b).vcomp_assoc (Q.mapCompHom (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k'))) (c := (g, T.comp₁ x (T.comp₁ k k'))) (α, (T.hom z'' a).id₁ (T.comp₁ x (T.comp₁ k k'))) (T.id₂ f, ax)),
      hQ_hom_inv, (T.hom z'' b).id_vcomp, ← (T.hom z'' b).vcomp_assoc (Q.mapHom2 _), ← Q.map_vcomp]
  have hPair : ((T.hom a b).prod Ha).vcomp
      (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ x (T.comp₁ k k')))
      (f := ((T.hom a b).comp₁ (T.id₂ g) α, Ha.comp₁ ax w0))
      (g := ((T.hom a b).comp₁ α (T.id₂ f), Ha.comp₁ (Ha.id₁ (T.comp₁ x (T.comp₁ k k'))) ax))
      (h := ((T.hom a b).comp₁ (T.id₂ g) α, Ha.comp₁ ax (Ha.id₁ (T.comp₁ (T.comp₁ x k) k'))))
      ((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
       Ha.vcomp (Ha.rightUnitorInv ax) (Ha.leftUnitorHom ax))
      ((T.hom a b).vcomp ((T.hom a b).rightUnitorInv α) ((T.hom a b).leftUnitorHom α),
       Ha.vcomp (Ha.vcomp (Ha.leftUnitorInv ax) (Ha.rightUnitorHom ax)) (Ha.hcomp (Ha.id₂ ax) pF)) =
      ((T.hom a b).hcomp ((T.hom a b).id₂ (T.id₂ g)) ((T.hom a b).id₂ α), Ha.hcomp (Ha.id₂ ax) pF) := by
    refine Prod.ext ?_ ?_
    · dsimp only [Bicategory.prod]
      rw [(T.hom a b).hcomp_id, (T.hom a b).vcomp_assoc,
          ← (T.hom a b).vcomp_assoc ((T.hom a b).rightUnitorHom α),
          (T.hom a b).rightUnitor_hom_inv, (T.hom a b).id_vcomp,
          (T.hom a b).leftUnitor_inv_hom]
    · dsimp only [Bicategory.prod]
      simp only [Ha.vcomp_assoc]
      rw [← Ha.vcomp_assoc (Ha.leftUnitorHom ax), Ha.leftUnitor_hom_inv, Ha.id_vcomp,
          ← Ha.vcomp_assoc (Ha.rightUnitorInv ax), Ha.rightUnitor_inv_hom, Ha.id_vcomp]
  rw [hPair]
  have hNatHom := Q.mapComp_natural
    (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ (T.comp₁ x k) k')) (c := (g, T.comp₁ x (T.comp₁ k k')))
    (g₁ := (T.id₂ g, ax)) (g₂ := (T.id₂ g, ax)) (f₁ := (α, w0)) (f₂ := (α, Ha.id₁ _))
    ((T.hom a b).id₂ (T.id₂ g), Ha.id₂ ax) ((T.hom a b).id₂ α, pF)
  rw [hNatHom, ← B.vcomp_assoc (Q.mapCompInv _ _), Q.mapComp_inv_hom, B.id_vcomp, Q.map_id₂]

/-- Bottom-face reduction for `y2_natComp_bicat`: relates `m1b` (the `gpsCompR k'` pushforward
of `y2NatMod α k`) to `Rb'.mapHom2(y2nc_mIdInv α x k)` and `comp2NatR`. -/
private theorem y2_natComp_src_bot_lem (T : GPSTricategory) (z'' z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    let B := T.hom z'' b
    let Rb' := gpsCompR T z'' z' b k'
    let a4 := T.comp₂ (T.assoc₂ f x k) (T.id₂ k')
    let b3 := T.comp₂ (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.id₂ k')
    let c2 := T.comp₂ (T.assoc₂ g x k) (T.id₂ k')
    let c3 := T.comp₂ (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.id₂ k')
    let c3Pre := T.comp₂ (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k))) (T.id₂ k')
    let m1b : B.Hom2 (B.comp₁ c2 b3) (B.comp₁ c3 a4) :=
      B.vcomp (Rb'.mapCompInv (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k))
        (B.vcomp (Rb'.mapHom2 ((y2NatMod T z' z a b α k).app x))
          (Rb'.mapCompHom (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))
    let mK : B.Hom2 c3Pre c3 := Rb'.mapHom2 (y2nc_mIdInv T z' z a b α x k)
    let nhK : (T.hom z' b).Hom2 ((T.hom z' b).comp₁ (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)))
        ((T.hom z' b).comp₁ (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k))) (T.assoc₂ f x k)) :=
      (T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k)
    m1b = B.vcomp (B.hcomp mK (B.id₂ a4))
      (T.comp2NatR (T.assoc₂ f x k) (T.assoc₂ g x k)
        (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
        (T.id₂ k') nhK) := by
  intro B Rb' a4 b3 c2 c3 c3Pre m1b mK nhK
  let Q := T.comp z'' z' b
  have hSplit : Rb'.mapHom2 ((y2NatMod T z' z a b α k).app x) =
      B.vcomp
        (Rb'.mapHom2 ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b α x k) ((T.hom z' b).id₂ (T.assoc₂ f x k))))
        (Rb'.mapHom2 nhK) :=
    Rb'.map_vcomp _ _
  have hStep : m1b = B.vcomp (B.vcomp (Rb'.mapCompInv (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k))
      (Rb'.mapHom2 ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b α x k) ((T.hom z' b).id₂ (T.assoc₂ f x k)))))
      (B.vcomp (Rb'.mapHom2 nhK) (Rb'.mapCompHom (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)))) :=
    (congrArg (fun u => B.vcomp (Rb'.mapCompInv (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k))
        (B.vcomp u (Rb'.mapCompHom (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))) hSplit).trans
      ((congrArg (B.vcomp (Rb'.mapCompInv (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k))) (B.vcomp_assoc _ _ _)).trans
        (B.vcomp_assoc _ _ _).symm)
  rw [hStep]
  have hNatInv := Rb'.mapCompInv_natural
    (g₁ := T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k))) (g₂ := T.comp₂ α (T.id₂ (T.comp₁ x k)))
    (f₁ := T.assoc₂ f x k) (f₂ := T.assoc₂ f x k)
    (y2nc_mIdInv T z' z a b α x k) ((T.hom z' b).id₂ (T.assoc₂ f x k))
  rw [Rb'.map_id₂] at hNatInv
  rw [← hNatInv, B.vcomp_assoc]
  refine congrArg (B.vcomp (B.hcomp mK (B.id₂ a4))) ?_
  dsimp only [B, Rb', gpsCompR, Pseudofunctor.fixRight, GPSTricategoryData.comp2NatR,
    GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃]
  simp only [(T.hom z'' b).vcomp_assoc]
  refine congrArg (B.vcomp _) ?_
  rw [← B.vcomp_assoc, ← B.vcomp_assoc, ← Q.map_vcomp, ← Q.map_vcomp]
  refine congrArg (fun m => B.vcomp (Q.mapHom2 m) _) ?_
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom z' b).id_vcomp, (T.hom z' b).vcomp_id]
  · dsimp only [Bicategory.prod]
    rw [(T.hom z'' z').vcomp_id, leftUnitorInv_id_eq_rightUnitorInv_id' (T.hom z'' z') k']

/-- Source (LHS) reduction for `y2_natComp_bicat`: relates `m1a`, `m1b`, and `iA` to
`y2nc_mOut` and `pentSrcNat`. -/
private theorem y2_natComp_src_lem (T : GPSTricategory) (z'' z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    let B := T.hom z'' b
    let Rb' := gpsCompR T z'' z' b k'
    let a1 := T.comp₂ (T.id₂ g) (T.assoc₂ x k k')
    let a2 := T.comp₂ α (T.id₂ (T.comp₁ (T.comp₁ x k) k'))
    let a3 := T.assoc₂ f (T.comp₁ x k) k'
    let a4 := T.comp₂ (T.assoc₂ f x k) (T.id₂ k')
    let b3 := T.comp₂ (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.id₂ k')
    let c1 := T.assoc₂ g (T.comp₁ x k) k'
    let c2 := T.comp₂ (T.assoc₂ g x k) (T.id₂ k')
    let c3 := T.comp₂ (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.id₂ k')
    let d1 := T.comp₂ α (T.id₂ (T.comp₁ x (T.comp₁ k k')))
    let d2 := T.comp₂ (T.id₂ f) (T.assoc₂ x k k')
    let m1a : B.Hom2 (B.comp₁ c1 c3) (B.comp₁ a2 a3) :=
      (y2NatMod T z'' z' a b α k').app (T.comp₁ x k)
    let m1b : B.Hom2 (B.comp₁ c2 b3) (B.comp₁ c3 a4) :=
      B.vcomp (Rb'.mapCompInv (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k))
        (B.vcomp (Rb'.mapHom2 ((y2NatMod T z' z a b α k).app x))
          (Rb'.mapCompHom (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))
    let iA : B.Hom2 (B.comp₁ d1 d2) (B.comp₁ a1 a2) :=
      (gpsCompL₂ T z'' a b α).natHom (T.assoc₂ x k k')
    B.vcomp (B.assocHom a1 a2 (B.comp₁ a3 a4))
      (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ a3 a4)))
        (B.vcomp (B.assocInv d1 d2 (B.comp₁ a3 a4))
          (B.vcomp (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ (T.pentSrc f x k k')))
            (T.pentSrcNat α (T.id₂ x) (T.id₂ k) (T.id₂ k'))))) =
    B.vcomp (B.hcomp (B.id₂ a1) (B.vcomp (B.assocHom a2 a3 a4) (B.vcomp (B.hcomp m1a (B.id₂ a4)) (B.assocInv c1 c3 a4))))
      (B.vcomp (B.hcomp (B.id₂ a1) (B.hcomp (B.id₂ c1) m1b))
        (B.vcomp (B.hcomp (B.id₂ a1) (B.assocHom c1 c2 b3))
          (B.assocHom a1 (B.comp₁ c1 c2) b3))) := by
  intro B Rb' a1 a2 a3 a4 b3 c1 c2 c3 d1 d2 m1a m1b iA
  let w0 := T.comp₂ (T.comp₂ (T.id₂ x) (T.id₂ k)) (T.id₂ k')
  let w1 := T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k'))
  let u2 := T.comp₂ α w0
  let u2Mid := T.comp₂ α (T.comp₂ (T.id₂ (T.comp₁ x k)) (T.id₂ k'))
  let u3 := T.comp₂ α w1
  let c3Pre := T.comp₂ (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k))) (T.id₂ k')
  let mK : B.Hom2 c3Pre c3 := Rb'.mapHom2 (y2nc_mIdInv T z' z a b α x k)
  let mMid2 : B.Hom2 u2 u2Mid :=
    (T.comp z'' a b).mapHom2
      (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (g, T.comp₁ (T.comp₁ x k) k'))
      (f := (α, w0)) (g := (α, T.comp₂ (T.id₂ (T.comp₁ x k)) (T.id₂ k')))
      ((T.hom a b).id₂ α,
        (T.comp z'' z' a).mapHom2
          (a := (T.comp₁ x k, k')) (b := (T.comp₁ x k, k'))
          (f := (T.comp₂ (T.id₂ x) (T.id₂ k), T.id₂ k'))
          (g := (T.id₂ (T.comp₁ x k), T.id₂ k'))
          ((T.comp z' z a).mapIdInv (x, k), (T.hom z'' z').id₂ (T.id₂ k')))
  let mIdTop2 : B.Hom2 u2Mid a2 := y2nc_mIdInv T z'' z' a b α (T.comp₁ x k) k'
  let mIdF : B.Hom2 u2 a2 := B.vcomp mIdTop2 mMid2
  let nhA : (T.hom z'' a).Hom2 ((T.hom z'' a).comp₁ (T.assoc₂ x k k') w0)
      ((T.hom z'' a).comp₁ w1 (T.assoc₂ x k k')) :=
    (T.assoc z'' z' z a).toFun.natHom
      (a := ((x, k), k')) (b := ((x, k), k')) ((T.id₂ x, T.id₂ k), T.id₂ k')
  let nhK' : B.Hom2 (B.comp₁ c1 c3Pre) (B.comp₁ u2 a3) :=
    (T.assoc z'' z' a b).toFun.natHom
      (a := ((f, T.comp₁ x k), k')) (b := ((g, T.comp₁ x k), k'))
      ((α, T.comp₂ (T.id₂ x) (T.id₂ k)), T.id₂ k')
  let nhK'' : B.Hom2 (B.comp₁ c1 c3) (B.comp₁ u2Mid a3) :=
    (T.assoc z'' z' a b).toFun.natHom
      (a := ((f, T.comp₁ x k), k')) (b := ((g, T.comp₁ x k), k'))
      ((α, T.id₂ (T.comp₁ x k)), T.id₂ k')
  let nhK : (T.hom z' b).Hom2 ((T.hom z' b).comp₁ (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)))
      ((T.hom z' b).comp₁ (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k))) (T.assoc₂ f x k)) :=
    (T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k)
  let botNat : B.Hom2 (B.comp₁ c2 b3) (B.comp₁ c3Pre a4) :=
    T.comp2NatR (T.assoc₂ f x k) (T.assoc₂ g x k)
      (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.comp₂ α (T.comp₂ (T.id₂ x) (T.id₂ k)))
      (T.id₂ k') nhK
  let topNat : B.Hom2 (B.comp₁ a1 u2) (B.comp₁ u3 d2) :=
    T.comp2NatL (T.assoc₂ x k k') (T.assoc₂ x k k') α w0 w1 nhA
  have hNatMid : B.vcomp nhK'' (B.hcomp (B.id₂ c1) mK) =
      B.vcomp (B.hcomp mMid2 (B.id₂ a3)) nhK' :=
    ((T.assoc z'' z' a b).toFun.nat_naturality
      (a := ((f, T.comp₁ x k), k')) (b := ((g, T.comp₁ x k), k'))
      (f₁ := ((α, T.comp₂ (T.id₂ x) (T.id₂ k)), T.id₂ k'))
      (f₂ := ((α, T.id₂ (T.comp₁ x k)), T.id₂ k'))
      (((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k)), (T.hom z'' z').id₂ (T.id₂ k'))).symm
  have hBot : m1b = B.vcomp (B.hcomp mK (B.id₂ a4)) botNat :=
    y2_natComp_src_bot_lem T z'' z' z a b α x k' k
  have hTop : B.vcomp iA (B.vcomp (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ d2)) topNat) =
      B.hcomp (B.id₂ a1) mIdF :=
    y2_natComp_src_top_lem T z'' z' z a b α x k' k
  let sMid : B.Hom2 (B.comp₁ (B.comp₁ c1 c2) b3) (B.comp₁ u2 (B.comp₁ a3 a4)) :=
    B.vcomp (B.assocHom u2 a3 a4)
      (B.vcomp (B.hcomp nhK' (B.id₂ a4))
        (B.vcomp (B.assocInv c1 c3Pre a4)
          (B.vcomp (B.hcomp (B.id₂ c1) botNat) (B.assocHom c1 c2 b3))))
  have hMidPair :
      B.vcomp (B.vcomp (B.assocHom a2 a3 a4) (B.vcomp (B.hcomp m1a (B.id₂ a4)) (B.assocInv c1 c3 a4)))
        (B.vcomp (B.hcomp (B.id₂ c1) m1b) (B.assocHom c1 c2 b3)) =
      B.vcomp (B.hcomp mIdF (B.id₂ (B.comp₁ a3 a4))) sMid := by
    rw [hBot]
    have hm1a_eq : m1a = B.vcomp (B.hcomp mIdTop2 (B.id₂ a3)) nhK'' := rfl
    rw [hm1a_eq]
    have hS1 : B.hcomp (B.id₂ c1) (B.vcomp (B.hcomp mK (B.id₂ a4)) botNat) =
        B.vcomp (B.hcomp (B.id₂ c1) (B.hcomp mK (B.id₂ a4))) (B.hcomp (B.id₂ c1) botNat) := by
      rw [B.interchange, B.id_vcomp]
    have hS2 : B.hcomp (B.vcomp (B.hcomp mIdTop2 (B.id₂ a3)) nhK'') (B.id₂ a4) =
        B.vcomp (B.hcomp (B.hcomp mIdTop2 (B.id₂ a3)) (B.id₂ a4)) (B.hcomp nhK'' (B.id₂ a4)) := by
      rw [B.interchange, B.id_vcomp]
    have hS3 : B.hcomp (B.vcomp (B.hcomp mMid2 (B.id₂ a3)) nhK') (B.id₂ a4) =
        B.vcomp (B.hcomp (B.hcomp mMid2 (B.id₂ a3)) (B.id₂ a4)) (B.hcomp nhK' (B.id₂ a4)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hS1, hS2]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv c1 c3 a4) (B.hcomp (B.id₂ c1) (B.hcomp mK (B.id₂ a4))),
        ← B.assocInv_natural (B.id₂ c1) mK (B.id₂ a4)]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp nhK'' (B.id₂ a4)) (B.hcomp (B.hcomp (B.id₂ c1) mK) (B.id₂ a4)),
        B.interchange, B.id_vcomp, hNatMid, hS3]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp mIdTop2 (B.id₂ a3)) (B.id₂ a4)),
        B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom a2 a3 a4),
        ← B.assoc_natural mIdF (B.id₂ a3) (B.id₂ a4),
        B.hcomp_id, B.vcomp_assoc]
  have hRHS_collapse :
      B.vcomp (B.hcomp (B.id₂ a1) (B.vcomp (B.assocHom a2 a3 a4) (B.vcomp (B.hcomp m1a (B.id₂ a4)) (B.assocInv c1 c3 a4))))
        (B.vcomp (B.hcomp (B.id₂ a1) (B.hcomp (B.id₂ c1) m1b))
          (B.vcomp (B.hcomp (B.id₂ a1) (B.assocHom c1 c2 b3))
            (B.assocHom a1 (B.comp₁ c1 c2) b3))) =
      B.vcomp (B.hcomp (B.id₂ a1) (B.hcomp mIdF (B.id₂ (B.comp₁ a3 a4))))
        (B.vcomp (B.hcomp (B.id₂ a1) sMid) (B.assocHom a1 (B.comp₁ c1 c2) b3)) := by
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ a1) _) (B.hcomp (B.id₂ a1) (B.assocHom c1 c2 b3)),
        B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ a1) _) (B.hcomp (B.id₂ a1) _),
        B.interchange, B.id_vcomp, hMidPair,
        ← B.vcomp_assoc (B.hcomp (B.id₂ a1) _)]
    rw [B.interchange, B.id_vcomp]
  rw [hRHS_collapse]
  dsimp only [GPSTricategoryData.pentSrcNat, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.id₃]
  rw [← B.vcomp_assoc (B.assocInv d1 d2 (B.comp₁ a3 a4)),
      ← B.hcomp_id d2 (B.comp₁ a3 a4),
      ← B.assocInv_natural (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ d2) (B.id₂ (B.comp₁ a3 a4))]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv u3 d2 (B.comp₁ a3 a4)) (B.assocHom u3 d2 (B.comp₁ a3 a4)),
      B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ d2)) _),
      B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp iA _), B.interchange, B.id_vcomp, hTop,
      ← B.vcomp_assoc (B.assocHom a1 a2 (B.comp₁ a3 a4)),
      ← B.assoc_natural (B.id₂ a1) mIdF (B.id₂ (B.comp₁ a3 a4)),
      B.vcomp_assoc,
      ← B.vcomp_assoc (B.assocHom a1 u2 (B.comp₁ a3 a4)) (B.assocInv a1 u2 (B.comp₁ a3 a4)),
      B.assoc_hom_inv, B.id_vcomp]
  dsimp only [B, sMid]
  refine congrArg ((T.hom z'' b).vcomp _) ?_
  rw [← (T.hom z'' b).vcomp_assoc ((T.hom z'' b).hcomp ((T.hom z'' b).id₂ a1) _)
      ((T.hom z'' b).hcomp ((T.hom z'' b).id₂ a1) _),
      (T.hom z'' b).interchange, (T.hom z'' b).id_vcomp]
  simp only [(T.hom z'' b).vcomp_assoc]
  rfl

/-- Main bicategory coherence equation for `y2_natComp_core`. -/
private theorem y2_natComp_bicat (T : GPSTricategory) (z'' z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    let B := T.hom z'' b
    let Rb' := gpsCompR T z'' z' b k'
    let a1 := T.comp₂ (T.id₂ g) (T.assoc₂ x k k')
    let a2 := T.comp₂ α (T.id₂ (T.comp₁ (T.comp₁ x k) k'))
    let a3 := T.assoc₂ f (T.comp₁ x k) k'
    let a4 := T.comp₂ (T.assoc₂ f x k) (T.id₂ k')
    let b1 := T.assoc₂ g x (T.comp₁ k k')
    let b2 := T.assoc₂ (T.comp₁ g x) k k'
    let b3 := T.comp₂ (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.id₂ k')
    let c1 := T.assoc₂ g (T.comp₁ x k) k'
    let c2 := T.comp₂ (T.assoc₂ g x k) (T.id₂ k')
    let c3 := T.comp₂ (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.id₂ k')
    let d1 := T.comp₂ α (T.id₂ (T.comp₁ x (T.comp₁ k k')))
    let d2 := T.comp₂ (T.id₂ f) (T.assoc₂ x k k')
    let e1 := T.assoc₂ f x (T.comp₁ k k')
    let e2 := T.assoc₂ (T.comp₁ f x) k k'
    let f1 := T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ (T.comp₁ k k'))
    let m1a : B.Hom2 (B.comp₁ c1 c3) (B.comp₁ a2 a3) :=
      (y2NatMod T z'' z' a b α k').app (T.comp₁ x k)
    let m1b : B.Hom2 (B.comp₁ c2 b3) (B.comp₁ c3 a4) :=
      B.vcomp (Rb'.mapCompInv (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k))
        (B.vcomp (Rb'.mapHom2 ((y2NatMod T z' z a b α k).app x))
          (Rb'.mapCompHom (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))
    let φ2 : B.Hom2 (B.comp₁ b1 b2) (B.comp₁ a1 (B.comp₁ c1 c2)) := T.pentInv g x k k'
    let iA : B.Hom2 (B.comp₁ d1 d2) (B.comp₁ a1 a2) :=
      (gpsCompL₂ T z'' a b α).natHom (T.assoc₂ x k k')
    let φ1 : B.Hom2 (B.comp₁ e1 e2) (B.comp₁ d2 (B.comp₁ a3 a4)) := T.pentInv f x k k'
    let m2 : B.Hom2 (B.comp₁ b1 f1) (B.comp₁ d1 e1) :=
      (y2NatMod T z'' z a b α (T.comp₁ k k')).app x
    let iB : B.Hom2 (B.comp₁ b2 b3) (B.comp₁ f1 e2) :=
      (gpsCompRComp T z'' z' z b k' k).natHom ((gpsCompL₂ T z a b α).app x)
    B.vcomp (B.hcomp (B.id₂ a1) (B.vcomp (B.assocHom a2 a3 a4) (B.vcomp (B.hcomp m1a (B.id₂ a4)) (B.assocInv c1 c3 a4))))
      (B.vcomp (B.hcomp (B.id₂ a1) (B.hcomp (B.id₂ c1) m1b))
        (B.vcomp (B.hcomp (B.id₂ a1) (B.assocHom c1 c2 b3))
          (B.vcomp (B.assocHom a1 (B.comp₁ c1 c2) b3)
            (B.vcomp (B.hcomp φ2 (B.id₂ b3)) (B.assocInv b1 b2 b3))))) =
    B.vcomp (B.assocHom a1 a2 (B.comp₁ a3 a4))
      (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ a3 a4)))
        (B.vcomp (B.assocInv d1 d2 (B.comp₁ a3 a4))
          (B.vcomp (B.hcomp (B.id₂ d1) φ1)
            (B.vcomp (B.assocHom d1 e1 e2)
              (B.vcomp (B.hcomp m2 (B.id₂ e2))
                (B.vcomp (B.assocInv b1 f1 e2) (B.hcomp (B.id₂ b1) iB))))))) := by
  intro B Rb' a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 d1 d2 e1 e2 f1 m1a m1b φ2 iA φ1 m2 iB
  have hTgt := y2_natComp_tgt_lem T z'' z' z a b α x k' k
  have hSrc := y2_natComp_src_lem T z'' z' z a b α x k' k
  have hPent : B.vcomp (B.hcomp (B.id₂ (T.comp₂ α (T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k'))))) φ1)
      (T.pentTgtNat α (T.id₂ x) (T.id₂ k) (T.id₂ k')) =
      B.vcomp (T.pentSrcNat α (T.id₂ x) (T.id₂ k) (T.id₂ k')) (B.hcomp φ2 (B.id₂ b3)) :=
    pentInv_nat' T α (T.id₂ x) (T.id₂ k) (T.id₂ k')
  rw [hTgt]
  have hSwap : B.vcomp (B.hcomp (B.id₂ d1) φ1)
      (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ (T.pentTgt f x k k'))) =
      B.vcomp (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ (T.pentSrc f x k k')))
        (B.hcomp (B.id₂ (T.comp₂ α (T.comp₂ (T.id₂ x) (T.comp₂ (T.id₂ k) (T.id₂ k'))))) φ1) := by
    rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ d1) φ1), hSwap]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ _) φ1) (T.pentTgtNat α (T.id₂ x) (T.id₂ k) (T.id₂ k')),
      hPent]
  simp only [← B.vcomp_assoc]
  rw [show B.vcomp (B.vcomp (B.vcomp (B.vcomp (B.assocHom a1 a2 (B.comp₁ a3 a4)) (B.hcomp iA (B.id₂ (B.comp₁ a3 a4)))) (B.assocInv d1 d2 (B.comp₁ a3 a4))) (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ (T.pentSrc f x k k')))) (T.pentSrcNat α (T.id₂ x) (T.id₂ k) (T.id₂ k')) =
      B.vcomp (B.assocHom a1 a2 (B.comp₁ a3 a4))
        (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ a3 a4)))
          (B.vcomp (B.assocInv d1 d2 (B.comp₁ a3 a4))
            (B.vcomp (B.hcomp (y2nc_mOut T z'' z' z a b α x k' k) (B.id₂ (T.pentSrc f x k k')))
              (T.pentSrcNat α (T.id₂ x) (T.id₂ k) (T.id₂ k'))))) by simp only [B.vcomp_assoc]]
  rw [hSrc]
  dsimp only [B]
  simp only [(T.hom z'' b).vcomp_assoc]
  rfl

/-- Abstract bridge lifting `r4_cube_of_bicat` into the exact `cubeCoh_of_app` goal shape
for `gpsNatCompSpec`. -/
private theorem s2_cube4_of_lift2 (C : Bicategory)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : C.Obj}
    {a1 : C.Hom w7 w9} {a2 : C.Hom w2 w7} {a3 : C.Hom w1 w2} {a4 : C.Hom w0 w1}
    {b1 : C.Hom w8 w9} {b2 : C.Hom w4 w8} {b3 : C.Hom w0 w4}
    {c1 : C.Hom w3 w7} {c2 : C.Hom w4 w3} {c3 : C.Hom w1 w3}
    {d1 : C.Hom w6 w9} {d2 : C.Hom w2 w6}
    {e1 : C.Hom w5 w6} {e2 : C.Hom w0 w5} {f1 : C.Hom w5 w8}
    (m1a : C.Hom2 (C.comp₁ c1 c3) (C.comp₁ a2 a3))
    (m1b : C.Hom2 (C.comp₁ c2 b3) (C.comp₁ c3 a4))
    (φ2 : C.Hom2 (C.comp₁ b1 b2) (C.comp₁ a1 (C.comp₁ c1 c2)))
    (iA : C.Hom2 (C.comp₁ d1 d2) (C.comp₁ a1 a2))
    (φ1 : C.Hom2 (C.comp₁ e1 e2) (C.comp₁ d2 (C.comp₁ a3 a4)))
    (m2 : C.Hom2 (C.comp₁ b1 f1) (C.comp₁ d1 e1))
    (iB : C.Hom2 (C.comp₁ b2 b3) (C.comp₁ f1 e2))
    {m1aS : (strictifyBicat C).Hom2 (.cons c1 (.cons c3 .nil)) (.cons a2 (.cons a3 .nil))}
    {m1bS : (strictifyBicat C).Hom2 (.cons c2 (.cons b3 .nil)) (.cons c3 (.cons a4 .nil))}
    {φ2S : (strictifyBicat C).Hom2 (.cons b1 (.cons b2 .nil)) (.cons a1 (.cons c1 (.cons c2 .nil)))}
    {iAS : (strictifyBicat C).Hom2 (.cons d1 (.cons d2 .nil)) (.cons a1 (.cons a2 .nil))}
    {φ1S : (strictifyBicat C).Hom2 (.cons e1 (.cons e2 .nil)) (.cons d2 (.cons a3 (.cons a4 .nil)))}
    {m2S : (strictifyBicat C).Hom2 (.cons b1 (.cons f1 .nil)) (.cons d1 (.cons e1 .nil))}
    {iBS : (strictifyBicat C).Hom2 (.cons b2 (.cons b3 .nil)) (.cons f1 (.cons e2 .nil))}
    (hm1a : m1aS = lift2 C m1a) (hm1b : m1bS = lift2 C m1b) (hφ2 : φ2S = lift23 C φ2)
    (hiA : iAS = lift2 C iA) (hφ1 : φ1S = lift23 C φ1)
    (hm2 : m2S = lift2 C m2) (hiB : iBS = lift2 C iB)
    (hBicat :
      C.vcomp (C.hcomp (C.id₂ a1) (C.vcomp (C.assocHom a2 a3 a4) (C.vcomp (C.hcomp m1a (C.id₂ a4)) (C.assocInv c1 c3 a4))))
        (C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp (C.id₂ c1) m1b))
          (C.vcomp (C.hcomp (C.id₂ a1) (C.assocHom c1 c2 b3))
            (C.vcomp (C.assocHom a1 (C.comp₁ c1 c2) b3)
              (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))))) =
      C.vcomp (C.assocHom a1 a2 (C.comp₁ a3 a4))
        (C.vcomp (C.hcomp iA (C.id₂ (C.comp₁ a3 a4)))
          (C.vcomp (C.assocInv d1 d2 (C.comp₁ a3 a4))
            (C.vcomp (C.hcomp (C.id₂ d1) φ1)
              (C.vcomp (C.assocHom d1 e1 e2)
                (C.vcomp (C.hcomp m2 (C.id₂ e2))
                  (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB)))))))) :
    let B := strictifyBicat C
    B.vcomp (B.hcomp (B.id₂ (.cons a1 .nil))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons a2 .nil) (.cons a3 .nil) (.cons a4 .nil)))
          (B.vcomp (B.hcomp m1aS (B.id₂ (.cons a4 .nil)))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons c1 .nil) (.cons c3 .nil) (.cons a4 .nil)).symm)
              (B.vcomp (B.hcomp (B.id₂ (.cons c1 .nil)) m1bS)
                (B.eqToHom₂ (B.assoc₁ (.cons c1 .nil) (.cons c2 .nil) (.cons b3 .nil))))))))
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons a1 .nil) (.cons c1 (.cons c2 .nil)) (.cons b3 .nil)))
        (B.vcomp (B.hcomp φ2S (B.id₂ (.cons b3 .nil)))
          (B.eqToHom₂ (B.assoc₁ (.cons b1 .nil) (.cons b2 .nil) (.cons b3 .nil)).symm))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons a1 .nil) (.cons a2 .nil) (.cons a3 (.cons a4 .nil))))
      (B.vcomp (B.hcomp iAS (B.id₂ (.cons a3 (.cons a4 .nil))))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons d1 .nil) (.cons d2 .nil) (.cons a3 (.cons a4 .nil))).symm)
          (B.vcomp (B.hcomp (B.id₂ (.cons d1 .nil)) φ1S)
            (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons d1 .nil) (.cons e1 .nil) (.cons e2 .nil)))
              (B.vcomp (B.hcomp m2S (B.id₂ (.cons e2 .nil)))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons b1 .nil) (.cons f1 .nil) (.cons e2 .nil)).symm)
                  (B.hcomp (B.id₂ (.cons b1 .nil)) iBS))))))) := by
  subst hm1a hm1b hφ2 hiA hφ1 hm2 hiB
  let S := strictifyBicat C
  let fL1a : S.Hom2 (.cons a1 (.cons c1 (.cons c3 (.cons a4 .nil)))) (.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil)))) :=
    S.hcomp (S.id₂ (.cons a1 .nil)) (S.hcomp (lift2 C m1a) (S.id₂ (.cons a4 .nil)))
  let fL1b : S.Hom2 (.cons a1 (.cons c1 (.cons c2 (.cons b3 .nil)))) (.cons a1 (.cons c1 (.cons c3 (.cons a4 .nil)))) :=
    S.hcomp (S.id₂ (.cons a1 .nil)) (S.hcomp (S.id₂ (.cons c1 .nil)) (lift2 C m1b))
  let fL2 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons c1 (.cons c2 (.cons b3 .nil)))) :=
    S.hcomp (lift23 C φ2) (S.id₂ (.cons b3 .nil))
  let fR1 : S.Hom2 (.cons d1 (.cons d2 (.cons a3 (.cons a4 .nil)))) (.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil)))) :=
    S.hcomp (lift2 C iA) (S.id₂ (.cons a3 (.cons a4 .nil)))
  let fR2 : S.Hom2 (.cons d1 (.cons e1 (.cons e2 .nil))) (.cons d1 (.cons d2 (.cons a3 (.cons a4 .nil)))) :=
    S.hcomp (S.id₂ (.cons d1 .nil)) (lift23 C φ1)
  let fR3 : S.Hom2 (.cons b1 (.cons f1 (.cons e2 .nil))) (.cons d1 (.cons e1 (.cons e2 .nil))) :=
    S.hcomp (lift2 C m2) (S.id₂ (.cons e2 .nil))
  let fR4 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons b1 (.cons f1 (.cons e2 .nil))) :=
    S.hcomp (S.id₂ (.cons b1 .nil)) (lift2 C iB)
  have hLHS :
      S.vcomp (S.hcomp (S.id₂ (.cons a1 .nil))
          (S.vcomp (S.id₂ (.cons a2 (.cons a3 (.cons a4 .nil))))
            (S.vcomp (S.hcomp (lift2 C m1a) (S.id₂ (.cons a4 .nil)))
              (S.vcomp (S.id₂ (.cons c1 (.cons c3 (.cons a4 .nil))))
                (S.vcomp (S.hcomp (S.id₂ (.cons c1 .nil)) (lift2 C m1b))
                  (S.id₂ (.cons c1 (.cons c2 (.cons b3 .nil)))))))))
        (S.vcomp (S.id₂ (.cons a1 (.cons c1 (.cons c2 (.cons b3 .nil)))))
          (S.vcomp fL2 (S.id₂ (.cons b1 (.cons b2 (.cons b3 .nil)))))) =
      S.vcomp fL1a (S.vcomp fL1b fL2) := by
    simp only [S.id_vcomp, S.vcomp_id]
    rw [← S.vcomp_assoc fL1a fL1b]
    refine congrArg (fun t => S.vcomp t fL2) ?_
    dsimp only [fL1a, fL1b]
    rw [S.interchange, S.id_vcomp]
  change S.vcomp (S.hcomp (S.id₂ (.cons a1 .nil))
        (S.vcomp (S.id₂ (.cons a2 (.cons a3 (.cons a4 .nil))))
          (S.vcomp (S.hcomp (lift2 C m1a) (S.id₂ (.cons a4 .nil)))
            (S.vcomp (S.id₂ (.cons c1 (.cons c3 (.cons a4 .nil))))
              (S.vcomp (S.hcomp (S.id₂ (.cons c1 .nil)) (lift2 C m1b))
                (S.id₂ (.cons c1 (.cons c2 (.cons b3 .nil)))))))))
      (S.vcomp (S.id₂ (.cons a1 (.cons c1 (.cons c2 (.cons b3 .nil)))))
        (S.vcomp fL2 (S.id₂ (.cons b1 (.cons b2 (.cons b3 .nil)))))) =
    S.vcomp (S.id₂ _) (S.vcomp fR1 (S.vcomp (S.id₂ _)
      (S.vcomp fR2 (S.vcomp (S.id₂ _) (S.vcomp fR3 (S.vcomp (S.id₂ _) fR4))))))
  rw [hLHS]
  simp only [S.id_vcomp]
  exact r4_cube_of_bicat C m1a m1b φ2 iA φ1 m2 iB hBicat

/-- Pointwise evaluation of `((gpsNatCompSpec T z'' z' z k' k).m₁ (y₂ T α)).app x`. -/
private theorem gpsNatCompSpec_m1_y2_app (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : (T.hom z a).Obj) :
    let S := strictifyBicat (T.hom z'' b)
    let Rb' := gpsCompR T z'' z' b k'
    let a2 := T.comp₂ α (T.id₂ (T.comp₁ (T.comp₁ x k) k'))
    let a3 := T.assoc₂ f (T.comp₁ x k) k'
    let a4 := T.comp₂ (T.assoc₂ f x k) (T.id₂ k')
    let b3 := T.comp₂ (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) (T.id₂ k')
    let c1 := T.assoc₂ g (T.comp₁ x k) k'
    let c2 := T.comp₂ (T.assoc₂ g x k) (T.id₂ k')
    let c3 := T.comp₂ (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.id₂ k')
    ((gpsNatCompSpec T z'' z' z k' k).m₁ (y₂ T α)).app x =
      S.vcomp (S.eqToHom₂ (S.assoc₁ (.cons a2 .nil) (.cons a3 .nil) (.cons a4 .nil)))
        (S.vcomp (S.hcomp (((y₂ T α).nat k').app (T.comp₁ x k)) (S.id₂ (.cons a4 .nil)))
          (S.vcomp (S.eqToHom₂ (S.assoc₁ (.cons c1 .nil) (.cons c3 .nil) (.cons a4 .nil)).symm)
            (S.vcomp (S.hcomp (S.id₂ (.cons c1 .nil)) ((strictifyMap Rb').mapHom2 (((y₂ T α).nat k).app x)))
              (S.eqToHom₂ (S.assoc₁ (.cons c1 .nil) (.cons c2 .nil) (.cons b3 .nil)))))) := by
  intro S Rb' a2 a3 a4 b3 c1 c2 c3
  change S.vcomp (S.id₂ (.cons a2 (.cons a3 (.cons a4 .nil))))
    (S.vcomp (S.hcomp (S.vcomp (S.id₂ (.cons a2 (.cons a3 .nil))) (S.vcomp (((y₂ T α).nat k').app (T.comp₁ x k)) (S.id₂ (.cons c1 (.cons c3 .nil))))) (S.id₂ (.cons a4 .nil)))
      (S.vcomp (S.id₂ (.cons c1 (.cons c3 (.cons a4 .nil))))
        (S.vcomp (S.hcomp (S.id₂ (.cons c1 .nil)) (S.vcomp (S.id₂ (.cons c3 (.cons a4 .nil))) (S.vcomp ((strictifyMap Rb').mapHom2 (((y₂ T α).nat k).app x)) (S.id₂ (.cons c2 (.cons b3 .nil))))))
          (S.id₂ (.cons c1 (.cons c2 (.cons b3 .nil))))))) =
    S.vcomp (S.id₂ (.cons a2 (.cons a3 (.cons a4 .nil))))
      (S.vcomp (S.hcomp (((y₂ T α).nat k').app (T.comp₁ x k)) (S.id₂ (.cons a4 .nil)))
        (S.vcomp (S.id₂ (.cons c1 (.cons c3 (.cons a4 .nil))))
          (S.vcomp (S.hcomp (S.id₂ (.cons c1 .nil)) ((strictifyMap Rb').mapHom2 (((y₂ T α).nat k).app x)))
            (S.id₂ (.cons c1 (.cons c2 (.cons b3 .nil)))))))
  have hA : S.vcomp (S.id₂ (.cons a2 (.cons a3 .nil)))
      (S.vcomp (((y₂ T α).nat k').app (T.comp₁ x k)) (S.id₂ (.cons c1 (.cons c3 .nil)))) =
      ((y₂ T α).nat k').app (T.comp₁ x k) :=
    (S.id_vcomp _).trans (S.vcomp_id _)
  have hB : S.vcomp (S.id₂ (.cons c3 (.cons a4 .nil)))
      (S.vcomp ((strictifyMap Rb').mapHom2 (((y₂ T α).nat k).app x)) (S.id₂ (.cons c2 (.cons b3 .nil)))) =
      (strictifyMap Rb').mapHom2 (((y₂ T α).nat k).app x) :=
    (S.id_vcomp _).trans (S.vcomp_id _)
  exact congrArg (S.vcomp _) (congrArg (fun u => S.vcomp (S.hcomp u _) _) hA) |>.trans
    (congrArg (S.vcomp _) (congrArg (S.vcomp _) (congrArg (S.vcomp _)
      (congrArg (fun u => S.vcomp (S.hcomp _ u) _) hB))))

/-- Core `CubeCoh` for `y₂ T α` against `gpsNatCompSpec T z'' z' z k' k`. -/
theorem y2_natComp_core (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    CubeCoh (gpsNatCompSpec T z'' z' z k' k)
      (gpsNatCompPhi_y1 T z'' z' z k' k f)
      (gpsNatCompPhi_y1 T z'' z' z k' k g)
      (y₂ T α) := by
  refine cubeCoh_of_app (gpsNatCompSpec T z'' z' z k' k)
    (gpsNatCompPhi_y1 T z'' z' z k' k f)
    (gpsNatCompPhi_y1 T z'' z' z k' k g)
    (y₂ T α) fun x => ?_
  let B := T.hom z'' b
  let Rb' := gpsCompR T z'' z' b k'
  let m1a := (y2NatMod T z'' z' a b α k').app (T.comp₁ x k)
  let m1b : B.Hom2 _ _ :=
    B.vcomp (Rb'.mapCompInv (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k))
      (B.vcomp (Rb'.mapHom2 ((y2NatMod T z' z a b α k).app x))
        (Rb'.mapCompHom (T.assoc₂ g x k) (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k))))
  have hm1b : ((strictifyMap Rb').mapHom2 (((y₂ T α).nat k).app x)) = lift2 B m1b := by
    rw [y2_nat_app T z' z a b α k x]
    exact strictifyMap_mapHom2_lift2 Rb' ((y2NatMod T z' z a b α k).app x)
  rw [gpsNatCompSpec_m1_y2_app T z'' z' z a b k' k α x]
  exact s2_cube4_of_lift2 B m1a m1b
    (T.pentInv g x k k')
    ((gpsCompL₂ T z'' a b α).natHom (T.assoc₂ x k k'))
    (T.pentInv f x k k')
    ((y2NatMod T z'' z a b α (T.comp₁ k k')).app x)
    ((gpsCompRComp T z'' z' z b k' k).natHom ((gpsCompL₂ T z a b α).app x))
    (y2_nat_app T z'' z' a b α k' (T.comp₁ x k))
    hm1b
    (gpsNatCompPhi_y1_app T z'' z' z a b k' k g x)
    (strictifyPsNat_inter_compRComp_L (gpsCompR T z'' z' a k') (gpsCompR T z' z a k)
      (gpsCompL₂ T z'' a b α) (gpsCompRComp T z'' z' z a k' k) x)
    (gpsNatCompPhi_y1_app T z'' z' z a b k' k f x)
    (y2_nat_app T z'' z a b α (T.comp₁ k k') x)
    (strictifyPsNat_inter_compRComp_R (gpsCompR T z'' z' b k') (gpsCompR T z' z b k)
      (gpsCompRComp T z'' z' z b k' k) (gpsCompL₂ T z a b α) x)
    (y2_natComp_bicat T z'' z' z a b α x k' k)

/-- `y₂_path T α` satisfies `gpsNatCompPred T`. -/
theorem y₂_natComp (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (gpsNatCompPred T).P (y₂_path T α) := by
  intro z'' z' z k' k
  exact cubeCompCoh_whiskerR (Δ := gpsDiagData T) k' k (T.comp₁ k k')
    (fun c => gpsCompRCompStrict T z'' z' z c k' k)
    (y₂ T α) (eval1G T (.nil : Path₁ T a a))
    (gpsNatCompPhi_y1 T z'' z' z k' k f)
    (gpsNatCompPhi_y1 T z'' z' z k' k g)
    (cubeCompPhiId (Δ := gpsDiagData T) k' k (T.comp₁ k k')
      (fun c => gpsCompRCompStrict T z'' z' z c k' k) a)
    (y2_natComp_core T z'' z' z a b k' k α)

/-! ### 1c. `y₂_st`, `y₃`, `y₃_path`, and `stToFun` -/

/-- Representable 2-cell `y₂_st T α : [f] ⇒ [g]` in `(st T).hom a b`. -/
def y₂_st (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    ((st T).hom a b).Hom (.cons f .nil) (.cons g .nil) :=
  ⟨y₂_path T α, ⟨y₂_nat2Cell T α, y₂_natComp T α⟩⟩

/-- Generic inverse of a `Diag3Cell` given componentwise inverses of its `Strict2Mod`s. -/
def diag3CellInv {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ η : Diag2Cell F G} (Φ : Diag3Cell θ η)
    (invApp : ∀ z : Δ.I, Strict2Mod (η.app z) (θ.app z))
    (hInvHom : ∀ z, Strict2Mod.vcomp (invApp z) (Φ.app z) = Strict2Mod.id (θ.app z))
    (hHomInv : ∀ z, Strict2Mod.vcomp (Φ.app z) (invApp z) = Strict2Mod.id (η.app z)) :
    Diag3Cell η θ where
  app := invApp
  pert {z' z} k := Strict2Mod.ext fun x => by
    let B := Δ.K b z'
    have hP := Φ.pert_app k x
    have hL1 : B.vcomp ((invApp z').app ((Δ.D a k).mapObj x)) ((Φ.app z').app ((Δ.D a k).mapObj x)) =
        B.id₂ ((θ.app z').app ((Δ.D a k).mapObj x)) :=
      congrArg (fun m => m.app ((Δ.D a k).mapObj x)) (hInvHom z')
    have hR1 : (Δ.K b z).vcomp ((Φ.app z).app x) ((invApp z).app x) =
        (Δ.K b z).id₂ ((η.app z).app x) :=
      congrArg (fun m => m.app x) (hHomInv z)
    have hR1' : B.vcomp ((Δ.D b k).mapHom2 ((Φ.app z).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x)) =
        B.id₂ ((Δ.D b k).mapHom ((η.app z).app x)) := by
      rw [← (Δ.D b k).map_vcomp, hR1, (Δ.D b k).map_id₂]
    have hP' : B.vcomp (B.hcomp ((Φ.app z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
        ((θ.nat k).app x) =
        B.vcomp ((η.nat k).app x)
          (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((Φ.app z).app x))) := hP
    have hStep := congrArg (fun u =>
      B.vcomp (B.hcomp ((invApp z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
        (B.vcomp u (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x))))) hP'
    have hLHS : B.vcomp (B.hcomp ((invApp z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
        (B.vcomp (B.vcomp (B.hcomp ((Φ.app z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x))) ((θ.nat k).app x))
          (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x)))) =
        B.vcomp ((θ.nat k).app x)
          (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x))) := by
      calc _ = B.vcomp (B.hcomp ((invApp z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
                (B.vcomp (B.hcomp ((Φ.app z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
                  (B.vcomp ((θ.nat k).app x)
                    (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x))))) :=
              congrArg (B.vcomp _) (B.vcomp_assoc _ _ _)
        _ = B.vcomp
              (B.vcomp (B.hcomp ((invApp z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
                (B.hcomp ((Φ.app z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x))))
              (B.vcomp ((θ.nat k).app x)
                (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x)))) :=
              (B.vcomp_assoc _ _ _).symm
        _ = _ :=
              Eq.trans
                (congrArg (fun u => B.vcomp u _)
                  (Eq.trans (B.interchange _ _ _ _)
                    (Eq.trans (congrArg (fun u => B.hcomp u _) hL1)
                      (Eq.trans (congrArg (B.hcomp _) (B.id_vcomp _)) (B.hcomp_id _ _)))))
                (B.id_vcomp _)
    have hRHS : B.vcomp (B.hcomp ((invApp z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
        (B.vcomp (B.vcomp ((η.nat k).app x)
            (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((Φ.app z).app x))))
          (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x)))) =
        B.vcomp (B.hcomp ((invApp z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
          ((η.nat k).app x) := by
      calc _ = B.vcomp (B.hcomp ((invApp z').app ((Δ.D a k).mapObj x)) (B.id₂ ((F.nat k).app x)))
                (B.vcomp ((η.nat k).app x)
                  (B.vcomp (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((Φ.app z).app x)))
                    (B.hcomp (B.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((invApp z).app x))))) :=
              congrArg (B.vcomp _) (B.vcomp_assoc _ _ _)
        _ = _ :=
              congrArg (B.vcomp _)
                (Eq.trans
                  (congrArg (B.vcomp _)
                    (Eq.trans (B.interchange _ _ _ _)
                      (Eq.trans (congrArg (fun u => B.hcomp u _) (B.id_vcomp _))
                        (Eq.trans (congrArg (B.hcomp _) hR1') (B.hcomp_id _ _)))))
                  (B.vcomp_id _))
    exact Eq.trans hRHS.symm (Eq.trans hStep.symm hLHS)

/-- `strictifyMap P` on a 1-step `BicatPath1` 2-cell `C.hcomp m (C.id₂ (C.id₁ x))`. -/
private theorem strictifyMap_mapHom2_single {A B : Bicategory} (P : Pseudofunctor A B)
    {x y : A.Obj} {f g : A.Hom x y} (m : A.Hom2 f g) :
    (strictifyMap P).mapHom2
      (a := x) (b := y) (f := .cons f .nil) (g := .cons g .nil)
      (A.hcomp m (A.id₂ (A.id₁ x))) =
    B.hcomp (P.mapHom2 m) (B.id₂ (B.id₁ (P.mapObj x))) := by
  dsimp only [strictifyMap, BicatPath1.map, BicatPath1.eval₁, evalMapHom, evalMapInv]
  rw [B.vcomp_assoc]
  have hN := P.mapComp_natural (g₁ := f) (g₂ := g) (f₁ := A.id₁ x) (f₂ := A.id₁ x) m (A.id₂ (A.id₁ x))
  rw [← B.vcomp_assoc (P.mapHom2 _), hN, P.map_id₂]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (P.mapCompInv g (A.id₁ x)), P.mapComp_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (P.mapHom g)) (P.mapIdInv x)),
      B.interchange, B.id_vcomp, B.vcomp_id,
      B.interchange, B.vcomp_id, P.mapId_inv_hom]

/-- Canonical 1-edge lift from `B.Hom2 u v` to `(strictifyBicat B).Hom2 (.cons u .nil) (.cons v .nil)`. -/
private def lift1 (B : Bicategory) {x y : B.Obj} {u v : B.Hom x y} (φ : B.Hom2 u v) :
    (strictifyBicat B).Hom2 (.cons u .nil) (.cons v .nil) :=
  B.hcomp φ (B.id₂ (B.id₁ x))

/-- Generic `lift2` perturbation bridge for 1-step 2-cells in `strictifyBicat B`. -/
private theorem lift2_pert_single (B : Bicategory) {x y₁ y₂ z : B.Obj}
    {u₁ u₂ : B.Hom y₁ z} {v₁ v₂ : B.Hom x y₂}
    {e₁ : B.Hom x y₁} {e₂ : B.Hom y₂ z}
    (φ : B.Hom2 u₁ u₂) (ψ : B.Hom2 v₁ v₂)
    (m₁ : B.Hom2 (B.comp₁ e₂ v₁) (B.comp₁ u₁ e₁))
    (m₂ : B.Hom2 (B.comp₁ e₂ v₂) (B.comp₁ u₂ e₁))
    (h : B.vcomp (B.hcomp φ (B.id₂ e₁)) m₁ = B.vcomp m₂ (B.hcomp (B.id₂ e₂) ψ)) :
    (strictifyBicat B).vcomp
      ((strictifyBicat B).hcomp (lift1 B φ) ((strictifyBicat B).id₂ (.cons e₁ .nil)))
      (lift2 B m₁) =
    (strictifyBicat B).vcomp (lift2 B m₂)
      ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e₂ .nil)) (lift1 B ψ)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, lift1, lift2,
    BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁, BicatPath1.append]
  simp only [B.vcomp_assoc]
  have hL1 : B.vcomp (B.hcomp (B.hcomp φ (B.id₂ (B.id₁ y₁))) (B.id₂ (B.comp₁ e₁ (B.id₁ x))))
      (B.vcomp (B.assocInv u₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))
        (B.vcomp (B.hcomp (B.id₂ u₁) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x))))
          (B.assocHom u₁ e₁ (B.id₁ x)))) =
      B.vcomp (B.assocInv u₂ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))
        (B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x))))
          (B.vcomp (B.assocHom u₂ e₁ (B.id₁ x))
            (B.hcomp (B.hcomp φ (B.id₂ e₁)) (B.id₂ (B.id₁ x))))) := by
    have hSwap : B.vcomp (B.hcomp φ (B.id₂ (B.comp₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))))
        (B.hcomp (B.id₂ u₁) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x)))) =
        B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x))))
          (B.hcomp φ (B.id₂ (B.comp₁ e₁ (B.id₁ x)))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    rw [← B.vcomp_assoc, B.assocInv_natural φ (B.id₂ (B.id₁ y₁)) (B.id₂ (B.comp₁ e₁ (B.id₁ x))),
        B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp φ _), B.hcomp_id (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)),
        hSwap, B.vcomp_assoc, ← B.hcomp_id e₁ (B.id₁ x),
        ← B.assoc_natural φ (B.id₂ e₁) (B.id₂ (B.id₁ x))]
  have hR1 : B.vcomp (B.assocInv e₂ v₂ (B.id₁ x))
      (B.vcomp (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₂ (B.id₁ x))))
        (B.vcomp (B.assocHom e₂ (B.id₁ y₂) (B.comp₁ v₂ (B.id₁ x)))
          (B.hcomp (B.id₂ (B.comp₁ e₂ (B.id₁ y₂))) (B.hcomp ψ (B.id₂ (B.id₁ x)))))) =
      B.vcomp (B.hcomp (B.hcomp (B.id₂ e₂) ψ) (B.id₂ (B.id₁ x)))
        (B.vcomp (B.assocInv e₂ v₁ (B.id₁ x))
          (B.vcomp (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x))))
            (B.assocHom e₂ (B.id₁ y₂) (B.comp₁ v₁ (B.id₁ x))))) := by
    have hSplit : B.hcomp (B.id₂ e₂)
        (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x))) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x)))) =
        B.vcomp (B.hcomp (B.id₂ e₂) (B.hcomp ψ (B.id₂ (B.id₁ x))))
          (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x)))) := by
      rw [B.interchange, B.id_vcomp]
    rw [← B.hcomp_id e₂ (B.id₁ y₂),
        ← B.assoc_natural (B.id₂ e₂) (B.id₂ (B.id₁ y₂)) (B.hcomp ψ (B.id₂ (B.id₁ x))),
        ← B.vcomp_assoc (B.hcomp (B.id₂ e₂) (B.leftUnitorHom _)),
        B.interchange, B.id_vcomp, ← B.leftUnitor_natural (B.hcomp ψ (B.id₂ (B.id₁ x))),
        hSplit, ← B.vcomp_assoc (B.assocInv e₂ v₂ (B.id₁ x)),
        ← B.vcomp_assoc (B.assocInv e₂ v₂ (B.id₁ x)),
        ← B.assocInv_natural (B.id₂ e₂) ψ (B.id₂ (B.id₁ x)), B.vcomp_assoc, B.vcomp_assoc]
  calc
    B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x))))
        (B.vcomp (B.assocHom u₂ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))
          (B.vcomp (B.hcomp (B.hcomp φ (B.id₂ (B.id₁ y₁))) (B.id₂ (B.comp₁ e₁ (B.id₁ x))))
            (B.vcomp (B.assocInv u₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))
              (B.vcomp (B.hcomp (B.id₂ u₁) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x))))
                (B.vcomp (B.assocHom u₁ e₁ (B.id₁ x))
                  (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x))) (B.assocInv e₂ v₁ (B.id₁ x))))))))
      = B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x))))
          (B.vcomp (B.assocHom u₂ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))
            (B.vcomp (B.assocInv u₂ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))
              (B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x))))
                (B.vcomp (B.assocHom u₂ e₁ (B.id₁ x))
                  (B.vcomp (B.hcomp (B.hcomp φ (B.id₂ e₁)) (B.id₂ (B.id₁ x)))
                    (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x))) (B.assocInv e₂ v₁ (B.id₁ x)))))))) := by
        have hL1' := congrArg (fun t => B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x))))
          (B.vcomp (B.assocHom u₂ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x)))
            (B.vcomp t (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x))) (B.assocInv e₂ v₁ (B.id₁ x)))))) hL1
        simp only [B.vcomp_assoc] at hL1'
        exact hL1'
    _ = B.vcomp (B.assocHom u₂ e₁ (B.id₁ x))
          (B.vcomp (B.hcomp (B.vcomp (B.hcomp φ (B.id₂ e₁)) m₁) (B.id₂ (B.id₁ x)))
            (B.assocInv e₂ v₁ (B.id₁ x))) := by
        rw [← B.vcomp_assoc (B.assocHom u₂ (B.id₁ y₁) _), B.assoc_hom_inv, B.id_vcomp,
            ← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.leftUnitorHom _)),
            B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.id_vcomp,
            ← B.vcomp_assoc (B.hcomp (B.hcomp φ (B.id₂ e₁)) _), B.interchange, B.id_vcomp]
    _ = B.vcomp (B.assocHom u₂ e₁ (B.id₁ x))
          (B.vcomp (B.hcomp m₂ (B.id₂ (B.id₁ x)))
            (B.vcomp (B.hcomp (B.hcomp (B.id₂ e₂) ψ) (B.id₂ (B.id₁ x)))
              (B.assocInv e₂ v₁ (B.id₁ x)))) := by
        rw [h, ← B.vcomp_assoc (B.hcomp m₂ _), B.interchange, B.id_vcomp]
    _ = B.vcomp (B.assocHom u₂ e₁ (B.id₁ x))
          (B.vcomp (B.hcomp m₂ (B.id₂ (B.id₁ x)))
            (B.vcomp (B.assocInv e₂ v₂ (B.id₁ x))
              (B.vcomp (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₂ (B.id₁ x))))
                (B.vcomp (B.assocHom e₂ (B.id₁ y₂) (B.comp₁ v₂ (B.id₁ x)))
                  (B.vcomp (B.hcomp (B.id₂ (B.comp₁ e₂ (B.id₁ y₂))) (B.hcomp ψ (B.id₂ (B.id₁ x))))
                    (B.vcomp (B.assocInv e₂ (B.id₁ y₂) (B.comp₁ v₁ (B.id₁ x)))
                      (B.hcomp (B.id₂ e₂) (B.leftUnitorInv (B.comp₁ v₁ (B.id₁ x)))))))))) := by
        have hR2 := congrArg (fun t => B.vcomp t
          (B.vcomp (B.assocInv e₂ (B.id₁ y₂) (B.comp₁ v₁ (B.id₁ x)))
            (B.hcomp (B.id₂ e₂) (B.leftUnitorInv (B.comp₁ v₁ (B.id₁ x)))))) hR1
        simp only [B.vcomp_assoc] at hR2
        rw [← B.vcomp_assoc (B.assocHom e₂ (B.id₁ y₂) (B.comp₁ v₁ (B.id₁ x))),
            B.assoc_hom_inv, B.id_vcomp,
            B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.vcomp_id] at hR2
        rw [← hR2]

/-- Pointwise perturbation equation for `y₃ T Γ`. -/
private theorem y3_pert_core (T : GPSTricategory) (z' z a b : T.Obj) (k : T.Hom₁ z' z)
    {f g : T.Hom₁ a b} {α β : T.Hom₂ f g} (Γ : T.Hom₃ α β) (x : T.Hom₁ z a) :
    let B := T.hom z' b
    let Rb := gpsCompR T z' z b k
    (strictifyBicat B).vcomp
        ((strictifyBicat B).hcomp
          ((strictifyMod (gpsCompL₃ T z' a b Γ)).app (T.comp₁ x k))
          ((strictifyBicat B).id₂ (.cons (T.assoc₂ f x k) .nil)))
        (((y₂ T α).nat k).app x) =
      (strictifyBicat B).vcomp
        (((y₂ T β).nat k).app x)
        ((strictifyBicat B).hcomp
          ((strictifyBicat B).id₂ (.cons (T.assoc₂ g x k) .nil))
          ((strictifyMap Rb).mapHom2 ((strictifyMod (gpsCompL₃ T z a b Γ)).app x))) := by
  intro B Rb
  rw [y2_nat_app T z' z a b α k x, y2_nat_app T z' z a b β k x]
  have hMap : (strictifyMap Rb).mapHom2 ((strictifyMod (gpsCompL₃ T z a b Γ)).app x) =
      lift1 B (Rb.mapHom2 ((gpsCompL₃ T z a b Γ).app x)) :=
    strictifyMap_mapHom2_single Rb ((gpsCompL₃ T z a b Γ).app x)
  erw [hMap]
  refine lift2_pert_single B
    ((gpsCompL₃ T z' a b Γ).app (T.comp₁ x k))
    (Rb.mapHom2 ((gpsCompL₃ T z a b Γ).app x))
    ((y2NatMod T z' z a b α k).app x)
    ((y2NatMod T z' z a b β k).app x) ?_
  have hNat := (T.assoc z' z a b).toFun.nat_naturality
    (a := ((f, x), k)) (b := ((g, x), k))
    (f₁ := ((α, T.id₂ x), T.id₂ k)) (f₂ := ((β, T.id₂ x), T.id₂ k))
    ((Γ, (T.hom z a).id₂ (T.id₂ x)), (T.hom z' z).id₂ (T.id₂ k))
  have hIdNat : (T.hom z' b).vcomp ((gpsCompL₃ T z' a b Γ).app (T.comp₁ x k))
      (y2nc_mIdInv T z' z a b α x k) =
      (T.hom z' b).vcomp (y2nc_mIdInv T z' z a b β x k)
        ((T.comp z' a b).mapHom2 (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
          (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k))) (g := (β, T.comp₂ (T.id₂ x) (T.id₂ k)))
          (Γ, (T.hom z' a).id₂ (T.comp₂ (T.id₂ x) (T.id₂ k)))) :=
    Eq.trans
      ((T.comp z' a b).map_vcomp
        (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k)))
        (g := (α, (T.hom z' a).id₁ (T.comp₁ x k)))
        (h := (β, (T.hom z' a).id₁ (T.comp₁ x k)))
        (Γ, (T.hom z' a).id₂ ((T.hom z' a).id₁ (T.comp₁ x k)))
        ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k))).symm
      (Eq.trans
        (congrArg ((T.comp z' a b).mapHom2 (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k)))
          (Prod.ext
            (Eq.trans ((T.hom a b).vcomp_id Γ) ((T.hom a b).id_vcomp Γ).symm)
            (Eq.trans ((T.hom z' a).id_vcomp ((T.comp z' z a).mapIdInv (x, k)))
              ((T.hom z' a).vcomp_id ((T.comp z' z a).mapIdInv (x, k))).symm)))
        ((T.comp z' a b).map_vcomp
          (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
          (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k)))
          (g := (β, T.comp₂ (T.id₂ x) (T.id₂ k)))
          (h := (β, (T.hom z' a).id₁ (T.comp₁ x k)))
          ((T.hom a b).id₂ β, (T.comp z' z a).mapIdInv (x, k))
          (Γ, (T.hom z' a).id₂ (T.comp₂ (T.id₂ x) (T.id₂ k)))))
  have hG : (((T.comp z' a b).comp (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
      (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))).mapHom2
        (a := ((f, x), k)) (b := ((g, x), k))
        (f := ((α, T.id₂ x), T.id₂ k)) (g := ((β, T.id₂ x), T.id₂ k))
        ((Γ, (T.hom z a).id₂ (T.id₂ x)), (T.hom z' z).id₂ (T.id₂ k))) =
      (T.comp z' a b).mapHom2 (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k))) (g := (β, T.comp₂ (T.id₂ x) (T.id₂ k)))
        (Γ, (T.hom z' a).id₂ (T.comp₂ (T.id₂ x) (T.id₂ k))) :=
    congrArg (fun u => (T.comp z' a b).mapHom2 (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k))) (g := (β, T.comp₂ (T.id₂ x) (T.id₂ k))) (Γ, u))
      ((T.comp z' z a).map_id₂ (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k))
  have hMid : (T.hom z' b).vcomp
      ((T.hom z' b).hcomp
        ((T.comp z' a b).mapHom2 (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
          (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k))) (g := (β, T.comp₂ (T.id₂ x) (T.id₂ k)))
          (Γ, (T.hom z' a).id₂ (T.comp₂ (T.id₂ x) (T.id₂ k))))
        ((T.hom z' b).id₂ (T.assoc₂ f x k)))
      ((T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k)) =
      (T.hom z' b).vcomp
        ((T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((g, x), k)) ((β, T.id₂ x), T.id₂ k))
        ((T.hom z' b).hcomp ((T.hom z' b).id₂ (T.assoc₂ g x k)) (Rb.mapHom2 ((gpsCompL₃ T z a b Γ).app x))) :=
    Eq.trans (congrArg (fun u => (T.hom z' b).vcomp ((T.hom z' b).hcomp u ((T.hom z' b).id₂ (T.assoc₂ f x k)))
        ((T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k))) hG.symm)
      hNat
  have hW : (T.hom z' b).vcomp
      ((T.hom z' b).hcomp ((gpsCompL₃ T z' a b Γ).app (T.comp₁ x k)) ((T.hom z' b).id₂ (T.assoc₂ f x k)))
      ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b α x k) ((T.hom z' b).id₂ (T.assoc₂ f x k))) =
      (T.hom z' b).vcomp
        ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b β x k) ((T.hom z' b).id₂ (T.assoc₂ f x k)))
        ((T.hom z' b).hcomp
          ((T.comp z' a b).mapHom2 (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
            (f := (α, T.comp₂ (T.id₂ x) (T.id₂ k))) (g := (β, T.comp₂ (T.id₂ x) (T.id₂ k)))
            (Γ, (T.hom z' a).id₂ (T.comp₂ (T.id₂ x) (T.id₂ k))))
          ((T.hom z' b).id₂ (T.assoc₂ f x k))) :=
    Eq.trans ((T.hom z' b).interchange _ _ _ _)
      (Eq.trans (congrArg (fun u => (T.hom z' b).hcomp u _) hIdNat)
        ((T.hom z' b).interchange _ _ _ _).symm)
  exact Eq.trans ((T.hom z' b).vcomp_assoc _ _ _).symm
    (Eq.trans (congrArg (fun u => (T.hom z' b).vcomp u _) hW)
      (Eq.trans ((T.hom z' b).vcomp_assoc _ _ _)
        (Eq.trans (congrArg ((T.hom z' b).vcomp _) hMid)
          ((T.hom z' b).vcomp_assoc _ _ _).symm)))

/-- Representable diagram 3-cell `y₃ T Γ : Diag3Cell (y₂ T α) (y₂ T β)` for `Γ : T.Hom₃ α β`. -/
def y₃ (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b}
    {α β : T.Hom₂ f g} (Γ : T.Hom₃ α β) :
    Diag3Cell (y₂ T α) (y₂ T β) where
  app z := strictifyMod (gpsCompL₃ T z a b Γ)
  pert {z' z} k := Strict2Mod.ext fun x => y3_pert_core T z' z a b k Γ x

/-- Path-lifted representable 3-cell `y₃_path T Γ : y₂_st T α ⇛ y₂_st T β` in `(st T).hom a b`. -/
def y₃_path (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b}
    {α β : T.Hom₂ f g} (Γ : T.Hom₃ α β) :
    ((st T).hom a b).Hom2 (y₂_st T α) (y₂_st T β) :=
  Diag3Cell.whiskerR (y₃ T Γ) (eval1G T .nil)

/-- Modification `(fixLeft₂ A B β).vcomp (fixLeft₂ A B α) ⇛ fixLeft₂ A B (A.comp₁ β α)`. -/
def fixLeft₂_vcomp_hom (A B : Bicategory) {f g h : A.Obj}
    (β : A.Hom g h) (α : A.Hom f g) :
    Modification ((fixLeft₂ A B β).vcomp (fixLeft₂ A B α)) (fixLeft₂ A B (A.comp₁ β α)) where
  app x := (A.id₂ (A.comp₁ β α), B.leftUnitorHom (B.id₁ x))
  naturality {x y} u := Prod.ext
    (by dsimp only [Bicategory.prod, PseudonaturalTrans.vcomp, fixLeft₂, Pseudofunctor.fixLeft]
        rw [A.hcomp_id, A.hcomp_id, A.id_vcomp, A.vcomp_id]
        have hsp1 : A.hcomp (A.vcomp (A.leftUnitorInv β) (A.rightUnitorHom β)) (A.id₂ α) =
            A.vcomp (A.hcomp (A.leftUnitorInv β) (A.id₂ α)) (A.hcomp (A.rightUnitorHom β) (A.id₂ α)) := by
          rw [A.interchange, A.id_vcomp]
        have hsp2 : A.hcomp (A.id₂ β) (A.vcomp (A.leftUnitorInv α) (A.rightUnitorHom α)) =
            A.vcomp (A.hcomp (A.id₂ β) (A.leftUnitorInv α)) (A.hcomp (A.id₂ β) (A.rightUnitorHom α)) := by
          rw [A.interchange, A.id_vcomp]
        have hL : A.vcomp (A.assocHom (A.id₁ h) β α) (A.hcomp (A.leftUnitorInv β) (A.id₂ α)) =
            A.leftUnitorInv (A.comp₁ β α) := by
          have h1 := A.leftUnitor_comp β α
          have h2 := congrArg (fun t => A.vcomp (A.assocHom (A.id₁ h) β α)
            (A.vcomp (A.hcomp (A.leftUnitorInv β) (A.id₂ α)) (A.vcomp t (A.leftUnitorInv (A.comp₁ β α))))) h1
          simp only [A.vcomp_assoc] at h2
          rw [← A.vcomp_assoc (A.hcomp (A.leftUnitorInv β) (A.id₂ α)) (A.hcomp (A.leftUnitorHom β) (A.id₂ α)), A.interchange,
              A.leftUnitor_inv_hom, A.id_vcomp, A.hcomp_id, A.id_vcomp,
              ← A.vcomp_assoc (A.assocHom (A.id₁ h) β α) (A.assocInv (A.id₁ h) β α), A.assoc_hom_inv, A.id_vcomp,
              A.leftUnitor_hom_inv, A.vcomp_id] at h2
          exact h2
        have hT : A.vcomp (A.hcomp (A.rightUnitorHom β) (A.id₂ α)) (A.assocInv β (A.id₁ g) α) =
            A.hcomp (A.id₂ β) (A.leftUnitorHom α) := by
          have h1 := congrArg (fun t => A.vcomp t (A.assocInv β (A.id₁ g) α)) (A.triangle β α)
          rw [A.vcomp_assoc, A.assoc_hom_inv, A.vcomp_id] at h1
          exact h1.symm
        rw [hsp1, hsp2]
        simp only [A.vcomp_assoc]
        rw [← A.vcomp_assoc (A.assocHom (A.id₁ h) β α), hL]
        congr 1
        rw [← A.vcomp_assoc (A.hcomp (A.rightUnitorHom β) (A.id₂ α)), hT,
            ← A.vcomp_assoc (A.hcomp (A.id₂ β) (A.leftUnitorHom α)), A.interchange,
            A.id_vcomp, A.leftUnitor_hom_inv, A.hcomp_id, A.id_vcomp,
            ← A.rightUnitor_comp β α])
    (by dsimp only [Bicategory.prod, PseudonaturalTrans.vcomp, fixLeft₂, Pseudofunctor.fixLeft]
        have hsp1 : B.hcomp (B.vcomp (B.rightUnitorInv u) (B.leftUnitorHom u)) (B.id₂ (B.id₁ x)) =
            B.vcomp (B.hcomp (B.rightUnitorInv u) (B.id₂ (B.id₁ x))) (B.hcomp (B.leftUnitorHom u) (B.id₂ (B.id₁ x))) := by
          rw [B.interchange, B.id_vcomp]
        have hsp2 : B.hcomp (B.id₂ (B.id₁ y)) (B.vcomp (B.rightUnitorInv u) (B.leftUnitorHom u)) =
            B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) (B.rightUnitorInv u)) (B.hcomp (B.id₂ (B.id₁ y)) (B.leftUnitorHom u)) := by
          rw [B.interchange, B.id_vcomp]
        rw [hsp1, hsp2]
        simp only [B.vcomp_assoc]
        have hR : B.vcomp (B.hcomp (B.id₂ u) (B.leftUnitorHom (B.id₁ x))) (B.assocHom u (B.id₁ x) (B.id₁ x)) =
            B.hcomp (B.rightUnitorHom u) (B.id₂ (B.id₁ x)) := B.triangle u (B.id₁ x)
        rw [← B.vcomp_assoc (B.hcomp (B.id₂ u) (B.leftUnitorHom (B.id₁ x))), hR,
            ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom u) (B.id₂ (B.id₁ x))), B.interchange,
            B.rightUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp]
        have hL1 : B.vcomp (B.hcomp (B.leftUnitorHom u) (B.id₂ (B.id₁ x)))
            (B.vcomp (B.assocInv (B.id₁ y) u (B.id₁ x)) (B.hcomp (B.id₂ (B.id₁ y)) (B.rightUnitorInv u))) =
            B.vcomp (B.rightUnitorInv u) (B.leftUnitorHom u) := by
          rw [← B.vcomp_assoc, ← B.leftUnitor_comp u (B.id₁ x),
              ← B.leftUnitor_natural (B.rightUnitorInv u)]
        rw [← B.vcomp_assoc (B.hcomp (B.leftUnitorHom u) (B.id₂ (B.id₁ x))),
            ← B.vcomp_assoc (B.vcomp (B.hcomp (B.leftUnitorHom u) (B.id₂ (B.id₁ x))) _),
            B.vcomp_assoc (B.hcomp (B.leftUnitorHom u) (B.id₂ (B.id₁ x))), hL1,
            B.vcomp_assoc]
        congr 1
        have hL2 : B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) (B.leftUnitorHom u)) (B.assocHom (B.id₁ y) (B.id₁ y) u) =
            B.hcomp (B.leftUnitorHom (B.id₁ y)) (B.id₂ u) := by
          rw [B.leftUnitor_id_eq_rightUnitor_id]
          exact B.triangle (B.id₁ y) u
        rw [hL2])

/-- Modification `(psNatWhiskerL Q η).vcomp (psNatWhiskerL Q θ) ⇛ psNatWhiskerL Q (η.vcomp θ)`. -/
def psNatWhiskerL_vcomp_hom {A B C : Bicategory} (Q : Pseudofunctor B C)
    {P₁ P₂ P₃ : Pseudofunctor A B}
    (η : PseudonaturalTrans P₂ P₃) (θ : PseudonaturalTrans P₁ P₂) :
    Modification ((psNatWhiskerL Q η).vcomp (psNatWhiskerL Q θ)) (psNatWhiskerL Q (η.vcomp θ)) where
  app x := Q.mapCompHom (η.app x) (θ.app x)
  naturality {x y} f := by
    dsimp only [PseudonaturalTrans.vcomp, psNatWhiskerL, Pseudofunctor.comp]
    have hTop : C.vcomp (Q.mapCompInv (P₃.mapHom f) (B.comp₁ (η.app x) (θ.app x)))
        (C.vcomp (Q.mapHom2 (B.assocHom (P₃.mapHom f) (η.app x) (θ.app x)))
          (Q.mapCompHom (B.comp₁ (P₃.mapHom f) (η.app x)) (θ.app x))) =
        C.vcomp (C.hcomp (C.id₂ (Q.mapHom (P₃.mapHom f))) (Q.mapCompHom (η.app x) (θ.app x)))
          (C.vcomp (C.assocHom (Q.mapHom (P₃.mapHom f)) (Q.mapHom (η.app x)) (Q.mapHom (θ.app x)))
            (C.hcomp (Q.mapCompInv (P₃.mapHom f) (η.app x)) (C.id₂ (Q.mapHom (θ.app x))))) := by
      have h1 := Q.map_assoc (P₃.mapHom f) (η.app x) (θ.app x)
      have hA := congrArg (fun t => C.vcomp (Q.mapCompInv (P₃.mapHom f) (B.comp₁ (η.app x) (θ.app x)))
        (C.vcomp t (C.hcomp (Q.mapCompInv (P₃.mapHom f) (η.app x)) (C.id₂ (Q.mapHom (θ.app x)))))) h1
      simp only [C.vcomp_assoc] at hA
      rw [C.interchange, Q.mapComp_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id,
          ← C.vcomp_assoc (Q.mapCompInv (P₃.mapHom f) (B.comp₁ (η.app x) (θ.app x))) (Q.mapCompHom (P₃.mapHom f) (B.comp₁ (η.app x) (θ.app x))), Q.mapComp_inv_hom, C.id_vcomp] at hA
      exact hA
    have hMid : C.vcomp (Q.mapHom2 (B.assocInv (η.app y) (P₂.mapHom f) (θ.app x)))
        (Q.mapCompHom (η.app y) (B.comp₁ (P₂.mapHom f) (θ.app x))) =
        C.vcomp (Q.mapCompHom (B.comp₁ (η.app y) (P₂.mapHom f)) (θ.app x))
          (C.vcomp (C.hcomp (Q.mapCompHom (η.app y) (P₂.mapHom f)) (C.id₂ (Q.mapHom (θ.app x))))
            (C.vcomp (C.assocInv (Q.mapHom (η.app y)) (Q.mapHom (P₂.mapHom f)) (Q.mapHom (θ.app x)))
              (C.hcomp (C.id₂ (Q.mapHom (η.app y))) (Q.mapCompInv (P₂.mapHom f) (θ.app x))))) := by
      have h1 := Q.map_assoc (η.app y) (P₂.mapHom f) (θ.app x)
      have hA := congrArg (fun t => C.vcomp (Q.mapHom2 (B.assocInv (η.app y) (P₂.mapHom f) (θ.app x)))
        (C.vcomp t (C.vcomp (C.assocInv (Q.mapHom (η.app y)) (Q.mapHom (P₂.mapHom f)) (Q.mapHom (θ.app x)))
          (C.hcomp (C.id₂ (Q.mapHom (η.app y))) (Q.mapCompInv (P₂.mapHom f) (θ.app x)))))) h1.symm
      simp only [C.vcomp_assoc] at hA
      rw [← C.vcomp_assoc (Q.mapHom2 (B.assocInv (η.app y) (P₂.mapHom f) (θ.app x))) (Q.mapHom2 (B.assocHom (η.app y) (P₂.mapHom f) (θ.app x))), ← Q.map_vcomp, B.assoc_inv_hom,
          Q.map_id₂, C.id_vcomp,
          ← C.vcomp_assoc (C.assocHom _ _ _), C.assoc_hom_inv, C.id_vcomp,
          C.interchange, C.id_vcomp, Q.mapComp_hom_inv, C.hcomp_id, C.vcomp_id] at hA
      exact hA
    have hSp1 : C.hcomp
        (C.vcomp (Q.mapCompInv (P₃.mapHom f) (η.app x))
          (C.vcomp (Q.mapHom2 (η.natHom f)) (Q.mapCompHom (η.app y) (P₂.mapHom f))))
        (C.id₂ (Q.mapHom (θ.app x))) =
        C.vcomp (C.hcomp (Q.mapCompInv (P₃.mapHom f) (η.app x)) (C.id₂ (Q.mapHom (θ.app x))))
          (C.vcomp (C.hcomp (Q.mapHom2 (η.natHom f)) (C.id₂ (Q.mapHom (θ.app x))))
            (C.hcomp (Q.mapCompHom (η.app y) (P₂.mapHom f)) (C.id₂ (Q.mapHom (θ.app x))))) := by
      rw [C.interchange, C.interchange, C.id_vcomp, C.id_vcomp]
    have hSp2 : C.hcomp (C.id₂ (Q.mapHom (η.app y)))
        (C.vcomp (Q.mapCompInv (P₂.mapHom f) (θ.app x))
          (C.vcomp (Q.mapHom2 (θ.natHom f)) (Q.mapCompHom (θ.app y) (P₁.mapHom f)))) =
        C.vcomp (C.hcomp (C.id₂ (Q.mapHom (η.app y))) (Q.mapCompInv (P₂.mapHom f) (θ.app x)))
          (C.vcomp (C.hcomp (C.id₂ (Q.mapHom (η.app y))) (Q.mapHom2 (θ.natHom f)))
            (C.hcomp (C.id₂ (Q.mapHom (η.app y))) (Q.mapCompHom (θ.app y) (P₁.mapHom f)))) := by
      rw [C.interchange, C.interchange, C.id_vcomp, C.id_vcomp]
    rw [hSp1, hSp2]
    symm
    simp only [Q.map_vcomp, C.vcomp_assoc]
    rw [Q.map_assoc (η.app y) (θ.app y) (P₁.mapHom f)]
    rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (B.id₂ (η.app y)) (θ.natHom f))),
        Q.mapComp_natural (B.id₂ (η.app y)) (θ.natHom f), Q.map_id₂]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapHom2 (B.assocInv (η.app y) (P₂.mapHom f) (θ.app x))), hMid]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (η.natHom f) (B.id₂ (θ.app x)))),
        Q.mapComp_natural (η.natHom f) (B.id₂ (θ.app x)), Q.map_id₂]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapCompInv (P₃.mapHom f) _),
        ← C.vcomp_assoc (C.vcomp (Q.mapCompInv (P₃.mapHom f) _) _),
        C.vcomp_assoc (Q.mapCompInv (P₃.mapHom f) _), hTop]
    simp only [C.vcomp_assoc]

/-- Modification `(gpsCompL₂ T z a b β).vcomp (gpsCompL₂ T z a b α) ⇛ gpsCompL₂ T z a b (T.vcomp₂ β α)`. -/
def gpsCompL₂_vcomp_hom (T : GPSTricategory) (z a b : T.Obj) {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) :
    Modification ((gpsCompL₂ T z a b β).vcomp (gpsCompL₂ T z a b α))
      (gpsCompL₂ T z a b ((T.hom a b).comp₁ β α)) :=
  Modification.vcomp
    (psNatWhiskerL_mod (T.comp z a b) (fixLeft₂_vcomp_hom (T.hom a b) (T.hom z a) β α))
    (psNatWhiskerL_vcomp_hom (T.comp z a b)
      (fixLeft₂ (T.hom a b) (T.hom z a) β) (fixLeft₂ (T.hom a b) (T.hom z a) α))

/-- Modification `PseudonaturalTrans.id (Pseudofunctor.fixLeft A B f) ⇛ fixLeft₂ A B (A.id₁ f)`. -/
def fixLeft₂_id_hom (A B : Bicategory) (f : A.Obj) :
    Modification (PseudonaturalTrans.id (Pseudofunctor.fixLeft A B f))
      (fixLeft₂ A B (A.id₁ f)) where
  app x := (A.id₂ (A.id₁ f), B.id₂ (B.id₁ x))
  naturality {x y} u := Prod.ext
    (by dsimp only [Bicategory.prod, PseudonaturalTrans.id, fixLeft₂, Pseudofunctor.fixLeft]
        rw [A.hcomp_id, A.id_vcomp, A.vcomp_id,
            A.leftUnitor_id_eq_rightUnitor_id, A.leftUnitorInv_id_eq_rightUnitorInv_id])
    (by dsimp only [Bicategory.prod, PseudonaturalTrans.id, fixLeft₂, Pseudofunctor.fixLeft]
        rw [B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id])

/-- Modification `PseudonaturalTrans.id (Q.comp P) ⇛ psNatWhiskerL Q (PseudonaturalTrans.id P)`. -/
def psNatWhiskerL_id_hom {A B C : Bicategory} (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    Modification (PseudonaturalTrans.id (Q.comp P))
      (psNatWhiskerL Q (PseudonaturalTrans.id P)) where
  app x := Q.mapIdHom (P.mapObj x)
  naturality {x y} f := by
    dsimp only [PseudonaturalTrans.id, psNatWhiskerL, Pseudofunctor.comp]
    have hL := Q.map_leftUnitor (P.mapHom f)
    have hR := Q.map_rightUnitor (P.mapHom f)
    have hR' : C.vcomp (Q.mapCompInv (P.mapHom f) (B.id₁ (P.mapObj x)))
        (Q.mapHom2 (B.rightUnitorInv (P.mapHom f))) =
        C.vcomp (C.hcomp (C.id₂ (Q.mapHom (P.mapHom f))) (Q.mapIdHom (P.mapObj x)))
          (C.rightUnitorInv (Q.mapHom (P.mapHom f))) := by
      have h1 := congrArg (fun t => C.vcomp (Q.mapCompInv (P.mapHom f) (B.id₁ (P.mapObj x)))
        (C.vcomp (Q.mapHom2 (B.rightUnitorInv (P.mapHom f)))
          (C.vcomp t (C.rightUnitorInv (Q.mapHom (P.mapHom f)))))) hR
      simp only [C.vcomp_assoc] at h1
      rw [← C.vcomp_assoc (Q.mapHom2 (B.rightUnitorInv _)), ← Q.map_vcomp, B.rightUnitor_inv_hom,
          Q.map_id₂, C.id_vcomp, ← C.vcomp_assoc (Q.mapCompInv _ _), Q.mapComp_inv_hom, C.id_vcomp,
          C.rightUnitor_hom_inv, C.vcomp_id] at h1
      exact h1.symm
    symm
    simp only [Q.map_vcomp, C.vcomp_assoc]
    rw [hL, ← C.vcomp_assoc (Q.mapCompInv (P.mapHom f) _), hR', C.vcomp_assoc]

/-- Modification `PseudonaturalTrans.id (gpsCompL T z a b f) ⇛ gpsCompL₂ T z a b (T.id₂ f)`. -/
def gpsCompL₂_id_hom (T : GPSTricategory) (z a b : T.Obj) (f : T.Hom₁ a b) :
    Modification (PseudonaturalTrans.id (gpsCompL T z a b f))
      (gpsCompL₂ T z a b ((T.hom a b).id₁ f)) :=
  Modification.vcomp
    (psNatWhiskerL_mod (T.comp z a b) (fixLeft₂_id_hom (T.hom a b) (T.hom z a) f))
    (psNatWhiskerL_id_hom (T.comp z a b) (Pseudofunctor.fixLeft (T.hom a b) (T.hom z a) f))

/-- Coherence modification `Strict2PsNat.id (strictifyMap P) ⇛ strictifyPsNat (PseudonaturalTrans.id P)`. -/
def strictifyPsNat_id_to {B C : Bicategory} (P : Pseudofunctor B C) :
    Strict2Mod (Strict2PsNat.id (strictifyMap P)) (strictifyPsNat (PseudonaturalTrans.id P)) where
  app x := C.leftUnitorInv (C.id₁ (P.mapObj x))
  naturality {x y} p := by
    dsimp only [strictifyBicat, strictifyBicatCore, Strict2PsNat.id, strictifyPsNat,
      PseudonaturalTrans.id, strictifyMap]
    rw [strictifyBicat_eqToHom₂' C]
    have hRUnit : C.vcomp (BicatPath1.evalCompInv C (p.map P) .nil)
        (eqToHom2B C (congrArg BicatPath1.eval₁ ((BicatPath1.nil_append (p.map P)).trans (BicatPath1.append_nil (p.map P)).symm))) =
        C.rightUnitorInv (p.map P).eval₁ := by
      have h1 := evalComp_rightUnit C (p.map P)
      have hEqInv : ∀ {a b : C.Obj} {u v : C.Hom a b} (e : u = v), C.vcomp (eqToHom2B C e.symm) (eqToHom2B C e) = C.id₂ u := by
        intro _ _ _ _ e; subst e; exact C.id_vcomp _
      have h2 := congrArg (fun t => C.vcomp (BicatPath1.evalCompInv C (p.map P) .nil)
        (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map P)).symm))
          (C.vcomp t (C.rightUnitorInv (p.map P).eval₁)))) h1
      simp only [C.vcomp_assoc] at h2
      rw [← C.vcomp_assoc (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map P)).symm))
            (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map P)))),
          hEqInv, C.id_vcomp,
          ← C.vcomp_assoc (BicatPath1.evalCompInv C (p.map P) .nil) (BicatPath1.evalCompHom C (p.map P) .nil),
          BicatPath1.evalComp_inv_hom, C.id_vcomp, C.rightUnitor_hom_inv, C.vcomp_id] at h2
      exact h2.symm
    simp only [C.vcomp_assoc]
    rw [hRUnit, ← C.vcomp_assoc (BicatPath1.evalCompInv C (.cons (C.id₁ (P.mapObj y)) .nil) (p.map P)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    change C.vcomp (BicatPath1.evalCompHom C (p.map P) (.cons (C.id₁ (P.mapObj x)) .nil))
        (C.vcomp (C.hcomp (evalMapInv P p) (C.rightUnitorInv (C.id₁ (P.mapObj x))))
          (C.vcomp (C.rightUnitorInv (P.mapHom p.eval₁))
            (C.vcomp (C.leftUnitorHom (P.mapHom p.eval₁))
              (C.vcomp (C.hcomp (C.rightUnitorHom (C.id₁ (P.mapObj y))) (evalMapHom P p))
                (C.vcomp (C.hcomp (C.leftUnitorInv (C.id₁ (P.mapObj y))) (C.id₂ (p.map P).eval₁))
                  (C.leftUnitorInv (p.map P).eval₁)))))) = _
    rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (C.id₁ (P.mapObj y))) (evalMapHom P p)),
        C.interchange, C.vcomp_id, ← C.leftUnitor_id_eq_rightUnitor_id, C.leftUnitor_hom_inv,
        ← C.vcomp_assoc (C.leftUnitorHom (P.mapHom p.eval₁)),
        ← C.leftUnitor_natural (evalMapHom P p),
        C.vcomp_assoc, C.leftUnitor_hom_inv, C.vcomp_id,
        ← C.rightUnitorInv_natural (evalMapHom P p)]
    have hSwap : C.vcomp (C.hcomp (evalMapInv P p) (C.rightUnitorInv (C.id₁ (P.mapObj x))))
        (C.hcomp (evalMapHom P p) (C.id₂ (C.id₁ (P.mapObj x)))) =
        C.hcomp (C.id₂ (p.map P).eval₁) (C.leftUnitorInv (C.id₁ (P.mapObj x))) := by
      rw [C.interchange, evalMap_inv_hom, C.vcomp_id, C.leftUnitorInv_id_eq_rightUnitorInv_id]
    rw [← C.vcomp_assoc (C.hcomp (evalMapInv P p) (C.rightUnitorInv (C.id₁ (P.mapObj x)))), hSwap]

/-- Inverse coherence modification `strictifyPsNat (PseudonaturalTrans.id P) ⇛ Strict2PsNat.id (strictifyMap P)`. -/
def strictifyPsNat_id_from {B C : Bicategory} (P : Pseudofunctor B C) :
    Strict2Mod (strictifyPsNat (PseudonaturalTrans.id P)) (Strict2PsNat.id (strictifyMap P)) :=
  Strict2Mod.inv (strictifyPsNat_id_to P)
    (fun x => C.leftUnitorHom (C.id₁ (P.mapObj x)))
    (fun x => C.leftUnitor_hom_inv (C.id₁ (P.mapObj x)))
    (fun x => C.leftUnitor_inv_hom (C.id₁ (P.mapObj x)))

/-- Generic `lift2` perturbation bridge for `y₂_id_hom` in `strictifyBicat B`. -/
private theorem lift2_pert_id (B : Bicategory) {x y : B.Obj}
    {u : B.Hom y y} {v : B.Hom x x} {e : B.Hom x y}
    (φ : B.Hom2 (B.id₁ y) u) (ψ : B.Hom2 (B.id₁ x) v)
    (m : B.Hom2 (B.comp₁ e v) (B.comp₁ u e))
    (h : B.vcomp (B.hcomp φ (B.id₂ e)) (B.leftUnitorInv e) =
         B.vcomp m (B.vcomp (B.hcomp (B.id₂ e) ψ) (B.rightUnitorInv e))) :
    (strictifyBicat B).vcomp
      ((strictifyBicat B).hcomp
        (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ y))) (B.leftUnitorInv (B.id₁ y)) :
          (strictifyBicat B).Hom2 .nil (.cons u .nil))
        ((strictifyBicat B).id₂ (.cons e .nil)))
      ((strictifyBicat B).eqToHom₂ (BicatPath1.append_nil (.cons e .nil)).symm) =
    (strictifyBicat B).vcomp
      (lift2 B m)
      ((strictifyBicat B).hcomp
        ((strictifyBicat B).id₂ (.cons e .nil))
        (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x))) (B.leftUnitorInv (B.id₁ x)) :
          (strictifyBicat B).Hom2 .nil (.cons v .nil))) := by
  dsimp only [strictifyBicat, strictifyBicatCore, lift2]
  rw [strictifyBicat_eqToHom₂' B]
  have hEq : eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (.cons e .nil)).symm) =
      B.id₂ (B.comp₁ e (B.id₁ x)) := rfl
  rw [hEq, B.vcomp_id]
  dsimp only [BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁, BicatPath1.append]
  simp only [B.vcomp_assoc]
  have hLHS : B.vcomp (B.hcomp (B.id₂ u) (B.leftUnitorHom (B.comp₁ e (B.id₁ x))))
      (B.vcomp (B.assocHom u (B.id₁ y) (B.comp₁ e (B.id₁ x)))
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ y))) (B.leftUnitorInv (B.id₁ y)))
            (B.id₂ (B.comp₁ e (B.id₁ x))))
          (B.leftUnitorInv (B.comp₁ e (B.id₁ x))))) =
      B.vcomp (B.assocHom u e (B.id₁ x))
        (B.hcomp (B.vcomp (B.hcomp φ (B.id₂ e)) (B.leftUnitorInv e)) (B.id₂ (B.id₁ x))) := by
    have hSp : B.hcomp (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ y))) (B.leftUnitorInv (B.id₁ y)))
        (B.id₂ (B.comp₁ e (B.id₁ x))) =
        B.vcomp (B.hcomp (B.hcomp φ (B.id₂ (B.id₁ y))) (B.id₂ (B.comp₁ e (B.id₁ x))))
          (B.hcomp (B.leftUnitorInv (B.id₁ y)) (B.id₂ (B.comp₁ e (B.id₁ x)))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp, B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom u (B.id₁ y) _),
        ← B.assoc_natural φ (B.id₂ (B.id₁ y)) (B.id₂ (B.comp₁ e (B.id₁ x))),
        B.hcomp_id (B.id₁ y) (B.comp₁ e (B.id₁ x)), B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (B.id₂ u) (B.leftUnitorHom _))]
    have hSwap : B.vcomp (B.hcomp (B.id₂ u) (B.leftUnitorHom (B.comp₁ e (B.id₁ x))))
        (B.hcomp φ (B.id₂ (B.comp₁ (B.id₁ y) (B.comp₁ e (B.id₁ x))))) =
        B.vcomp (B.hcomp φ (B.id₂ (B.comp₁ e (B.id₁ x))))
          (B.hcomp (B.id₂ (B.id₁ y)) (B.leftUnitorHom (B.comp₁ e (B.id₁ x)))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    rw [hSwap, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ y)) (B.leftUnitorHom _)),
        B.triangle (B.id₁ y) (B.comp₁ e (B.id₁ x)),
        ← B.leftUnitor_id_eq_rightUnitor_id,
        ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom (B.id₁ y)) _),
        B.interchange, B.leftUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp]
    have hSp2 : B.hcomp (B.vcomp (B.hcomp φ (B.id₂ e)) (B.leftUnitorInv e)) (B.id₂ (B.id₁ x)) =
        B.vcomp (B.hcomp (B.hcomp φ (B.id₂ e)) (B.id₂ (B.id₁ x))) (B.hcomp (B.leftUnitorInv e) (B.id₂ (B.id₁ x))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp2, ← B.vcomp_assoc (B.assocHom u e (B.id₁ x)),
        ← B.assoc_natural φ (B.id₂ e) (B.id₂ (B.id₁ x)), B.hcomp_id e (B.id₁ x), B.vcomp_assoc]
    congr 1
    have h1 := B.leftUnitor_comp e (B.id₁ x)
    have h2 := congrArg (fun t => B.vcomp (B.assocHom (B.id₁ y) e (B.id₁ x))
      (B.vcomp (B.hcomp (B.leftUnitorInv e) (B.id₂ (B.id₁ x)))
        (B.vcomp t (B.leftUnitorInv (B.comp₁ e (B.id₁ x)))))) h1
    simp only [B.vcomp_assoc] at h2
    rw [← B.vcomp_assoc (B.hcomp (B.leftUnitorInv e) (B.id₂ (B.id₁ x))) (B.hcomp (B.leftUnitorHom e) (B.id₂ (B.id₁ x))),
        B.interchange, B.leftUnitor_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom (B.id₁ y) e (B.id₁ x)) (B.assocInv (B.id₁ y) e (B.id₁ x)),
        B.assoc_hom_inv, B.id_vcomp, B.leftUnitor_hom_inv, B.vcomp_id] at h2
    exact h2.symm
  have hRHS : B.vcomp (B.assocInv e v (B.id₁ x))
      (B.vcomp (B.hcomp (B.id₂ e) (B.leftUnitorHom (B.comp₁ v (B.id₁ x))))
        (B.vcomp (B.assocHom e (B.id₁ x) (B.comp₁ v (B.id₁ x)))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ e (B.id₁ x)))
              (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x))) (B.leftUnitorInv (B.id₁ x))))
            (B.vcomp (B.assocInv e (B.id₁ x) (B.id₁ x))
              (B.hcomp (B.id₂ e) (B.leftUnitorInv (B.id₁ x))))))) =
      B.hcomp (B.vcomp (B.hcomp (B.id₂ e) ψ) (B.rightUnitorInv e)) (B.id₂ (B.id₁ x)) := by
    have hSp : B.hcomp (B.id₂ (B.comp₁ e (B.id₁ x)))
        (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x))) (B.leftUnitorInv (B.id₁ x))) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ e (B.id₁ x))) (B.hcomp ψ (B.id₂ (B.id₁ x))))
          (B.hcomp (B.id₂ (B.comp₁ e (B.id₁ x))) (B.leftUnitorInv (B.id₁ x))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp, B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom e (B.id₁ x) (B.comp₁ v (B.id₁ x))),
        ← B.hcomp_id e (B.id₁ x),
        ← B.assoc_natural (B.id₂ e) (B.id₂ (B.id₁ x)) (B.hcomp ψ (B.id₂ (B.id₁ x))),
        B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ e) (B.leftUnitorHom _)),
        B.interchange, B.id_vcomp, ← B.leftUnitor_natural (B.hcomp ψ (B.id₂ (B.id₁ x)))]
    have hSp2 : B.hcomp (B.id₂ e) (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x))) (B.leftUnitorHom (B.comp₁ (B.id₁ x) (B.id₁ x)))) =
        B.vcomp (B.hcomp (B.id₂ e) (B.hcomp ψ (B.id₂ (B.id₁ x))))
          (B.hcomp (B.id₂ e) (B.leftUnitorHom (B.comp₁ (B.id₁ x) (B.id₁ x)))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp2, B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv e v (B.id₁ x)),
        ← B.assocInv_natural (B.id₂ e) ψ (B.id₂ (B.id₁ x)), B.vcomp_assoc]
    have hSp3 : B.hcomp (B.vcomp (B.hcomp (B.id₂ e) ψ) (B.rightUnitorInv e)) (B.id₂ (B.id₁ x)) =
        B.vcomp (B.hcomp (B.hcomp (B.id₂ e) ψ) (B.id₂ (B.id₁ x)))
          (B.hcomp (B.rightUnitorInv e) (B.id₂ (B.id₁ x))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp3]
    congr 1
    rw [← B.vcomp_assoc (B.assocHom e (B.id₁ x) (B.comp₁ (B.id₁ x) (B.id₁ x))),
        ← B.assoc_natural (B.id₂ e) (B.id₂ (B.id₁ x)) (B.leftUnitorInv (B.id₁ x)),
        B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ e) (B.leftUnitorHom _)),
        B.interchange, B.id_vcomp, ← B.leftUnitor_natural (B.leftUnitorInv (B.id₁ x)),
        B.leftUnitor_inv_hom, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom e (B.id₁ x) (B.id₁ x)), B.assoc_hom_inv, B.id_vcomp]
    have h1 := B.triangle e (B.id₁ x)
    have h2 := congrArg (fun t => B.vcomp (B.hcomp (B.rightUnitorInv e) (B.id₂ (B.id₁ x)))
      (B.vcomp t (B.vcomp (B.assocInv e (B.id₁ x) (B.id₁ x)) (B.hcomp (B.id₂ e) (B.leftUnitorInv (B.id₁ x)))))) h1
    simp only [B.vcomp_assoc] at h2
    rw [← B.vcomp_assoc (B.assocHom e (B.id₁ x) (B.id₁ x)), B.assoc_hom_inv, B.id_vcomp,
        B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.vcomp_id,
        ← B.vcomp_assoc (B.hcomp (B.rightUnitorInv e) _), B.interchange, B.rightUnitor_inv_hom,
        B.id_vcomp, B.hcomp_id, B.id_vcomp] at h2
    exact h2.symm
  rw [hLHS, hRHS, B.interchange, B.id_vcomp, ← h]

/-- `strictifyMap P` on a 0-step-to-1-step 2-cell in `strictifyBicat A`. -/
private theorem strictifyMap_mapHom2_nil_single {A B : Bicategory} (P : Pseudofunctor A B)
    {x : A.Obj} {u : A.Hom x x} (m : A.Hom2 (A.id₁ x) u) :
    (strictifyMap P).mapHom2 (a := x) (b := x) (f := .nil) (g := .cons u .nil)
      (A.vcomp (A.hcomp m (A.id₂ (A.id₁ x))) (A.leftUnitorInv (A.id₁ x))) =
    B.vcomp (B.hcomp (B.vcomp (P.mapHom2 m) (P.mapIdHom x)) (B.id₂ (B.id₁ (P.mapObj x))))
      (B.leftUnitorInv (B.id₁ (P.mapObj x))) := by
  dsimp only [strictifyMap, BicatPath1.map, BicatPath1.eval₁, evalMapHom, evalMapInv]
  rw [P.map_vcomp]
  simp only [B.vcomp_assoc]
  have hN := P.mapComp_natural (g₁ := A.id₁ x) (g₂ := u) (f₁ := A.id₁ x) (f₂ := A.id₁ x) m (A.id₂ (A.id₁ x))
  have hLInv : B.vcomp (P.mapCompInv (A.id₁ x) (A.id₁ x))
      (B.vcomp (P.mapHom2 (A.leftUnitorInv (A.id₁ x))) (P.mapIdHom x)) =
      B.vcomp (B.hcomp (P.mapIdHom x) (P.mapIdHom x)) (B.leftUnitorInv (B.id₁ (P.mapObj x))) := by
    have hL := P.map_leftUnitor (A.id₁ x)
    have h1 := congrArg (fun t => B.vcomp (P.mapCompInv (A.id₁ x) (A.id₁ x))
      (B.vcomp (P.mapHom2 (A.leftUnitorInv (A.id₁ x))) (B.vcomp t (B.leftUnitorInv (P.mapHom (A.id₁ x)))))) hL
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (P.mapHom2 (A.leftUnitorInv _)), ← P.map_vcomp, A.leftUnitor_inv_hom,
        P.map_id₂, B.id_vcomp, ← B.vcomp_assoc (P.mapCompInv _ _), P.mapComp_inv_hom, B.id_vcomp,
        B.leftUnitor_hom_inv, B.vcomp_id] at h1
    have h2 := congrArg (fun t => B.vcomp t (P.mapIdHom x)) h1
    simp only [B.vcomp_assoc] at h2
    rw [← B.leftUnitorInv_natural (P.mapIdHom x),
        ← B.vcomp_assoc (B.hcomp (P.mapIdHom x) _), B.interchange, B.vcomp_id, B.id_vcomp] at h2
    exact h2.symm
  have hN' : B.vcomp (P.mapCompInv u (A.id₁ x)) (P.mapHom2 (A.hcomp m (A.id₂ (A.id₁ x)))) =
      B.vcomp (B.hcomp (P.mapHom2 m) (B.id₂ (P.mapHom (A.id₁ x)))) (P.mapCompInv (A.id₁ x) (A.id₁ x)) := by
    have h1 := congrArg (fun t => B.vcomp (P.mapCompInv u (A.id₁ x))
      (B.vcomp t (P.mapCompInv (A.id₁ x) (A.id₁ x)))) hN
    simp only [B.vcomp_assoc] at h1
    rw [P.mapComp_hom_inv, B.vcomp_id, ← B.vcomp_assoc (P.mapCompInv u (A.id₁ x)) (P.mapCompHom u (A.id₁ x)),
        P.mapComp_inv_hom, B.id_vcomp, P.map_id₂] at h1
    exact h1
  rw [← B.vcomp_assoc (P.mapCompInv u (A.id₁ x)), hN']
  simp only [B.vcomp_assoc]
  rw [hLInv]
  simp only [← B.vcomp_assoc]
  rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, P.mapId_inv_hom]

/-- Pointwise perturbation equation for `y₂_id_hom T f`. -/
private theorem y2_id_pert_core (T : GPSTricategory) (z' z a b : T.Obj) (k : T.Hom₁ z' z)
    (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z' b
    let Rb := gpsCompR T z' z b k
    let appZ' := (Strict2Mod.vcomp (strictifyMod (gpsCompL₂_id_hom T z' a b f))
      (strictifyPsNat_id_to (gpsCompL T z' a b f))).app (T.comp₁ x k)
    let appZ := (Strict2Mod.vcomp (strictifyMod (gpsCompL₂_id_hom T z a b f))
      (strictifyPsNat_id_to (gpsCompL T z a b f))).app x
    (strictifyBicat B).vcomp
        ((strictifyBicat B).hcomp appZ' ((strictifyBicat B).id₂ (.cons (T.assoc₂ f x k) .nil)))
        (((Diag2Cell.id (y₁ T f)).nat k).app x) =
      (strictifyBicat B).vcomp
        (((y₂ T ((T.hom a b).id₁ f)).nat k).app x)
        ((strictifyBicat B).hcomp
          ((strictifyBicat B).id₂ (.cons (T.assoc₂ f x k) .nil))
          ((strictifyMap Rb).mapHom2 appZ)) := by
  intro B Rb appZ' appZ
  rw [y2_nat_app T z' z a b ((T.hom a b).id₁ f) k x]
  have hMap : (strictifyMap Rb).mapHom2 appZ =
      B.vcomp (B.hcomp (B.vcomp (Rb.mapHom2 ((gpsCompL₂_id_hom T z a b f).app x)) (Rb.mapIdHom (T.comp₁ f x)))
        (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ f x) k))))
        (B.leftUnitorInv (B.id₁ (T.comp₁ (T.comp₁ f x) k))) :=
    strictifyMap_mapHom2_nil_single Rb ((gpsCompL₂_id_hom T z a b f).app x)
  have hIdNat : (((Diag2Cell.id (y₁ T f)).nat k).app x) =
      (strictifyBicat B).eqToHom₂ (BicatPath1.append_nil (.cons (T.assoc₂ f x k) .nil)).symm := by
    change ((PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat B)).eqToHom₂ _).app x = _
    exact PsNat2Cat_eqToHom₂_app (A := strictifyBicat (T.hom z a)) (B := strictifyBicat B) _ x
  erw [hIdNat, hMap]
  refine lift2_pert_id B
    ((gpsCompL₂_id_hom T z' a b f).app (T.comp₁ x k))
    (B.vcomp (Rb.mapHom2 ((gpsCompL₂_id_hom T z a b f).app x)) (Rb.mapIdHom (T.comp₁ f x)))
    ((y2NatMod T z' z a b ((T.hom a b).id₁ f) k).app x) ?_
  have hNatId := (T.assoc z' z a b).toFun.nat_id ((f, x), k)
  have hAppL : (gpsCompL₂_id_hom T z' a b f).app (T.comp₁ x k) =
      (T.comp z' a b).mapIdHom (f, T.comp₁ x k) :=
    Eq.trans
      (congrArg (fun u => (T.hom z' b).vcomp u ((T.comp z' a b).mapIdHom (f, T.comp₁ x k)))
        ((T.comp z' a b).map_id₂ (a := (f, T.comp₁ x k)) (b := (f, T.comp₁ x k))
          ((T.hom a b).id₁ f, (T.hom z' a).id₁ (T.comp₁ x k))))
      ((T.hom z' b).id_vcomp _)
  have hAppR : (gpsCompL₂_id_hom T z a b f).app x =
      (T.comp z a b).mapIdHom (f, x) :=
    Eq.trans
      (congrArg (fun u => (T.hom z b).vcomp u ((T.comp z a b).mapIdHom (f, x)))
        ((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, x))
          ((T.hom a b).id₁ f, (T.hom z a).id₁ x)))
      ((T.hom z b).id_vcomp _)
  rw [hAppL, hAppR]
  have hR_id : (T.hom z' b).vcomp (Rb.mapHom2 ((T.comp z a b).mapIdHom (f, x))) (Rb.mapIdHom (T.comp₁ f x)) =
      ((T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))).mapIdHom ((f, x), k) := by
    dsimp only [Rb, gpsCompR, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.fixRight, Pseudofunctor.id]
    rw [(T.comp z' z b).map_id₂ (a := (T.comp₁ f x, k)) (b := (T.comp₁ f x, k)) ((T.hom z b).id₁ (T.comp₁ f x), (T.hom z' z).id₁ k), (T.hom z' b).id_vcomp]
  have hL_id : (T.hom z' b).vcomp (y2nc_mIdInv T z' z a b (T.id₂ f) x k)
      (((T.comp z' a b).comp (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
        (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))).mapIdHom ((f, x), k)) =
      (T.comp z' a b).mapIdHom (f, T.comp₁ x k) := by
    dsimp only [y2nc_mIdInv, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc]
    rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp]
    have hPair : ((T.hom a b).prod (T.hom z' a)).vcomp
        (a := (f, T.comp₁ x k)) (b := (f, T.comp₁ x k))
        (f := ((T.hom a b).id₁ f, (T.hom z' a).id₁ (T.comp₁ x k)))
        (g := ((T.hom a b).id₁ f, T.comp₂ (T.id₂ x) (T.id₂ k)))
        (h := ((T.hom a b).id₁ f, (T.hom z' a).id₁ (T.comp₁ x k)))
        ((T.hom a b).id₂ (T.id₂ f), (T.comp z' z a).mapIdInv (x, k))
        ((T.hom a b).vcomp ((T.hom a b).id₂ ((T.hom a b).id₁ f)) ((T.hom a b).id₂ ((T.hom a b).id₁ f)),
          (T.hom z' a).vcomp
            ((T.comp z' z a).mapHom2 (a := (x, k)) (b := (x, k))
              (f := ((T.hom z a).prod (T.hom z' z)).id₁ (x, k))
              (g := ((T.hom z a).prod (T.hom z' z)).id₁ (x, k))
              ((T.hom z a).id₂ ((T.hom z a).id₁ x), (T.hom z' z).id₂ ((T.hom z' z).id₁ k)))
            ((T.comp z' z a).mapIdHom (x, k))) =
        ((T.hom a b).prod (T.hom z' a)).id₂ (a := (f, T.comp₁ x k)) (b := (f, T.comp₁ x k))
          ((T.hom a b).id₁ f, (T.hom z' a).id₁ (T.comp₁ x k)) := by
      refine Prod.ext ?_ ?_
      · dsimp only [Bicategory.prod]; rw [(T.hom a b).id_vcomp, (T.hom a b).id_vcomp]
      · dsimp only [Bicategory.prod]
        have hM : (T.comp z' z a).mapHom2 (a := (x, k)) (b := (x, k))
            (f := ((T.hom z a).id₁ x, (T.hom z' z).id₁ k))
            (g := ((T.hom z a).id₁ x, (T.hom z' z).id₁ k))
            ((T.hom z a).id₂ ((T.hom z a).id₁ x), (T.hom z' z).id₂ ((T.hom z' z).id₁ k)) =
            (T.hom z' a).id₂ (T.comp₂ (T.id₂ x) (T.id₂ k)) :=
          (T.comp z' z a).map_id₂ (a := (x, k)) (b := (x, k)) ((T.hom z a).id₁ x, (T.hom z' z).id₁ k)
        rw [hM, (T.hom z' a).id_vcomp, (T.comp z' z a).mapId_inv_hom]
    rw [hPair, (T.comp z' a b).map_id₂, (T.hom z' b).id_vcomp]
  have h1 := congrArg (fun t => (T.hom z' b).vcomp
      ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b (T.id₂ f) x k) ((T.hom z' b).id₂ (T.assoc₂ f x k)))
      ((T.hom z' b).vcomp t ((T.hom z' b).rightUnitorInv (T.assoc₂ f x k)))) hNatId
  have hRHS1 : (T.hom z' b).vcomp
      ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b (T.id₂ f) x k) ((T.hom z' b).id₂ (T.assoc₂ f x k)))
      ((T.hom z' b).vcomp
        ((T.hom z' b).vcomp
          ((T.hom z' b).hcomp
            (((T.comp z' a b).comp (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
              (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))).mapIdHom ((f, x), k))
            ((T.hom z' b).id₂ (T.assoc₂ f x k)))
          ((T.hom z' b).vcomp ((T.hom z' b).leftUnitorInv (T.assoc₂ f x k)) ((T.hom z' b).rightUnitorHom (T.assoc₂ f x k))))
        ((T.hom z' b).rightUnitorInv (T.assoc₂ f x k))) =
      (T.hom z' b).vcomp
        ((T.hom z' b).hcomp ((T.comp z' a b).mapIdHom (f, T.comp₁ x k)) ((T.hom z' b).id₂ (T.assoc₂ f x k)))
        ((T.hom z' b).leftUnitorInv (T.assoc₂ f x k)) := by
    simp only [(T.hom z' b).vcomp_assoc]
    rw [(T.hom z' b).rightUnitor_hom_inv, (T.hom z' b).vcomp_id,
        ← (T.hom z' b).vcomp_assoc ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b (T.id₂ f) x k) _),
        (T.hom z' b).interchange, (T.hom z' b).id_vcomp, hL_id]
  have hLHS1 : (T.hom z' b).vcomp
      ((T.hom z' b).hcomp (y2nc_mIdInv T z' z a b (T.id₂ f) x k) ((T.hom z' b).id₂ (T.assoc₂ f x k)))
      ((T.hom z' b).vcomp
        ((T.hom z' b).vcomp
          ((T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((f, x), k)) ((T.id₂ f, T.id₂ x), T.id₂ k))
          ((T.hom z' b).hcomp ((T.hom z' b).id₂ (T.assoc₂ f x k))
            (((T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))).mapIdHom ((f, x), k))))
        ((T.hom z' b).rightUnitorInv (T.assoc₂ f x k))) =
      (T.hom z' b).vcomp
        ((y2NatMod T z' z a b ((T.hom a b).id₁ f) k).app x)
        ((T.hom z' b).vcomp
          ((T.hom z' b).hcomp ((T.hom z' b).id₂ (T.assoc₂ f x k))
            ((T.hom z' b).vcomp (Rb.mapHom2 ((T.comp z a b).mapIdHom (f, x))) (Rb.mapIdHom (T.comp₁ f x))))
          ((T.hom z' b).rightUnitorInv (T.assoc₂ f x k))) :=
    Eq.trans
      (congrArg ((T.hom z' b).vcomp _) ((T.hom z' b).vcomp_assoc _ _ _))
      (Eq.trans
        ((T.hom z' b).vcomp_assoc _ _ _).symm
        (congrArg (fun u => (T.hom z' b).vcomp _ ((T.hom z' b).vcomp ((T.hom z' b).hcomp _ u) _)) hR_id.symm))
  exact Eq.trans hRHS1.symm (Eq.trans h1 hLHS1)

/-- Representable diagram unitor `y₂_id_hom T f : Diag3Cell (Diag2Cell.id (y₁ T f)) (y₂ T (T.id₂ f))`. -/
def y₂_id_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (Diag2Cell.id (y₁ T f)) (y₂ T ((T.hom a b).id₁ f)) where
  app z := Strict2Mod.vcomp
    (strictifyMod (gpsCompL₂_id_hom T z a b f))
    (strictifyPsNat_id_to (gpsCompL T z a b f))
  pert {z' z} k := Strict2Mod.ext fun x => y2_id_pert_core T z' z a b k f x

private theorem y2_id_inv_aux1 (B : Bicategory) {x : B.Obj} {u : B.Hom x x}
    (h : B.Hom2 (B.id₁ x) u) (hInv : B.Hom2 u (B.id₁ x)) (hih : B.vcomp hInv h = B.id₂ (B.id₁ x)) :
    B.vcomp (B.hcomp hInv (B.id₂ (B.id₁ x))) (B.hcomp h (B.id₂ (B.id₁ x))) =
      B.id₂ (B.comp₁ (B.id₁ x) (B.id₁ x)) := by
  rw [B.interchange, hih, B.id_vcomp, B.hcomp_id]

private theorem y2_id_inv_aux2 (B : Bicategory) {x : B.Obj} {u : B.Hom x x}
    (h : B.Hom2 (B.id₁ x) u) (hInv : B.Hom2 u (B.id₁ x)) (hhi : B.vcomp h hInv = B.id₂ u) :
    B.vcomp (B.hcomp h (B.id₂ (B.id₁ x))) (B.hcomp hInv (B.id₂ (B.id₁ x))) =
      B.id₂ (B.comp₁ u (B.id₁ x)) := by
  rw [B.interchange, hhi, B.id_vcomp, B.hcomp_id]

private theorem y2_id_inv_aux3 (B : Bicategory) {x : B.Obj} {u : B.Hom x x}
    (h : B.Hom2 (B.id₁ x) u) (hInv : B.Hom2 u (B.id₁ x)) (hih : B.vcomp hInv h = B.id₂ (B.id₁ x)) :
    B.vcomp (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp hInv (B.id₂ (B.id₁ x))))
      (B.vcomp (B.hcomp h (B.id₂ (B.id₁ x))) (B.leftUnitorInv (B.id₁ x))) = B.id₂ (B.id₁ x) := by
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp hInv _), B.interchange, hih, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      B.leftUnitor_hom_inv]

private theorem y2_id_inv_aux4 (B : Bicategory) {x : B.Obj} {u : B.Hom x x}
    (h : B.Hom2 (B.id₁ x) u) (hInv : B.Hom2 u (B.id₁ x)) (hhi : B.vcomp h hInv = B.id₂ u) :
    B.vcomp (B.vcomp (B.hcomp h (B.id₂ (B.id₁ x))) (B.leftUnitorInv (B.id₁ x)))
      (B.vcomp (B.leftUnitorHom (B.id₁ x)) (B.hcomp hInv (B.id₂ (B.id₁ x)))) =
      B.id₂ (B.comp₁ u (B.id₁ x)) := by
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.leftUnitorInv _), B.leftUnitor_inv_hom, B.id_vcomp,
      B.interchange, hhi, B.id_vcomp, B.hcomp_id]

/-- Inverse representable diagram unitor `y₂_id_inv T f : Diag3Cell (y₂ T (T.id₂ f)) (Diag2Cell.id (y₁ T f))`. -/
def y₂_id_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (y₂ T ((T.hom a b).id₁ f)) (Diag2Cell.id (y₁ T f)) :=
  have hMod : ∀ (z : T.Obj) (x : T.Hom₁ z a),
      (gpsCompL₂_id_hom T z a b f).app x = (T.comp z a b).mapIdHom (f, x) :=
    fun z x =>
      Eq.trans
        (congrArg (fun u => (T.hom z b).vcomp u ((T.comp z a b).mapIdHom (f, x)))
          ((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, x))
            ((T.hom a b).id₁ f, (T.hom z a).id₁ x)))
        ((T.hom z b).id_vcomp _)
  diag3CellInv (y₂_id_hom T f)
    (fun (z : T.Obj) => Strict2Mod.vcomp (strictifyPsNat_id_from (gpsCompL T z a b f))
      (Strict2Mod.inv (strictifyMod (gpsCompL₂_id_hom T z a b f))
        (fun (x : T.Hom₁ z a) => (T.hom z b).hcomp ((T.comp z a b).mapIdInv (f, x)) ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
        (fun (x : T.Hom₁ z a) =>
          (congrArg (fun u => (T.hom z b).vcomp _ ((T.hom z b).hcomp u _)) (hMod z x)).trans
            (y2_id_inv_aux1 (T.hom z b) ((T.comp z a b).mapIdHom (f, x)) ((T.comp z a b).mapIdInv (f, x)) ((T.comp z a b).mapId_inv_hom (f, x))))
        (fun (x : T.Hom₁ z a) =>
          (congrArg (fun u => (T.hom z b).vcomp ((T.hom z b).hcomp u _) _) (hMod z x)).trans
            (y2_id_inv_aux2 (T.hom z b) ((T.comp z a b).mapIdHom (f, x)) ((T.comp z a b).mapIdInv (f, x)) ((T.comp z a b).mapId_hom_inv (f, x))))))
    (fun (z : T.Obj) => Strict2Mod.ext fun (x : T.Hom₁ z a) =>
      (congrArg (fun u => (T.hom z b).vcomp _ ((T.hom z b).vcomp ((T.hom z b).hcomp u _) _)) (hMod z x)).trans
        (y2_id_inv_aux3 (T.hom z b) ((T.comp z a b).mapIdHom (f, x)) ((T.comp z a b).mapIdInv (f, x)) ((T.comp z a b).mapId_inv_hom (f, x))))
    (fun (z : T.Obj) => Strict2Mod.ext fun (x : T.Hom₁ z a) =>
      (congrArg (fun u => (T.hom z b).vcomp ((T.hom z b).vcomp ((T.hom z b).hcomp u _) _) _) (hMod z x)).trans
        (y2_id_inv_aux4 (T.hom z b) ((T.comp z a b).mapIdHom (f, x)) ((T.comp z a b).mapIdInv (f, x)) ((T.comp z a b).mapId_hom_inv (f, x))))

/-- `strictifyMap P` on a 2-step-to-1-step 2-cell in `strictifyBicat A`. -/
private theorem strictifyMap_mapHom2_pair_single {A B : Bicategory} (P : Pseudofunctor A B)
    {x y z : A.Obj} {u₂ : A.Hom y z} {u₁ : A.Hom x y} {w : A.Hom x z}
    (m : A.Hom2 (A.comp₁ u₂ u₁) w) :
    (strictifyMap P).mapHom2 (a := x) (b := z) (f := .cons u₂ (.cons u₁ .nil)) (g := .cons w .nil)
      (A.vcomp (A.hcomp m (A.id₂ (A.id₁ x))) (A.assocInv u₂ u₁ (A.id₁ x))) =
    B.vcomp (B.hcomp (B.vcomp (P.mapHom2 m) (P.mapCompHom u₂ u₁)) (B.id₂ (B.id₁ (P.mapObj x))))
      (B.assocInv (P.mapHom u₂) (P.mapHom u₁) (B.id₁ (P.mapObj x))) := by
  dsimp only [strictifyMap, BicatPath1.map, BicatPath1.eval₁, evalMapHom, evalMapInv]
  rw [P.map_vcomp]
  simp only [B.vcomp_assoc]
  have hN := P.mapComp_natural (g₁ := A.comp₁ u₂ u₁) (g₂ := w) (f₁ := A.id₁ x) (f₂ := A.id₁ x) m (A.id₂ (A.id₁ x))
  have hN' : B.vcomp (P.mapCompInv w (A.id₁ x)) (P.mapHom2 (A.hcomp m (A.id₂ (A.id₁ x)))) =
      B.vcomp (B.hcomp (P.mapHom2 m) (B.id₂ (P.mapHom (A.id₁ x)))) (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x)) := by
    have h1 := congrArg (fun t => B.vcomp (P.mapCompInv w (A.id₁ x))
      (B.vcomp t (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x)))) hN
    simp only [B.vcomp_assoc] at h1
    rw [P.mapComp_hom_inv, B.vcomp_id, ← B.vcomp_assoc (P.mapCompInv w (A.id₁ x)) (P.mapCompHom w (A.id₁ x)),
        P.mapComp_inv_hom, B.id_vcomp, P.map_id₂] at h1
    exact h1
  have hAss : B.vcomp (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x))
      (B.vcomp (P.mapHom2 (A.assocInv u₂ u₁ (A.id₁ x)))
        (B.vcomp (P.mapCompHom u₂ (A.comp₁ u₁ (A.id₁ x)))
          (B.hcomp (B.id₂ (P.mapHom u₂)) (P.mapCompHom u₁ (A.id₁ x))))) =
      B.vcomp (B.hcomp (P.mapCompHom u₂ u₁) (B.id₂ (P.mapHom (A.id₁ x))))
        (B.assocInv (P.mapHom u₂) (P.mapHom u₁) (P.mapHom (A.id₁ x))) := by
    have hA := P.map_assoc u₂ u₁ (A.id₁ x)
    have h1 := congrArg (fun t => B.vcomp (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x))
      (B.vcomp (P.mapHom2 (A.assocInv u₂ u₁ (A.id₁ x)))
        (B.vcomp t (B.assocInv (P.mapHom u₂) (P.mapHom u₁) (P.mapHom (A.id₁ x)))))) hA
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (P.mapHom2 (A.assocInv u₂ u₁ (A.id₁ x))) (P.mapHom2 (A.assocHom u₂ u₁ (A.id₁ x))), ← P.map_vcomp, A.assoc_inv_hom,
        P.map_id₂, B.id_vcomp, ← B.vcomp_assoc (P.mapCompInv (A.comp₁ u₂ u₁) (A.id₁ x)) (P.mapCompHom (A.comp₁ u₂ u₁) (A.id₁ x)), P.mapComp_inv_hom, B.id_vcomp,
        B.assoc_hom_inv, B.vcomp_id] at h1
    exact h1.symm
  rw [← B.vcomp_assoc (P.mapCompInv w (A.id₁ x)), hN']
  simp only [B.vcomp_assoc]
  have hSp : B.hcomp (B.id₂ (P.mapHom u₂))
      (B.vcomp (P.mapCompHom u₁ (A.id₁ x)) (B.hcomp (B.id₂ (P.mapHom u₁)) (P.mapIdHom x))) =
      B.vcomp (B.hcomp (B.id₂ (P.mapHom u₂)) (P.mapCompHom u₁ (A.id₁ x)))
        (B.hcomp (B.id₂ (P.mapHom u₂)) (B.hcomp (B.id₂ (P.mapHom u₁)) (P.mapIdHom x))) := by
    rw [B.interchange, B.id_vcomp]
  have hAss' := congrArg (fun t => B.vcomp t (B.hcomp (B.id₂ (P.mapHom u₂)) (B.hcomp (B.id₂ (P.mapHom u₁)) (P.mapIdHom x)))) hAss
  simp only [B.vcomp_assoc] at hAss'
  rw [hSp, hAss']
  have hNat := B.assocInv_natural (B.id₂ (P.mapHom u₂)) (B.id₂ (P.mapHom u₁)) (P.mapIdHom x)
  rw [B.hcomp_id (P.mapHom u₂) (P.mapHom u₁)] at hNat
  rw [← hNat, ← B.vcomp_assoc (B.hcomp (P.mapCompHom u₂ u₁) _),
      B.interchange, B.vcomp_id, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (P.mapHom2 m) _), B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (P.mapHom w)) (P.mapIdInv x)),
      B.interchange, B.id_vcomp, P.mapId_inv_hom]

/-- Generic `lift2` perturbation bridge for `y₂_vcomp_hom` in `strictifyBicat B`. -/
private theorem lift2_pert_vcomp (B : Bicategory)
    {x₁ x₂ y₁ y₂ y₃ z : B.Obj}
    {u₂ : B.Hom y₂ z} {u₁ : B.Hom y₁ y₂} {u : B.Hom y₁ z}
    {v₂ : B.Hom x₂ y₃} {v₁ : B.Hom x₁ x₂} {v : B.Hom x₁ y₃}
    {e₃ : B.Hom y₃ z} {e₂ : B.Hom x₂ y₂} {e₁ : B.Hom x₁ y₁}
    (φ : B.Hom2 (B.comp₁ u₂ u₁) u) (ψ : B.Hom2 (B.comp₁ v₂ v₁) v)
    (m₂ : B.Hom2 (B.comp₁ e₃ v₂) (B.comp₁ u₂ e₂))
    (m₁ : B.Hom2 (B.comp₁ e₂ v₁) (B.comp₁ u₁ e₁))
    (m : B.Hom2 (B.comp₁ e₃ v) (B.comp₁ u e₁))
    (h : B.vcomp (B.hcomp φ (B.id₂ e₁))
           (B.vcomp (B.assocInv u₂ u₁ e₁)
             (B.vcomp (B.hcomp (B.id₂ u₂) m₁)
               (B.vcomp (B.assocHom u₂ e₂ v₁)
                 (B.vcomp (B.hcomp m₂ (B.id₂ v₁)) (B.assocInv e₃ v₂ v₁))))) =
         B.vcomp m (B.hcomp (B.id₂ e₃) ψ)) :
    ((strictifyBicat B).vcomp
      (α := .cons e₃ (.cons v₂ (.cons v₁ .nil)))
      (β := .cons u₂ (.cons u₁ (.cons e₁ .nil)))
      (γ := .cons u (.cons e₁ .nil))
      ((strictifyBicat B).hcomp
        (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ y₁))) (B.assocInv u₂ u₁ (B.id₁ y₁)) :
          (strictifyBicat B).Hom2 (.cons u₂ (.cons u₁ .nil)) (.cons u .nil))
        ((strictifyBicat B).id₂ (.cons e₁ .nil)))
      ((strictifyBicat B).vcomp
        (α := .cons e₃ (.cons v₂ (.cons v₁ .nil)))
        (β := .cons u₂ (.cons e₂ (.cons v₁ .nil)))
        (γ := .cons u₂ (.cons u₁ (.cons e₁ .nil)))
        ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons u₂ .nil)) (lift2 B m₁))
        ((strictifyBicat B).hcomp (lift2 B m₂) ((strictifyBicat B).id₂ (.cons v₁ .nil))))) =
    (strictifyBicat B).vcomp
      (lift2 B m)
      ((strictifyBicat B).hcomp
        ((strictifyBicat B).id₂ (.cons e₃ .nil))
        (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x₁))) (B.assocInv v₂ v₁ (B.id₁ x₁)) :
          (strictifyBicat B).Hom2 (.cons v₂ (.cons v₁ .nil)) (.cons v .nil))) := by
  -- Use `fromStrict` (equivalently: conjugate by `BicatPath1.evalCompHom`/`evalCompInv`)!
  -- Actually, simplify directly via `evalCompHom`/`evalCompInv` on 3-edge paths:
  -- Notice every term in `strictifyBicat B` on `.cons a (.cons b (.cons c .nil))`
  -- is conjugated by `B.assocHom` + `B.hcomp _ (B.id₂ (B.id₁ x₁))`!
  -- Let's factor the 3-step canonical isomorphism `can3 B a b c : B.comp₁ (B.comp₁ a b) c ≅ (cons a (cons b (cons c nil))).eval₁`:
  have hCan := fun {p q r s : B.Obj} (a : B.Hom r s) (b : B.Hom q r) (c : B.Hom p q) =>
    B.vcomp (B.assocHom a b (B.comp₁ c (B.id₁ p)))
      (B.assocHom (B.comp₁ a b) c (B.id₁ p))
  -- Wait: let's prove `evalComp_hcomp` cleanly by unfolding `strictifyBicat`!
  dsimp only [strictifyBicat, strictifyBicatCore, lift2,
    BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁, BicatPath1.append]
  simp only [B.vcomp_assoc]
  -- Left-collapse: cancel inner `evalCompInv`/`evalCompHom` pairs using `assoc` + `leftUnitor` + `pentagon`!
  -- First, clean up the outer `(id₂ u) ⊗ leftUnitorHom` and `(id₂ u₂) ⊗ ...` on LHS:
  have hPhi : B.vcomp (B.hcomp (B.id₂ u) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x₁))))
      (B.vcomp (B.assocHom u (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ y₁))) (B.assocInv u₂ u₁ (B.id₁ y₁)))
            (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))))
          (B.vcomp (B.assocInv u₂ (B.comp₁ u₁ (B.id₁ y₁)) (B.comp₁ e₁ (B.id₁ x₁)))
            (B.hcomp (B.id₂ u₂)
              (B.vcomp (B.assocInv u₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))
                (B.hcomp (B.id₂ u₁) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x₁))))))))) =
      B.vcomp (B.assocHom u e₁ (B.id₁ x₁))
        (B.vcomp (B.hcomp (B.hcomp φ (B.id₂ e₁)) (B.id₂ (B.id₁ x₁)))
          (B.vcomp (B.hcomp (B.assocInv u₂ u₁ e₁) (B.id₂ (B.id₁ x₁)))
            (B.vcomp (B.assocInv u₂ (B.comp₁ u₁ e₁) (B.id₁ x₁))
              (B.hcomp (B.id₂ u₂) (B.assocInv u₁ e₁ (B.id₁ x₁)))))) := by
    have hSp : B.hcomp (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ y₁))) (B.assocInv u₂ u₁ (B.id₁ y₁)))
        (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))) =
        B.vcomp (B.hcomp (B.hcomp φ (B.id₂ (B.id₁ y₁))) (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))))
          (B.hcomp (B.assocInv u₂ u₁ (B.id₁ y₁)) (B.id₂ (B.comp₁ e₁ (B.id₁ x₁)))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp, B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom u (B.id₁ y₁) _),
        ← B.assoc_natural φ (B.id₂ (B.id₁ y₁)) (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))),
        B.hcomp_id (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)), B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (B.id₂ u) (B.leftUnitorHom _))]
    have hSwap : B.vcomp (B.hcomp (B.id₂ u) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x₁))))
        (B.hcomp φ (B.id₂ (B.comp₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁))))) =
        B.vcomp (B.hcomp φ (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))))
          (B.hcomp (B.id₂ (B.comp₁ u₂ u₁)) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x₁)))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    rw [hSwap, B.vcomp_assoc]
    -- Push `assocHom u e₁ (id₁ x₁)` past `hcomp (hcomp φ (id₂ e₁)) (id₂ (id₁ x₁))`:
    rw [← B.vcomp_assoc (B.assocHom u e₁ (B.id₁ x₁)),
        ← B.assoc_natural φ (B.id₂ e₁) (B.id₂ (B.id₁ x₁)), B.hcomp_id e₁ (B.id₁ x₁), B.vcomp_assoc]
    congr 1
    -- Now pure coherence for `(u₂, u₁, e₁, id₁ x₁)` with `id₁ y₁`!
    -- Invert pentagon on `(u₂, u₁, id₁ y₁, comp₁ e₁ (id₁ x₁))`:
    have hP1 : B.vcomp (B.assocHom (B.comp₁ u₂ u₁) (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))
        (B.vcomp (B.hcomp (B.assocInv u₂ u₁ (B.id₁ y₁)) (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))))
          (B.assocInv u₂ (B.comp₁ u₁ (B.id₁ y₁)) (B.comp₁ e₁ (B.id₁ x₁)))) =
        B.vcomp (B.assocInv u₂ u₁ (B.comp₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁))))
          (B.hcomp (B.id₂ u₂) (B.assocHom u₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))) := by
      have hp := B.pentagon u₂ u₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁))
      have h1 := congrArg (fun t => B.vcomp (B.assocInv u₂ u₁ (B.comp₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁))))
        (B.vcomp t (B.vcomp (B.hcomp (B.assocInv u₂ u₁ (B.id₁ y₁)) (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))))
          (B.assocInv u₂ (B.comp₁ u₁ (B.id₁ y₁)) (B.comp₁ e₁ (B.id₁ x₁)))))) hp
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.assocInv u₂ u₁ (B.comp₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))) (B.assocHom u₂ u₁ (B.comp₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))), B.assoc_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (B.hcomp (B.assocHom u₂ u₁ (B.id₁ y₁)) _),
          B.interchange, B.assoc_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
          B.assoc_hom_inv, B.vcomp_id] at h1
      exact h1.symm
    rw [← B.vcomp_assoc (B.assocHom (B.comp₁ u₂ u₁) (B.id₁ y₁) _),
        ← B.vcomp_assoc (B.vcomp (B.assocHom (B.comp₁ u₂ u₁) (B.id₁ y₁) _) _),
        B.vcomp_assoc (B.assocHom (B.comp₁ u₂ u₁) (B.id₁ y₁) _), hP1, B.vcomp_assoc]
    rw [B.interchange, B.id_vcomp, ← B.vcomp_assoc (B.assocHom u₁ (B.id₁ y₁) _),
        B.assoc_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ u₂ u₁)) (B.leftUnitorHom _)),
        ← B.hcomp_id u₂ u₁,
        B.assocInv_natural (B.id₂ u₂) (B.id₂ u₁) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x₁))),
        B.vcomp_assoc, B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.hcomp_id, B.vcomp_id]
    -- Now LHS is `B.assocInv u₂ u₁ (B.comp₁ e₁ (B.id₁ x₁))`!
    -- And RHS is pentagon on `(u₂, u₁, e₁, id₁ x₁)`!
    have hp2 := B.pentagon u₂ u₁ e₁ (B.id₁ x₁)
    have h2 := congrArg (fun t => B.vcomp (B.assocInv u₂ u₁ (B.comp₁ e₁ (B.id₁ x₁)))
      (B.vcomp t (B.vcomp (B.hcomp (B.assocInv u₂ u₁ e₁) (B.id₂ (B.id₁ x₁)))
        (B.vcomp (B.assocInv u₂ (B.comp₁ u₁ e₁) (B.id₁ x₁))
          (B.hcomp (B.id₂ u₂) (B.assocInv u₁ e₁ (B.id₁ x₁))))))) hp2
    simp only [B.vcomp_assoc] at h2
    rw [← B.vcomp_assoc (B.hcomp (B.assocHom u₂ u₁ e₁) _), B.interchange, B.assoc_hom_inv,
        B.id_vcomp, B.hcomp_id, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom u₂ (B.comp₁ u₁ e₁) (B.id₁ x₁)), B.assoc_hom_inv, B.id_vcomp,
        B.interchange, B.id_vcomp, B.assoc_hom_inv, B.hcomp_id, B.vcomp_id,
        ← B.vcomp_assoc (B.assocInv u₂ u₁ (B.comp₁ e₁ (B.id₁ x₁))) (B.assocHom u₂ u₁ (B.comp₁ e₁ (B.id₁ x₁))),
        B.assoc_inv_hom, B.id_vcomp] at h2
    exact h2
  -- Notice `hPhi` already matches the start of LHS!
  -- Now let's simplify the middle `(id₂ u₂ ⊗ lift2 m₁) ∘ (lift2 m₂ ⊗ id₂ v₁)` and RHS `ψ` cleanly!
  -- Wait: let's prove this in 2 clean lemmas: `hMid` (middle) and `hPsi` (RHS)!
  have hPsi : B.vcomp (B.assocInv e₃ v (B.id₁ x₁))
      (B.vcomp (B.hcomp (B.id₂ e₃) (B.leftUnitorHom (B.comp₁ v (B.id₁ x₁))))
        (B.vcomp (B.assocHom e₃ (B.id₁ y₃) (B.comp₁ v (B.id₁ x₁)))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ e₃ (B.id₁ y₃)))
              (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x₁))) (B.assocInv v₂ v₁ (B.id₁ x₁))))
            (B.vcomp (B.assocInv e₃ (B.id₁ y₃) (B.comp₁ v₂ (B.comp₁ v₁ (B.id₁ x₁))))
              (B.hcomp (B.id₂ e₃) (B.leftUnitorInv (B.comp₁ v₂ (B.comp₁ v₁ (B.id₁ x₁))))))))) =
      B.vcomp (B.hcomp (B.hcomp (B.id₂ e₃) ψ) (B.id₂ (B.id₁ x₁)))
        (B.vcomp (B.assocInv e₃ (B.comp₁ v₂ v₁) (B.id₁ x₁))
          (B.hcomp (B.id₂ e₃) (B.assocInv v₂ v₁ (B.id₁ x₁)))) := by
    have hSp : B.hcomp (B.id₂ (B.comp₁ e₃ (B.id₁ y₃)))
        (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x₁))) (B.assocInv v₂ v₁ (B.id₁ x₁))) =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ e₃ (B.id₁ y₃))) (B.hcomp ψ (B.id₂ (B.id₁ x₁))))
          (B.hcomp (B.id₂ (B.comp₁ e₃ (B.id₁ y₃))) (B.assocInv v₂ v₁ (B.id₁ x₁))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp, B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom e₃ (B.id₁ y₃) _),
        ← B.hcomp_id e₃ (B.id₁ y₃),
        ← B.assoc_natural (B.id₂ e₃) (B.id₂ (B.id₁ y₃)) (B.hcomp ψ (B.id₂ (B.id₁ x₁))),
        B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ e₃) (B.leftUnitorHom _)),
        B.interchange, B.id_vcomp, ← B.leftUnitor_natural (B.hcomp ψ (B.id₂ (B.id₁ x₁)))]
    have hSp2 : B.hcomp (B.id₂ e₃) (B.vcomp (B.hcomp ψ (B.id₂ (B.id₁ x₁))) (B.leftUnitorHom (B.comp₁ (B.comp₁ v₂ v₁) (B.id₁ x₁)))) =
        B.vcomp (B.hcomp (B.id₂ e₃) (B.hcomp ψ (B.id₂ (B.id₁ x₁))))
          (B.hcomp (B.id₂ e₃) (B.leftUnitorHom (B.comp₁ (B.comp₁ v₂ v₁) (B.id₁ x₁)))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp2, B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv e₃ v (B.id₁ x₁)),
        ← B.assocInv_natural (B.id₂ e₃) ψ (B.id₂ (B.id₁ x₁)), B.vcomp_assoc]
    congr 1
    rw [← B.vcomp_assoc (B.assocHom e₃ (B.id₁ y₃) _),
        ← B.assoc_natural (B.id₂ e₃) (B.id₂ (B.id₁ y₃)) (B.assocInv v₂ v₁ (B.id₁ x₁)),
        B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ e₃) (B.leftUnitorHom _)),
        B.interchange, B.id_vcomp, ← B.leftUnitor_natural (B.assocInv v₂ v₁ (B.id₁ x₁)),
        ← B.vcomp_assoc (B.assocHom e₃ (B.id₁ y₃) _), B.assoc_hom_inv, B.id_vcomp,
        B.interchange, B.id_vcomp, B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id]
  have hMid1 : B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorHom (B.comp₁ u₁ (B.comp₁ e₁ (B.id₁ x₁)))))
      (B.vcomp (B.assocHom u₂ (B.id₁ y₂) (B.comp₁ u₁ (B.comp₁ e₁ (B.id₁ x₁))))
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ u₂ (B.id₁ y₂)))
            (B.vcomp (B.assocHom u₁ e₁ (B.id₁ x₁))
              (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x₁))) (B.assocInv e₂ v₁ (B.id₁ x₁)))))
          (B.vcomp (B.assocInv u₂ (B.id₁ y₂) (B.comp₁ e₂ (B.comp₁ v₁ (B.id₁ x₁))))
            (B.hcomp (B.id₂ u₂) (B.leftUnitorInv (B.comp₁ e₂ (B.comp₁ v₁ (B.id₁ x₁)))))))) =
      B.hcomp (B.id₂ u₂)
        (B.vcomp (B.assocHom u₁ e₁ (B.id₁ x₁))
          (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x₁))) (B.assocInv e₂ v₁ (B.id₁ x₁)))) := by
    rw [← B.hcomp_id u₂ (B.id₁ y₂),
        ← B.vcomp_assoc (B.assocHom u₂ (B.id₁ y₂) _),
        ← B.assoc_natural (B.id₂ u₂) (B.id₂ (B.id₁ y₂))
          (B.vcomp (B.assocHom u₁ e₁ (B.id₁ x₁))
            (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x₁))) (B.assocInv e₂ v₁ (B.id₁ x₁)))),
        B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom u₂ (B.id₁ y₂) _), B.assoc_hom_inv, B.id_vcomp,
        B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.leftUnitorHom _),
        ← B.leftUnitor_natural
          (B.vcomp (B.assocHom u₁ e₁ (B.id₁ x₁))
            (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x₁))) (B.assocInv e₂ v₁ (B.id₁ x₁)))),
        B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id]
  have hMid2 : B.vcomp (B.assocInv u₂ (B.comp₁ e₂ v₁) (B.id₁ x₁))
      (B.vcomp (B.hcomp (B.id₂ u₂) (B.assocInv e₂ v₁ (B.id₁ x₁)))
        (B.vcomp (B.hcomp (B.id₂ u₂) (B.vcomp (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁))))
            (B.assocHom e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))))
          (B.vcomp (B.assocHom u₂ (B.comp₁ e₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))
            (B.vcomp (B.hcomp
                (B.vcomp (B.assocHom u₂ e₂ (B.id₁ x₂))
                  (B.vcomp (B.hcomp m₂ (B.id₂ (B.id₁ x₂))) (B.assocInv e₃ v₂ (B.id₁ x₂))))
                (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
              (B.vcomp (B.assocInv e₃ (B.comp₁ v₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))
                (B.hcomp (B.id₂ e₃)
                  (B.vcomp (B.assocInv v₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))
                    (B.hcomp (B.id₂ v₂) (B.leftUnitorInv (B.comp₁ v₁ (B.id₁ x₁))))))))))) =
      B.vcomp (B.hcomp (B.assocHom u₂ e₂ v₁) (B.id₂ (B.id₁ x₁)))
        (B.vcomp (B.hcomp (B.hcomp m₂ (B.id₂ v₁)) (B.id₂ (B.id₁ x₁)))
          (B.vcomp (B.hcomp (B.assocInv e₃ v₂ v₁) (B.id₂ (B.id₁ x₁)))
            (B.vcomp (B.assocInv e₃ (B.comp₁ v₂ v₁) (B.id₁ x₁))
              (B.hcomp (B.id₂ e₃) (B.assocInv v₂ v₁ (B.id₁ x₁)))))) := by
    have hSp : B.hcomp
        (B.vcomp (B.assocHom u₂ e₂ (B.id₁ x₂))
          (B.vcomp (B.hcomp m₂ (B.id₂ (B.id₁ x₂))) (B.assocInv e₃ v₂ (B.id₁ x₂))))
        (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))) =
        B.vcomp (B.hcomp (B.assocHom u₂ e₂ (B.id₁ x₂)) (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
          (B.vcomp (B.hcomp (B.hcomp m₂ (B.id₂ (B.id₁ x₂))) (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
            (B.hcomp (B.assocInv e₃ v₂ (B.id₁ x₂)) (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
    have hP1 : B.vcomp (B.assocHom u₂ (B.comp₁ e₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))
        (B.hcomp (B.assocHom u₂ e₂ (B.id₁ x₂)) (B.id₂ (B.comp₁ v₁ (B.id₁ x₁)))) =
        B.vcomp (B.hcomp (B.id₂ u₂) (B.assocInv e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁))))
          (B.vcomp (B.assocHom u₂ e₂ (B.comp₁ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁))))
            (B.assocHom (B.comp₁ u₂ e₂) (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))) := by
      have hp := B.pentagon u₂ e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁))
      have h1 := congrArg (fun t => B.vcomp (B.hcomp (B.id₂ u₂) (B.assocInv e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))) t) hp.symm
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.assocInv e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))) (B.hcomp (B.id₂ u₂) (B.assocHom e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))),
          B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp] at h1
      exact h1.symm
    have hP2 : B.vcomp (B.assocHom (B.comp₁ e₃ v₂) (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))
        (B.vcomp (B.hcomp (B.assocInv e₃ v₂ (B.id₁ x₂)) (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
          (B.assocInv e₃ (B.comp₁ v₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))) =
        B.vcomp (B.assocInv e₃ v₂ (B.comp₁ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁))))
          (B.hcomp (B.id₂ e₃) (B.assocHom v₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))) := by
      have hp := B.pentagon e₃ v₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁))
      have h1 := congrArg (fun t => B.vcomp (B.assocInv e₃ v₂ (B.comp₁ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁))))
        (B.vcomp t (B.vcomp (B.hcomp (B.assocInv e₃ v₂ (B.id₁ x₂)) (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
          (B.assocInv e₃ (B.comp₁ v₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))))) hp
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.assocInv e₃ v₂ (B.comp₁ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))) (B.assocHom e₃ v₂ (B.comp₁ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))), B.assoc_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (B.hcomp (B.assocHom e₃ v₂ (B.id₁ x₂)) _),
          B.interchange, B.assoc_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
          B.assoc_hom_inv, B.vcomp_id] at h1
      exact h1.symm
    rw [hSp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom u₂ (B.comp₁ e₂ (B.id₁ x₂)) _), hP1]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.vcomp _ _)),
        B.interchange, B.id_vcomp, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id,
        ← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.assocInv e₂ v₁ (B.id₁ x₁)))]
    -- Cancel `hcomp (id₂ u₂) (hcomp (id₂ e₂) (leftUnitorHom _))` with `assocHom u₂ e₂ _`:
    have hL1 : B.vcomp (B.hcomp (B.id₂ u₂) (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁)))))
        (B.assocHom u₂ e₂ (B.comp₁ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))) =
        B.vcomp (B.assocHom u₂ e₂ (B.comp₁ v₁ (B.id₁ x₁)))
          (B.hcomp (B.id₂ (B.comp₁ u₂ e₂)) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁)))) := by
      rw [← B.hcomp_id u₂ e₂]
      exact B.assoc_natural (B.id₂ u₂) (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁)))
    rw [B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.assocInv e₂ v₁ (B.id₁ x₁))),
        ← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.hcomp (B.id₂ e₂) (B.leftUnitorHom _))),
        hL1]
    simp only [B.vcomp_assoc]
    -- Push `hcomp (hcomp m₂ (id₂ (id₁ x₂))) (id₂ (comp₁ v₁ (id₁ x₁)))` through `assocHom (comp₁ u₂ e₂) (id₁ x₂) _`:
    rw [← B.vcomp_assoc (B.assocHom (B.comp₁ u₂ e₂) (B.id₁ x₂) _),
        ← B.assoc_natural m₂ (B.id₂ (B.id₁ x₂)) (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))),
        B.hcomp_id (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)), B.vcomp_assoc,
        ← B.vcomp_assoc (B.assocHom (B.comp₁ e₃ v₂) (B.id₁ x₂) _),
        ← B.vcomp_assoc (B.vcomp (B.assocHom (B.comp₁ e₃ v₂) (B.id₁ x₂) _) _),
        B.vcomp_assoc (B.assocHom (B.comp₁ e₃ v₂) (B.id₁ x₂) _), hP2]
    simp only [B.vcomp_assoc]
    rw [B.interchange, B.id_vcomp, ← B.vcomp_assoc (B.assocHom v₂ (B.id₁ x₂) _),
        B.assoc_hom_inv, B.id_vcomp]
    have hSwap : B.vcomp (B.hcomp (B.id₂ (B.comp₁ u₂ e₂)) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁))))
        (B.hcomp m₂ (B.id₂ (B.comp₁ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁))))) =
        B.vcomp (B.hcomp m₂ (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
          (B.hcomp (B.id₂ (B.comp₁ e₃ v₂)) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁)))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ u₂ e₂)) (B.leftUnitorHom _)), hSwap]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ e₃ v₂)) (B.leftUnitorHom _)),
        ← B.hcomp_id e₃ v₂,
        B.assocInv_natural (B.id₂ e₃) (B.id₂ v₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁))),
        B.vcomp_assoc, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        B.leftUnitor_hom_inv, B.hcomp_id, B.hcomp_id, B.vcomp_id]
    -- Now LHS is:
    -- `assocInv u₂ (comp₁ e₂ v₁) (id₁ x₁) ∘ hcomp (id₂ u₂) (assocInv e₂ v₁ (id₁ x₁)) ∘ assocHom u₂ e₂ (comp₁ v₁ (id₁ x₁)) ∘ hcomp m₂ (id₂ (comp₁ v₁ (id₁ x₁))) ∘ assocInv e₃ v₂ (comp₁ v₁ (id₁ x₁))`!
    -- Apply pentagon on `(u₂, e₂, v₁, id₁ x₁)` on the left and pentagon on `(e₃, v₂, v₁, id₁ x₁)` on the right!
    have hPL : B.vcomp (B.assocInv u₂ (B.comp₁ e₂ v₁) (B.id₁ x₁))
        (B.vcomp (B.hcomp (B.id₂ u₂) (B.assocInv e₂ v₁ (B.id₁ x₁)))
          (B.assocHom u₂ e₂ (B.comp₁ v₁ (B.id₁ x₁)))) =
        B.vcomp (B.hcomp (B.assocHom u₂ e₂ v₁) (B.id₂ (B.id₁ x₁)))
          (B.assocInv (B.comp₁ u₂ e₂) v₁ (B.id₁ x₁)) := by
      have hp := B.pentagon u₂ e₂ v₁ (B.id₁ x₁)
      have h1 := congrArg (fun t => B.vcomp (B.assocInv u₂ (B.comp₁ e₂ v₁) (B.id₁ x₁))
        (B.vcomp (B.hcomp (B.id₂ u₂) (B.assocInv e₂ v₁ (B.id₁ x₁)))
          (B.vcomp t (B.assocInv (B.comp₁ u₂ e₂) v₁ (B.id₁ x₁))))) hp
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.assocInv e₂ v₁ _)),
          B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp,
          ← B.vcomp_assoc (B.assocInv u₂ (B.comp₁ e₂ v₁) _), B.assoc_inv_hom, B.id_vcomp,
          B.assoc_hom_inv, B.vcomp_id] at h1
      exact h1.symm
    have hPR : B.vcomp (B.assocInv (B.comp₁ e₃ v₂) v₁ (B.id₁ x₁))
        (B.assocInv e₃ v₂ (B.comp₁ v₁ (B.id₁ x₁))) =
        B.vcomp (B.hcomp (B.assocInv e₃ v₂ v₁) (B.id₂ (B.id₁ x₁)))
          (B.vcomp (B.assocInv e₃ (B.comp₁ v₂ v₁) (B.id₁ x₁))
            (B.hcomp (B.id₂ e₃) (B.assocInv v₂ v₁ (B.id₁ x₁)))) := by
      have hp := B.pentagon e₃ v₂ v₁ (B.id₁ x₁)
      have h1 := congrArg (fun t => B.vcomp (B.hcomp (B.assocInv e₃ v₂ v₁) (B.id₂ (B.id₁ x₁)))
        (B.vcomp (B.assocInv e₃ (B.comp₁ v₂ v₁) (B.id₁ x₁))
          (B.vcomp (B.hcomp (B.id₂ e₃) (B.assocInv v₂ v₁ (B.id₁ x₁)))
            (B.vcomp t (B.vcomp (B.assocInv (B.comp₁ e₃ v₂) v₁ (B.id₁ x₁))
              (B.assocInv e₃ v₂ (B.comp₁ v₁ (B.id₁ x₁)))))))) hp
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ e₃) (B.assocInv v₂ v₁ _)),
          B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp,
          ← B.vcomp_assoc (B.assocInv e₃ (B.comp₁ v₂ v₁) _), B.assoc_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (B.hcomp (B.assocInv e₃ v₂ v₁) _), B.interchange, B.assoc_inv_hom,
          B.id_vcomp, B.hcomp_id, B.id_vcomp,
          ← B.vcomp_assoc (B.assocHom (B.comp₁ e₃ v₂) v₁ _), B.assoc_hom_inv, B.id_vcomp,
          B.assoc_hom_inv, B.vcomp_id] at h1
      exact h1
    rw [← B.vcomp_assoc (B.assocInv u₂ (B.comp₁ e₂ v₁) _),
        ← B.vcomp_assoc (B.vcomp (B.assocInv u₂ (B.comp₁ e₂ v₁) _) _),
        B.vcomp_assoc (B.assocInv u₂ (B.comp₁ e₂ v₁) _), hPL]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv (B.comp₁ u₂ e₂) v₁ _),
        ← B.hcomp_id v₁ (B.id₁ x₁),
        ← B.assocInv_natural m₂ (B.id₂ v₁) (B.id₂ (B.id₁ x₁)),
        B.vcomp_assoc, hPR]
  -- Assemble LHS = RHS from hPhi, hMid1, hMid2, hPsi, and h!
  have h1 := congrArg (fun t => B.vcomp (B.hcomp (B.id₂ u) (B.leftUnitorHom (B.comp₁ e₁ (B.id₁ x₁))))
    (B.vcomp (B.assocHom u (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))
      (B.vcomp (B.hcomp (B.vcomp (B.hcomp φ (B.id₂ (B.id₁ y₁))) (B.assocInv u₂ u₁ (B.id₁ y₁)))
          (B.id₂ (B.comp₁ e₁ (B.id₁ x₁))))
        (B.vcomp (B.assocInv u₂ (B.comp₁ u₁ (B.id₁ y₁)) (B.comp₁ e₁ (B.id₁ x₁)))
          (B.vcomp (B.hcomp (B.id₂ u₂)
              (B.vcomp (B.assocInv u₁ (B.id₁ y₁) (B.comp₁ e₁ (B.id₁ x₁)))
                (B.hcomp (B.id₂ u₁) (B.leftUnitorInv (B.comp₁ e₁ (B.id₁ x₁))))))
            (B.vcomp t
              (B.vcomp (B.hcomp (B.id₂ u₂) (B.vcomp (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁))))
                  (B.assocHom e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))))
                (B.vcomp (B.assocHom u₂ (B.comp₁ e₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))
                  (B.vcomp (B.hcomp
                      (B.vcomp (B.assocHom u₂ e₂ (B.id₁ x₂))
                        (B.vcomp (B.hcomp m₂ (B.id₂ (B.id₁ x₂))) (B.assocInv e₃ v₂ (B.id₁ x₂))))
                      (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
                    (B.vcomp (B.assocInv e₃ (B.comp₁ v₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))
                      (B.hcomp (B.id₂ e₃)
                        (B.vcomp (B.assocInv v₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))
                          (B.hcomp (B.id₂ v₂) (B.leftUnitorInv (B.comp₁ v₁ (B.id₁ x₁)))))))))))))))) hMid1
  simp only [B.vcomp_assoc] at h1
  rw [h1, hPsi]
  -- Now replace the prefix with hPhi:
  have hPhi' := congrArg (fun t => B.vcomp t
    (B.vcomp (B.hcomp (B.id₂ u₂) (B.vcomp (B.assocHom u₁ e₁ (B.id₁ x₁))
        (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x₁))) (B.assocInv e₂ v₁ (B.id₁ x₁)))))
      (B.vcomp (B.hcomp (B.id₂ u₂) (B.vcomp (B.hcomp (B.id₂ e₂) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x₁))))
          (B.assocHom e₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))))
        (B.vcomp (B.assocHom u₂ (B.comp₁ e₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))
          (B.vcomp (B.hcomp
              (B.vcomp (B.assocHom u₂ e₂ (B.id₁ x₂))
                (B.vcomp (B.hcomp m₂ (B.id₂ (B.id₁ x₂))) (B.assocInv e₃ v₂ (B.id₁ x₂))))
              (B.id₂ (B.comp₁ v₁ (B.id₁ x₁))))
            (B.vcomp (B.assocInv e₃ (B.comp₁ v₂ (B.id₁ x₂)) (B.comp₁ v₁ (B.id₁ x₁)))
              (B.hcomp (B.id₂ e₃)
                (B.vcomp (B.assocInv v₂ (B.id₁ x₂) (B.comp₁ v₁ (B.id₁ x₁)))
                  (B.hcomp (B.id₂ v₂) (B.leftUnitorInv (B.comp₁ v₁ (B.id₁ x₁)))))))))))) hPhi
  simp only [B.vcomp_assoc] at hPhi'
  rw [hPhi']
  -- Cancel `hcomp (id₂ u₂) (assocInv u₁ e₁ (id₁ x₁))` with `hcomp (id₂ u₂) (assocHom u₁ e₁ (id₁ x₁))`:
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.assocInv u₁ e₁ (B.id₁ x₁))),
      B.interchange, B.id_vcomp, ← B.vcomp_assoc (B.assocInv u₁ e₁ (B.id₁ x₁)),
      B.assoc_inv_hom, B.id_vcomp]
  have hSpM1 : B.hcomp (B.id₂ u₂) (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ x₁))) (B.assocInv e₂ v₁ (B.id₁ x₁))) =
      B.vcomp (B.hcomp (B.id₂ u₂) (B.hcomp m₁ (B.id₂ (B.id₁ x₁))))
        (B.hcomp (B.id₂ u₂) (B.assocInv e₂ v₁ (B.id₁ x₁))) := by
    rw [B.interchange, B.id_vcomp]
  rw [hSpM1]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv u₂ (B.comp₁ u₁ e₁) (B.id₁ x₁)),
      ← B.assocInv_natural (B.id₂ u₂) m₁ (B.id₂ (B.id₁ x₁)), B.vcomp_assoc, hMid2]
  simp only [← B.vcomp_assoc]
  have hComb : B.vcomp
      (B.vcomp (B.vcomp (B.vcomp (B.vcomp
        (B.hcomp (B.hcomp φ (B.id₂ e₁)) (B.id₂ (B.id₁ x₁)))
        (B.hcomp (B.assocInv u₂ u₁ e₁) (B.id₂ (B.id₁ x₁))))
        (B.hcomp (B.hcomp (B.id₂ u₂) m₁) (B.id₂ (B.id₁ x₁))))
        (B.hcomp (B.assocHom u₂ e₂ v₁) (B.id₂ (B.id₁ x₁))))
        (B.hcomp (B.hcomp m₂ (B.id₂ v₁)) (B.id₂ (B.id₁ x₁))))
      (B.hcomp (B.assocInv e₃ v₂ v₁) (B.id₂ (B.id₁ x₁))) =
      B.vcomp (B.hcomp m (B.id₂ (B.id₁ x₁))) (B.hcomp (B.hcomp (B.id₂ e₃) ψ) (B.id₂ (B.id₁ x₁))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    simp only [B.vcomp_assoc]
    rw [h]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp φ (B.id₂ e₁)) _),
      ← B.vcomp_assoc (B.vcomp (B.hcomp (B.hcomp φ (B.id₂ e₁)) _) _),
      ← B.vcomp_assoc (B.vcomp (B.vcomp (B.hcomp (B.hcomp φ (B.id₂ e₁)) _) _) _),
      ← B.vcomp_assoc (B.vcomp (B.vcomp (B.vcomp (B.hcomp (B.hcomp φ (B.id₂ e₁)) _) _) _) _),
      ← B.vcomp_assoc (B.vcomp (B.vcomp (B.vcomp (B.vcomp (B.hcomp (B.hcomp φ (B.id₂ e₁)) _) _) _) _) _),
      hComb]
  simp only [B.vcomp_assoc]

/-- Helper: for any pseudofunctor `P : A → B` and `w : A.Obj`, `mapIdInv` commutes with `leftUnitorHom` and `mapCompHom`. -/
private theorem pseudofunctor_mapIdInv_leftUnitor {A B : Bicategory} (P : Pseudofunctor A B) (w : A.Obj) :
    B.vcomp (P.mapIdInv w)
      (B.vcomp (P.mapHom2 (A.leftUnitorHom (A.id₁ w))) (P.mapCompHom (A.id₁ w) (A.id₁ w))) =
    B.vcomp (B.leftUnitorHom (B.id₁ (P.mapObj w)))
      (B.hcomp (P.mapIdInv w) (P.mapIdInv w)) := by
  have hL := P.map_leftUnitor (A.id₁ w)
  have h1 := congrArg (fun t => B.vcomp (P.mapIdInv w)
    (B.vcomp t (B.hcomp (P.mapIdInv w) (B.id₂ (P.mapHom (A.id₁ w)))))) hL
  simp only [B.vcomp_assoc] at h1
  rw [B.interchange, P.mapId_hom_inv, B.id_vcomp, B.hcomp_id, B.vcomp_id,
      ← B.vcomp_assoc (P.mapIdInv w) (B.leftUnitorHom (P.mapHom (A.id₁ w))),
      B.leftUnitor_natural (P.mapIdInv w), B.vcomp_assoc,
      B.interchange, B.id_vcomp, B.vcomp_id] at h1
  exact h1

set_option maxHeartbeats 800000 in
/-- Pointwise perturbation equation for `y₂_vcomp_hom T β α`. -/
private theorem y2_vcomp_pert_core (T : GPSTricategory) (z' z a b : T.Obj) (k : T.Hom₁ z' z)
    {f g h : T.Hom₁ a b} (β : T.Hom₂ g h) (α : T.Hom₂ f g) (x : T.Hom₁ z a) :
    let B := T.hom z' b
    let S := strictifyBicat B
    let Rb := gpsCompR T z' z b k
    let appZ' := (Strict2Mod.vcomp (strictifyMod (gpsCompL₂_vcomp_hom T z' a b β α))
      (strictifyPsNat_vcomp_to (gpsCompL₂ T z' a b β) (gpsCompL₂ T z' a b α))).app (T.comp₁ x k)
    let appZ := (Strict2Mod.vcomp (strictifyMod (gpsCompL₂_vcomp_hom T z a b β α))
      (strictifyPsNat_vcomp_to (gpsCompL₂ T z a b β) (gpsCompL₂ T z a b α))).app x
    S.vcomp
        (S.hcomp appZ' (S.id₂ (.cons (T.assoc₂ f x k) .nil)))
        ((((y₂ T β).vcomp (y₂ T α)).nat k).app x) =
      S.vcomp
        (((y₂ T ((T.hom a b).comp₁ β α)).nat k).app x)
        (S.hcomp (S.id₂ (.cons (T.assoc₂ h x k) .nil)) ((strictifyMap Rb).mapHom2 appZ)) := by
  intro B S Rb appZ' appZ
  rw [y2_nat_app T z' z a b ((T.hom a b).comp₁ β α) k x]
  have hMap : (strictifyMap Rb).mapHom2 appZ =
      B.vcomp (B.hcomp
          (B.vcomp (Rb.mapHom2 ((gpsCompL₂_vcomp_hom T z a b β α).app x))
            (Rb.mapCompHom ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)))
          (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ f x) k))))
        (B.assocInv (Rb.mapHom ((gpsCompL₂ T z a b β).app x)) (Rb.mapHom ((gpsCompL₂ T z a b α).app x))
          (B.id₁ (T.comp₁ (T.comp₁ f x) k))) :=
    strictifyMap_mapHom2_pair_single Rb ((gpsCompL₂_vcomp_hom T z a b β α).app x)
  have hVcompNat : ((((y₂ T β).vcomp (y₂ T α)).nat k).app x) =
      S.vcomp
        (α := .cons (T.assoc₂ h x k) (.cons (T.comp₂ (T.comp₂ β (T.id₂ x)) (T.id₂ k)) (.cons (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) .nil)))
        (β := .cons (T.comp₂ β (T.id₂ (T.comp₁ x k))) (.cons (T.assoc₂ g x k) (.cons (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) .nil)))
        (γ := .cons (T.comp₂ β (T.id₂ (T.comp₁ x k))) (.cons (T.comp₂ α (T.id₂ (T.comp₁ x k))) (.cons (T.assoc₂ f x k) .nil)))
        (S.hcomp (S.id₂ (.cons (T.comp₂ β (T.id₂ (T.comp₁ x k))) .nil))
          (lift2 B ((y2NatMod T z' z a b α k).app x)))
        (S.hcomp (lift2 B ((y2NatMod T z' z a b β k).app x))
          (S.id₂ (.cons (T.comp₂ (T.comp₂ α (T.id₂ x)) (T.id₂ k)) .nil))) := by
    have hα : ((y₂ T α).nat k).app x = lift2 B ((y2NatMod T z' z a b α k).app x) := y2_nat_app T z' z a b α k x
    have hβ : ((y₂ T β).nat k).app x = lift2 B ((y2NatMod T z' z a b β k).app x) := y2_nat_app T z' z a b β k x
    dsimp only [Diag2Cell.vcomp, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2CatCore.whiskerL, Strict2CatCore.whiskerR]
    erw [PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, PsNat2Cat_eqToHom₂_app, hα, hβ]
    have hEqRefl : ∀ {o₁ o₂ : S.Obj} {u : S.Hom o₁ o₂} (p : u = u), S.eqToHom₂ p = S.id₂ u := fun _ => rfl
    erw [hEqRefl, hEqRefl, hEqRefl, S.id_vcomp, S.id_vcomp, S.vcomp_id]
    rfl
  erw [hVcompNat, hMap]
  refine lift2_pert_vcomp B
    ((gpsCompL₂_vcomp_hom T z' a b β α).app (T.comp₁ x k))
    (B.vcomp (Rb.mapHom2 ((gpsCompL₂_vcomp_hom T z a b β α).app x))
      (Rb.mapCompHom ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)))
    ((y2NatMod T z' z a b β k).app x)
    ((y2NatMod T z' z a b α k).app x)
    ((y2NatMod T z' z a b ((T.hom a b).comp₁ β α) k).app x) ?_
  let G := (T.comp z' a b).comp (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
    (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))
  let F := (T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))
  let e₃ := T.assoc₂ h x k
  let e₂ := T.assoc₂ g x k
  let e₁ := T.assoc₂ f x k
  let g2 : ((T.hom a b).prod (T.hom z a) |>.prod (T.hom z' z)).Hom ((g, x), k) ((h, x), k) := ((β, T.id₂ x), T.id₂ k)
  let g1 : ((T.hom a b).prod (T.hom z a) |>.prod (T.hom z' z)).Hom ((f, x), k) ((g, x), k) := ((α, T.id₂ x), T.id₂ k)
  let g12 : ((T.hom a b).prod (T.hom z a) |>.prod (T.hom z' z)).Hom ((f, x), k) ((h, x), k) := (((T.hom a b).comp₁ β α, T.id₂ x), T.id₂ k)
  let lu : ((T.hom a b).prod (T.hom z a) |>.prod (T.hom z' z)).Hom2
      ((((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)).comp₁ g2 g1) g12 :=
    (((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x)), (T.hom z' z).leftUnitorHom (T.id₂ k))
  have hNatComp := (T.assoc z' z a b).toFun.nat_comp (a := ((f, x), k)) (b := ((g, x), k)) (c := ((h, x), k)) g2 g1
  have hNatLu := (T.assoc z' z a b).toFun.nat_naturality
    (a := ((f, x), k)) (b := ((h, x), k))
    (f₁ := (((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)).comp₁ g2 g1) (f₂ := g12) lu
  have hF_eq : B.vcomp (F.mapHom2 lu) (F.mapCompHom g2 g1) =
      B.vcomp (Rb.mapHom2 ((gpsCompL₂_vcomp_hom T z a b β α).app x))
        (Rb.mapCompHom ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)) := by
    let uL₁ : ((T.hom z b).prod (T.hom z' z)).Hom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ h x, k))
        ((T.comp z a b).mapHom (a := (f, x)) (b := (h, x)) ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)),
          (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k))
        ((T.comp z a b).mapHom (a := (f, x)) (b := (h, x)) ((T.hom a b).comp₁ β α, T.id₂ x), T.id₂ k) :=
      ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
          ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x)),
        (T.hom z' z).leftUnitorHom (T.id₂ k))
    let uL₂ : ((T.hom z b).prod (T.hom z' z)).Hom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ h x, k))
        ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (h, x)) (β, T.id₂ x))
            ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
          (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k))
        ((T.comp z a b).mapHom (a := (f, x)) (b := (h, x)) ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)),
          (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k)) :=
      ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x),
        (T.hom z' z).id₂ ((T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k)))
    let uR₁ : ((T.hom z b).prod (T.hom z' z)).Hom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ h x, k))
        ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (h, x)) (β, T.id₂ x))
            ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)), T.id₂ k)
        ((T.comp z a b).mapHom (a := (f, x)) (b := (h, x)) ((T.hom a b).comp₁ β α, T.id₂ x), T.id₂ k) :=
      ((gpsCompL₂_vcomp_hom T z a b β α).app x, (T.hom z' z).id₂ (T.id₂ k))
    let uR₂ : ((T.hom z b).prod (T.hom z' z)).Hom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ h x, k))
        ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (h, x)) (β, T.id₂ x))
            ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
          (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k))
        ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (h, x)) (β, T.id₂ x))
            ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)), T.id₂ k) :=
      ((T.hom z b).id₂ _, (T.hom z' z).leftUnitorHom (T.id₂ k))
    let mc := (T.comp z' z b).mapCompHom (a := (T.comp₁ f x, k)) (b := (T.comp₁ g x, k)) (c := (T.comp₁ h x, k))
      ((T.comp z a b).mapHom (a := (g, x)) (b := (h, x)) (β, T.id₂ x), T.id₂ k)
      ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x), T.id₂ k)
    have hL : B.vcomp (F.mapHom2 lu) (F.mapCompHom g2 g1) =
        B.vcomp ((T.comp z' z b).mapHom2 (((T.hom z b).prod (T.hom z' z)).vcomp uL₁ uL₂)) mc :=
      ((T.hom z' b).vcomp_assoc ((T.comp z' z b).mapHom2 uL₁) ((T.comp z' z b).mapHom2 uL₂) mc).symm.trans
        (congrArg (fun m => B.vcomp m mc) ((T.comp z' z b).map_vcomp uL₁ uL₂).symm)
    have hR : B.vcomp (Rb.mapHom2 ((gpsCompL₂_vcomp_hom T z a b β α).app x))
          (Rb.mapCompHom ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)) =
        B.vcomp ((T.comp z' z b).mapHom2 (((T.hom z b).prod (T.hom z' z)).vcomp uR₁ uR₂)) mc :=
      ((T.hom z' b).vcomp_assoc ((T.comp z' z b).mapHom2 uR₁) ((T.comp z' z b).mapHom2 uR₂) mc).symm.trans
        (congrArg (fun m => B.vcomp m mc) ((T.comp z' z b).map_vcomp uR₁ uR₂).symm)
    refine hL.trans ((congrArg (fun u => B.vcomp ((T.comp z' z b).mapHom2 u) mc) ?_).trans hR.symm)
    refine Prod.ext ?_ ?_
    · exact ((T.hom z b).vcomp_id _).symm
    · exact ((T.hom z' z).vcomp_id _).trans ((T.hom z' z).id_vcomp _).symm
  have hG_eq : B.vcomp (y2nc_mIdInv T z' z a b ((T.hom a b).comp₁ β α) x k) (B.vcomp (G.mapHom2 lu) (G.mapCompHom g2 g1)) =
      B.vcomp ((gpsCompL₂_vcomp_hom T z' a b β α).app (T.comp₁ x k))
        (B.hcomp (y2nc_mIdInv T z' z a b β x k) (y2nc_mIdInv T z' z a b α x k)) := by
    dsimp only [B, y2nc_mIdInv, G, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
      Pseudofunctor.prodAssoc, Pseudofunctor.fixLeft, gpsCompL₂_vcomp_hom, Modification.vcomp, psNatWhiskerL_mod,
      psNatWhiskerL_vcomp_hom, fixLeft₂_vcomp_hom, fixLeft₂, lu, g2, g1, g12]
    rw [← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp, ← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp]
    have hNatC := (T.comp z' a b).mapComp_natural
      (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k)) (c := (h, T.comp₁ x k))
      (g₁ := (β, T.comp₂ (T.id₂ x) (T.id₂ k))) (g₂ := (β, T.id₂ (T.comp₁ x k)))
      (f₁ := (α, T.comp₂ (T.id₂ x) (T.id₂ k))) (f₂ := (α, T.id₂ (T.comp₁ x k)))
      ((T.hom a b).id₂ β, (T.comp z' z a).mapIdInv (x, k))
      ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k))
    erw [(T.hom z' b).vcomp_assoc, ← hNatC, ← (T.hom z' b).vcomp_assoc, ← (T.comp z' a b).map_vcomp]
    refine congrArg (fun u => (T.hom z' b).vcomp ((T.comp z' a b).mapHom2 u) _) ?_
    refine Prod.ext ?_ ?_
    · dsimp only [Bicategory.prod]
      simp only [(T.hom a b).id_vcomp, (T.hom a b).hcomp_id]
      exact ((T.hom a b).id_vcomp _).symm
    · dsimp only [Bicategory.prod]
      have hMapId := (T.comp z' z a).map_id₂ (a := (x, k)) (b := (x, k))
        ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x), (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k))
      dsimp only [Bicategory.prod] at hMapId
      rw [hMapId, (T.hom z' a).id_vcomp, (T.hom z' a).vcomp_assoc]
      exact pseudofunctor_mapIdInv_leftUnitor (T.comp z' z a) (x, k)
  have hStep1 : B.vcomp (B.hcomp (B.vcomp (G.mapHom2 lu) (G.mapCompHom g2 g1)) (B.id₂ e₁))
      (B.vcomp (B.assocInv (G.mapHom g2) (G.mapHom g1) e₁)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom g2)) ((T.assoc z' z a b).toFun.natHom g1))
          (B.vcomp (B.assocHom (G.mapHom g2) e₂ (F.mapHom g1))
            (B.vcomp (B.hcomp ((T.assoc z' z a b).toFun.natHom g2) (B.id₂ (F.mapHom g1)))
              (B.assocInv e₃ (F.mapHom g2) (F.mapHom g1)))))) =
      B.vcomp ((T.assoc z' z a b).toFun.natHom g12)
        (B.hcomp (B.id₂ e₃) (B.vcomp (F.mapHom2 lu) (F.mapCompHom g2 g1))) := by
    have hSp1 : B.hcomp (B.vcomp (G.mapHom2 lu) (G.mapCompHom g2 g1)) (B.id₂ e₁) =
        B.vcomp (B.hcomp (G.mapHom2 lu) (B.id₂ e₁)) (B.hcomp (G.mapCompHom g2 g1) (B.id₂ e₁)) := by
      rw [B.interchange, B.id_vcomp]
    have hSp2 : B.hcomp (B.id₂ e₃) (B.vcomp (F.mapHom2 lu) (F.mapCompHom g2 g1)) =
        B.vcomp (B.hcomp (B.id₂ e₃) (F.mapHom2 lu)) (B.hcomp (B.id₂ e₃) (F.mapCompHom g2 g1)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp1, hSp2, B.vcomp_assoc, ← hNatComp, ← B.vcomp_assoc, hNatLu, B.vcomp_assoc]
  have hWhisk : B.vcomp (B.hcomp (y2nc_mIdInv T z' z a b ((T.hom a b).comp₁ β α) x k) (B.id₂ e₁))
      (B.vcomp (B.hcomp (B.vcomp (G.mapHom2 lu) (G.mapCompHom g2 g1)) (B.id₂ e₁))
        (B.vcomp (B.assocInv (G.mapHom g2) (G.mapHom g1) e₁)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom g2)) ((T.assoc z' z a b).toFun.natHom g1))
            (B.vcomp (B.assocHom (G.mapHom g2) e₂ (F.mapHom g1))
              (B.vcomp (B.hcomp ((T.assoc z' z a b).toFun.natHom g2) (B.id₂ (F.mapHom g1)))
                (B.assocInv e₃ (F.mapHom g2) (F.mapHom g1))))))) =
      B.vcomp ((y2NatMod T z' z a b ((T.hom a b).comp₁ β α) k).app x)
        (B.hcomp (B.id₂ e₃) (B.vcomp (F.mapHom2 lu) (F.mapCompHom g2 g1))) := by
    rw [hStep1, ← B.vcomp_assoc]; rfl
  erw [← hF_eq, ← hWhisk]
  let mIdβ := y2nc_mIdInv T z' z a b β x k
  let mIdα := y2nc_mIdInv T z' z a b α x k
  have hPushGen : ∀ {o₁ o₂ o₃ o₄ o₅ o₆ : B.Obj}
      {u₁ u₂ : B.Hom o₅ o₆} {v₁ v₂ : B.Hom o₄ o₅}
      {e₁' : B.Hom o₁ o₄} {e₂' : B.Hom o₂ o₅} {e₃' : B.Hom o₃ o₆}
      {w₁ : B.Hom o₁ o₂} {w₂ : B.Hom o₂ o₃}
      (mu : B.Hom2 u₁ u₂) (mv : B.Hom2 v₁ v₂)
      (n₁ : B.Hom2 (B.comp₁ e₂' w₁) (B.comp₁ v₁ e₁'))
      (n₂ : B.Hom2 (B.comp₁ e₃' w₂) (B.comp₁ u₁ e₂')),
      B.vcomp (B.hcomp (B.hcomp mu mv) (B.id₂ e₁'))
        (B.vcomp (B.assocInv u₁ v₁ e₁')
          (B.vcomp (B.hcomp (B.id₂ u₁) n₁)
            (B.vcomp (B.assocHom u₁ e₂' w₁)
              (B.vcomp (B.hcomp n₂ (B.id₂ w₁)) (B.assocInv e₃' w₂ w₁))))) =
      B.vcomp (B.assocInv u₂ v₂ e₁')
        (B.vcomp (B.hcomp (B.id₂ u₂) (B.vcomp (B.hcomp mv (B.id₂ e₁')) n₁))
          (B.vcomp (B.assocHom u₂ e₂' w₁)
            (B.vcomp (B.hcomp (B.vcomp (B.hcomp mu (B.id₂ e₂')) n₂) (B.id₂ w₁))
              (B.assocInv e₃' w₂ w₁)))) := by
    intro o₁ o₂ o₃ o₄ o₅ o₆ u₁ u₂ v₁ v₂ e₁' e₂' e₃' w₁ w₂ mu mv n₁ n₂
    have h1 : B.hcomp (B.id₂ u₂) (B.vcomp (B.hcomp mv (B.id₂ e₁')) n₁) =
        B.vcomp (B.hcomp (B.id₂ u₂) (B.hcomp mv (B.id₂ e₁'))) (B.hcomp (B.id₂ u₂) n₁) := by
      rw [B.interchange, B.id_vcomp]
    have h2 : B.hcomp (B.vcomp (B.hcomp mu (B.id₂ e₂')) n₂) (B.id₂ w₁) =
        B.vcomp (B.hcomp (B.hcomp mu (B.id₂ e₂')) (B.id₂ w₁)) (B.hcomp n₂ (B.id₂ w₁)) := by
      rw [B.interchange, B.id_vcomp]
    rw [h1, h2, ← B.vcomp_assoc, B.assocInv_natural mu mv (B.id₂ e₁'), B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    have hDecomp : B.hcomp mu (B.hcomp mv (B.id₂ e₁')) =
        B.vcomp (B.hcomp (B.id₂ u₂) (B.hcomp mv (B.id₂ e₁'))) (B.hcomp mu (B.id₂ (B.comp₁ v₁ e₁'))) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id]
    have hSwap1 : B.vcomp (B.hcomp mu (B.id₂ (B.comp₁ v₁ e₁'))) (B.hcomp (B.id₂ u₁) n₁) =
        B.vcomp (B.hcomp (B.id₂ u₂) n₁) (B.hcomp mu (B.id₂ (B.comp₁ e₂' w₁))) := by
      rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
    rw [hDecomp, B.vcomp_assoc, B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    rw [← B.vcomp_assoc (B.hcomp mu _), hSwap1, B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    rw [← B.vcomp_assoc (B.hcomp mu _), ← B.hcomp_id e₂' w₁,
        B.assoc_natural mu (B.id₂ e₂') (B.id₂ w₁), B.vcomp_assoc, B.vcomp_assoc]
  have hPush : B.vcomp (B.hcomp (B.hcomp mIdβ mIdα) (B.id₂ e₁))
      (B.vcomp (B.assocInv (G.mapHom g2) (G.mapHom g1) e₁)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom g2)) ((T.assoc z' z a b).toFun.natHom g1))
          (B.vcomp (B.assocHom (G.mapHom g2) e₂ (F.mapHom g1))
            (B.vcomp (B.hcomp ((T.assoc z' z a b).toFun.natHom g2) (B.id₂ (F.mapHom g1)))
              (B.assocInv e₃ (F.mapHom g2) (F.mapHom g1)))))) =
      B.vcomp (B.assocInv (T.comp₂ β (T.id₂ (T.comp₁ x k))) (T.comp₂ α (T.id₂ (T.comp₁ x k))) e₁)
        (B.vcomp (B.hcomp (B.id₂ (T.comp₂ β (T.id₂ (T.comp₁ x k)))) ((y2NatMod T z' z a b α k).app x))
          (B.vcomp (B.assocHom (T.comp₂ β (T.id₂ (T.comp₁ x k))) e₂ (F.mapHom g1))
            (B.vcomp (B.hcomp ((y2NatMod T z' z a b β k).app x) (B.id₂ (F.mapHom g1)))
              (B.assocInv e₃ (F.mapHom g2) (F.mapHom g1))))) :=
    hPushGen mIdβ mIdα ((T.assoc z' z a b).toFun.natHom g1) ((T.assoc z' z a b).toFun.natHom g2)
  erw [← B.vcomp_assoc (B.hcomp (y2nc_mIdInv T z' z a b ((T.hom a b).comp₁ β α) x k) _),
      B.interchange, B.id_vcomp, hG_eq]
  have hSpG : B.hcomp (B.vcomp ((gpsCompL₂_vcomp_hom T z' a b β α).app (T.comp₁ x k)) (B.hcomp mIdβ mIdα)) (B.id₂ e₁) =
      B.vcomp (B.hcomp ((gpsCompL₂_vcomp_hom T z' a b β α).app (T.comp₁ x k)) (B.id₂ e₁))
        (B.hcomp (B.hcomp mIdβ mIdα) (B.id₂ e₁)) :=
    (congrArg (B.hcomp _) (B.id_vcomp (B.id₂ e₁)).symm).trans
      (B.interchange ((gpsCompL₂_vcomp_hom T z' a b β α).app (T.comp₁ x k)) (B.hcomp mIdβ mIdα) (B.id₂ e₁) (B.id₂ e₁)).symm
  erw [hSpG, B.vcomp_assoc, hPush]; rfl

/-- Representable diagram compositor `y₂_vcomp_hom T β α : Diag3Cell ((y₂ T β).vcomp (y₂ T α)) (y₂ T (T.vcomp₂ β α))`. -/
def y₂_vcomp_hom (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) :
    Diag3Cell ((y₂ T β).vcomp (y₂ T α)) (y₂ T ((T.hom a b).comp₁ β α)) where
  app z := Strict2Mod.vcomp
    (strictifyMod (gpsCompL₂_vcomp_hom T z a b β α))
    (strictifyPsNat_vcomp_to (gpsCompL₂ T z a b β) (gpsCompL₂ T z a b α))
  pert {z' z} k := Strict2Mod.ext fun x => y2_vcomp_pert_core T z' z a b k β α x

/-- Helper: inverse of `(gpsCompL₂_vcomp_hom T z a b β α).app x`. -/
private def gpsCompL₂_vcomp_inv_app (T : GPSTricategory) (z a b : T.Obj) {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) (x : T.Hom₁ z a) :
    (T.hom z b).Hom2 ((gpsCompL₂ T z a b ((T.hom a b).comp₁ β α)).app x)
      ((T.hom z b).comp₁ ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)) :=
  (T.hom z b).vcomp
    ((T.comp z a b).mapCompInv (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x))
    ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
      (f := ((T.hom a b).comp₁ β α, T.id₂ x))
      (g := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorInv (T.id₂ x)))

private theorem gpsCompL₂_vcomp_inv_hom (T : GPSTricategory) (z a b : T.Obj) {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) (x : T.Hom₁ z a) :
    (T.hom z b).vcomp (gpsCompL₂_vcomp_inv_app T z a b β α x)
      ((gpsCompL₂_vcomp_hom T z a b β α).app x) =
    (T.hom z b).id₂ ((T.hom z b).comp₁ ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)) := by
  let B := T.hom z b
  change B.vcomp
      (B.vcomp ((T.comp z a b).mapCompInv (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x))
        ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
          (f := ((T.hom a b).comp₁ β α, T.id₂ x))
          (g := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
          ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorInv (T.id₂ x))))
      (B.vcomp
        ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
          (f := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
          (g := ((T.hom a b).comp₁ β α, T.id₂ x))
          ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x)))
        ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x))) = _
  rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp z a b).mapHom2 _), ← (T.comp z a b).map_vcomp]
  have hPair : ((T.hom a b).prod (T.hom z a)).vcomp
      (a := (f, x)) (b := (h, x))
      (f := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      (g := ((T.hom a b).comp₁ β α, T.id₂ x))
      (h := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorInv (T.id₂ x))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x)) =
      ((T.hom a b).prod (T.hom z a)).id₂ (a := (f, x)) (b := (h, x))
        ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)) :=
    Prod.ext ((T.hom a b).id_vcomp _) ((T.hom z a).leftUnitor_inv_hom _)
  rw [hPair, (T.comp z a b).map_id₂, B.id_vcomp]
  exact (T.comp z a b).mapComp_inv_hom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x)

private theorem gpsCompL₂_vcomp_hom_inv (T : GPSTricategory) (z a b : T.Obj) {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) (x : T.Hom₁ z a) :
    (T.hom z b).vcomp ((gpsCompL₂_vcomp_hom T z a b β α).app x)
      (gpsCompL₂_vcomp_inv_app T z a b β α x) =
    (T.hom z b).id₂ ((gpsCompL₂ T z a b ((T.hom a b).comp₁ β α)).app x) := by
  let B := T.hom z b
  change B.vcomp
      (B.vcomp
        ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
          (f := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
          (g := ((T.hom a b).comp₁ β α, T.id₂ x))
          ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x)))
        ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x)))
      (B.vcomp ((T.comp z a b).mapCompInv (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x))
        ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
          (f := ((T.hom a b).comp₁ β α, T.id₂ x))
          (g := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
          ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorInv (T.id₂ x)))) = _
  rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp z a b).mapCompHom _ _),
      (T.comp z a b).mapComp_hom_inv, B.id_vcomp, ← (T.comp z a b).map_vcomp]
  have hPair : ((T.hom a b).prod (T.hom z a)).vcomp
      (a := (f, x)) (b := (h, x))
      (f := ((T.hom a b).comp₁ β α, T.id₂ x))
      (g := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
      (h := ((T.hom a b).comp₁ β α, T.id₂ x))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorInv (T.id₂ x)) =
      ((T.hom a b).prod (T.hom z a)).id₂ (a := (f, x)) (b := (h, x))
        ((T.hom a b).comp₁ β α, T.id₂ x) :=
    Prod.ext ((T.hom a b).id_vcomp _) ((T.hom z a).leftUnitor_hom_inv _)
  rw [hPair]
  exact (T.comp z a b).map_id₂ (a := (f, x)) (b := (h, x)) ((T.hom a b).comp₁ β α, T.id₂ x)

private theorem y2_vcomp_inv_aux1 (B : Bicategory) {x y z : B.Obj}
    {v : B.Hom y z} {u : B.Hom x y} {w : B.Hom x z}
    (h : B.Hom2 (B.comp₁ v u) w) (hInv : B.Hom2 w (B.comp₁ v u))
    (hih : B.vcomp hInv h = B.id₂ (B.comp₁ v u)) :
    B.vcomp (B.hcomp hInv (B.id₂ (B.id₁ x))) (B.hcomp h (B.id₂ (B.id₁ x))) =
      B.id₂ (B.comp₁ (B.comp₁ v u) (B.id₁ x)) := by
  rw [B.interchange, hih, B.id_vcomp, B.hcomp_id]

private theorem y2_vcomp_inv_aux2 (B : Bicategory) {x y z : B.Obj}
    {v : B.Hom y z} {u : B.Hom x y} {w : B.Hom x z}
    (h : B.Hom2 (B.comp₁ v u) w) (hInv : B.Hom2 w (B.comp₁ v u))
    (hhi : B.vcomp h hInv = B.id₂ w) :
    B.vcomp (B.hcomp h (B.id₂ (B.id₁ x))) (B.hcomp hInv (B.id₂ (B.id₁ x))) =
      B.id₂ (B.comp₁ w (B.id₁ x)) := by
  rw [B.interchange, hhi, B.id_vcomp, B.hcomp_id]

private theorem y2_vcomp_inv_aux3 (B : Bicategory) {x y z : B.Obj}
    {v : B.Hom y z} {u : B.Hom x y} {w : B.Hom x z}
    (h : B.Hom2 (B.comp₁ v u) w) (hInv : B.Hom2 w (B.comp₁ v u))
    (hih : B.vcomp hInv h = B.id₂ (B.comp₁ v u)) :
    B.vcomp (B.vcomp (B.assocHom v u (B.id₁ x)) (B.hcomp hInv (B.id₂ (B.id₁ x))))
      (B.vcomp (B.hcomp h (B.id₂ (B.id₁ x))) (B.assocInv v u (B.id₁ x))) =
      B.id₂ (B.comp₁ v (B.comp₁ u (B.id₁ x))) := by
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp hInv _), B.interchange, hih, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      B.assoc_hom_inv]

private theorem y2_vcomp_inv_aux4 (B : Bicategory) {x y z : B.Obj}
    {v : B.Hom y z} {u : B.Hom x y} {w : B.Hom x z}
    (h : B.Hom2 (B.comp₁ v u) w) (hInv : B.Hom2 w (B.comp₁ v u))
    (hhi : B.vcomp h hInv = B.id₂ w) :
    B.vcomp (B.vcomp (B.hcomp h (B.id₂ (B.id₁ x))) (B.assocInv v u (B.id₁ x)))
      (B.vcomp (B.assocHom v u (B.id₁ x)) (B.hcomp hInv (B.id₂ (B.id₁ x)))) =
      B.id₂ (B.comp₁ w (B.id₁ x)) := by
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp,
      B.interchange, hhi, B.id_vcomp, B.hcomp_id]

/-- Inverse representable diagram compositor `y₂_vcomp_inv T β α : Diag3Cell (y₂ T (T.vcomp₂ β α)) ((y₂ T β).vcomp (y₂ T α))`. -/
def y₂_vcomp_inv (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) :
    Diag3Cell (y₂ T ((T.hom a b).comp₁ β α)) ((y₂ T β).vcomp (y₂ T α)) :=
  diag3CellInv (y₂_vcomp_hom T β α)
    (fun (z : T.Obj) => Strict2Mod.vcomp
      (strictifyPsNat_vcomp_from (gpsCompL₂ T z a b β) (gpsCompL₂ T z a b α))
      (Strict2Mod.inv (strictifyMod (gpsCompL₂_vcomp_hom T z a b β α))
        (fun x => (T.hom z b).hcomp (gpsCompL₂_vcomp_inv_app T z a b β α x)
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
        (fun x => y2_vcomp_inv_aux1 (T.hom z b)
          ((gpsCompL₂_vcomp_hom T z a b β α).app x) (gpsCompL₂_vcomp_inv_app T z a b β α x)
          (gpsCompL₂_vcomp_inv_hom T z a b β α x))
        (fun x => y2_vcomp_inv_aux2 (T.hom z b)
          ((gpsCompL₂_vcomp_hom T z a b β α).app x) (gpsCompL₂_vcomp_inv_app T z a b β α x)
          (gpsCompL₂_vcomp_hom_inv T z a b β α x))))
    (fun (z : T.Obj) => Strict2Mod.ext fun x =>
      y2_vcomp_inv_aux3 (T.hom z b)
        ((gpsCompL₂_vcomp_hom T z a b β α).app x) (gpsCompL₂_vcomp_inv_app T z a b β α x)
        (gpsCompL₂_vcomp_inv_hom T z a b β α x))
    (fun (z : T.Obj) => Strict2Mod.ext fun x =>
      y2_vcomp_inv_aux4 (T.hom z b)
        ((gpsCompL₂_vcomp_hom T z a b β α).app x) (gpsCompL₂_vcomp_inv_app T z a b β α x)
        (gpsCompL₂_vcomp_hom_inv T z a b β α x))

/-- Pointwise evaluation of `diagramHom2Cat.eqToHom₂` at `(z, x)`. -/
private theorem diag_eqToHom₂_app_app {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {θ η : Diag2Cell F G} (h : θ = η)
    (z : Δ.I) (x : (Δ.K a z).Obj) :
    (((diagramHom2Cat Δ a b).eqToHom₂ h).app z).app x =
      (Δ.K b z).eqToHom₂ (congrArg (fun t => (t.app z).app x) h) := by
  subst h; rfl

/-- Helper: `sub2Gray` `Hom2` equality reduces to `Diag3Cell` equality. -/
private theorem st_hom2_ext (T : GPSTricategory) {a b : T.Obj}
    {p q : ((st T).hom a b).Obj} {θ η : ((st T).hom a b).Hom p q}
    {Φ Ψ : ((st T).hom a b).Hom2 θ η}
    (h : ∀ (z : T.Obj) (x : T.Hom₁ z a), (Φ.app z).app x = (Ψ.app z).app x) :
    Φ = Ψ :=
  Diag3Cell.ext fun z => Strict2Mod.ext fun x => h z x

private def stToFun_compHom (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) :
    Diag3Cell (Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (eval1G T .nil)) (Diag2Cell.whiskerR (y₂ T α) (eval1G T .nil)))
      (Diag2Cell.whiskerR (y₂ T ((T.hom a b).comp₁ β α)) (eval1G T .nil)) :=
  Diag3Cell.vcomp
    (Diag3Cell.whiskerR (y₂_vcomp_hom T β α) (eval1G T .nil))
    ((diagramHom2Cat (gpsDiagData T) a b).eqToHom₂
      (Diag2Cell.whiskerR_vcomp (y₂ T β) (y₂ T α) (eval1G T .nil)).symm)

private def stToFun_compInv (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) :
    Diag3Cell (Diag2Cell.whiskerR (y₂ T ((T.hom a b).comp₁ β α)) (eval1G T .nil))
      (Diag2Cell.vcomp (Diag2Cell.whiskerR (y₂ T β) (eval1G T .nil)) (Diag2Cell.whiskerR (y₂ T α) (eval1G T .nil))) :=
  Diag3Cell.vcomp
    ((diagramHom2Cat (gpsDiagData T) a b).eqToHom₂
      (Diag2Cell.whiskerR_vcomp (y₂ T β) (y₂ T α) (eval1G T .nil)))
    (Diag3Cell.whiskerR (y₂_vcomp_inv T β α) (eval1G T .nil))

private def stToFun_idHom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (Diag2Cell.id ((y₁ T f).comp (eval1G T .nil)))
      (Diag2Cell.whiskerR (y₂ T ((T.hom a b).id₁ f)) (eval1G T .nil)) :=
  Diag3Cell.vcomp
    (Diag3Cell.whiskerR (y₂_id_hom T f) (eval1G T .nil))
    ((diagramHom2Cat (gpsDiagData T) a b).eqToHom₂
      (Diag2Cell.whiskerR_id (y₁ T f) (eval1G T .nil)).symm)

private def stToFun_idInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (Diag2Cell.whiskerR (y₂ T ((T.hom a b).id₁ f)) (eval1G T .nil))
      (Diag2Cell.id ((y₁ T f).comp (eval1G T .nil))) :=
  Diag3Cell.vcomp
    ((diagramHom2Cat (gpsDiagData T) a b).eqToHom₂
      (Diag2Cell.whiskerR_id (y₁ T f) (eval1G T .nil)))
    (Diag3Cell.whiskerR (y₂_id_inv T f) (eval1G T .nil))

private theorem s2_eqToHom₂_refl (C : Bicategory) {x y : C.Obj} {p : BicatPath1 C x y} (h : p = p) :
    (strictifyBicat C).eqToHom₂ h = (strictifyBicat C).id₂ p := rfl

private theorem diag_vcomp_whiskerR_vcomp_symm_app {Δ : DiagData} {a b c : Δ.Obj}
    {F G H : Diag1Cell Δ b c} {E : Diag1Cell Δ a b}
    {η : Diag2Cell G H} {θ : Diag2Cell F G} {κ : Diag2Cell (F.comp E) (H.comp E)}
    (Φ : Diag3Cell (Diag2Cell.whiskerR (η.vcomp θ) E) κ) (z : Δ.I) (x : (Δ.K a z).Obj) :
    ((Diag3Cell.vcomp Φ ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_vcomp η θ E).symm)).app z).app x =
      (Φ.app z).app x := by
  have h := diag_eqToHom₂_app_app (Diag2Cell.whiskerR_vcomp η θ E).symm z x
  change (Δ.K c z).vcomp ((Φ.app z).app x) _ = _
  rw [h]; exact (Δ.K c z).vcomp_id _

private theorem diag_vcomp_whiskerR_vcomp_app {Δ : DiagData} {a b c : Δ.Obj}
    {F G H : Diag1Cell Δ b c} {E : Diag1Cell Δ a b}
    {η : Diag2Cell G H} {θ : Diag2Cell F G} {κ : Diag2Cell (F.comp E) (H.comp E)}
    (Φ : Diag3Cell κ (Diag2Cell.whiskerR (η.vcomp θ) E)) (z : Δ.I) (x : (Δ.K a z).Obj) :
    ((Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_vcomp η θ E)) Φ).app z).app x =
      (Φ.app z).app x := by
  have h := diag_eqToHom₂_app_app (Diag2Cell.whiskerR_vcomp η θ E) z x
  change (Δ.K c z).vcomp _ ((Φ.app z).app x) = _
  rw [h]; exact (Δ.K c z).id_vcomp _

private theorem diag_vcomp_whiskerR_id_symm_app {Δ : DiagData} {a b c : Δ.Obj}
    {F : Diag1Cell Δ b c} {E : Diag1Cell Δ a b} {κ : Diag2Cell (F.comp E) (F.comp E)}
    (Φ : Diag3Cell (Diag2Cell.whiskerR (Diag2Cell.id F) E) κ) (z : Δ.I) (x : (Δ.K a z).Obj) :
    ((Diag3Cell.vcomp Φ ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_id F E).symm)).app z).app x =
      (Φ.app z).app x := by
  have h := diag_eqToHom₂_app_app (Diag2Cell.whiskerR_id F E).symm z x
  change (Δ.K c z).vcomp ((Φ.app z).app x) _ = _
  rw [h]; exact (Δ.K c z).vcomp_id _

private theorem diag_vcomp_whiskerR_id_app {Δ : DiagData} {a b c : Δ.Obj}
    {F : Diag1Cell Δ b c} {E : Diag1Cell Δ a b} {κ : Diag2Cell (F.comp E) (F.comp E)}
    (Φ : Diag3Cell κ (Diag2Cell.whiskerR (Diag2Cell.id F) E)) (z : Δ.I) (x : (Δ.K a z).Obj) :
    ((Diag3Cell.vcomp ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_id F E)) Φ).app z).app x =
      (Φ.app z).app x := by
  have h := diag_eqToHom₂_app_app (Diag2Cell.whiskerR_id F E) z x
  change (Δ.K c z).vcomp _ ((Φ.app z).app x) = _
  rw [h]; exact (Δ.K c z).id_vcomp _

private theorem stToFun_compHom_app (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) (z : T.Obj) (x : T.Hom₁ z a) :
    ((stToFun_compHom T β α).app z).app x =
      (T.hom z b).vcomp
        ((T.hom z b).hcomp ((gpsCompL₂_vcomp_hom T z a b β α).app x)
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
        ((T.hom z b).assocInv ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)
          ((T.hom z b).id₁ (T.comp₁ f x))) := by
  dsimp only [stToFun_compHom]
  erw [diag_vcomp_whiskerR_vcomp_symm_app]
  rfl

private theorem stToFun_compInv_app (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) (z : T.Obj) (x : T.Hom₁ z a) :
    ((stToFun_compInv T β α).app z).app x =
      (T.hom z b).vcomp
        ((T.hom z b).assocHom ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)
          ((T.hom z b).id₁ (T.comp₁ f x)))
        ((T.hom z b).hcomp (gpsCompL₂_vcomp_inv_app T z a b β α x)
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x)))) := by
  dsimp only [stToFun_compInv]
  erw [diag_vcomp_whiskerR_vcomp_app]
  rfl

private theorem stToFun_idHom_app (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((stToFun_idHom T f).app z).app x =
      (T.hom z b).vcomp
        ((T.hom z b).hcomp ((T.comp z a b).mapIdHom (f, x))
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
        ((T.hom z b).leftUnitorInv ((T.hom z b).id₁ (T.comp₁ f x))) := by
  have hMod : (gpsCompL₂_id_hom T z a b f).app x = (T.comp z a b).mapIdHom (f, x) :=
    Eq.trans
      (congrArg (fun u => (T.hom z b).vcomp u ((T.comp z a b).mapIdHom (f, x)))
        ((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, x))
          ((T.hom a b).id₁ f, (T.hom z a).id₁ x)))
      ((T.hom z b).id_vcomp _)
  dsimp only [stToFun_idHom]
  erw [diag_vcomp_whiskerR_id_symm_app]
  exact congrArg (fun u => (T.hom z b).vcomp ((T.hom z b).hcomp u _) _) hMod

private theorem stToFun_idInv_app (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((stToFun_idInv T f).app z).app x =
      (T.hom z b).vcomp
        ((T.hom z b).leftUnitorHom ((T.hom z b).id₁ (T.comp₁ f x)))
        ((T.hom z b).hcomp ((T.comp z a b).mapIdInv (f, x))
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x)))) := by
  dsimp only [stToFun_idInv]
  erw [diag_vcomp_whiskerR_id_app]
  rfl

private theorem st_eqToHom₂_app_app (T : GPSTricategory) {a b : T.Obj}
    {p q : ((st T).hom a b).Obj} {θ η : ((st T).hom a b).Hom p q} (h : θ = η)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((st T).hom a b).eqToHom₂ h).app z).app x =
      (strictifyBicat (T.hom z b)).eqToHom₂ (congrArg (fun t => (t.val.app z).app x) h) := by
  subst h; rfl

/-- Forward pseudofunctor `stToFun T a b : T.hom a b ⟶ Bicategory.ofStrict2Cat ((st T).hom a b)`. -/
def stToFun (T : GPSTricategory) (a b : T.Obj) :
    Pseudofunctor (T.hom a b) (Bicategory.ofStrict2Cat ((st T).hom a b)) where
  mapObj f := .cons f .nil
  mapHom α := y₂_st T α
  mapHom2 Γ := y₃_path T Γ
  mapCompHom {f g h} β α := stToFun_compHom T β α
  mapCompInv {f g h} β α := stToFun_compInv T β α
  mapIdHom f := stToFun_idHom T f
  mapIdInv f := stToFun_idInv T f
  map_id₂ {f g} α := st_hom2_ext T fun z x => by
    change (T.hom z b).hcomp
        ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x)) (f := (α, T.id₂ x)) (g := (α, T.id₂ x))
          ((T.hom a b).id₂ α, (T.hom z a).id₂ (T.id₂ x)))
        ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))) =
      (T.hom z b).id₂ ((T.hom z b).comp₁ (T.comp₂ α (T.id₂ x)) ((T.hom z b).id₁ (T.comp₁ f x)))
    rw [(T.comp z a b).map_id₂ (a := (f, x)) (b := (g, x)) (α, T.id₂ x), (T.hom z b).hcomp_id]
  map_vcomp {f g} {α β γ} Δ Γ := st_hom2_ext T fun z x => by
    change (T.hom z b).hcomp
        ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x)) (f := (α, T.id₂ x)) (g := (γ, T.id₂ x))
          ((T.hom a b).vcomp Δ Γ, (T.hom z a).id₂ (T.id₂ x)))
        ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))) =
      (T.hom z b).vcomp
        ((T.hom z b).hcomp
          ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x)) (f := (β, T.id₂ x)) (g := (γ, T.id₂ x))
            (Δ, (T.hom z a).id₂ (T.id₂ x)))
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
        ((T.hom z b).hcomp
          ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x)) (f := (α, T.id₂ x)) (g := (β, T.id₂ x))
            (Γ, (T.hom z a).id₂ (T.id₂ x)))
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
    rw [(T.hom z b).interchange, (T.hom z b).id_vcomp, ← (T.comp z a b).map_vcomp]
    refine congrArg (fun u => (T.hom z b).hcomp
      ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x)) (f := (α, T.id₂ x)) (g := (γ, T.id₂ x)) u) _) ?_
    exact Prod.ext rfl ((T.hom z a).id_vcomp _).symm
  mapComp_hom_inv {f g h} β α := st_hom2_ext T fun z x => by
    let B := T.hom z b
    change B.vcomp (((stToFun_compHom T β α).app z).app x) (((stToFun_compInv T β α).app z).app x) = B.id₂ _
    rw [stToFun_compHom_app, stToFun_compInv_app]
    exact y2_vcomp_inv_aux4 B
      ((gpsCompL₂_vcomp_hom T z a b β α).app x) (gpsCompL₂_vcomp_inv_app T z a b β α x)
      (gpsCompL₂_vcomp_hom_inv T z a b β α x)
  mapComp_inv_hom {f g h} β α := st_hom2_ext T fun z x => by
    let B := T.hom z b
    change B.vcomp (((stToFun_compInv T β α).app z).app x) (((stToFun_compHom T β α).app z).app x) = B.id₂ _
    rw [stToFun_compInv_app, stToFun_compHom_app]
    exact y2_vcomp_inv_aux3 B
      ((gpsCompL₂_vcomp_hom T z a b β α).app x) (gpsCompL₂_vcomp_inv_app T z a b β α x)
      (gpsCompL₂_vcomp_inv_hom T z a b β α x)
  mapId_hom_inv f := st_hom2_ext T fun z x => by
    let B := T.hom z b
    change B.vcomp (((stToFun_idHom T f).app z).app x) (((stToFun_idInv T f).app z).app x) = B.id₂ _
    rw [stToFun_idHom_app, stToFun_idInv_app]
    exact y2_id_inv_aux4 B ((T.comp z a b).mapIdHom (f, x)) ((T.comp z a b).mapIdInv (f, x))
      ((T.comp z a b).mapId_hom_inv (f, x))
  mapId_inv_hom f := st_hom2_ext T fun z x => by
    let B := T.hom z b
    change B.vcomp (((stToFun_idInv T f).app z).app x) (((stToFun_idHom T f).app z).app x) = B.id₂ _
    rw [stToFun_idInv_app, stToFun_idHom_app]
    exact y2_id_inv_aux3 B ((T.comp z a b).mapIdHom (f, x)) ((T.comp z a b).mapIdInv (f, x))
      ((T.comp z a b).mapId_inv_hom (f, x))
  mapComp_natural {f g h} {β₁ β₂} {α₁ α₂} Ψ Φ := st_hom2_ext T fun z x => by
    let B := T.hom z b
    let S := strictifyBicat B
    let u₁ := T.comp₂ β₁ (T.id₂ x)
    let u₂ := T.comp₂ β₂ (T.id₂ x)
    let v₁ := T.comp₂ α₁ (T.id₂ x)
    let v₂ := T.comp₂ α₂ (T.id₂ x)
    let pΨ := (T.comp z a b).mapHom2 (a := (g, x)) (b := (h, x)) (f := (β₁, T.id₂ x)) (g := (β₂, T.id₂ x)) (Ψ, (T.hom z a).id₂ (T.id₂ x))
    let pΦ := (T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x)) (f := (α₁, T.id₂ x)) (g := (α₂, T.id₂ x)) (Φ, (T.hom z a).id₂ (T.id₂ x))
    let pH := (T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
      (f := ((T.hom a b).comp₁ β₁ α₁, T.id₂ x)) (g := ((T.hom a b).comp₁ β₂ α₂, T.id₂ x))
      ((T.hom a b).hcomp Ψ Φ, (T.hom z a).id₂ (T.id₂ x))
    change B.vcomp (B.hcomp pH (B.id₂ (B.id₁ (T.comp₁ f x)))) (((stToFun_compHom T β₁ α₁).app z).app x) =
      B.vcomp (((stToFun_compHom T β₂ α₂).app z).app x)
        (S.hcomp (((y₃_path T Ψ).app z).app x) (((y₃_path T Φ).app z).app x))
    rw [stToFun_compHom_app, stToFun_compHom_app]
    have hHcomp : S.hcomp (α₁ := .cons v₁ .nil) (α₂ := .cons v₂ .nil) (β₁ := .cons u₁ .nil) (β₂ := .cons u₂ .nil)
        (B.hcomp pΨ (B.id₂ (B.id₁ (T.comp₁ g x))))
        (B.hcomp pΦ (B.id₂ (B.id₁ (T.comp₁ f x)))) =
        B.hcomp pΨ (B.hcomp pΦ (B.id₂ (B.id₁ (T.comp₁ f x)))) := by
      dsimp only [S, strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.assocHom u₂ (B.id₁ (T.comp₁ g x)) _),
          ← B.assoc_natural pΨ (B.id₂ (B.id₁ (T.comp₁ g x))) (B.hcomp pΦ (B.id₂ (B.id₁ (T.comp₁ f x)))),
          B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom u₁ (B.id₁ (T.comp₁ g x)) _),
          B.assoc_hom_inv, B.id_vcomp,
          ← B.vcomp_assoc (B.hcomp (B.id₂ u₂) (B.leftUnitorHom _))]
      have hSw : B.vcomp (B.hcomp (B.id₂ u₂) (B.leftUnitorHom (B.comp₁ v₂ (B.id₁ (T.comp₁ f x)))))
          (B.hcomp pΨ (B.hcomp (B.id₂ (B.id₁ (T.comp₁ g x))) (B.hcomp pΦ (B.id₂ (B.id₁ (T.comp₁ f x)))))) =
          B.vcomp (B.hcomp pΨ (B.hcomp pΦ (B.id₂ (B.id₁ (T.comp₁ f x)))))
            (B.hcomp (B.id₂ u₁) (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ (T.comp₁ f x))))) := by
        rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id,
            B.leftUnitor_natural (B.hcomp pΦ (B.id₂ (B.id₁ (T.comp₁ f x))))]
      rw [hSw, B.vcomp_assoc, B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.vcomp_id]
    erw [hHcomp]
    let m₁ : B.Hom2 (B.comp₁ u₁ v₁) (T.comp₂ ((T.hom a b).comp₁ β₁ α₁) (T.id₂ x)) := (gpsCompL₂_vcomp_hom T z a b β₁ α₁).app x
    let m₂ : B.Hom2 (B.comp₁ u₂ v₂) (T.comp₂ ((T.hom a b).comp₁ β₂ α₂) (T.id₂ x)) := (gpsCompL₂_vcomp_hom T z a b β₂ α₂).app x
    change B.vcomp (B.hcomp pH (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp (B.hcomp m₁ (B.id₂ (B.id₁ (T.comp₁ f x))))
          (B.assocInv u₁ v₁ (B.id₁ (T.comp₁ f x)))) =
      B.vcomp (B.vcomp (B.hcomp m₂ (B.id₂ (B.id₁ (T.comp₁ f x))))
          (B.assocInv u₂ v₂ (B.id₁ (T.comp₁ f x))))
        (B.hcomp pΨ (B.hcomp pΦ (B.id₂ (B.id₁ (T.comp₁ f x)))))
    rw [B.vcomp_assoc,
        ← B.assocInv_natural pΨ pΦ (B.id₂ (B.id₁ (T.comp₁ f x))),
        ← B.vcomp_assoc (B.hcomp m₂ _),
        B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp pH _),
        B.interchange, B.id_vcomp]
    refine congrArg (fun m => B.vcomp (B.hcomp m _) _) ?_
    change B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
            (f := ((T.hom a b).comp₁ β₁ α₁, T.id₂ x)) (g := ((T.hom a b).comp₁ β₂ α₂, T.id₂ x))
            ((T.hom a b).hcomp Ψ Φ, (T.hom z a).id₂ (T.id₂ x)))
        (B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
            (f := ((T.hom a b).comp₁ β₁ α₁, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))) (g := ((T.hom a b).comp₁ β₁ α₁, T.id₂ x))
            ((T.hom a b).id₂ ((T.hom a b).comp₁ β₁ α₁), (T.hom z a).leftUnitorHom (T.id₂ x)))
          ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β₁, T.id₂ x) (α₁, T.id₂ x))) =
      B.vcomp (B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
            (f := ((T.hom a b).comp₁ β₂ α₂, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))) (g := ((T.hom a b).comp₁ β₂ α₂, T.id₂ x))
            ((T.hom a b).id₂ ((T.hom a b).comp₁ β₂ α₂), (T.hom z a).leftUnitorHom (T.id₂ x)))
          ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β₂, T.id₂ x) (α₂, T.id₂ x)))
        (B.hcomp ((T.comp z a b).mapHom2 (a := (g, x)) (b := (h, x)) (Ψ, (T.hom z a).id₂ (T.id₂ x)))
          ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x)) (Φ, (T.hom z a).id₂ (T.id₂ x))))
    dsimp only [B]
    have hNat := (T.comp z a b).mapComp_natural (a := (f, x)) (b := (g, x)) (c := (h, x))
      (g₁ := (β₁, T.id₂ x)) (g₂ := (β₂, T.id₂ x))
      (f₁ := (α₁, T.id₂ x)) (f₂ := (α₂, T.id₂ x))
      (Ψ, (T.hom z a).id₂ (T.id₂ x)) (Φ, (T.hom z a).id₂ (T.id₂ x))
    rw [← (T.hom z b).vcomp_assoc, ← (T.comp z a b).map_vcomp, (T.hom z b).vcomp_assoc]
    erw [← hNat]
    rw [← (T.hom z b).vcomp_assoc, ← (T.comp z a b).map_vcomp]
    refine congrArg (fun m => (T.hom z b).vcomp ((T.comp z a b).mapHom2 m) _) ?_
    refine Prod.ext ?_ ?_
    · dsimp only [Bicategory.prod]; rw [(T.hom a b).vcomp_id, (T.hom a b).id_vcomp]
    · dsimp only [Bicategory.prod]; rw [(T.hom z a).id_vcomp, (T.hom z a).hcomp_id, (T.hom z a).vcomp_id]
  map_assoc {f g h k} γ β α := st_hom2_ext T fun z x => by
    let B := T.hom z b
    let S := strictifyBicat B
    let uγ := T.comp₂ γ (T.id₂ x)
    let uβ := T.comp₂ β (T.id₂ x)
    let uα := T.comp₂ α (T.id₂ x)
    let uγβ := T.comp₂ ((T.hom a b).comp₁ γ β) (T.id₂ x)
    let uβα := T.comp₂ ((T.hom a b).comp₁ β α) (T.id₂ x)
    let cγβ : B.Hom2 (B.comp₁ uγ uβ) uγβ := (gpsCompL₂_vcomp_hom T z a b γ β).app x
    let cβα : B.Hom2 (B.comp₁ uβ uα) uβα := (gpsCompL₂_vcomp_hom T z a b β α).app x
    let cL : B.Hom2 (B.comp₁ uγβ uα) (T.comp₂ ((T.hom a b).comp₁ ((T.hom a b).comp₁ γ β) α) (T.id₂ x)) :=
      (gpsCompL₂_vcomp_hom T z a b ((T.hom a b).comp₁ γ β) α).app x
    let cR : B.Hom2 (B.comp₁ uγ uβα) (T.comp₂ ((T.hom a b).comp₁ γ ((T.hom a b).comp₁ β α)) (T.id₂ x)) :=
      (gpsCompL₂_vcomp_hom T z a b γ ((T.hom a b).comp₁ β α)).app x
    let aMap : B.Hom2 (T.comp₂ ((T.hom a b).comp₁ ((T.hom a b).comp₁ γ β) α) (T.id₂ x))
        (T.comp₂ ((T.hom a b).comp₁ γ ((T.hom a b).comp₁ β α)) (T.id₂ x)) :=
      (T.comp z a b).mapHom2 (a := (f, x)) (b := (k, x))
        (f := ((T.hom a b).comp₁ ((T.hom a b).comp₁ γ β) α, T.id₂ x))
        (g := ((T.hom a b).comp₁ γ ((T.hom a b).comp₁ β α), T.id₂ x))
        ((T.hom a b).assocHom γ β α, (T.hom z a).id₂ (T.id₂ x))
    have hBicat : B.vcomp aMap (B.vcomp cL (B.hcomp cγβ (B.id₂ uα))) =
        B.vcomp cR (B.vcomp (B.hcomp (B.id₂ uγ) cβα) (B.assocHom uγ uβ uα)) := by
      change B.vcomp aMap
          (B.vcomp
            (B.vcomp
              ((T.comp z a b).mapHom2 (a := (f, x)) (b := (k, x))
                (f := ((T.hom a b).comp₁ ((T.hom a b).comp₁ γ β) α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
                (g := ((T.hom a b).comp₁ ((T.hom a b).comp₁ γ β) α, T.id₂ x))
                ((T.hom a b).id₂ ((T.hom a b).comp₁ ((T.hom a b).comp₁ γ β) α), (T.hom z a).leftUnitorHom (T.id₂ x)))
              ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (k, x)) ((T.hom a b).comp₁ γ β, T.id₂ x) (α, T.id₂ x)))
            (B.hcomp
              (B.vcomp
                ((T.comp z a b).mapHom2 (a := (g, x)) (b := (k, x))
                  (f := ((T.hom a b).comp₁ γ β, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
                  (g := ((T.hom a b).comp₁ γ β, T.id₂ x))
                  ((T.hom a b).id₂ ((T.hom a b).comp₁ γ β), (T.hom z a).leftUnitorHom (T.id₂ x)))
                ((T.comp z a b).mapCompHom (a := (g, x)) (b := (h, x)) (c := (k, x)) (γ, T.id₂ x) (β, T.id₂ x)))
              (B.id₂ uα))) =
        B.vcomp
          (B.vcomp
            ((T.comp z a b).mapHom2 (a := (f, x)) (b := (k, x))
              (f := ((T.hom a b).comp₁ γ ((T.hom a b).comp₁ β α), (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
              (g := ((T.hom a b).comp₁ γ ((T.hom a b).comp₁ β α), T.id₂ x))
              ((T.hom a b).id₂ ((T.hom a b).comp₁ γ ((T.hom a b).comp₁ β α)), (T.hom z a).leftUnitorHom (T.id₂ x)))
            ((T.comp z a b).mapCompHom (a := (f, x)) (b := (h, x)) (c := (k, x)) (γ, T.id₂ x) ((T.hom a b).comp₁ β α, T.id₂ x)))
          (B.vcomp
            (B.hcomp (B.id₂ uγ)
              (B.vcomp
                ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
                  (f := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
                  (g := ((T.hom a b).comp₁ β α, T.id₂ x))
                  ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x)))
                ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x))))
            (B.assocHom uγ uβ uα))
      have hSp1 : B.hcomp (B.vcomp ((T.comp z a b).mapHom2 (a := (g, x)) (b := (k, x))
            (f := ((T.hom a b).comp₁ γ β, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
            (g := ((T.hom a b).comp₁ γ β, T.id₂ x))
            ((T.hom a b).id₂ ((T.hom a b).comp₁ γ β), (T.hom z a).leftUnitorHom (T.id₂ x)))
            ((T.comp z a b).mapCompHom (a := (g, x)) (b := (h, x)) (c := (k, x)) (γ, T.id₂ x) (β, T.id₂ x))) (B.id₂ uα) =
          B.vcomp (B.hcomp ((T.comp z a b).mapHom2 (a := (g, x)) (b := (k, x))
            (f := ((T.hom a b).comp₁ γ β, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
            (g := ((T.hom a b).comp₁ γ β, T.id₂ x))
            ((T.hom a b).id₂ ((T.hom a b).comp₁ γ β), (T.hom z a).leftUnitorHom (T.id₂ x))) (B.id₂ uα))
            (B.hcomp ((T.comp z a b).mapCompHom (a := (g, x)) (b := (h, x)) (c := (k, x)) (γ, T.id₂ x) (β, T.id₂ x)) (B.id₂ uα)) := by
        rw [B.interchange, B.id_vcomp]
      have hSp2 : B.hcomp (B.id₂ uγ)
          (B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
            (f := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
            (g := ((T.hom a b).comp₁ β α, T.id₂ x))
            ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x)))
            ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x))) =
          B.vcomp (B.hcomp (B.id₂ uγ) ((T.comp z a b).mapHom2 (a := (f, x)) (b := (h, x))
            (f := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
            (g := ((T.hom a b).comp₁ β α, T.id₂ x))
            ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x))))
            (B.hcomp (B.id₂ uγ) ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (h, x)) (β, T.id₂ x) (α, T.id₂ x))) := by
        rw [B.interchange, B.id_vcomp]
      erw [hSp1, hSp2]
      have hNat1 := (T.comp z a b).mapComp_natural
        (a := (f, x)) (b := (g, x)) (c := (k, x))
        (g₁ := ((T.hom a b).comp₁ γ β, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
        (g₂ := ((T.hom a b).comp₁ γ β, T.id₂ x))
        (f₁ := (α, T.id₂ x)) (f₂ := (α, T.id₂ x))
        ((T.hom a b).id₂ ((T.hom a b).comp₁ γ β), (T.hom z a).leftUnitorHom (T.id₂ x))
        ((T.hom a b).id₂ α, (T.hom z a).id₂ (T.id₂ x))
      rw [(T.comp z a b).map_id₂] at hNat1
      have hNat2 := (T.comp z a b).mapComp_natural
        (a := (f, x)) (b := (h, x)) (c := (k, x))
        (g₁ := (γ, T.id₂ x)) (g₂ := (γ, T.id₂ x))
        (f₁ := ((T.hom a b).comp₁ β α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
        (f₂ := ((T.hom a b).comp₁ β α, T.id₂ x))
        ((T.hom a b).id₂ γ, (T.hom z a).id₂ (T.id₂ x))
        ((T.hom a b).id₂ ((T.hom a b).comp₁ β α), (T.hom z a).leftUnitorHom (T.id₂ x))
      rw [(T.comp z a b).map_id₂] at hNat2
      simp only [B.vcomp_assoc]
      erw [← B.vcomp_assoc ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (k, x)) ((T.hom a b).comp₁ γ β, T.id₂ x) (α, T.id₂ x)),
          ← hNat1,
          ← B.vcomp_assoc ((T.comp z a b).mapCompHom (a := (f, x)) (b := (h, x)) (c := (k, x)) (γ, T.id₂ x) ((T.hom a b).comp₁ β α, T.id₂ x)),
          ← hNat2, B.vcomp_assoc, B.vcomp_assoc,
          ← (T.comp z a b).map_assoc (a := (f, x)) (b := (g, x)) (c := (h, x)) (d := (k, x)) (γ, T.id₂ x) (β, T.id₂ x) (α, T.id₂ x)]
      dsimp only [B, aMap]
      simp only [← (T.hom z b).vcomp_assoc, ← (T.comp z a b).map_vcomp]
      refine congrArg (fun m => (T.hom z b).vcomp ((T.hom z b).vcomp ((T.comp z a b).mapHom2 m) _) _) ?_
      refine Prod.ext ?_ ?_
      · dsimp only [Bicategory.prod]
        rw [(T.hom a b).hcomp_id, (T.hom a b).hcomp_id, (T.hom a b).vcomp_id, (T.hom a b).vcomp_id,
            (T.hom a b).id_vcomp, (T.hom a b).id_vcomp]
      · dsimp only [Bicategory.prod]
        have hTri : (T.hom z a).vcomp ((T.hom z a).hcomp ((T.hom z a).id₂ (T.id₂ x)) ((T.hom z a).leftUnitorHom (T.id₂ x)))
            ((T.hom z a).assocHom (T.id₂ x) (T.id₂ x) (T.id₂ x)) =
            (T.hom z a).hcomp ((T.hom z a).leftUnitorHom (T.id₂ x)) ((T.hom z a).id₂ (T.id₂ x)) :=
          ((T.hom z a).triangle (T.id₂ x) (T.id₂ x)).trans
            (congrArg (fun u => (T.hom z a).hcomp u _) ((T.hom z a).leftUnitor_id_eq_rightUnitor_id x).symm)
        rw [(T.hom z a).id_vcomp, hTri]
    have hAssocApp : ((((Bicategory.ofStrict2Cat ((st T).hom a b)).assocHom (y₂_st T γ) (y₂_st T β) (y₂_st T α)).app z).app x) =
        B.id₂ (B.comp₁ uγ (B.comp₁ uβ (B.comp₁ uα (B.id₁ (T.comp₁ f x))))) :=
      (st_eqToHom₂_app_app T _ z x).trans (s2_eqToHom₂_refl _ _)
    change B.vcomp (B.hcomp aMap (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp (((stToFun_compHom T ((T.hom a b).comp₁ γ β) α).app z).app x)
          (S.hcomp (((stToFun_compHom T γ β).app z).app x) (S.id₂ (.cons uα .nil)))) =
      B.vcomp (((stToFun_compHom T γ ((T.hom a b).comp₁ β α)).app z).app x)
        (B.vcomp (S.hcomp (S.id₂ (.cons uγ .nil)) (((stToFun_compHom T β α).app z).app x))
          ((((Bicategory.ofStrict2Cat ((st T).hom a b)).assocHom (y₂_st T γ) (y₂_st T β) (y₂_st T α)).app z).app x))
    rw [hAssocApp, stToFun_compHom_app, stToFun_compHom_app, stToFun_compHom_app, stToFun_compHom_app]
    change B.vcomp (B.hcomp aMap (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp (B.vcomp (B.hcomp cL (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uγβ uα (B.id₁ (T.comp₁ f x))))
          (S.hcomp (B.vcomp (B.hcomp cγβ (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.assocInv uγ uβ (B.id₁ (T.comp₁ g x))) : S.Hom2 (.cons uγ (.cons uβ .nil)) (.cons uγβ .nil))
            (S.id₂ (.cons uα .nil)))) =
      B.vcomp (B.vcomp (B.hcomp cR (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uγ uβα (B.id₁ (T.comp₁ f x))))
        (B.vcomp (S.hcomp (S.id₂ (.cons uγ .nil))
            (B.vcomp (B.hcomp cβα (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uβ uα (B.id₁ (T.comp₁ f x))) : S.Hom2 (.cons uβ (.cons uα .nil)) (.cons uβα .nil)))
          (B.id₂ (B.comp₁ uγ (B.comp₁ uβ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))))
    rw [B.vcomp_id]
    have hR : S.hcomp (S.id₂ (.cons uγ .nil))
        (B.vcomp (B.hcomp cβα (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uβ uα (B.id₁ (T.comp₁ f x))) : S.Hom2 (.cons uβ (.cons uα .nil)) (.cons uβα .nil)) =
        B.hcomp (B.id₂ uγ) (B.vcomp (B.hcomp cβα (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uβ uα (B.id₁ (T.comp₁ f x)))) :=
      s2_hcomp_id_single B uγ _
    rw [hR]
    have hL : B.vcomp (B.assocInv uγβ uα (B.id₁ (T.comp₁ f x)))
        (S.hcomp (B.vcomp (B.hcomp cγβ (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.assocInv uγ uβ (B.id₁ (T.comp₁ g x))) : S.Hom2 (.cons uγ (.cons uβ .nil)) (.cons uγβ .nil))
          (S.id₂ (.cons uα .nil))) =
        B.vcomp (B.hcomp (B.hcomp cγβ (B.id₂ uα)) (B.id₂ (B.id₁ (T.comp₁ f x))))
          (B.vcomp (B.hcomp (B.assocInv uγ uβ uα) (B.id₂ (B.id₁ (T.comp₁ f x))))
            (B.vcomp (B.assocInv uγ (B.comp₁ uβ uα) (B.id₁ (T.comp₁ f x)))
              (B.hcomp (B.id₂ uγ) (B.assocInv uβ uα (B.id₁ (T.comp₁ f x)))))) := by
      dsimp only [S, strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
      simp only [B.vcomp_assoc]
      have hSp : B.hcomp (B.vcomp (B.hcomp cγβ (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.assocInv uγ uβ (B.id₁ (T.comp₁ g x))))
          (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))) =
          B.vcomp (B.hcomp (B.hcomp cγβ (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
            (B.hcomp (B.assocInv uγ uβ (B.id₁ (T.comp₁ g x))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x))))) := by
        rw [B.interchange, B.id_vcomp]
      rw [hSp]
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.assocHom uγβ (B.id₁ (T.comp₁ g x)) _),
          ← B.assoc_natural cγβ (B.id₂ (B.id₁ (T.comp₁ g x))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))),
          B.hcomp_id (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x))), B.vcomp_assoc,
          ← B.vcomp_assoc (B.hcomp (B.id₂ uγβ) (B.leftUnitorHom _))]
      have hSw : B.vcomp (B.hcomp (B.id₂ uγβ) (B.leftUnitorHom (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
          (B.hcomp cγβ (B.id₂ (B.comp₁ (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))) =
          B.vcomp (B.hcomp cγβ (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
            (B.hcomp (B.id₂ (B.comp₁ uγ uβ)) (B.leftUnitorHom (B.comp₁ uα (B.id₁ (T.comp₁ f x))))) := by
        rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
      rw [hSw, B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv uγβ uα _),
          ← B.hcomp_id uα (B.id₁ (T.comp₁ f x)),
          ← B.assocInv_natural cγβ (B.id₂ uα) (B.id₂ (B.id₁ (T.comp₁ f x))), B.vcomp_assoc]
      congr 1
      have hP1 : B.vcomp (B.assocHom (B.comp₁ uγ uβ) (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x))))
          (B.vcomp (B.hcomp (B.assocInv uγ uβ (B.id₁ (T.comp₁ g x))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
            (B.assocInv uγ (B.comp₁ uβ (B.id₁ (T.comp₁ g x))) (B.comp₁ uα (B.id₁ (T.comp₁ f x))))) =
          B.vcomp (B.assocInv uγ uβ (B.comp₁ (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
            (B.hcomp (B.id₂ uγ) (B.assocHom uβ (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x))))) := by
        have hp := B.pentagon uγ uβ (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x)))
        have h1 := congrArg (fun t => B.vcomp (B.assocInv uγ uβ (B.comp₁ (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
          (B.vcomp t (B.vcomp (B.hcomp (B.assocInv uγ uβ (B.id₁ (T.comp₁ g x))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
            (B.assocInv uγ (B.comp₁ uβ (B.id₁ (T.comp₁ g x))) (B.comp₁ uα (B.id₁ (T.comp₁ f x))))))) hp
        simp only [B.vcomp_assoc] at h1
        rw [← B.vcomp_assoc (B.assocInv uγ uβ _) (B.assocHom uγ uβ _), B.assoc_inv_hom, B.id_vcomp,
            ← B.vcomp_assoc (B.hcomp (B.assocHom uγ uβ _) _), B.interchange, B.assoc_hom_inv,
            B.id_vcomp, B.hcomp_id, B.id_vcomp, B.assoc_hom_inv, B.vcomp_id] at h1
        exact h1.symm
      rw [B.hcomp_id uα (B.id₁ (T.comp₁ f x)),
          ← B.vcomp_assoc (B.assocHom (B.comp₁ uγ uβ) (B.id₁ (T.comp₁ g x)) _),
          ← B.vcomp_assoc (B.vcomp (B.assocHom (B.comp₁ uγ uβ) (B.id₁ (T.comp₁ g x)) _) _),
          B.vcomp_assoc (B.assocHom (B.comp₁ uγ uβ) (B.id₁ (T.comp₁ g x)) _), hP1, B.vcomp_assoc,
          B.interchange, B.id_vcomp, ← B.vcomp_assoc (B.assocHom uβ (B.id₁ (T.comp₁ g x)) _),
          B.assoc_hom_inv, B.id_vcomp,
          ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ uγ uβ)) (B.leftUnitorHom _)),
          ← B.hcomp_id uγ uβ,
          B.assocInv_natural (B.id₂ uγ) (B.id₂ uβ) (B.leftUnitorHom (B.comp₁ uα (B.id₁ (T.comp₁ f x)))),
          B.vcomp_assoc, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
          B.leftUnitor_hom_inv, B.hcomp_id, B.hcomp_id, B.vcomp_id]
      have hp2 := B.pentagon uγ uβ uα (B.id₁ (T.comp₁ f x))
      have h2 := congrArg (fun t => B.vcomp (B.assocInv (B.comp₁ uγ uβ) uα (B.id₁ (T.comp₁ f x)))
        (B.vcomp (B.assocInv uγ uβ (B.comp₁ uα (B.id₁ (T.comp₁ f x))))
          (B.vcomp t (B.vcomp (B.hcomp (B.assocInv uγ uβ uα) (B.id₂ (B.id₁ (T.comp₁ f x))))
            (B.vcomp (B.assocInv uγ (B.comp₁ uβ uα) (B.id₁ (T.comp₁ f x)))
              (B.hcomp (B.id₂ uγ) (B.assocInv uβ uα (B.id₁ (T.comp₁ f x))))))))) hp2
      simp only [B.vcomp_assoc] at h2
      rw [← B.vcomp_assoc (B.hcomp (B.assocHom uγ uβ uα) _), B.interchange, B.assoc_hom_inv,
          B.id_vcomp, B.hcomp_id, B.id_vcomp,
          ← B.vcomp_assoc (B.assocHom uγ (B.comp₁ uβ uα) _), B.assoc_hom_inv, B.id_vcomp,
          B.interchange, B.id_vcomp, B.assoc_hom_inv, B.hcomp_id, B.vcomp_id,
          ← B.vcomp_assoc (B.assocInv uγ uβ _), B.assoc_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (B.assocInv (B.comp₁ uγ uβ) uα _), B.assoc_inv_hom, B.id_vcomp] at h2
      exact h2
    simp only [B.vcomp_assoc]
    rw [hL]
    have hSpR : B.hcomp (B.id₂ uγ) (B.vcomp (B.hcomp cβα (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uβ uα (B.id₁ (T.comp₁ f x)))) =
        B.vcomp (B.hcomp (B.id₂ uγ) (B.hcomp cβα (B.id₂ (B.id₁ (T.comp₁ f x)))))
          (B.hcomp (B.id₂ uγ) (B.assocInv uβ uα (B.id₁ (T.comp₁ f x)))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSpR,
        ← B.vcomp_assoc (B.assocInv uγ uβα _),
        ← B.assocInv_natural (B.id₂ uγ) cβα (B.id₂ (B.id₁ (T.comp₁ f x)))]
    simp only [← B.vcomp_assoc]
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp]
    refine congrArg (fun m => B.vcomp (B.vcomp (B.hcomp m _) _) _) ?_
    have hB' := congrArg (fun t => B.vcomp t (B.assocInv uγ uβ uα)) hBicat
    simp only [B.vcomp_assoc] at hB' ⊢
    rw [B.assoc_hom_inv, B.vcomp_id] at hB'
    exact hB'
  map_leftUnitor {f g} α := st_hom2_ext T fun z x => by
    let B := T.hom z b
    let S := strictifyBicat B
    let uα := T.comp₂ α (T.id₂ x)
    let uid := T.comp₂ ((T.hom a b).id₁ g) (T.id₂ x)
    let cL : B.Hom2 (B.comp₁ uid uα) (T.comp₂ ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α) (T.id₂ x)) :=
      (gpsCompL₂_vcomp_hom T z a b ((T.hom a b).id₁ g) α).app x
    let idg : B.Hom2 (B.id₁ (T.comp₁ g x)) uid := (T.comp z a b).mapIdHom (g, x)
    have hBicat : B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
          (f := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, T.id₂ x)) (g := (α, T.id₂ x))
          ((T.hom a b).leftUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
        (B.vcomp cL (B.hcomp idg (B.id₂ uα))) = B.leftUnitorHom uα := by
      change B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
            (f := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, T.id₂ x)) (g := (α, T.id₂ x))
            ((T.hom a b).leftUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
          (B.vcomp (B.vcomp
              ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
                (f := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
                (g := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, T.id₂ x))
                ((T.hom a b).id₂ ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α), (T.hom z a).leftUnitorHom (T.id₂ x)))
              ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (g, x)) ((T.hom a b).id₁ g, T.id₂ x) (α, T.id₂ x)))
            (B.hcomp idg (B.id₂ uα))) = B.leftUnitorHom uα
      rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp z a b).mapHom2 _), ← (T.comp z a b).map_vcomp]
      have hPair : ((T.hom a b).prod (T.hom z a)).vcomp
          (a := (f, x)) (b := (g, x))
          (f := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
          (g := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, T.id₂ x))
          (h := (α, T.id₂ x))
          ((T.hom a b).leftUnitorHom α, (T.hom z a).id₂ (T.id₂ x))
          ((T.hom a b).id₂ ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α), (T.hom z a).leftUnitorHom (T.id₂ x)) =
          ((T.hom a b).prod (T.hom z a)).leftUnitorHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x) := by
        dsimp only [Bicategory.prod]
        exact Prod.ext ((T.hom a b).vcomp_id _) ((T.hom z a).id_vcomp _)
      rw [hPair]
      exact (T.comp z a b).map_leftUnitor (a := (f, x)) (b := (g, x)) (α, T.id₂ x)
    have hLUApp : ((((Bicategory.ofStrict2Cat ((st T).hom a b)).leftUnitorHom (y₂_st T α)).app z).app x) =
        B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x))) :=
      (st_eqToHom₂_app_app T _ z x).trans (s2_eqToHom₂_refl _ _)
    change B.vcomp
        (B.hcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
            (f := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, T.id₂ x)) (g := (α, T.id₂ x))
            ((T.hom a b).leftUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
            (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp (((stToFun_compHom T ((T.hom a b).id₁ g) α).app z).app x)
          (S.hcomp (((stToFun_idHom T g).app z).app x) (S.id₂ (.cons uα .nil)))) =
      ((((Bicategory.ofStrict2Cat ((st T).hom a b)).leftUnitorHom (y₂_st T α)).app z).app x)
    rw [hLUApp, stToFun_compHom_app, stToFun_idHom_app]
    change B.vcomp
        (B.hcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
            (f := ((T.hom a b).comp₁ ((T.hom a b).id₁ g) α, T.id₂ x)) (g := (α, T.id₂ x))
            ((T.hom a b).leftUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
            (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp (B.vcomp (B.hcomp cL (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uid uα (B.id₁ (T.comp₁ f x))))
          (S.hcomp (B.vcomp (B.hcomp idg (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.leftUnitorInv (B.id₁ (T.comp₁ g x))) : S.Hom2 .nil (.cons uid .nil))
            (S.id₂ (.cons uα .nil)))) =
      B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))
    have hL : B.vcomp (B.assocInv uid uα (B.id₁ (T.comp₁ f x)))
        (S.hcomp (B.vcomp (B.hcomp idg (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.leftUnitorInv (B.id₁ (T.comp₁ g x))) : S.Hom2 .nil (.cons uid .nil))
          (S.id₂ (.cons uα .nil))) =
        B.hcomp (B.vcomp (B.hcomp idg (B.id₂ uα)) (B.leftUnitorInv uα)) (B.id₂ (B.id₁ (T.comp₁ f x))) := by
      dsimp only [S, strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
      simp only [B.vcomp_assoc]
      have hSp : B.hcomp (B.vcomp (B.hcomp idg (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.leftUnitorInv (B.id₁ (T.comp₁ g x))))
          (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))) =
          B.vcomp (B.hcomp (B.hcomp idg (B.id₂ (B.id₁ (T.comp₁ g x)))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
            (B.hcomp (B.leftUnitorInv (B.id₁ (T.comp₁ g x))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x))))) := by
        rw [B.interchange, B.id_vcomp]
      rw [hSp]
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.assocHom uid (B.id₁ (T.comp₁ g x)) _),
          ← B.assoc_natural idg (B.id₂ (B.id₁ (T.comp₁ g x))) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))),
          B.hcomp_id (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x))), B.vcomp_assoc,
          ← B.vcomp_assoc (B.hcomp (B.id₂ uid) (B.leftUnitorHom _))]
      have hSw : B.vcomp (B.hcomp (B.id₂ uid) (B.leftUnitorHom (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
          (B.hcomp idg (B.id₂ (B.comp₁ (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))) =
          B.vcomp (B.hcomp idg (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))
            (B.hcomp (B.id₂ (B.id₁ (T.comp₁ g x))) (B.leftUnitorHom (B.comp₁ uα (B.id₁ (T.comp₁ f x))))) := by
        rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
      rw [hSw, B.vcomp_assoc,
          ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ (T.comp₁ g x))) (B.leftUnitorHom _)),
          B.triangle (B.id₁ (T.comp₁ g x)) (B.comp₁ uα (B.id₁ (T.comp₁ f x))),
          ← B.leftUnitor_id_eq_rightUnitor_id,
          ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom (B.id₁ (T.comp₁ g x))) _),
          B.interchange, B.leftUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
          ← B.vcomp_assoc (B.assocInv uid uα _), ← B.hcomp_id uα (B.id₁ (T.comp₁ f x)),
          ← B.assocInv_natural idg (B.id₂ uα) (B.id₂ (B.id₁ (T.comp₁ f x))), B.vcomp_assoc]
      have hSp2 : B.hcomp (B.vcomp (B.hcomp idg (B.id₂ uα)) (B.leftUnitorInv uα)) (B.id₂ (B.id₁ (T.comp₁ f x))) =
          B.vcomp (B.hcomp (B.hcomp idg (B.id₂ uα)) (B.id₂ (B.id₁ (T.comp₁ f x))))
            (B.hcomp (B.leftUnitorInv uα) (B.id₂ (B.id₁ (T.comp₁ f x)))) := by
        rw [B.interchange, B.id_vcomp]
      rw [hSp2]
      congr 1
      have h1 := B.leftUnitor_comp uα (B.id₁ (T.comp₁ f x))
      have h2 := congrArg (fun t => B.vcomp (B.hcomp (B.leftUnitorInv uα) (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp t (B.leftUnitorInv (B.comp₁ uα (B.id₁ (T.comp₁ f x)))))) h1.symm
      simp only [B.vcomp_assoc] at h2
      rw [← B.vcomp_assoc (B.hcomp (B.leftUnitorInv uα) _), B.interchange, B.leftUnitor_inv_hom,
          B.id_vcomp, B.hcomp_id, B.id_vcomp, B.leftUnitor_hom_inv, B.vcomp_id] at h2
      exact h2
    simp only [B.vcomp_assoc]
    rw [hL]
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        ← B.vcomp_assoc ((T.comp z a b).mapHom2 _),
        ← B.vcomp_assoc (B.vcomp ((T.comp z a b).mapHom2 _) _),
        B.vcomp_assoc ((T.comp z a b).mapHom2 _), hBicat, B.leftUnitor_hom_inv, B.hcomp_id]
  map_rightUnitor {f g} α := st_hom2_ext T fun z x => by
    let B := T.hom z b
    let S := strictifyBicat B
    let uα := T.comp₂ α (T.id₂ x)
    let uid := T.comp₂ ((T.hom a b).id₁ f) (T.id₂ x)
    let cR : B.Hom2 (B.comp₁ uα uid) (T.comp₂ ((T.hom a b).comp₁ α ((T.hom a b).id₁ f)) (T.id₂ x)) :=
      (gpsCompL₂_vcomp_hom T z a b α ((T.hom a b).id₁ f)).app x
    let idf : B.Hom2 (B.id₁ (T.comp₁ f x)) uid := (T.comp z a b).mapIdHom (f, x)
    have hBicat : B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
          (f := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), T.id₂ x)) (g := (α, T.id₂ x))
          ((T.hom a b).rightUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
        (B.vcomp cR (B.hcomp (B.id₂ uα) idf)) = B.rightUnitorHom uα := by
      change B.vcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
            (f := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), T.id₂ x)) (g := (α, T.id₂ x))
            ((T.hom a b).rightUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
          (B.vcomp (B.vcomp
              ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
                (f := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
                (g := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), T.id₂ x))
                ((T.hom a b).id₂ ((T.hom a b).comp₁ α ((T.hom a b).id₁ f)), (T.hom z a).leftUnitorHom (T.id₂ x)))
              ((T.comp z a b).mapCompHom (a := (f, x)) (b := (f, x)) (c := (g, x)) (α, T.id₂ x) ((T.hom a b).id₁ f, T.id₂ x)))
            (B.hcomp (B.id₂ uα) idf)) = B.rightUnitorHom uα
      rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp z a b).mapHom2 _), ← (T.comp z a b).map_vcomp]
      have hPair : ((T.hom a b).prod (T.hom z a)).vcomp
          (a := (f, x)) (b := (g, x))
          (f := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
          (g := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), T.id₂ x))
          (h := (α, T.id₂ x))
          ((T.hom a b).rightUnitorHom α, (T.hom z a).id₂ (T.id₂ x))
          ((T.hom a b).id₂ ((T.hom a b).comp₁ α ((T.hom a b).id₁ f)), (T.hom z a).leftUnitorHom (T.id₂ x)) =
          ((T.hom a b).prod (T.hom z a)).rightUnitorHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x) := by
        dsimp only [Bicategory.prod]
        exact Prod.ext ((T.hom a b).vcomp_id _) ((T.hom z a).id_vcomp _ |>.trans ((T.hom z a).leftUnitor_id_eq_rightUnitor_id x))
      rw [hPair]
      exact (T.comp z a b).map_rightUnitor (a := (f, x)) (b := (g, x)) (α, T.id₂ x)
    have hRUApp : ((((Bicategory.ofStrict2Cat ((st T).hom a b)).rightUnitorHom (y₂_st T α)).app z).app x) =
        B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x))) :=
      (st_eqToHom₂_app_app T _ z x).trans (s2_eqToHom₂_refl _ _)
    change B.vcomp
        (B.hcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
            (f := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), T.id₂ x)) (g := (α, T.id₂ x))
            ((T.hom a b).rightUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
            (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp (((stToFun_compHom T α ((T.hom a b).id₁ f)).app z).app x)
          (S.hcomp (S.id₂ (.cons uα .nil)) (((stToFun_idHom T f).app z).app x))) =
      ((((Bicategory.ofStrict2Cat ((st T).hom a b)).rightUnitorHom (y₂_st T α)).app z).app x)
    rw [hRUApp, stToFun_compHom_app, stToFun_idHom_app]
    change B.vcomp
        (B.hcomp ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
            (f := ((T.hom a b).comp₁ α ((T.hom a b).id₁ f), T.id₂ x)) (g := (α, T.id₂ x))
            ((T.hom a b).rightUnitorHom α, (T.hom z a).id₂ (T.id₂ x)))
            (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp (B.vcomp (B.hcomp cR (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.assocInv uα uid (B.id₁ (T.comp₁ f x))))
          (S.hcomp (S.id₂ (.cons uα .nil))
            (B.vcomp (B.hcomp idf (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.leftUnitorInv (B.id₁ (T.comp₁ f x))) : S.Hom2 .nil (.cons uid .nil)))) =
      B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f x)))
    have hR : S.hcomp (S.id₂ (.cons uα .nil))
        (B.vcomp (B.hcomp idf (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.leftUnitorInv (B.id₁ (T.comp₁ f x))) : S.Hom2 .nil (.cons uid .nil)) =
        B.hcomp (B.id₂ uα) (B.vcomp (B.hcomp idf (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.leftUnitorInv (B.id₁ (T.comp₁ f x)))) :=
      s2_hcomp_id_single B uα _
    rw [hR]
    have hSp : B.hcomp (B.id₂ uα) (B.vcomp (B.hcomp idf (B.id₂ (B.id₁ (T.comp₁ f x)))) (B.leftUnitorInv (B.id₁ (T.comp₁ f x)))) =
        B.vcomp (B.hcomp (B.id₂ uα) (B.hcomp idf (B.id₂ (B.id₁ (T.comp₁ f x)))))
          (B.hcomp (B.id₂ uα) (B.leftUnitorInv (B.id₁ (T.comp₁ f x)))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hSp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv uα uid _),
        ← B.assocInv_natural (B.id₂ uα) idf (B.id₂ (B.id₁ (T.comp₁ f x)))]
    have hTri : B.vcomp (B.assocInv uα (B.id₁ (T.comp₁ f x)) (B.id₁ (T.comp₁ f x)))
        (B.hcomp (B.id₂ uα) (B.leftUnitorInv (B.id₁ (T.comp₁ f x)))) =
        B.hcomp (B.rightUnitorInv uα) (B.id₂ (B.id₁ (T.comp₁ f x))) := by
      have h1 := B.triangle uα (B.id₁ (T.comp₁ f x))
      have h2 := congrArg (fun t => B.vcomp (B.hcomp (B.rightUnitorInv uα) (B.id₂ (B.id₁ (T.comp₁ f x))))
        (B.vcomp t (B.vcomp (B.assocInv uα (B.id₁ (T.comp₁ f x)) (B.id₁ (T.comp₁ f x)))
          (B.hcomp (B.id₂ uα) (B.leftUnitorInv (B.id₁ (T.comp₁ f x))))))) h1
      simp only [B.vcomp_assoc] at h2
      rw [← B.vcomp_assoc (B.assocHom uα _ _), B.assoc_hom_inv, B.id_vcomp,
          B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.vcomp_id,
          ← B.vcomp_assoc (B.hcomp (B.rightUnitorInv uα) _), B.interchange, B.rightUnitor_inv_hom,
          B.id_vcomp, B.hcomp_id, B.id_vcomp] at h2
      exact h2.symm
    rw [B.vcomp_assoc, hTri, B.interchange, B.id_vcomp,
        B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
        ← B.vcomp_assoc ((T.comp z a b).mapHom2 _),
        ← B.vcomp_assoc (B.vcomp ((T.comp z a b).mapHom2 _) _),
        B.vcomp_assoc ((T.comp z a b).mapHom2 _), hBicat, B.rightUnitor_hom_inv, B.hcomp_id]

end Y2NatCompAndToFun

end TriDHTT
