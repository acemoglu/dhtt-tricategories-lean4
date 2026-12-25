/-
  GPS Coherence — Forward Associativity Modification (`ωFwd / ωFwdInv` and `ωFwd_nat`).
  Split from `GPSCoherenceFwd.lean` (frozen) to keep builds fast and modular.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSCoherenceFwd

set_option autoImplicit false

namespace TriDHTT

/-! ### Section 1: 5-edge and 6-edge Conjugation & Strictification Helpers -/

private def r5Hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3)
    (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0))))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) :=
  C.hcomp (C.id₂ f1) (r4Hom C f2 f3 f4 f5)

private def r5Inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3)
    (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) :=
  C.hcomp (C.id₂ f1) (r4Inv C f2 f3 f4 f5)

private theorem r5_inv_hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3)
    (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Inv C f1 f2 f3 f4 f5) (r5Hom C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) := by
  dsimp only [r5Hom, r5Inv]
  rw [C.interchange, C.id_vcomp, r4_inv_hom, C.hcomp_id]

private theorem r5_hom_inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3)
    (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Hom C f1 f2 f3 f4 f5) (r5Inv C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) := by
  dsimp only [r5Hom, r5Inv]
  rw [C.interchange, C.id_vcomp, r4_hom_inv, C.hcomp_id]

private def r6Hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0)))))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 f6))))) :=
  C.hcomp (C.id₂ f1) (r5Hom C f2 f3 f4 f5 f6)

private def r6Inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 f6)))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0))))))) :=
  C.hcomp (C.id₂ f1) (r5Inv C f2 f3 f4 f5 f6)

private theorem r6_inv_hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.vcomp (r6Inv C f1 f2 f3 f4 f5 f6) (r6Hom C f1 f2 f3 f4 f5 f6) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0))))))) := by
  dsimp only [r6Hom, r6Inv]
  rw [C.interchange, C.id_vcomp, r5_inv_hom, C.hcomp_id]

private theorem r6_hom_inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.vcomp (r6Hom C f1 f2 f3 f4 f5 f6) (r6Inv C f1 f2 f3 f4 f5 f6) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 f6))))) := by
  dsimp only [r6Hom, r6Inv]
  rw [C.interchange, C.id_vcomp, r5_hom_inv, C.hcomp_id]

private theorem evalMapHom_r2 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (a1 : B.Hom w1 w2) (a2 : B.Hom w0 w1) :
    C.vcomp (P.mapHom2 (r2Hom B a1 a2)) (evalMapHom P (.cons a1 (.cons a2 .nil))) =
      C.vcomp (P.mapCompHom a1 a2) (r2Hom C (P.mapHom a1) (P.mapHom a2)) := by
  dsimp only [r2Hom, evalMapHom, BicatPath1.eval₁]
  have hNat := P.mapComp_natural (B.id₂ a1) (B.rightUnitorHom a2)
  rw [P.map_id₂] at hNat
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, P.map_rightUnitor]

private theorem evalMapInv_r2 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (a1 : B.Hom w1 w2) (a2 : B.Hom w0 w1) :
    C.vcomp (evalMapInv P (.cons a1 (.cons a2 .nil))) (P.mapHom2 (r2Inv B a1 a2)) =
      C.vcomp (r2Inv C (P.mapHom a1) (P.mapHom a2)) (P.mapCompInv a1 a2) := by
  have h1 := evalMapHom_r2 P a1 a2
  have hPre := congrArg (fun w => C.vcomp (r2Inv C (P.mapHom a1) (P.mapHom a2))
    (C.vcomp (P.mapCompInv a1 a2) (C.vcomp w (C.vcomp (evalMapInv P (.cons a1 (.cons a2 .nil)))
      (P.mapHom2 (r2Inv B a1 a2)))))) h1
  simp only [C.vcomp_assoc] at hPre
  rw [← C.vcomp_assoc (evalMapHom P (.cons a1 (.cons a2 .nil))), evalMap_hom_inv, C.id_vcomp,
      ← P.map_vcomp, r2_hom_inv, P.map_id₂, C.vcomp_id,
      ← C.vcomp_assoc (P.mapCompInv a1 a2), P.mapComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (r2Inv C _ _), r2_inv_hom, C.id_vcomp] at hPre
  exact hPre.symm

private theorem evalMapHom_r3 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 : B.Obj} (b1 : B.Hom w2 w3) (b2 : B.Hom w1 w2) (b3 : B.Hom w0 w1) :
    C.vcomp (P.mapHom2 (r3Hom B b1 b2 b3)) (evalMapHom P (.cons b1 (.cons b2 (.cons b3 .nil)))) =
      C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
        (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))
          (r3Hom C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))) := by
  change C.vcomp (P.mapHom2 (B.hcomp (B.id₂ b1) (r2Hom B b2 b3)))
      (C.vcomp (P.mapCompHom b1 (B.comp₁ b2 (B.comp₁ b3 (B.id₁ w0))))
        (C.hcomp (C.id₂ (P.mapHom b1)) (evalMapHom P (.cons b2 (.cons b3 .nil))))) = _
  have hNat := P.mapComp_natural (B.id₂ b1) (r2Hom B b2 b3)
  rw [P.map_id₂] at hNat
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, evalMapHom_r2 P b2 b3]
  change _ = C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
      (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))
        (C.hcomp (C.id₂ (P.mapHom b1)) (r2Hom C (P.mapHom b2) (P.mapHom b3))))
  rw [C.interchange, C.id_vcomp]

theorem strictifyMap_lift32 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 w4 : B.Obj}
    {b1 : B.Hom w3 w4} {b2 : B.Hom w2 w3} {b3 : B.Hom w0 w2}
    {a1 : B.Hom w1 w4} {a2 : B.Hom w0 w1}
    (m : B.Hom2 (B.comp₁ b1 (B.comp₁ b2 b3)) (B.comp₁ a1 a2)) :
    (strictifyMap P).mapHom2 (lift32 B m) =
      lift32 C (C.vcomp (P.mapCompInv a1 a2)
        (C.vcomp (P.mapHom2 m)
          (C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
            (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))))) := by
  change C.vcomp (evalMapInv P (.cons a1 (.cons a2 .nil)))
      (C.vcomp (P.mapHom2 (B.vcomp (r2Inv B a1 a2) (B.vcomp m (r3Hom B b1 b2 b3))))
        (evalMapHom P (.cons b1 (.cons b2 (.cons b3 .nil))))) =
    C.vcomp (r2Inv C (P.mapHom a1) (P.mapHom a2))
      (C.vcomp (C.vcomp (P.mapCompInv a1 a2)
        (C.vcomp (P.mapHom2 m)
          (C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
            (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3)))))
        (r3Hom C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3)))
  rw [P.map_vcomp, P.map_vcomp]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapInv P _), evalMapInv_r2 P a1 a2]
  simp only [C.vcomp_assoc]
  rw [evalMapHom_r3 P b1 b2 b3]

/-- General right-whiskering of `lift32 C m` by any path `q : BicatPath1 C w0 w1`. -/
private theorem s2_hcomp_lift32_id_q (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    {s3 : C.Hom w4 w5} {s2 : C.Hom w3 w4} {s1 : C.Hom w1 w3}
    {t2 : C.Hom w2 w5} {t1 : C.Hom w1 w2}
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (q : BicatPath1 C w0 w1) :
    (strictifyBicat C).hcomp (lift32 C m) ((strictifyBicat C).id₂ q) =
      C.vcomp (C.assocHom t2 t1 q.eval₁)
        (C.vcomp (C.hcomp m (C.id₂ q.eval₁))
          (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) q.eval₁)
            (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 q.eval₁)))) := by
  have hStepT : BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) q =
      C.vcomp (C.assocHom t2 t1 q.eval₁) (C.hcomp (r2Hom C t2 t1) (C.id₂ q.eval₁)) := by
    dsimp only [r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle t1 q.eval₁]
    exact C.assoc_natural (C.id₂ t2) (C.rightUnitorHom t1) (C.id₂ q.eval₁)
  have hStepS : BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) q =
      C.vcomp (C.hcomp (C.id₂ s3) (C.assocHom s2 s1 q.eval₁))
        (C.vcomp (C.assocHom s3 (C.comp₁ s2 s1) q.eval₁)
          (C.hcomp (r3Hom C s3 s2 s1) (C.id₂ q.eval₁))) := by
    dsimp only [r3Hom, BicatPath1.evalCompHom]
    rw [C.triangle s1 q.eval₁]
    have hInner := C.assoc_natural (C.id₂ s2) (C.rightUnitorHom s1) (C.id₂ q.eval₁)
    have hL := C.assoc_natural (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.id₂ q.eval₁)
    rw [hInner, ← C.id_vcomp (C.id₂ s3), ← C.interchange, C.vcomp_assoc, hL, C.id_vcomp]
  have hStepSInv : BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) q =
      C.vcomp (C.hcomp (r3Inv C s3 s2 s1) (C.id₂ q.eval₁))
        (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) q.eval₁)
          (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 q.eval₁))) := by
    apply bicat_cancel_left_inv C
      (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) q)
      (BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) q)
      (BicatPath1.evalComp_inv_hom C _ _)
    rw [BicatPath1.evalComp_hom_inv, hStepS]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (r3Hom C s3 s2 s1) _), C.interchange, r3_hom_inv, C.id_vcomp,
        C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.assocHom s3 (C.comp₁ s2 s1) q.eval₁), C.assoc_hom_inv, C.id_vcomp,
        C.interchange, C.id_vcomp, C.assoc_hom_inv, C.hcomp_id]
  change C.vcomp (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) q)
      (C.vcomp (C.hcomp (lift32 C m) (C.id₂ q.eval₁))
        (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) q)) = _
  rw [hStepT, hStepSInv]
  dsimp only [lift32]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (r2Hom C t2 t1) _), C.interchange, C.id_vcomp,
      ← C.vcomp_assoc (r2Hom C t2 t1), r2_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.vcomp m (r3Hom C s3 s2 s1)) _), C.interchange, C.id_vcomp,
      C.vcomp_assoc m, r3_hom_inv, C.vcomp_id]

private theorem r3_conj_hcomp_lift32_id (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    {s3 : C.Hom w4 w5} {s2 : C.Hom w3 w4} {s1 : C.Hom w1 w3}
    {t2 : C.Hom w2 w5} {t1 : C.Hom w1 w2}
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (α : C.Hom w0 w1) :
    C.vcomp (r3Hom C t2 t1 α)
      (C.vcomp ((strictifyBicat C).hcomp (lift32 C m) ((strictifyBicat C).id₂ (.cons α .nil)))
        (r4Inv C s3 s2 s1 α)) =
      C.vcomp (C.assocHom t2 t1 α)
        (C.vcomp (C.hcomp m (C.id₂ α))
          (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) α)
            (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 α)))) := by
  rw [s2_hcomp_lift32_id_q C m (.cons α .nil)]
  dsimp only [r3Hom, r4Inv, r3Inv, r2Hom, r2Inv, BicatPath1.eval₁]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) (C.rightUnitorHom α))),
      C.assoc_natural (C.id₂ t2) (C.id₂ t1) (C.rightUnitorHom α),
      C.hcomp_id t2 t1, C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ t2 t1)) (C.rightUnitorHom α)),
      C.interchange, C.id_vcomp, C.vcomp_id,
      ← C.vcomp_id m, ← C.id_vcomp (C.rightUnitorHom α), ← C.interchange,
      C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ s3 (C.comp₁ s2 s1))) (C.rightUnitorHom α)),
      ← C.hcomp_id s3 (C.comp₁ s2 s1),
      C.assocInv_natural (C.id₂ s3) (C.id₂ (C.comp₁ s2 s1)) (C.rightUnitorHom α),
      C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ (C.comp₁ s2 s1)) (C.rightUnitorHom α))),
      C.interchange, C.id_vcomp,
      ← C.hcomp_id s2 s1,
      C.assocInv_natural (C.id₂ s2) (C.id₂ s1) (C.rightUnitorHom α),
      C.interchange, C.id_vcomp, C.vcomp_assoc, C.interchange, C.id_vcomp,
      C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.hcomp_id,
      C.vcomp_id, C.hcomp_id s2 s1, C.hcomp_id s3 (C.comp₁ s2 s1), C.vcomp_id]

private theorem r5_conj_hcomp_lift32_id3 (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 w7 : C.Obj}
    {s3 : C.Hom w6 w7} {s2 : C.Hom w5 w6} {s1 : C.Hom w3 w5}
    {t2 : C.Hom w4 w7} {t1 : C.Hom w3 w4}
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (a : C.Hom w2 w3) (b : C.Hom w1 w2) (c : C.Hom w0 w1) :
    C.vcomp (r5Hom C t2 t1 a b c)
      (C.vcomp ((strictifyBicat C).hcomp (lift32 C m)
          ((strictifyBicat C).id₂ (.cons a (.cons b (.cons c .nil)))))
        (r6Inv C s3 s2 s1 a b c)) =
      C.vcomp (C.assocHom t2 t1 (C.comp₁ a (C.comp₁ b c)))
        (C.vcomp (C.hcomp m (C.id₂ (C.comp₁ a (C.comp₁ b c))))
          (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) (C.comp₁ a (C.comp₁ b c)))
            (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 (C.comp₁ a (C.comp₁ b c)))))) := by
  rw [s2_hcomp_lift32_id_q C m (.cons a (.cons b (.cons c .nil)))]
  dsimp only [r5Hom, r4Hom, r6Inv, r5Inv, r4Inv, BicatPath1.eval₁]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) (r3Hom C a b c))),
      C.assoc_natural (C.id₂ t2) (C.id₂ t1) (r3Hom C a b c),
      C.hcomp_id t2 t1, C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ t2 t1)) (r3Hom C a b c)),
      C.interchange, C.id_vcomp, C.vcomp_id,
      ← C.vcomp_id m, ← C.id_vcomp (r3Hom C a b c), ← C.interchange,
      C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ s3 (C.comp₁ s2 s1))) (r3Hom C a b c)),
      ← C.hcomp_id s3 (C.comp₁ s2 s1),
      C.assocInv_natural (C.id₂ s3) (C.id₂ (C.comp₁ s2 s1)) (r3Hom C a b c),
      C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ (C.comp₁ s2 s1)) (r3Hom C a b c))),
      C.interchange, C.id_vcomp,
      ← C.hcomp_id s2 s1,
      C.assocInv_natural (C.id₂ s2) (C.id₂ s1) (r3Hom C a b c),
      C.interchange, C.id_vcomp, C.vcomp_assoc, C.interchange, C.id_vcomp,
      C.interchange, C.id_vcomp, r3_hom_inv, C.hcomp_id, C.hcomp_id,
      C.vcomp_id, C.hcomp_id s2 s1, C.hcomp_id s3 (C.comp₁ s2 s1), C.vcomp_id]

private theorem r5_conj_hcomp_id_lift32_id (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (e : C.Hom w5 w6)
    {s3 : C.Hom w4 w5} {s2 : C.Hom w3 w4} {s1 : C.Hom w1 w3}
    {t2 : C.Hom w2 w5} {t1 : C.Hom w1 w2}
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (α : C.Hom w0 w1) :
    C.vcomp (r4Hom C e t2 t1 α)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e .nil))
          ((strictifyBicat C).hcomp (lift32 C m) ((strictifyBicat C).id₂ (.cons α .nil))))
        (r5Inv C e s3 s2 s1 α)) =
      C.hcomp (C.id₂ e)
        (C.vcomp (C.assocHom t2 t1 α)
          (C.vcomp (C.hcomp m (C.id₂ α))
            (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) α)
              (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 α))))) := by
  rw [s2_hcomp_id_single]
  dsimp only [r4Hom, r5Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  exact congrArg (C.hcomp (C.id₂ e)) (r3_conj_hcomp_lift32_id C m α)

private theorem r6_conj_hcomp_id3_lift32 (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 w7 : C.Obj}
    (e1 : C.Hom w6 w7) (e2 : C.Hom w5 w6) (e3 : C.Hom w4 w5)
    {s3 : C.Hom w3 w4} {s2 : C.Hom w2 w3} {s1 : C.Hom w0 w2}
    {t2 : C.Hom w1 w4} {t1 : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1)) :
    C.vcomp (r5Hom C e1 e2 e3 t2 t1)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e1 (.cons e2 (.cons e3 .nil))))
          (lift32 C m))
        (r6Inv C e1 e2 e3 s3 s2 s1)) =
      C.hcomp (C.id₂ e1) (C.hcomp (C.id₂ e2) (C.hcomp (C.id₂ e3) m)) := by
  have hL : (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e1 (.cons e2 (.cons e3 .nil))))
      (lift32 C m) =
      C.hcomp (C.id₂ e1) (C.hcomp (C.id₂ e2)
        ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e3 .nil)) (lift32 C m))) := by
    have h1 := s2_hcomp_id_single C e1
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e2 (.cons e3 .nil))) (lift32 C m))
    have h2 := s2_hcomp_id_single C e2
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e3 .nil)) (lift32 C m))
    have hA1 := (strictifyBicat C).hcomp_assoc
      ((strictifyBicat C).id₂ (.cons e1 .nil))
      ((strictifyBicat C).id₂ (.cons e2 (.cons e3 .nil))) (lift32 C m)
    change (strictifyBicat C).vcomp ((strictifyBicat C).id₂ _) _ =
      (strictifyBicat C).vcomp _ ((strictifyBicat C).id₂ _) at hA1
    rw [(strictifyBicat C).id_vcomp, (strictifyBicat C).vcomp_id] at hA1
    have hA2 := (strictifyBicat C).hcomp_assoc
      ((strictifyBicat C).id₂ (.cons e2 .nil))
      ((strictifyBicat C).id₂ (.cons e3 .nil)) (lift32 C m)
    change (strictifyBicat C).vcomp ((strictifyBicat C).id₂ _) _ =
      (strictifyBicat C).vcomp _ ((strictifyBicat C).id₂ _) at hA2
    rw [(strictifyBicat C).id_vcomp, (strictifyBicat C).vcomp_id] at hA2
    rw [(strictifyBicat C).hcomp_id (.cons e1 .nil) (.cons e2 (.cons e3 .nil))] at hA1
    rw [(strictifyBicat C).hcomp_id (.cons e2 .nil) (.cons e3 .nil)] at hA2
    exact hA1.trans (h1.trans (congrArg (C.hcomp (C.id₂ e1)) (hA2.trans h2)))
  rw [hL]
  dsimp only [r5Hom, r4Hom, r6Inv, r5Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
      C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  exact congrArg (C.hcomp (C.id₂ e1)) (congrArg (C.hcomp (C.id₂ e2)) (r4_conj_hcomp_id_lift32 C e3 m))

private theorem r6_conj_hcomp_id2_lift2_id2 (C : Bicategory) {w0 w1 w2 w3 w4 w4' w5 w6 : C.Obj}
    (e1 : C.Hom w5 w6) (e2 : C.Hom w4 w5)
    {u : C.Hom w3 w4} {v : C.Hom w2 w3} {u' : C.Hom w4' w4} {v' : C.Hom w2 w4'}
    (w : C.Hom w1 w2) (z : C.Hom w0 w1)
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    C.vcomp (r6Hom C e1 e2 u' v' w z)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e1 (.cons e2 .nil)))
          ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w (.cons z .nil)))))
        (r6Inv C e1 e2 u v w z)) =
      C.hcomp (C.id₂ e1) (C.hcomp (C.id₂ e2)
        (C.vcomp (C.assocHom u' v' (C.comp₁ w z))
          (C.vcomp (C.hcomp m (C.id₂ (C.comp₁ w z)))
            (C.assocInv u v (C.comp₁ w z))))) := by
  have hL : (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e1 (.cons e2 .nil)))
      ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w (.cons z .nil)))) =
      C.hcomp (C.id₂ e1) (C.hcomp (C.id₂ e2)
        ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w (.cons z .nil))))) := by
    have h1 := s2_hcomp_id_single C e1
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons e2 .nil))
        ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w (.cons z .nil)))))
    have h2 := s2_hcomp_id_single C e2
      ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w (.cons z .nil))))
    have hA := (strictifyBicat C).hcomp_assoc
      ((strictifyBicat C).id₂ (.cons e1 .nil))
      ((strictifyBicat C).id₂ (.cons e2 .nil))
      ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w (.cons z .nil))))
    change (strictifyBicat C).vcomp ((strictifyBicat C).id₂ _) _ =
      (strictifyBicat C).vcomp _ ((strictifyBicat C).id₂ _) at hA
    rw [(strictifyBicat C).id_vcomp, (strictifyBicat C).vcomp_id] at hA
    rw [(strictifyBicat C).hcomp_id (.cons e1 .nil) (.cons e2 .nil)] at hA
    exact hA.trans (h1.trans (congrArg (C.hcomp (C.id₂ e1)) h2))
  rw [hL]
  dsimp only [r6Hom, r5Hom, r6Inv, r5Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
      C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  exact congrArg (C.hcomp (C.id₂ e1)) (congrArg (C.hcomp (C.id₂ e2)) (r4_conj_hcomp_lift2_id2 C w z m))

/-! ### Section 2: Raw 3-cells `ωFwdRawInv` and `ωFwdRaw` in `diagramGray (gpsDiagData T)` -/

/-- Raw 2-cell source of `ωFwd`: `(binCompRaw h g ⊗ y₁ f) • binCompRaw (h⊗g) f`,
transported along `Diag1Cell.comp_assoc`. -/
def ωFwdRawSrc (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    Diag2Cell (y₁ T (T.comp₁ (T.comp₁ h g) f)) ((y₁ T h).comp ((y₁ T g).comp (y₁ T f))) :=
  s2TransportHom ((diagramGray (gpsDiagData T)).hom a d) rfl
    (Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) (y₁ T f)).symm
    ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp (binCompRaw T (T.comp₁ h g) f))

/-- Raw 2-cell target of `ωFwd`: `(y₁ h ⊗ binCompRaw g f) • binCompRaw h (g⊗f) • y₂ (assoc₂ h g f)`. -/
def ωFwdRawTgt (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    Diag2Cell (y₁ T (T.comp₁ (T.comp₁ h g) f)) ((y₁ T h).comp ((y₁ T g).comp (y₁ T f))) :=
  (Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)).vcomp
    ((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f)))

private def assocSrcIdHom (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.id₂ (T.comp₁ (T.comp₁ h g) f))
           (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.id₂ f)) :=
  (T.hom a d).vcomp (T.comp₃ ((T.comp b c d).mapIdHom (h, g)) (T.id₃ (T.id₂ f)))
    ((T.comp a b d).mapIdHom (T.comp₁ h g, f))

private def assocTgtIdHom (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    T.Hom₃ (T.id₂ (T.comp₁ h (T.comp₁ g f)))
           (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.id₂ f))) :=
  (T.hom a d).vcomp (T.comp₃ (T.id₃ (T.id₂ h)) ((T.comp a b c).mapIdHom (g, f)))
    ((T.comp a c d).mapIdHom (h, T.comp₁ g f))

private theorem gpsCompL2_natHom_assoc (T : GPSTricategory) (z : T.Obj) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    let B := T.hom z d
    B.vcomp
      (B.hcomp (T.comp₃ (assocTgtIdHom T h g f) (T.id₃ α))
        (B.id₂ (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))
      ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α) =
    B.vcomp
      (T.comp2NatR (T.assoc₂ h g f) (T.assoc₂ h g f)
        (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.id₂ f))
        (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.id₂ f))) α
        ((T.assoc a b c d).toFun.natHom (a := ((h, g), f)) (b := ((h, g), f))
          ((T.id₂ h, T.id₂ g), T.id₂ f)))
      (B.hcomp (B.id₂ (T.comp₂ (T.assoc₂ h g f) (T.id₂ y)))
        (T.comp₃ (assocSrcIdHom T h g f) (T.id₃ α))) := by
  let B := T.hom z d
  let Ba := T.hom a d
  let Bz := T.hom z a
  have hNatId :
      Ba.vcomp (Ba.hcomp (assocTgtIdHom T h g f) (Ba.id₂ (T.assoc₂ h g f)))
        (Ba.vcomp (Ba.leftUnitorInv (T.assoc₂ h g f)) (Ba.rightUnitorHom (T.assoc₂ h g f))) =
      Ba.vcomp ((T.assoc a b c d).toFun.natHom (a := ((h, g), f)) (b := ((h, g), f))
          ((T.id₂ h, T.id₂ g), T.id₂ f))
        (Ba.hcomp (Ba.id₂ (T.assoc₂ h g f)) (assocSrcIdHom T h g f)) := by
    have h0 := (T.assoc a b c d).toFun.nat_id ((h, g), f)
    have hL : (((T.comp a c d).comp
        (((Pseudofunctor.id (T.hom c d)).prod (T.comp a b c)).comp
          (Pseudofunctor.prodAssoc (T.hom c d) (T.hom b c) (T.hom a b)))).mapIdHom ((h, g), f)) =
        assocTgtIdHom T h g f := by
      dsimp only [assocTgtIdHom, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
        Pseudofunctor.prodAssoc, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
      rw [(T.comp a b c).map_id₂, (T.hom a c).id_vcomp, (T.hom c d).id_vcomp]
    have hR : (((T.comp a b d).comp ((T.comp b c d).prod (Pseudofunctor.id (T.hom a b)))).mapIdHom ((h, g), f)) =
        assocSrcIdHom T h g f := by
      dsimp only [assocSrcIdHom, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
        GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [hL, hR] at h0
    exact h0
  dsimp only [B, gpsCompL₂, psNatWhiskerL, fixLeft₂, Pseudofunctor.fixLeft,
    GPSTricategoryData.comp2NatR, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  let P := (T.hom a d).prod (T.hom z a)
  let eL : P.Hom (T.comp₁ (T.comp₁ h g) f, x) (T.comp₁ h (T.comp₁ g f), x) := (T.assoc₂ h g f, T.id₂ x)
  let eR : P.Hom (T.comp₁ (T.comp₁ h g) f, y) (T.comp₁ h (T.comp₁ g f), y) := (T.assoc₂ h g f, T.id₂ y)
  let t1 : P.Hom (T.comp₁ h (T.comp₁ g f), x) (T.comp₁ h (T.comp₁ g f), y) := (T.id₂ (T.comp₁ h (T.comp₁ g f)), α)
  let t2 : P.Hom (T.comp₁ h (T.comp₁ g f), x) (T.comp₁ h (T.comp₁ g f), y) := (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.id₂ f)), α)
  let s1 : P.Hom (T.comp₁ (T.comp₁ h g) f, x) (T.comp₁ (T.comp₁ h g) f, y) := (T.id₂ (T.comp₁ (T.comp₁ h g) f), α)
  let s2 : P.Hom (T.comp₁ (T.comp₁ h g) f, x) (T.comp₁ (T.comp₁ h g) f, y) := (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.id₂ f), α)
  have hNatInv := (T.comp z a d).mapCompInv_natural ((assocTgtIdHom T h g f, Bz.id₂ α) : P.Hom2 t1 t2) (P.id₂ eL)
  have hIdL : (T.comp z a d).mapHom2 (P.id₂ eL) = (T.hom z d).id₂ ((T.comp z a d).mapHom eL) :=
    (T.comp z a d).map_id₂ eL
  rw [hIdL] at hNatInv
  have hNatHom := (T.comp z a d).mapComp_natural (P.id₂ eR) ((assocSrcIdHom T h g f, Bz.id₂ α) : P.Hom2 s1 s2)
  have hIdR : (T.comp z a d).mapHom2 (P.id₂ eR) = (T.hom z d).id₂ ((T.comp z a d).mapHom eR) :=
    (T.comp z a d).map_id₂ eR
  rw [hIdR] at hNatHom
  erw [← (T.hom z d).vcomp_assoc, hNatInv, (T.hom z d).vcomp_assoc, (T.hom z d).vcomp_assoc,
      (T.hom z d).vcomp_assoc, ← hNatHom,
      ← (T.hom z d).vcomp_assoc ((T.comp z a d).mapHom2 _), ← (T.hom z d).vcomp_assoc ((T.comp z a d).mapHom2 _),
      ← (T.comp z a d).map_vcomp, ← (T.comp z a d).map_vcomp]
  refine congrArg (fun t => (T.hom z d).vcomp ((T.comp z a d).mapCompInv t2 eL)
    ((T.hom z d).vcomp ((T.comp z a d).mapHom2 t) ((T.comp z a d).mapCompHom eR s1))) ?_
  refine Prod.ext ?_ ?_
  · exact hNatId
  · change Bz.vcomp (Bz.hcomp (Bz.id₂ α) (Bz.id₂ (T.id₂ x))) (Bz.vcomp (Bz.rightUnitorInv α) (Bz.leftUnitorHom α)) =
      Bz.vcomp (Bz.vcomp (Bz.rightUnitorInv α) (Bz.leftUnitorHom α)) (Bz.hcomp (Bz.id₂ (T.id₂ y)) (Bz.id₂ α))
    rw [Bz.hcomp_id, Bz.hcomp_id, Bz.id_vcomp, Bz.vcomp_id]

/-! ### Private helpers for Section 2 -/

/-- Helper: transport `Strict2Mod` along an equality of target `Strict2PsNat`s. -/
def s2Mod_of_tgtEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η₁ η₂ : Strict2PsNat F G} (h : η₁ = η₂) (m : Strict2Mod θ η₁) :
    Strict2Mod θ η₂ :=
  h ▸ m

theorem s2Mod_of_tgtEq_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η₁ η₂ : Strict2PsNat F G} (h : η₁ = η₂) (m : Strict2Mod θ η₁) (x : A.Obj) :
    (s2Mod_of_tgtEq h m).app x =
      B.vcomp (B.eqToHom₂ (congrArg (fun p => p.app x) h)) (m.app x) := by
  cases h
  exact (B.id_vcomp (m.app x)).symm

/-- Generic perturbation helper for `Diag3Cell` whose target is `s2TransportHom D rfl hG η`. -/
def diag3_of_transportTgt {Δ : DiagData} {a b : Δ.Obj}
    {F G₁ G₂ : Diag1Cell Δ a b} (hG : G₂ = G₁)
    (θ : Diag2Cell F G₂) (η : Diag2Cell F G₁)
    (Φ : ∀ z, Strict2Mod (θ.app z) ((s2TransportHom ((diagramGray Δ).hom a b) rfl hG η).app z))
    (hPert : ∀ {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj),
      let S := Δ.K b z'
      S.vcomp
        (S.hcomp ((Φ z').app ((Δ.D a k).mapObj x)) (S.id₂ ((F.nat k).app x)))
        ((θ.nat k).app x) =
      S.vcomp
        (((s2TransportHom ((diagramGray Δ).hom a b) rfl hG η).nat k).app x)
        (S.hcomp (S.id₂ ((G₂.nat k).app x)) ((Δ.D b k).mapHom2 ((Φ z).app x)))) :
    Diag3Cell θ (s2TransportHom ((diagramGray Δ).hom a b) rfl hG η) where
  app := Φ
  pert k := Strict2Mod.ext (hPert k)

private theorem r4_conj_hcomp_id2_lift2_w (C : Bicategory)
    {a b b' c d e : C.Obj}
    (u1 : C.Hom d e) (u2 : C.Hom c d) {u3 : C.Hom b c} {u4 : C.Hom b' c} {v3 : C.Hom a b} {v4 : C.Hom a b'}
    (m : C.Hom2 (C.comp₁ u3 v3) (C.comp₁ u4 v4)) :
    let S := strictifyBicat C
    C.vcomp (r4Hom C u1 u2 u4 v4)
      (C.vcomp
        ((S.hcomp (S.id₂ (.cons u1 (.cons u2 .nil))) (lift2 C m) :
            S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons v3 .nil))))
                   (.cons u1 (.cons u2 (.cons u4 (.cons v4 .nil))))))
        (r4Inv C u1 u2 u3 v3)) =
    C.hcomp (C.id₂ u1) (C.hcomp (C.id₂ u2) m) := by
  let S := strictifyBicat C
  have hSplit :
      (S.hcomp (S.id₂ (.cons u1 (.cons u2 .nil))) (lift2 C m) :
        S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons v3 .nil))))
               (.cons u1 (.cons u2 (.cons u4 (.cons v4 .nil))))) =
      (S.hcomp (S.id₂ (.cons u1 .nil))
        (S.hcomp (S.id₂ (.cons u2 .nil)) (lift2 C m) :
          S.Hom2 (.cons u2 (.cons u3 (.cons v3 .nil)))
                 (.cons u2 (.cons u4 (.cons v4 .nil)))) :
        S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons v3 .nil))))
               (.cons u1 (.cons u2 (.cons u4 (.cons v4 .nil))))) := by
    have hA := S.hcomp_assoc (S.id₂ (.cons u1 .nil)) (S.id₂ (.cons u2 .nil)) (lift2 C m)
    rw [S.hcomp_id] at hA
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at hA
    rw [S.id_vcomp, S.vcomp_id] at hA
    exact hA
  change C.vcomp (r4Hom C u1 u2 u4 v4)
    (C.vcomp (S.hcomp (S.id₂ (.cons u1 (.cons u2 .nil))) (lift2 C m) :
        S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons v3 .nil))))
               (.cons u1 (.cons u2 (.cons u4 (.cons v4 .nil)))))
      (r4Inv C u1 u2 u3 v3)) = _
  rw [hSplit, s2_hcomp_id_single C u1]
  dsimp only [r4Hom, r4Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, r3_conj_hcomp_id_lift2 C u2 m]

private theorem s2_lift32_nat_of_bicat_w (C : Bicategory)
    {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : C.Obj}
    {s1 : C.Hom x0 x1} {s2 : C.Hom x1 x2} {s3 : C.Hom x2 x3}
    {s1' : C.Hom y0 y1} {s2' : C.Hom y1 y2} {s3' : C.Hom y2 y3}
    {t1 : C.Hom x0 x4} {t2 : C.Hom x4 x3}
    {t1' : C.Hom y0 y4} {t2' : C.Hom y4 y3}
    {α : C.Hom x0 y0} {β1 : C.Hom x4 y4} {β2 : C.Hom x1 y1} {β3 : C.Hom x2 y2} {γ : C.Hom x3 y3}
    (m₁ : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (m₂ : C.Hom2 (C.comp₁ s3' (C.comp₁ s2' s1')) (C.comp₁ t2' t1'))
    (tNat1 : C.Hom2 (C.comp₁ t1' α) (C.comp₁ β1 t1))
    (tNat2 : C.Hom2 (C.comp₁ t2' β1) (C.comp₁ γ t2))
    (sNat1 : C.Hom2 (C.comp₁ s1' α) (C.comp₁ β2 s1))
    (sNat2 : C.Hom2 (C.comp₁ s2' β2) (C.comp₁ β3 s2))
    (sNat3 : C.Hom2 (C.comp₁ s3' β3) (C.comp₁ γ s3))
    (hBicat :
      C.vcomp (C.assocHom γ t2 t1)
        (C.vcomp (C.hcomp tNat2 (C.id₂ t1))
          (C.vcomp (C.assocInv t2' β1 t1)
            (C.vcomp (C.hcomp (C.id₂ t2') tNat1)
              (C.vcomp (C.assocHom t2' t1' α)
                (C.hcomp m₂ (C.id₂ α)))))) =
      C.vcomp (C.hcomp (C.id₂ γ) m₁)
        (C.vcomp (C.assocHom γ s3 (C.comp₁ s2 s1))
          (C.vcomp (C.hcomp sNat3 (C.id₂ (C.comp₁ s2 s1)))
            (C.vcomp (C.assocInv s3' β3 (C.comp₁ s2 s1))
              (C.vcomp (C.hcomp (C.id₂ s3')
                (C.vcomp (C.assocHom β3 s2 s1)
                  (C.vcomp (C.hcomp sNat2 (C.id₂ s1))
                    (C.vcomp (C.assocInv s2' β2 s1)
                      (C.vcomp (C.hcomp (C.id₂ s2') sNat1)
                        (C.assocHom s2' s1' α))))))
                (C.assocHom s3' (C.comp₁ s2' s1') α)))))) :
    let S := strictifyBicat C
    (S.vcomp
      (S.vcomp
        (S.hcomp (lift2 C tNat2) (S.id₂ (.cons t1 .nil)) :
          S.Hom2 (.cons t2' (.cons β1 (.cons t1 .nil))) (.cons γ (.cons t2 (.cons t1 .nil))))
        (S.hcomp (S.id₂ (.cons t2' .nil)) (lift2 C tNat1) :
          S.Hom2 (.cons t2' (.cons t1' (.cons α .nil))) (.cons t2' (.cons β1 (.cons t1 .nil)))))
      (S.hcomp (lift32 C m₂) (S.id₂ (.cons α .nil)) :
        S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons t2' (.cons t1' (.cons α .nil)))) :
      S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil))))
             (.cons γ (.cons t2 (.cons t1 .nil)))) =
    (S.vcomp
      (S.hcomp (S.id₂ (.cons γ .nil)) (lift32 C m₁) :
        S.Hom2 (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil)))) (.cons γ (.cons t2 (.cons t1 .nil))))
      (S.vcomp
        (S.hcomp (lift2 C sNat3) (S.id₂ (.cons s2 (.cons s1 .nil))) :
          S.Hom2 (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil)))) (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil)))))
        (S.vcomp
          (S.hcomp (S.id₂ (.cons s3' .nil)) (S.hcomp (lift2 C sNat2) (S.id₂ (.cons s1 .nil))) :
            S.Hom2 (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil)))) (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil)))))
          (S.hcomp (S.id₂ (.cons s3' (.cons s2' .nil))) (lift2 C sNat1) :
            S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil))))))) :
      S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil))))
             (.cons γ (.cons t2 (.cons t1 .nil)))) := by
  let S := strictifyBicat C
  let pL1 : S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil))))
      (.cons t2' (.cons t1' (.cons α .nil))) :=
    S.hcomp (lift32 C m₂) (S.id₂ (.cons α .nil))
  let pL2 : S.Hom2 (.cons t2' (.cons t1' (.cons α .nil)))
      (.cons t2' (.cons β1 (.cons t1 .nil))) :=
    S.hcomp (S.id₂ (.cons t2' .nil)) (lift2 C tNat1)
  let pL3 : S.Hom2 (.cons t2' (.cons β1 (.cons t1 .nil)))
      (.cons γ (.cons t2 (.cons t1 .nil))) :=
    S.hcomp (lift2 C tNat2) (S.id₂ (.cons t1 .nil))
  let pR1 : S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil))))
      (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil)))) :=
    S.hcomp (S.id₂ (.cons s3' (.cons s2' .nil))) (lift2 C sNat1)
  let pR2 : S.Hom2 (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil))))
      (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil)))) :=
    S.hcomp (S.id₂ (.cons s3' .nil)) (S.hcomp (lift2 C sNat2) (S.id₂ (.cons s1 .nil)))
  let pR3 : S.Hom2 (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil))))
      (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil)))) :=
    S.hcomp (lift2 C sNat3) (S.id₂ (.cons s2 (.cons s1 .nil)))
  let pR4 : S.Hom2 (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil))))
      (.cons γ (.cons t2 (.cons t1 .nil))) :=
    S.hcomp (S.id₂ (.cons γ .nil)) (lift32 C m₁)
  apply bicat_cancel_left_inv C (r3Inv C γ t2 t1) (r3Hom C γ t2 t1) (r3_inv_hom C γ t2 t1)
  apply bicat_cancel_right_inv C (r4Inv C s3' s2' s1' α) (r4Hom C s3' s2' s1' α) (r4_inv_hom C s3' s2' s1' α)
  have hL :
      C.vcomp (r3Hom C γ t2 t1)
        (C.vcomp (S.vcomp (S.vcomp pL3 pL2) pL1) (r4Inv C s3' s2' s1' α)) =
      C.vcomp
        (C.vcomp (C.assocHom γ t2 t1)
          (C.vcomp (C.hcomp tNat2 (C.id₂ t1))
            (C.vcomp (C.assocInv t2' β1 t1)
              (C.vcomp (C.hcomp (C.id₂ t2') tNat1)
                (C.vcomp (C.assocHom t2' t1' α)
                  (C.hcomp m₂ (C.id₂ α)))))))
        (C.vcomp (C.assocInv s3' (C.comp₁ s2' s1') α)
          (C.hcomp (C.id₂ s3') (C.assocInv s2' s1' α))) := by
    change C.vcomp (r3Hom C γ t2 t1)
        (C.vcomp (C.vcomp (C.vcomp pL3 pL2) pL1) (r4Inv C s3' s2' s1' α)) = _
    calc C.vcomp (r3Hom C γ t2 t1)
          (C.vcomp (C.vcomp (C.vcomp pL3 pL2) pL1) (r4Inv C s3' s2' s1' α))
        = C.vcomp (C.vcomp (r3Hom C γ t2 t1) (C.vcomp pL3 (r3Inv C t2' β1 t1)))
            (C.vcomp (C.vcomp (r3Hom C t2' β1 t1) (C.vcomp pL2 (r3Inv C t2' t1' α)))
              (C.vcomp (r3Hom C t2' t1' α) (C.vcomp pL1 (r4Inv C s3' s2' s1' α)))) := by
          simp only [C.vcomp_assoc]
          rw [← C.vcomp_assoc (r3Inv C t2' β1 t1) (r3Hom C t2' β1 t1), r3_inv_hom, C.id_vcomp,
              ← C.vcomp_assoc (r3Inv C t2' t1' α) (r3Hom C t2' t1' α), r3_inv_hom, C.id_vcomp]
      _ = _ := by
          rw [r3_conj_hcomp_lift2_id C t1 tNat2,
              r3_conj_hcomp_id_lift2 C t2' tNat1,
              r3_conj_hcomp_lift32_id C m₂ α]
          simp only [C.vcomp_assoc]
  have hR :
      C.vcomp (r3Hom C γ t2 t1)
        (C.vcomp (S.vcomp pR4 (S.vcomp pR3 (S.vcomp pR2 pR1))) (r4Inv C s3' s2' s1' α)) =
      C.vcomp (C.hcomp (C.id₂ γ) m₁)
        (C.vcomp (C.assocHom γ s3 (C.comp₁ s2 s1))
          (C.vcomp (C.hcomp sNat3 (C.id₂ (C.comp₁ s2 s1)))
            (C.vcomp (C.assocInv s3' β3 (C.comp₁ s2 s1))
              (C.hcomp (C.id₂ s3')
                (C.vcomp (C.assocHom β3 s2 s1)
                  (C.vcomp (C.hcomp sNat2 (C.id₂ s1))
                    (C.vcomp (C.assocInv s2' β2 s1)
                      (C.hcomp (C.id₂ s2') sNat1)))))))) := by
    change C.vcomp (r3Hom C γ t2 t1)
        (C.vcomp (C.vcomp pR4 (C.vcomp pR3 (C.vcomp pR2 pR1))) (r4Inv C s3' s2' s1' α)) = _
    calc C.vcomp (r3Hom C γ t2 t1)
          (C.vcomp (C.vcomp pR4 (C.vcomp pR3 (C.vcomp pR2 pR1))) (r4Inv C s3' s2' s1' α))
        = C.vcomp (C.vcomp (r3Hom C γ t2 t1) (C.vcomp pR4 (r4Inv C γ s3 s2 s1)))
            (C.vcomp (C.vcomp (r4Hom C γ s3 s2 s1) (C.vcomp pR3 (r4Inv C s3' β3 s2 s1)))
              (C.vcomp (C.vcomp (r4Hom C s3' β3 s2 s1) (C.vcomp pR2 (r4Inv C s3' s2' β2 s1)))
                (C.vcomp (r4Hom C s3' s2' β2 s1) (C.vcomp pR1 (r4Inv C s3' s2' s1' α))))) := by
          simp only [C.vcomp_assoc]
          rw [← C.vcomp_assoc (r4Inv C γ s3 s2 s1) (r4Hom C γ s3 s2 s1), r4_inv_hom, C.id_vcomp,
              ← C.vcomp_assoc (r4Inv C s3' β3 s2 s1) (r4Hom C s3' β3 s2 s1), r4_inv_hom, C.id_vcomp,
              ← C.vcomp_assoc (r4Inv C s3' s2' β2 s1) (r4Hom C s3' s2' β2 s1), r4_inv_hom, C.id_vcomp]
      _ = _ := by
          dsimp only [pR1, pR2, pR3, pR4]
          have hR1 := r4_conj_hcomp_id2_lift2_w C s3' s2' sNat1
          rw [r4_conj_hcomp_id_lift32 C γ m₁,
              r4_conj_hcomp_lift2_id2 C s2 s1 sNat3,
              r4_conj_hcomp_id_lift2_id C s3' s1 sNat2,
              hR1]
          simp only [C.vcomp_assoc]
          refine congrArg (C.vcomp _) (congrArg (C.vcomp _) (congrArg (C.vcomp _) (congrArg (C.vcomp _) ?_)))
          rw [C.interchange, C.id_vcomp, C.vcomp_assoc, C.vcomp_assoc]
  rw [C.vcomp_assoc (r3Hom C γ t2 t1), C.vcomp_assoc (r3Hom C γ t2 t1)]
  change C.vcomp (r3Hom C γ t2 t1) (C.vcomp (S.vcomp (S.vcomp pL3 pL2) pL1) (r4Inv C s3' s2' s1' α)) =
    C.vcomp (r3Hom C γ t2 t1) (C.vcomp (S.vcomp pR4 (S.vcomp pR3 (S.vcomp pR2 pR1))) (r4Inv C s3' s2' s1' α))
  rw [hL, hR, hBicat]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp _) (congrArg (C.vcomp _) (congrArg (C.vcomp _) (congrArg (C.vcomp _) ?_)))
  rw [← C.vcomp_assoc (C.assocHom s3' (C.comp₁ s2' s1') α) (C.assocInv s3' (C.comp₁ s2' s1') α),
      C.assoc_hom_inv, C.id_vcomp,
      C.interchange, C.id_vcomp,
      C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc,
      C.assoc_hom_inv, C.vcomp_id]

/-- Bicategorical naturality for `ωFwdRawAppInv0`: relates `T.pent_nat (id h) (id g) (id f) α`
to the strictified component naturality of `ωFwdRawTgt` and `ωFwdRawSrc`. -/
private theorem ωFwdRawAppInv0_bicat (T : GPSTricategory) (z : T.Obj) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    let B := T.hom z d
    let α0 := T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α
    let β1 := T.comp₂ (T.id₂ (T.comp₁ h g)) (T.comp₂ (T.id₂ f) α)
    let β2 := T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α
    let β3 := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
    let γ := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
    let s1 := T.comp₂ (T.assoc₂ h g f) (T.id₂ x)
    let s2 := T.assoc₂ h (T.comp₁ g f) x
    let s3 := T.comp₂ (T.id₂ h) (T.assoc₂ g f x)
    let s1' := T.comp₂ (T.assoc₂ h g f) (T.id₂ y)
    let s2' := T.assoc₂ h (T.comp₁ g f) y
    let s3' := T.comp₂ (T.id₂ h) (T.assoc₂ g f y)
    let t1 := T.assoc₂ (T.comp₁ h g) f x
    let t2 := T.assoc₂ h g (T.comp₁ f x)
    let t1' := T.assoc₂ (T.comp₁ h g) f y
    let t2' := T.assoc₂ h g (T.comp₁ f y)
    let tNat1 : B.Hom2 (B.comp₁ t1' α0) (B.comp₁ β1 t1) :=
      (gpsBinAssocPsNat T z (T.comp₁ h g) f).natHom α
    let tNat2 : B.Hom2 (B.comp₁ t2' β1) (B.comp₁ γ t2) :=
      (gpsBinAssocPsNat T z h g).natHom (T.comp₂ (T.id₂ f) α)
    let sNat1 : B.Hom2 (B.comp₁ s1' α0) (B.comp₁ β2 s1) :=
      (gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α
    let sNat2 : B.Hom2 (B.comp₁ s2' β2) (B.comp₁ β3 s2) :=
      (gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α
    let sNat3 : B.Hom2 (B.comp₁ s3' β3) (B.comp₁ γ s3) :=
      T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
        (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
        (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
        ((gpsBinAssocPsNat T z g f).natHom α)
    B.vcomp (B.assocHom γ t2 t1)
      (B.vcomp (B.hcomp tNat2 (B.id₂ t1))
        (B.vcomp (B.assocInv t2' β1 t1)
          (B.vcomp (B.hcomp (B.id₂ t2') tNat1)
            (B.vcomp (B.assocHom t2' t1' α0)
              (B.hcomp (T.pentHom h g f y) (B.id₂ α0)))))) =
    B.vcomp (B.hcomp (B.id₂ γ) (T.pentHom h g f x))
      (B.vcomp (B.assocHom γ s3 (B.comp₁ s2 s1))
        (B.vcomp (B.hcomp sNat3 (B.id₂ (B.comp₁ s2 s1)))
          (B.vcomp (B.assocInv s3' β3 (B.comp₁ s2 s1))
            (B.vcomp (B.hcomp (B.id₂ s3')
              (B.vcomp (B.assocHom β3 s2 s1)
                (B.vcomp (B.hcomp sNat2 (B.id₂ s1))
                  (B.vcomp (B.assocInv s2' β2 s1)
                    (B.vcomp (B.hcomp (B.id₂ s2') sNat1)
                      (B.assocHom s2' s1' α0))))))
              (B.assocHom s3' (B.comp₁ s2' s1') α0))))) := by
  let B := T.hom z d
  let α0 := T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α
  let β1 := T.comp₂ (T.id₂ (T.comp₁ h g)) (T.comp₂ (T.id₂ f) α)
  let β2 := T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α
  let β3 := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
  let γ := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
  let s1 := T.comp₂ (T.assoc₂ h g f) (T.id₂ x)
  let s2 := T.assoc₂ h (T.comp₁ g f) x
  let s3 := T.comp₂ (T.id₂ h) (T.assoc₂ g f x)
  let s1' := T.comp₂ (T.assoc₂ h g f) (T.id₂ y)
  let s2' := T.assoc₂ h (T.comp₁ g f) y
  let s3' := T.comp₂ (T.id₂ h) (T.assoc₂ g f y)
  let t1 := T.assoc₂ (T.comp₁ h g) f x
  let t2 := T.assoc₂ h g (T.comp₁ f x)
  let t1' := T.assoc₂ (T.comp₁ h g) f y
  let t2' := T.assoc₂ h g (T.comp₁ f y)
  let u0 := T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.id₂ f)) α
  let u1 := T.comp₂ (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.id₂ f))) α
  let u2 := T.comp₂ (T.id₂ h) (T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ f)) α)
  let mF1 : B.Hom2 α0 (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ h g)) (T.id₂ f)) α) :=
    T.comp₃ ((T.comp a b d).mapIdHom (T.comp₁ h g, f)) (T.id₃ α)
  let mF2 : B.Hom2 (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ h g)) (T.id₂ f)) α) u0 :=
    T.comp₃ (T.comp₃ ((T.comp b c d).mapIdHom (h, g)) (T.id₃ (T.id₂ f))) (T.id₃ α)
  let mF : B.Hom2 α0 u0 := T.comp₃ (assocSrcIdHom T h g f) (T.id₃ α)
  have hmF : mF = B.vcomp mF2 mF1 := by
    dsimp only [mF, mF2, mF1, assocSrcIdHom, B,
      GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [← (T.comp z a d).map_vcomp]
    refine congrArg (T.comp z a d).mapHom2 ?_
    exact Prod.ext rfl ((T.hom z a).id_vcomp _).symm
  let mG1 : B.Hom2 β2 (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ (T.comp₁ g f))) α) :=
    T.comp₃ ((T.comp a c d).mapIdHom (h, T.comp₁ g f)) (T.id₃ α)
  let mG2 : B.Hom2 (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ (T.comp₁ g f))) α) u1 :=
    T.comp₃ (T.comp₃ (T.id₃ (T.id₂ h)) ((T.comp a b c).mapIdHom (g, f))) (T.id₃ α)
  let mG : B.Hom2 β2 u1 := T.comp₃ (assocTgtIdHom T h g f) (T.id₃ α)
  have hmG : mG = B.vcomp mG2 mG1 := by
    dsimp only [mG, mG2, mG1, assocTgtIdHom, B,
      GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [← (T.comp z a d).map_vcomp]
    refine congrArg (T.comp z a d).mapHom2 ?_
    exact Prod.ext rfl ((T.hom z a).id_vcomp _).symm
  let mB1 : B.Hom2 β1 (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.comp₂ (T.id₂ f) α)) :=
    gpsBinSrcIsoHom T z h g (T.comp₂ (T.id₂ f) α)
  let mB3 : B.Hom2 β3 u2 :=
    T.comp₃ (T.id₃ (T.id₂ h)) (gpsBinSrcIsoHom T z g f α)
  have ht1_slide :
      B.vcomp ((T.assoc z a b d).toFun.natHom
          (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
          ((T.comp₂ (T.id₂ h) (T.id₂ g), T.id₂ f), α))
        (B.hcomp (B.id₂ t1') mF) =
      B.vcomp (B.hcomp mB1 (B.id₂ t1))
        ((gpsBinAssocPsNat T z (T.comp₁ h g) f).natHom α) := by
    have hNat := ((T.assoc z a b d).toFun.nat_naturality
      (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
      (f₁ := ((T.id₂ (T.comp₁ h g), T.id₂ f), α))
      (f₂ := ((T.comp₂ (T.id₂ h) (T.id₂ g), T.id₂ f), α))
      (((T.comp b c d).mapIdHom (h, g), T.id₃ (T.id₂ f)), T.id₃ α)).symm
    have hNat' :
        B.vcomp ((T.assoc z a b d).toFun.natHom
            (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
            ((T.comp₂ (T.id₂ h) (T.id₂ g), T.id₂ f), α))
          (B.hcomp (B.id₂ t1') mF2) =
        B.vcomp (B.hcomp mB1 (B.id₂ t1))
          ((T.assoc z a b d).toFun.natHom
            (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
            ((T.id₂ (T.comp₁ h g), T.id₂ f), α)) :=
      hNat.trans (congrArg (fun (u : (T.hom z b).Hom2 (T.comp₂ (T.id₂ f) α) (T.comp₂ (T.id₂ f) α)) =>
        (T.hom z d).vcomp ((T.hom z d).hcomp ((T.comp z b d).mapHom2
            (a := (T.comp₁ h g, T.comp₁ f x)) (b := (T.comp₁ h g, T.comp₁ f y))
            (f := (T.id₂ (T.comp₁ h g), T.comp₂ (T.id₂ f) α))
            (g := (T.comp₂ (T.id₂ h) (T.id₂ g), T.comp₂ (T.id₂ f) α))
            ((T.comp b c d).mapIdHom (h, g), u)) ((T.hom z d).id₂ t1))
          ((T.assoc z a b d).toFun.natHom
            (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
            ((T.id₂ (T.comp₁ h g), T.id₂ f), α)))
        ((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, y)) (T.id₂ f, α)))
    calc B.vcomp ((T.assoc z a b d).toFun.natHom
            (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
            ((T.comp₂ (T.id₂ h) (T.id₂ g), T.id₂ f), α))
          (B.hcomp (B.id₂ t1') mF)
        = B.vcomp
            (B.vcomp ((T.assoc z a b d).toFun.natHom
                (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
                ((T.comp₂ (T.id₂ h) (T.id₂ g), T.id₂ f), α))
              (B.hcomp (B.id₂ t1') mF2))
            (B.hcomp (B.id₂ t1') mF1) := by
          have hDist : B.hcomp (B.id₂ t1') (B.vcomp mF2 mF1) =
              B.vcomp (B.hcomp (B.id₂ t1') mF2) (B.hcomp (B.id₂ t1') mF1) :=
            ((B.interchange (B.id₂ t1') (B.id₂ t1') mF2 mF1).trans
              (congrArg (fun u => B.hcomp u _) (B.id_vcomp _))).symm
          rw [hmF, hDist, ← B.vcomp_assoc]
      _ = B.vcomp (B.hcomp mB1 (B.id₂ t1))
            (B.vcomp ((T.assoc z a b d).toFun.natHom
                (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y))
                ((T.id₂ (T.comp₁ h g), T.id₂ f), α))
              (B.hcomp (B.id₂ t1') mF1)) := by
          rw [hNat', B.vcomp_assoc]
      _ = _ := rfl
  have hs2_slide :
      B.vcomp ((T.assoc z a c d).toFun.natHom
          (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
          ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α))
        (B.hcomp (B.id₂ s2') mG) =
      B.vcomp (B.hcomp mB3 (B.id₂ s2))
        ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α) := by
    have hNat := ((T.assoc z a c d).toFun.nat_naturality
      (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
      (f₁ := ((T.id₂ h, T.id₂ (T.comp₁ g f)), α))
      (f₂ := ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α))
      ((T.id₃ (T.id₂ h), (T.comp a b c).mapIdHom (g, f)), T.id₃ α)).symm
    have hNat' :
        B.vcomp ((T.assoc z a c d).toFun.natHom
            (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
            ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α))
          (B.hcomp (B.id₂ s2') mG2) =
        B.vcomp (B.hcomp mB3 (B.id₂ s2))
          ((T.assoc z a c d).toFun.natHom
            (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
            ((T.id₂ h, T.id₂ (T.comp₁ g f)), α)) := hNat
    calc B.vcomp ((T.assoc z a c d).toFun.natHom
            (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
            ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α))
          (B.hcomp (B.id₂ s2') mG)
        = B.vcomp
            (B.vcomp ((T.assoc z a c d).toFun.natHom
                (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
                ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α))
              (B.hcomp (B.id₂ s2') mG2))
            (B.hcomp (B.id₂ s2') mG1) := by
          have hDist : B.hcomp (B.id₂ s2') (B.vcomp mG2 mG1) =
              B.vcomp (B.hcomp (B.id₂ s2') mG2) (B.hcomp (B.id₂ s2') mG1) :=
            ((B.interchange (B.id₂ s2') (B.id₂ s2') mG2 mG1).trans
              (congrArg (fun u => B.hcomp u _) (B.id_vcomp _))).symm
          rw [hmG, hDist, ← B.vcomp_assoc]
      _ = B.vcomp (B.hcomp mB3 (B.id₂ s2))
            (B.vcomp ((T.assoc z a c d).toFun.natHom
                (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
                ((T.id₂ h, T.id₂ (T.comp₁ g f)), α))
              (B.hcomp (B.id₂ s2') mG1)) := by
          rw [hNat', B.vcomp_assoc]
      _ = _ := rfl
  have hs3_slide :
      B.vcomp
        (T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
          (T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ f)) α)
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
          ((T.assoc z a b c).toFun.natHom
            (a := ((g, f), x)) (b := ((g, f), y))
            ((T.id₂ g, T.id₂ f), α)))
        (B.hcomp (B.id₂ s3') mB3) =
      T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
        (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
        (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
        ((gpsBinAssocPsNat T z g f).natHom α) := by
    let P := T.comp z c d
    dsimp only [GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, B, s3', mB3, GPSTricategoryData.id₃]
    simp only [(T.hom z d).vcomp_assoc]
    refine congrArg ((T.hom z d).vcomp _) ?_
    have hNatC := (P.mapComp_natural
      (a := (h, T.comp₁ (T.comp₁ g f) x)) (b := (h, T.comp₁ (T.comp₁ g f) y)) (c := (h, T.comp₁ g (T.comp₁ f y)))
      (f₁ := (T.id₂ h, T.comp₂ (T.id₂ (T.comp₁ g f)) α)) (f₂ := (T.id₂ h, T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ f)) α))
      (g₁ := (T.id₂ h, T.assoc₂ g f y)) (g₂ := (T.id₂ h, T.assoc₂ g f y))
      ((T.hom c d).id₂ (T.id₂ h), (T.hom z c).id₂ (T.assoc₂ g f y))
      ((T.hom c d).id₂ (T.id₂ h), gpsBinSrcIsoHom T z g f α)).symm
    rw [P.map_id₂] at hNatC
    refine (congrArg ((T.hom z d).vcomp _) hNatC).trans ?_
    rw [← (T.hom z d).vcomp_assoc, ← P.map_vcomp]
    refine congrArg (fun q => (T.hom z d).vcomp (P.mapHom2 q) _) ?_
    exact Prod.ext
      (by
        change (T.hom c d).vcomp _ ((T.hom c d).hcomp ((T.hom c d).id₂ (T.id₂ h)) ((T.hom c d).id₂ (T.id₂ h))) = _
        rw [(T.hom c d).hcomp_id, (T.hom c d).vcomp_id])
      rfl
  have hPent := congrArg (fun q => B.vcomp q (B.hcomp (B.id₂ (T.pentSrc h g f y)) mF))
    (T.pent_nat (T.id₂ h) (T.id₂ g) (T.id₂ f) α)
  have hRHS_eq :
      B.vcomp
        (B.vcomp (T.pentTgtNat (T.id₂ h) (T.id₂ g) (T.id₂ f) α)
          (B.hcomp (T.pentHom h g f y) (B.id₂ u0)))
        (B.hcomp (B.id₂ (T.pentSrc h g f y)) mF) =
      B.vcomp (B.assocHom γ t2 t1)
        (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z h g).natHom (T.comp₂ (T.id₂ f) α)) (B.id₂ t1))
          (B.vcomp (B.assocInv t2' β1 t1)
            (B.vcomp (B.hcomp (B.id₂ t2') ((gpsBinAssocPsNat T z (T.comp₁ h g) f).natHom α))
              (B.vcomp (B.assocHom t2' t1' α0)
                (B.hcomp (T.pentHom h g f y) (B.id₂ α0)))))) := by
    have hSwap :
        B.vcomp (B.hcomp (T.pentHom h g f y) (B.id₂ u0))
          (B.hcomp (B.id₂ (T.pentSrc h g f y)) mF) =
        B.vcomp (B.hcomp (B.id₂ (T.pentTgt h g f y)) mF)
          (B.hcomp (T.pentHom h g f y) (B.id₂ α0)) := by
      rw [B.interchange, B.interchange, B.vcomp_id, B.id_vcomp, B.id_vcomp, B.vcomp_id]
    rw [B.vcomp_assoc, hSwap, ← B.vcomp_assoc]
    dsimp only [GPSTricategoryData.pentTgtNat, GPSTricategoryData.pentTgt, B,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
    rw [(T.hom z d).vcomp_assoc, (T.hom z d).vcomp_assoc, (T.hom z d).vcomp_assoc,
        (T.hom z d).vcomp_assoc, (T.hom z d).vcomp_assoc]
    refine congrArg ((T.hom z d).vcomp _) ?_
    have hA1 := (B.assoc_natural (B.id₂ t2') (B.id₂ t1') mF).symm
    rw [B.hcomp_id] at hA1
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).assocHom t2' t1' u0) ((T.hom z d).hcomp ((T.hom z d).id₂ ((T.hom z d).comp₁ t2' t1')) mF), hA1]
    let baHgfNat : (T.hom z d).Hom2 ((T.hom z d).comp₁ t1' α0) ((T.hom z d).comp₁ β1 t1) :=
      (gpsBinAssocPsNat T z (T.comp₁ h g) f).natHom α
    have ht1_slide' : (T.hom z d).vcomp ((T.assoc z a b d).toFun.natHom (a := ((T.comp₁ h g, f), x)) (b := ((T.comp₁ h g, f), y)) ((T.comp₂ (T.id₂ h) (T.id₂ g), T.id₂ f), α)) ((T.hom z d).hcomp ((T.hom z d).id₂ t1') mF) =
        (T.hom z d).vcomp ((T.hom z d).hcomp mB1 ((T.hom z d).id₂ t1)) baHgfNat := ht1_slide
    rw [(T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ t2') _),
        ← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ t2') _) ((T.hom z d).hcomp ((T.hom z d).id₂ t2') ((T.hom z d).hcomp ((T.hom z d).id₂ t1') mF)),
        (T.hom z d).interchange, (T.hom z d).id_vcomp, ht1_slide']
    have hDist2 : (T.hom z d).hcomp ((T.hom z d).id₂ t2') ((T.hom z d).vcomp ((T.hom z d).hcomp mB1 ((T.hom z d).id₂ t1)) baHgfNat) =
        (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ t2') ((T.hom z d).hcomp mB1 ((T.hom z d).id₂ t1))) ((T.hom z d).hcomp ((T.hom z d).id₂ t2') baHgfNat) :=
      (((T.hom z d).interchange ((T.hom z d).id₂ t2') ((T.hom z d).id₂ t2') ((T.hom z d).hcomp mB1 ((T.hom z d).id₂ t1)) baHgfNat).trans
        (congrArg (fun u => (T.hom z d).hcomp u _) ((T.hom z d).id_vcomp _))).symm
    refine (congrArg ((T.hom z d).vcomp _) (congrArg ((T.hom z d).vcomp _)
      ((congrArg (fun u => (T.hom z d).vcomp u _) hDist2).trans ((T.hom z d).vcomp_assoc _ _ _)))).trans ?_
    have hA2 := (B.assocInv_natural (B.id₂ t2') mB1 (B.id₂ t1)).symm
    have hA2' : (T.hom z d).vcomp ((T.hom z d).assocInv t2' (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.comp₂ (T.id₂ f) α)) t1)
        ((T.hom z d).hcomp ((T.hom z d).id₂ t2') ((T.hom z d).hcomp mB1 ((T.hom z d).id₂ t1))) =
        (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).hcomp ((T.hom z d).id₂ t2') mB1) ((T.hom z d).id₂ t1))
          ((T.hom z d).assocInv t2' β1 t1) := hA2
    have hEnd : (T.hom z d).vcomp
        ((T.hom z d).hcomp ((T.assoc z b c d).toFun.natHom (a := ((h, g), T.comp₁ f x)) (b := ((h, g), T.comp₁ f y)) ((T.id₂ h, T.id₂ g), T.comp₂ (T.id₂ f) α)) ((T.hom z d).id₂ t1))
        ((T.hom z d).vcomp ((T.hom z d).assocInv t2' (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.comp₂ (T.id₂ f) α)) t1)
          ((T.hom z d).hcomp ((T.hom z d).id₂ t2') ((T.hom z d).hcomp mB1 ((T.hom z d).id₂ t1)))) =
        (T.hom z d).vcomp
          ((T.hom z d).hcomp ((gpsBinAssocPsNat T z h g).natHom (T.comp₂ (T.id₂ f) α)) ((T.hom z d).id₂ t1))
          ((T.hom z d).assocInv t2' β1 t1) := by
      rw [hA2', ← (T.hom z d).vcomp_assoc, (T.hom z d).interchange, (T.hom z d).id_vcomp]
      rfl
    calc (T.hom z d).vcomp _ ((T.hom z d).vcomp _ ((T.hom z d).vcomp _ _))
        = (T.hom z d).vcomp
            ((T.hom z d).vcomp ((T.hom z d).hcomp ((T.assoc z b c d).toFun.natHom (a := ((h, g), T.comp₁ f x)) (b := ((h, g), T.comp₁ f y)) ((T.id₂ h, T.id₂ g), T.comp₂ (T.id₂ f) α)) ((T.hom z d).id₂ t1))
              ((T.hom z d).vcomp ((T.hom z d).assocInv t2' (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.comp₂ (T.id₂ f) α)) t1)
                ((T.hom z d).hcomp ((T.hom z d).id₂ t2') ((T.hom z d).hcomp mB1 ((T.hom z d).id₂ t1)))))
            ((T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ t2') baHgfNat)
              ((T.hom z d).vcomp ((T.hom z d).assocHom t2' t1' α0)
                ((T.hom z d).hcomp (T.pentHom h g f y) ((T.hom z d).id₂ α0)))) := by
          simp only [(T.hom z d).vcomp_assoc]; rfl
      _ = _ := by
          exact (congrArg (fun u => (T.hom z d).vcomp u _) hEnd).trans ((T.hom z d).vcomp_assoc _ _ _)
  have hLHS_eq :
      B.vcomp
        (B.vcomp (B.hcomp (B.id₂ γ) (T.pentHom h g f x))
          (T.pentSrcNat (T.id₂ h) (T.id₂ g) (T.id₂ f) α))
        (B.hcomp (B.id₂ (T.pentSrc h g f y)) mF) =
      B.vcomp (B.hcomp (B.id₂ γ) (T.pentHom h g f x))
        (B.vcomp (B.assocHom γ s3 (B.comp₁ s2 s1))
          (B.vcomp (B.hcomp
              (T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
                (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
                (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
                ((gpsBinAssocPsNat T z g f).natHom α))
              (B.id₂ (B.comp₁ s2 s1)))
            (B.vcomp (B.assocInv s3' β3 (B.comp₁ s2 s1))
              (B.vcomp (B.hcomp (B.id₂ s3')
                (B.vcomp (B.assocHom β3 s2 s1)
                  (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α) (B.id₂ s1))
                    (B.vcomp (B.assocInv s2' β2 s1)
                      (B.vcomp (B.hcomp (B.id₂ s2') ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α))
                        (B.assocHom s2' s1' α0))))))
                (B.assocHom s3' (B.comp₁ s2' s1') α0))))) := by
    rw [B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    have hS1_push :
        B.vcomp
          (B.hcomp (B.id₂ s3')
            (B.vcomp (B.assocHom u2 s2 s1)
              (B.vcomp (B.hcomp ((T.assoc z a c d).toFun.natHom
                  (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
                  ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α)) (B.id₂ s1))
                (B.assocInv s2' u1 s1))))
          (B.vcomp
            (B.hcomp (B.id₂ s3')
              (B.vcomp
                (B.hcomp (B.id₂ s2')
                  (T.comp2NatR (T.assoc₂ h g f) (T.assoc₂ h g f)
                    (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.id₂ f))
                    (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.id₂ f))) α
                    ((T.assoc a b c d).toFun.natHom (a := ((h, g), f)) (b := ((h, g), f))
                      ((T.id₂ h, T.id₂ g), T.id₂ f))))
                (B.assocHom s2' s1' u0)))
            (B.hcomp (B.id₂ s3') (B.hcomp (B.id₂ (B.comp₁ s2' s1')) mF))) =
        B.vcomp
          (B.hcomp (B.id₂ s3') (B.hcomp mB3 (B.id₂ (B.comp₁ s2 s1))))
          (B.hcomp (B.id₂ s3')
            (B.vcomp (B.assocHom β3 s2 s1)
              (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α) (B.id₂ s1))
                (B.vcomp (B.assocInv s2' β2 s1)
                  (B.vcomp (B.hcomp (B.id₂ s2') ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α))
                    (B.assocHom s2' s1' α0)))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      refine congrArg (B.hcomp (B.id₂ s3')) ?_
      rw [B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc]
      have hA2 := (B.assoc_natural (B.id₂ s2') (B.id₂ s1') mF).symm
      rw [B.hcomp_id] at hA2
      rw [hA2]
      let gcl2Nat : B.Hom2 (B.comp₁ s1' α0) (B.comp₁ β2 s1) :=
        (gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α
      have hGcl2 : B.vcomp
          (T.comp2NatR (T.assoc₂ h g f) (T.assoc₂ h g f)
            (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.id₂ f))
            (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.id₂ f))) α
            ((T.assoc a b c d).toFun.natHom (a := ((h, g), f)) (b := ((h, g), f))
              ((T.id₂ h, T.id₂ g), T.id₂ f)))
          (B.hcomp (B.id₂ s1') mF) =
          B.vcomp (B.hcomp mG (B.id₂ s1)) gcl2Nat :=
        (gpsCompL2_natHom_assoc T z h g f α).symm
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ s2') _) (B.hcomp (B.id₂ s2') (B.hcomp (B.id₂ s1') mF)),
          B.interchange, B.id_vcomp, hGcl2]
      have hDistS2 : B.hcomp (B.id₂ s2') (B.vcomp (B.hcomp mG (B.id₂ s1)) gcl2Nat) =
          B.vcomp (B.hcomp (B.id₂ s2') (B.hcomp mG (B.id₂ s1))) (B.hcomp (B.id₂ s2') gcl2Nat) :=
        ((B.interchange (B.id₂ s2') (B.id₂ s2') (B.hcomp mG (B.id₂ s1)) gcl2Nat).trans
          (congrArg (fun u => B.hcomp u _) (B.id_vcomp _))).symm
      rw [hDistS2, B.vcomp_assoc]
      have hA3 := (B.assocInv_natural (B.id₂ s2') mG (B.id₂ s1)).symm
      rw [← B.vcomp_assoc (B.assocInv s2' u1 s1) (B.hcomp (B.id₂ s2') (B.hcomp mG (B.id₂ s1))), hA3,
          B.vcomp_assoc]
      let baNat : B.Hom2 (B.comp₁ s2' β2) (B.comp₁ β3 s2) :=
        (gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α
      have hs2_slide' : B.vcomp ((T.assoc z a c d).toFun.natHom (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y)) ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α)) (B.hcomp (B.id₂ s2') mG) =
          B.vcomp (B.hcomp mB3 (B.id₂ s2)) baNat := hs2_slide
      rw [← B.vcomp_assoc (B.hcomp _ (B.id₂ s1)) (B.hcomp (B.hcomp (B.id₂ s2') mG) (B.id₂ s1)),
          B.interchange, B.id_vcomp, hs2_slide']
      have hDistS3 : B.hcomp (B.vcomp (B.hcomp mB3 (B.id₂ s2)) baNat) (B.id₂ s1) =
          B.vcomp (B.hcomp (B.hcomp mB3 (B.id₂ s2)) (B.id₂ s1)) (B.hcomp baNat (B.id₂ s1)) :=
        ((B.interchange (B.hcomp mB3 (B.id₂ s2)) baNat (B.id₂ s1) (B.id₂ s1)).trans
          (congrArg (fun u => B.hcomp _ u) (B.id_vcomp _))).symm
      rw [hDistS3, B.vcomp_assoc]
      have hA4 := (B.assoc_natural mB3 (B.id₂ s2) (B.id₂ s1)).symm
      rw [B.hcomp_id] at hA4
      rw [← B.vcomp_assoc (B.assocHom u2 s2 s1) (B.hcomp (B.hcomp mB3 (B.id₂ s2)) (B.id₂ s1)), hA4,
          B.vcomp_assoc]
      rfl
    dsimp only [GPSTricategoryData.pentSrcNat, GPSTricategoryData.pentSrc, B,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
    simp only [(T.hom z d).vcomp_assoc]
    refine congrArg ((T.hom z d).vcomp _) ?_
    have hA1 := (B.assoc_natural (B.id₂ s3') (B.id₂ (B.comp₁ s2' s1')) mF).symm
    rw [B.hcomp_id] at hA1
    have hA1' : (T.hom z d).vcomp ((T.hom z d).assocHom s3' ((T.hom z d).comp₁ s2' s1') u0)
        ((T.hom z d).hcomp ((T.hom z d).id₂ ((T.hom z d).comp₁ s3' ((T.hom z d).comp₁ s2' s1'))) mF) =
        (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ s3') ((T.hom z d).hcomp ((T.hom z d).id₂ ((T.hom z d).comp₁ s2' s1')) mF))
          ((T.hom z d).assocHom s3' ((T.hom z d).comp₁ s2' s1') α0) := hA1
    have hTail : (T.hom z d).vcomp
        ((T.hom z d).hcomp ((T.hom z d).id₂ s3')
          ((T.hom z d).vcomp ((T.hom z d).assocHom u2 s2 s1)
            ((T.hom z d).vcomp ((T.hom z d).hcomp ((T.assoc z a c d).toFun.natHom
                (a := ((h, T.comp₁ g f), x)) (b := ((h, T.comp₁ g f), y))
                ((T.id₂ h, T.comp₂ (T.id₂ g) (T.id₂ f)), α)) ((T.hom z d).id₂ s1))
              ((T.hom z d).assocInv s2' u1 s1))))
        ((T.hom z d).vcomp
          ((T.hom z d).hcomp ((T.hom z d).id₂ s3')
            ((T.hom z d).vcomp
              ((T.hom z d).hcomp ((T.hom z d).id₂ s2')
                (T.comp2NatR (T.assoc₂ h g f) (T.assoc₂ h g f)
                  (T.comp₂ (T.comp₂ (T.id₂ h) (T.id₂ g)) (T.id₂ f))
                  (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.id₂ f))) α
                  ((T.assoc a b c d).toFun.natHom (a := ((h, g), f)) (b := ((h, g), f))
                    ((T.id₂ h, T.id₂ g), T.id₂ f))))
              ((T.hom z d).assocHom s2' s1' u0)))
          ((T.hom z d).vcomp ((T.hom z d).assocHom s3' ((T.hom z d).comp₁ s2' s1') u0)
            ((T.hom z d).hcomp ((T.hom z d).id₂ ((T.hom z d).comp₁ s3' ((T.hom z d).comp₁ s2' s1'))) mF))) =
        (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ s3') ((T.hom z d).hcomp mB3 ((T.hom z d).id₂ ((T.hom z d).comp₁ s2 s1))))
          ((T.hom z d).vcomp
            ((T.hom z d).hcomp ((T.hom z d).id₂ s3')
              ((T.hom z d).vcomp ((T.hom z d).assocHom β3 s2 s1)
                ((T.hom z d).vcomp ((T.hom z d).hcomp ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α) ((T.hom z d).id₂ s1))
                  ((T.hom z d).vcomp ((T.hom z d).assocInv s2' β2 s1)
                    ((T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ s2') ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α))
                      ((T.hom z d).assocHom s2' s1' α0))))))
            ((T.hom z d).assocHom s3' ((T.hom z d).comp₁ s2' s1') α0)) := by
      rw [hA1', ← (T.hom z d).vcomp_assoc _ _ ((T.hom z d).assocHom s3' _ α0),
          ← (T.hom z d).vcomp_assoc _ _ ((T.hom z d).assocHom s3' _ α0)]
      exact (congrArg (fun u => (T.hom z d).vcomp u ((T.hom z d).assocHom s3' _ α0)) hS1_push).trans ((T.hom z d).vcomp_assoc _ _ _)
    calc (T.hom z d).vcomp _ ((T.hom z d).vcomp _ ((T.hom z d).vcomp _ ((T.hom z d).vcomp _ ((T.hom z d).vcomp _ _))))
        = (T.hom z d).vcomp _ ((T.hom z d).vcomp _ ((T.hom z d).vcomp
            ((T.hom z d).hcomp ((T.hom z d).id₂ s3') ((T.hom z d).hcomp mB3 ((T.hom z d).id₂ ((T.hom z d).comp₁ s2 s1))))
            ((T.hom z d).vcomp _ _))) := congrArg ((T.hom z d).vcomp _) (congrArg ((T.hom z d).vcomp _) hTail)
      _ = _ := by
          have hA5 := (B.assocInv_natural (B.id₂ s3') mB3 (B.id₂ (B.comp₁ s2 s1))).symm
          have hA5' : (T.hom z d).vcomp ((T.hom z d).assocInv s3' u2 ((T.hom z d).comp₁ s2 s1))
              ((T.hom z d).hcomp ((T.hom z d).id₂ s3') ((T.hom z d).hcomp mB3 ((T.hom z d).id₂ ((T.hom z d).comp₁ s2 s1)))) =
              (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).hcomp ((T.hom z d).id₂ s3') mB3) ((T.hom z d).id₂ ((T.hom z d).comp₁ s2 s1)))
                ((T.hom z d).assocInv s3' β3 ((T.hom z d).comp₁ s2 s1)) := hA5
          rw [← (T.hom z d).vcomp_assoc ((T.hom z d).assocInv s3' u2 _), hA5',
              (T.hom z d).vcomp_assoc, ← (T.hom z d).vcomp_assoc _ ((T.hom z d).hcomp ((T.hom z d).hcomp ((T.hom z d).id₂ s3') mB3) _),
              (T.hom z d).interchange, (T.hom z d).id_vcomp]
          exact congrArg (fun u => (T.hom z d).vcomp ((T.hom z d).hcomp u _) _) hs3_slide
  exact hRHS_eq.symm.trans (hPent.symm.trans hLHS_eq)

set_option maxHeartbeats 600000 in
private theorem ωFwdRawAppInv0_nat_single (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    ((gpsDiagData T).K d z).vcomp
      (((((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp
          (binCompRaw T (T.comp₁ h g) f)).app z)).natHom (.cons α .nil))
      (((gpsDiagData T).K d z).hcomp
        (lift32 (T.hom z d) (T.pentHom h g f y))
        (((gpsDiagData T).K d z).id₂
          (((y₁ T (T.comp₁ (T.comp₁ h g) f)).app z).mapHom (.cons α .nil)))) =
    ((gpsDiagData T).K d z).vcomp
      (((gpsDiagData T).K d z).hcomp
        (((gpsDiagData T).K d z).id₂
          ((((y₁ T h).comp ((y₁ T g).comp (y₁ T f))).app z).mapHom (.cons α .nil)))
        (lift32 (T.hom z d) (T.pentHom h g f x)))
      (((ωFwdRawTgt T h g f).app z).natHom (.cons α .nil)) := by
      let S := strictifyBicat (T.hom z d)
      let B := T.hom z d
      have hG2 :
          ((((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp
              (binCompRaw T (T.comp₁ h g) f)).app z).natHom (.cons α .nil)) =
          (S.vcomp
            (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h g).natHom (T.comp₂ (T.id₂ f) α)))
              (S.id₂ (.cons (T.assoc₂ (T.comp₁ h g) f x) .nil)))
            (S.hcomp (S.id₂ (.cons (T.assoc₂ h g (T.comp₁ f y)) .nil))
              (lift2 B ((gpsBinAssocPsNat T z (T.comp₁ h g) f).natHom α))) :
            S.Hom2
              (.cons (T.assoc₂ h g (T.comp₁ f y)) (.cons (T.assoc₂ (T.comp₁ h g) f y)
                (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil)))
              (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α)))
                (.cons (T.assoc₂ h g (T.comp₁ f x)) (.cons (T.assoc₂ (T.comp₁ h g) f x) .nil)))) := by
        dsimp only [Diag2Cell.vcomp, Diag2Cell.whiskerR]
        erw [s2_psnat_vcomp_natHom (((binCompRaw T h g).app z).whiskerR ((y₁ T f).app z))
            ((binCompRaw T (T.comp₁ h g) f).app z) (.cons α .nil)]
        dsimp only [Strict2PsNat.whiskerR]
        have hBC1 := binCompApp_natHom_single T h g z (T.comp₂ (T.id₂ f) α)
        have hBC2 := binCompApp_natHom_single T (T.comp₁ h g) f z α
        erw [hBC1, hBC2, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S,
            S.vcomp_id, S.id_vcomp, S.id_vcomp]
        rfl
      have hW_L :
          (((binCompRaw T g f).app z).whiskerL ((y₁ T h).app z)).natHom (.cons α .nil) =
          lift2 B (T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
            (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
            (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
            ((gpsBinAssocPsNat T z g f).natHom α)) := by
        dsimp only [Strict2PsNat.whiskerL]
        have hBC := binCompApp_natHom_single T g f z α
        have hMap := strictifyMap_gpsCompL_lift2 T (z := z) h
          (T.assoc₂ g f x) (T.assoc₂ g f y)
          (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
          ((gpsBinAssocPsNat T z g f).natHom α)
        erw [s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S, S.id_vcomp, S.vcomp_id]
        change ((strictifyMap (gpsCompL T z c d h)).mapHom2 ((binCompApp T g f z).natHom (.cons α .nil))) = _
        rw [hBC]
        exact hMap
      have hSrc :
          ((ωFwdRawTgt T h g f).app z).natHom (.cons α .nil) =
          (S.vcomp
            (S.hcomp (lift2 B (T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
                (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
                (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
                ((gpsBinAssocPsNat T z g f).natHom α)))
              (S.id₂ (.cons (T.assoc₂ h (T.comp₁ g f) x) (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))) :
              S.Hom2
                (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                  (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                    (.cons (T.assoc₂ h (T.comp₁ g f) x)
                      (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))
                (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α)))
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
                    (.cons (T.assoc₂ h (T.comp₁ g f) x)
                      (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))))
            (S.vcomp
              (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) .nil))
                (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α))
                  (S.id₂ (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))) :
                S.Hom2
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.assoc₂ h (T.comp₁ g f) y)
                      (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                      (.cons (T.assoc₂ h (T.comp₁ g f) x)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))))
              (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) (.cons (T.assoc₂ h (T.comp₁ g f) y) .nil)))
                (lift2 B ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α)) :
                S.Hom2
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.assoc₂ h (T.comp₁ g f) y)
                      (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                        (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil))))
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.assoc₂ h (T.comp₁ g f) y)
                      (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))))) :
            S.Hom2
              (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                (.cons (T.assoc₂ h (T.comp₁ g f) y)
                  (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                    (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil))))
              (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α)))
                (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
                  (.cons (T.assoc₂ h (T.comp₁ g f) x)
                    (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))) := by
        have hInner :
            ((((binCompRaw T h (T.comp₁ g f)).app z).vcomp ((y₂ T (T.assoc₂ h g f)).app z)).natHom (.cons α .nil)) =
            (S.vcomp
              (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α))
                (S.id₂ (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))
              (S.hcomp (S.id₂ (.cons (T.assoc₂ h (T.comp₁ g f) y) .nil))
                (lift2 B ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α))) :
              S.Hom2
                (.cons (T.assoc₂ h (T.comp₁ g f) y)
                  (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                    (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil)))
                (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                  (.cons (T.assoc₂ h (T.comp₁ g f) x)
                    (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))) := by
          erw [s2_psnat_vcomp_natHom ((binCompRaw T h (T.comp₁ g f)).app z)
              ((y₂ T (T.assoc₂ h g f)).app z) (.cons α .nil)]
          have hBC := binCompApp_natHom_single T h (T.comp₁ g f) z α
          have hY2 : ((y₂ T (T.assoc₂ h g f)).app z).natHom (.cons α .nil) =
              lift2 B ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α) :=
            strictifyPsNat_natHom_single (gpsCompL₂ T z a d (T.assoc₂ h g f)) α
          erw [hBC, hY2, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S,
              S.vcomp_id, S.id_vcomp, S.id_vcomp]
          rfl
        have hOuter := s2_psnat_vcomp_natHom (((binCompRaw T g f).app z).whiskerL ((y₁ T h).app z))
            (((binCompRaw T h (T.comp₁ g f)).app z).vcomp ((y₂ T (T.assoc₂ h g f)).app z)) (.cons α .nil)
        have hOuter' :
            ((((binCompRaw T g f).app z).whiskerL ((y₁ T h).app z)).vcomp
              (((binCompRaw T h (T.comp₁ g f)).app z).vcomp ((y₂ T (T.assoc₂ h g f)).app z))).natHom (.cons α .nil) =
            (S.vcomp
              (S.hcomp (lift2 B (T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
                  (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
                  (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
                  ((gpsBinAssocPsNat T z g f).natHom α)))
                (S.id₂ (.cons (T.assoc₂ h (T.comp₁ g f) x) (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))) :
                S.Hom2
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                      (.cons (T.assoc₂ h (T.comp₁ g f) x)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))
                  (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α)))
                    (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
                      (.cons (T.assoc₂ h (T.comp₁ g f) x)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))))
              (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) .nil))
                (S.vcomp
                  (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α))
                    (S.id₂ (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))
                  (S.hcomp (S.id₂ (.cons (T.assoc₂ h (T.comp₁ g f) y) .nil))
                    (lift2 B ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α)))) :
                S.Hom2
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.assoc₂ h (T.comp₁ g f) y)
                      (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                        (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil))))
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                      (.cons (T.assoc₂ h (T.comp₁ g f) x)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))) :
              S.Hom2
                (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                  (.cons (T.assoc₂ h (T.comp₁ g f) y)
                    (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                      (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil))))
                (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α)))
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
                    (.cons (T.assoc₂ h (T.comp₁ g f) x)
                      (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))) := by
          refine eq_of_heq (HEq.trans (heq_of_eq hOuter) ?_)
          refine HEq.trans (s2_vcomp_eqToHom₂_left_heq S _ _) ?_
          refine s2_vcomp_heq S rfl rfl rfl ?_ ?_
          · exact s2_hcomp_heq S rfl rfl rfl rfl (heq_of_eq hW_L) (s2_id₂_heq S rfl)
          · refine HEq.trans (s2_vcomp_eqToHom₂_left_heq S _ _) ?_
            refine HEq.trans (s2_vcomp_eqToHom₂_right_heq S _ _) ?_
            exact s2_hcomp_heq S rfl rfl rfl rfl (s2_id₂_heq S rfl) (heq_of_eq hInner)
        have hDist :
            (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) .nil))
              (S.vcomp
                (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α))
                  (S.id₂ (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))
                (S.hcomp (S.id₂ (.cons (T.assoc₂ h (T.comp₁ g f) y) .nil))
                  (lift2 B ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α)))) :
              S.Hom2
                (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                  (.cons (T.assoc₂ h (T.comp₁ g f) y)
                    (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                      (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil))))
                (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                  (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                    (.cons (T.assoc₂ h (T.comp₁ g f) x)
                      (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))) =
            S.vcomp
              (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) .nil))
                (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α))
                  (S.id₂ (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))) :
                S.Hom2
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.assoc₂ h (T.comp₁ g f) y)
                      (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                      (.cons (T.assoc₂ h (T.comp₁ g f) x)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))))
              (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) (.cons (T.assoc₂ h (T.comp₁ g f) y) .nil)))
                (lift2 B ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α)) :
                S.Hom2
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.assoc₂ h (T.comp₁ g f) y)
                      (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                        (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil))))
                  (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y))
                    (.cons (T.assoc₂ h (T.comp₁ g f) y)
                      (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α)
                        (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))))) := by
          let gcl2Lift : S.Hom2
              (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil))
              (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α)
                (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)) :=
            lift2 B ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α)
          let baLift : S.Hom2
              (.cons (T.assoc₂ h (T.comp₁ g f) y)
                (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α) .nil))
              (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                (.cons (T.assoc₂ h (T.comp₁ g f) x) .nil)) :=
            lift2 B ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α)
          let β1 : S.Hom2
              (.cons (T.assoc₂ h (T.comp₁ g f) y)
                (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α)
                  (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)))
              (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ (T.comp₁ g f)) α))
                (.cons (T.assoc₂ h (T.comp₁ g f) x)
                  (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))) :=
            S.hcomp baLift (S.id₂ (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))
          let β2 : S.Hom2
              (.cons (T.assoc₂ h (T.comp₁ g f) y)
                (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ y))
                  (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ h g) f)) α) .nil)))
              (.cons (T.assoc₂ h (T.comp₁ g f) y)
                (.cons (T.comp₂ (T.id₂ (T.comp₁ h (T.comp₁ g f))) α)
                  (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil))) :=
            S.hcomp (S.id₂ (.cons (T.assoc₂ h (T.comp₁ g f) y) .nil)) gcl2Lift
          have hI := (S.interchange
            (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) .nil))
            (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) .nil))
            β1 β2).symm
          rw [S.id_vcomp] at hI
          have hA := S.hcomp_assoc
            (S.id₂ (.cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f y)) .nil))
            (S.id₂ (.cons (T.assoc₂ h (T.comp₁ g f) y) .nil))
            gcl2Lift
          rw [S.hcomp_id] at hA
          change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at hA
          rw [S.id_vcomp, S.vcomp_id] at hA
          exact hI.trans (congrArg (S.vcomp _) hA.symm)
        exact hOuter'.trans (congrArg (S.vcomp _) hDist)
      have hMain := s2_lift32_nat_of_bicat_w B
        (T.pentHom h g f x) (T.pentHom h g f y)
        ((gpsBinAssocPsNat T z (T.comp₁ h g) f).natHom α)
        ((gpsBinAssocPsNat T z h g).natHom (T.comp₂ (T.id₂ f) α))
        ((gpsCompL₂ T z a d (T.assoc₂ h g f)).natHom α)
        ((gpsBinAssocPsNat T z h (T.comp₁ g f)).natHom α)
        (T.comp2NatL (T.assoc₂ g f x) (T.assoc₂ g f y) (T.id₂ h)
          (T.comp₂ (T.id₂ (T.comp₁ g f)) α)
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ f) α))
          ((gpsBinAssocPsNat T z g f).natHom α))
        (ωFwdRawAppInv0_bicat T z h g f α)
      exact (congrArg (fun u => S.vcomp u _) hG2).trans (hMain.trans (congrArg (S.vcomp _) hSrc.symm))

/-- Un-transported pointwise inverse modification `(ωFwdRawTgt T h g f).app z ⇛ (G₂).app z`
given by `x ↦ lift32 (T.hom z d) (T.pentHom h g f x)`. -/
def ωFwdRawAppInv0 (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod
      ((ωFwdRawTgt T h g f).app z)
      ((((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp
          (binCompRaw T (T.comp₁ h g) f)).app z)) :=
  Strict2Mod.mkBicatPath
    (fun x => lift32 (T.hom z d) (T.pentHom h g f x))
    (fun {_ _} α => ωFwdRawAppInv0_nat_single T h g f z α)

/-- Pointwise modification `(ωFwdRawInv T h g f).app z : (ωFwdRawTgt T h g f).app z ⇛ (ωFwdRawSrc T h g f).app z`. -/
def ωFwdRawAppInv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((ωFwdRawTgt T h g f).app z) ((ωFwdRawSrc T h g f).app z) :=
  s2Mod_of_tgtEq
    (diag2_transportR_app_eq (Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) (y₁ T f)).symm
      ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp (binCompRaw T (T.comp₁ h g) f)) z rfl).symm
    (ωFwdRawAppInv0 T h g f z)



/-! ### Section 2B: `ωFwdRawInv`, `ωFwdRaw`, and raw inverse laws via `T.ta1_K5` -/

/-- Single-arrow evaluation of `(binCompApp T h g z').natInv` is `lift2` of `T.assocNatR h g β`. -/
private theorem binCompApp_natInv_single (T : GPSTricategory) {a b c : T.Obj}
    (h : T.Hom₁ b c) (g : T.Hom₁ a b) (z' : T.Obj)
    {x y : T.Hom₁ z' a} (β : T.Hom₂ x y) :
    let B := T.hom z' c
    let S := strictifyBicat B
    ((binCompApp T h g z').natInv (.cons β .nil) :
      S.Hom2
        (.cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) β)) (.cons (T.assoc₂ h g x) .nil))
        (.cons (T.assoc₂ h g y) (.cons (T.comp₂ (T.id₂ (T.comp₁ h g)) β) .nil))) =
    lift2 B (T.assocNatR h g β) := by
  let B := T.hom z' c
  let S := strictifyBicat B
  have hHom := binCompApp_natHom_single T h g z' β
  have hRL : S.vcomp (lift2 B (T.assocNatR h g β))
      (lift2 B ((gpsBinAssocPsNat T z' h g).natHom β)) = S.id₂ _ := by
    change B.vcomp (lift2 B _) (lift2 B _) = B.id₂ _
    dsimp only [lift2]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp]
    erw [← B.vcomp_assoc (B.hcomp (T.assocNatR h g β) _),
         B.interchange, (gpsBinAssocPsNat T z' h g).nat_inv_hom β,
         B.id_vcomp, B.hcomp_id, B.id_vcomp, B.assoc_hom_inv]
  have hInv : S.vcomp ((binCompApp T h g z').natHom (.cons β .nil))
      ((binCompApp T h g z').natInv (.cons β .nil)) = S.id₂ _ :=
    (binCompApp T h g z').nat_hom_inv (.cons β .nil)
  rw [hHom] at hInv
  exact (S.id_vcomp _).symm.trans
    ((congrArg (fun u => S.vcomp u _) hRL.symm).trans
      ((S.vcomp_assoc _ _ _).trans
        ((congrArg (S.vcomp _) hInv).trans (S.vcomp_id _))))

set_option maxHeartbeats 600000 in
/-- Core strictified `K₅` pentagon-perturbation identity in `strictifyBicat (T.hom z' d)`,
obtained directly by conjugating `T.ta1_K5 h g f x k` (zero inversions). -/
theorem ωFwdRaw_ta1_core (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {z' z : T.Obj} (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z' d
    let S := strictifyBicat B
    let e1 := T.comp₂ (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) (T.id₂ k)
    let e2 := T.comp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.id₂ k)
    let e3 := T.comp₂ (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)) (T.id₂ k)
    let e4 := T.assoc₂ h (T.comp₁ g (T.comp₁ f x)) k
    let e5 := T.comp₂ (T.id₂ h) (T.assoc₂ g (T.comp₁ f x) k)
    let e6 := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
    let q1 := T.comp₂ (T.assoc₂ (T.comp₁ h g) f x) (T.id₂ k)
    let q2 := T.comp₂ (T.assoc₂ h g (T.comp₁ f x)) (T.id₂ k)
    let a1 := T.assoc₂ h g (T.comp₁ (T.comp₁ f x) k)
    let a2 := T.assoc₂ (T.comp₁ h g) (T.comp₁ f x) k
    let t3 := T.assoc₂ h g (T.comp₁ f (T.comp₁ x k))
    let t2 := T.assoc₂ (T.comp₁ h g) f (T.comp₁ x k)
    let t1 := T.assoc₂ (T.comp₁ (T.comp₁ h g) f) x k
    let c1 := T.comp₂ (T.id₂ (T.comp₁ h g)) (T.assoc₂ f x k)
    let s_mid := T.comp₂ (T.id₂ h) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))
    let a_mid := T.assoc₂ h (T.comp₁ (T.comp₁ g f) x) k
    let b1 := T.comp₂ (T.id₂ h) (T.assoc₂ g f (T.comp₁ x k))
    let b2 := T.comp₂ (T.id₂ h) (T.assoc₂ (T.comp₁ g f) x k)
    let d2 := T.assoc₂ h (T.comp₁ g f) (T.comp₁ x k)
    let d3 := T.assoc₂ (T.comp₁ h (T.comp₁ g f)) x k
    let d4 := T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.comp₁ x k))
    let s1 : B.Hom2 (B.comp₁ e3 (B.comp₁ e2 e1)) (B.comp₁ q2 q1) :=
      B.vcomp (T.comp2R_split (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x) k)
        (B.vcomp (T.comp₃ (T.pentHom h g f x) (T.id₃ (T.id₂ k)))
          (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
              (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))) k)
            (B.hcomp (B.id₂ e3)
              (T.comp2R_merge (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) k))))
    let s2 : B.Hom2 (B.comp₁ e6 (B.comp₁ e5 s_mid)) (B.comp₁ b1 b2) :=
      B.vcomp (T.comp2L_split h (T.assoc₂ g f (T.comp₁ x k)) (T.assoc₂ (T.comp₁ g f) x k))
        (B.vcomp (T.comp₃ (T.id₃ (T.id₂ h)) (T.pentHom g f x k))
          (B.vcomp (T.comp2L_merge h (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
              (T.vcomp₂ (T.assoc₂ g (T.comp₁ f x) k) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))))
            (B.hcomp (B.id₂ e6)
              (T.comp2L_merge h (T.assoc₂ g (T.comp₁ f x) k) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))))))
    let natM : B.Hom2 (B.comp₁ e4 e3) (B.comp₁ s_mid a_mid) :=
      (T.assoc z' z c d).toFun.natHom
        (a := ((h, T.comp₁ (T.comp₁ g f) x), k))
        (b := ((h, T.comp₁ g (T.comp₁ f x)), k))
        ((T.id₂ h, T.assoc₂ g f x), T.id₂ k)
    let natL_fwd : B.Hom2 (B.comp₁ d3 e1) (B.comp₁ d4 t1) :=
      (y2NatMod T z' z a d (T.assoc₂ h g f) k).app x
    let P1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
        (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil))))) :=
      S.hcomp (S.id₂ (.cons e6 (.cons e5 (.cons e4 .nil)))) (lift32 B s1)
    let P2 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil)))))
        (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))) :=
      S.hcomp (S.id₂ (.cons e6 .nil))
        (S.hcomp (lift32 B (T.pentHom h g (T.comp₁ f x) k)) (S.id₂ (.cons q1 .nil)))
    let P3 : S.Hom2 (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil))))
        (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil)))) :=
      S.hcomp (lift2 B (T.assocNatR h g (T.assoc₂ f x k))) (S.id₂ (.cons a2 (.cons q1 .nil)))
    let P4 : S.Hom2 (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil))))
        (.cons t3 (.cons t2 (.cons t1 .nil))) :=
      S.hcomp (S.id₂ (.cons t3 .nil)) (lift32 B (T.pentHom (T.comp₁ h g) f x k))
    let R1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
        (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil)))))) :=
      S.hcomp (S.id₂ (.cons e6 (.cons e5 .nil)))
        (S.hcomp (lift2 B natM) (S.id₂ (.cons e2 (.cons e1 .nil))))
    let R2 : S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))))
        (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) :=
      S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid (.cons e2 (.cons e1 .nil))))
    let R3 : S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))))
        (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1 .nil))
        (S.hcomp (lift32 B (T.pentHom h (T.comp₁ g f) x k)) (S.id₂ (.cons e1 .nil)))
    let R4 : S.Hom2 (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil))))
        (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1 (.cons d2 .nil))) (lift2 B natL_fwd)
    let R5 : S.Hom2 (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil))))
        (.cons t3 (.cons t2 (.cons t1 .nil))) :=
      S.hcomp (lift32 B (T.pentHom h g f (T.comp₁ x k))) (S.id₂ (.cons t1 .nil))
    S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1)) =
      S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1))) := by
  let B := T.hom z' d
  let S := strictifyBicat B
  let e1 := T.comp₂ (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) (T.id₂ k)
  let e2 := T.comp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.id₂ k)
  let e3 := T.comp₂ (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)) (T.id₂ k)
  let e4 := T.assoc₂ h (T.comp₁ g (T.comp₁ f x)) k
  let e5 := T.comp₂ (T.id₂ h) (T.assoc₂ g (T.comp₁ f x) k)
  let e6 := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
  let q1 := T.comp₂ (T.assoc₂ (T.comp₁ h g) f x) (T.id₂ k)
  let q2 := T.comp₂ (T.assoc₂ h g (T.comp₁ f x)) (T.id₂ k)
  let a1 := T.assoc₂ h g (T.comp₁ (T.comp₁ f x) k)
  let a2 := T.assoc₂ (T.comp₁ h g) (T.comp₁ f x) k
  let t3 := T.assoc₂ h g (T.comp₁ f (T.comp₁ x k))
  let t2 := T.assoc₂ (T.comp₁ h g) f (T.comp₁ x k)
  let t1 := T.assoc₂ (T.comp₁ (T.comp₁ h g) f) x k
  let c1 := T.comp₂ (T.id₂ (T.comp₁ h g)) (T.assoc₂ f x k)
  let s_mid := T.comp₂ (T.id₂ h) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))
  let a_mid := T.assoc₂ h (T.comp₁ (T.comp₁ g f) x) k
  let b1 := T.comp₂ (T.id₂ h) (T.assoc₂ g f (T.comp₁ x k))
  let b2 := T.comp₂ (T.id₂ h) (T.assoc₂ (T.comp₁ g f) x k)
  let d2 := T.assoc₂ h (T.comp₁ g f) (T.comp₁ x k)
  let d3 := T.assoc₂ (T.comp₁ h (T.comp₁ g f)) x k
  let d4 := T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.comp₁ x k))
  let s1 : B.Hom2 (B.comp₁ e3 (B.comp₁ e2 e1)) (B.comp₁ q2 q1) :=
    B.vcomp (T.comp2R_split (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x) k)
      (B.vcomp (T.comp₃ (T.pentHom h g f x) (T.id₃ (T.id₂ k)))
        (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
            (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))) k)
          (B.hcomp (B.id₂ e3)
            (T.comp2R_merge (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) k))))
  let s2 : B.Hom2 (B.comp₁ e6 (B.comp₁ e5 s_mid)) (B.comp₁ b1 b2) :=
    B.vcomp (T.comp2L_split h (T.assoc₂ g f (T.comp₁ x k)) (T.assoc₂ (T.comp₁ g f) x k))
      (B.vcomp (T.comp₃ (T.id₃ (T.id₂ h)) (T.pentHom g f x k))
        (B.vcomp (T.comp2L_merge h (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
            (T.vcomp₂ (T.assoc₂ g (T.comp₁ f x) k) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))))
          (B.hcomp (B.id₂ e6)
            (T.comp2L_merge h (T.assoc₂ g (T.comp₁ f x) k) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))))))
  let natM : B.Hom2 (B.comp₁ e4 e3) (B.comp₁ s_mid a_mid) :=
    (T.assoc z' z c d).toFun.natHom
      (a := ((h, T.comp₁ (T.comp₁ g f) x), k))
      (b := ((h, T.comp₁ g (T.comp₁ f x)), k))
      ((T.id₂ h, T.assoc₂ g f x), T.id₂ k)
  let natL_fwd : B.Hom2 (B.comp₁ d3 e1) (B.comp₁ d4 t1) :=
    (y2NatMod T z' z a d (T.assoc₂ h g f) k).app x
  let P1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
      (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil))))) :=
    S.hcomp (S.id₂ (.cons e6 (.cons e5 (.cons e4 .nil)))) (lift32 B s1)
  let P2 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil)))))
      (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))) :=
    S.hcomp (S.id₂ (.cons e6 .nil))
      (S.hcomp (lift32 B (T.pentHom h g (T.comp₁ f x) k)) (S.id₂ (.cons q1 .nil)))
  let P3 : S.Hom2 (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil))))
      (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil)))) :=
    S.hcomp (lift2 B (T.assocNatR h g (T.assoc₂ f x k))) (S.id₂ (.cons a2 (.cons q1 .nil)))
  let P4 : S.Hom2 (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil))))
      (.cons t3 (.cons t2 (.cons t1 .nil))) :=
    S.hcomp (S.id₂ (.cons t3 .nil)) (lift32 B (T.pentHom (T.comp₁ h g) f x k))
  let R1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
      (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil)))))) :=
    S.hcomp (S.id₂ (.cons e6 (.cons e5 .nil)))
      (S.hcomp (lift2 B natM) (S.id₂ (.cons e2 (.cons e1 .nil))))
  let R2 : S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))))
      (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) :=
    S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid (.cons e2 (.cons e1 .nil))))
  let R3 : S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))))
      (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1 .nil))
      (S.hcomp (lift32 B (T.pentHom h (T.comp₁ g f) x k)) (S.id₂ (.cons e1 .nil)))
  let R4 : S.Hom2 (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil))))
      (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1 (.cons d2 .nil))) (lift2 B natL_fwd)
  let R5 : S.Hom2 (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil))))
      (.cons t3 (.cons t2 (.cons t1 .nil))) :=
    S.hcomp (lift32 B (T.pentHom h g f (T.comp₁ x k))) (S.id₂ (.cons t1 .nil))
  have hLHS_conj :
      B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
      T.ta1LHS h g f x k := by
    have hp4 := r4_conj_hcomp_id_lift32 B t3 (T.pentHom (T.comp₁ h g) f x k)
    have hp3 := r4_conj_hcomp_lift2_id2 B a2 q1 (T.assocNatR h g (T.assoc₂ f x k))
    have hp2 := r5_conj_hcomp_id_lift32_id B e6 (T.pentHom h g (T.comp₁ f x) k) q1
    have hp1 := r6_conj_hcomp_id3_lift32 B e6 e5 e4 s1
    change B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (B.vcomp P4 (B.vcomp P3 (B.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) = _
    have hFactor :
        B.vcomp (r3Hom B t3 t2 t1)
          (B.vcomp (B.vcomp P4 (B.vcomp P3 (B.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
        B.vcomp (B.vcomp (r3Hom B t3 t2 t1) (B.vcomp P4 (r4Inv B t3 c1 a2 q1)))
          (B.vcomp (B.vcomp (r4Hom B t3 c1 a2 q1) (B.vcomp P3 (r4Inv B e6 a1 a2 q1)))
            (B.vcomp (B.vcomp (r4Hom B e6 a1 a2 q1) (B.vcomp P2 (r5Inv B e6 e5 e4 q2 q1)))
              (B.vcomp (r5Hom B e6 e5 e4 q2 q1) (B.vcomp P1 (r6Inv B e6 e5 e4 e3 e2 e1))))) := by
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r4Inv B t3 c1 a2 q1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r4Inv B e6 a1 a2 q1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r5Inv B e6 e5 e4 q2 q1), r5_inv_hom, B.id_vcomp]
    rw [hFactor, hp4, hp3, hp2, hp1]
    dsimp only [GPSTricategoryPre.ta1LHS]
    have hTassoc : ∀ {u v : T.Hom₁ z' d} {p q r s : T.Hom₂ u v}
        (α : T.Hom₃ r s) (β : T.Hom₃ q r) (γ : T.Hom₃ p q),
        T.vcomp₃ (T.vcomp₃ α β) γ = T.vcomp₃ α (T.vcomp₃ β γ) := fun α β γ => B.vcomp_assoc α β γ
    simp only [B.vcomp_assoc, hTassoc]
    refine congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_)))
    rw [B.interchange, B.id_vcomp]
    have hR :
        B.vcomp (B.hcomp (B.id₂ e6) (B.assocHom a1 a2 q1))
          (B.vcomp (B.hcomp (B.id₂ e6) (B.hcomp (T.pentHom h g (T.comp₁ f x) k) (B.id₂ q1)))
            (B.vcomp (B.hcomp (B.id₂ e6) (B.vcomp (B.assocInv e5 (B.comp₁ e4 q2) q1) (B.hcomp (B.id₂ e5) (B.assocInv e4 q2 q1))))
              (B.hcomp (B.id₂ e6) (B.hcomp (B.id₂ e5) (B.hcomp (B.id₂ e4) s1))))) =
        B.hcomp (B.id₂ e6)
          (B.vcomp (B.assocHom a1 a2 q1)
            (B.vcomp (B.hcomp (T.pentHom h g (T.comp₁ f x) k) (B.id₂ q1))
              (B.vcomp (B.assocInv e5 (B.comp₁ e4 q2) q1)
                (B.vcomp (B.hcomp (B.id₂ e5) (B.assocInv e4 q2 q1))
                  (B.hcomp (B.id₂ e5) (B.hcomp (B.id₂ e4) s1)))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      simp only [B.vcomp_assoc]
    simp only [B.vcomp_assoc]
    exact hR.symm
  have hRHS_conj :
      B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
      T.ta1RHS h g f x k := by
    have hr5 := r3_conj_hcomp_lift32_id B (T.pentHom h g f (T.comp₁ x k)) t1
    have hr4 := r4_conj_hcomp_id2_lift2_w B b1 d2 natL_fwd
    have hr3 := r5_conj_hcomp_id_lift32_id B b1 (T.pentHom h (T.comp₁ g f) x k) e1
    have hr2 := r5_conj_hcomp_lift32_id3 B s2 a_mid e2 e1
    have hr1 := r6_conj_hcomp_id2_lift2_id2 B e6 e5 e2 e1 natM
    change B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (B.vcomp R5 (B.vcomp R4 (B.vcomp R3 (B.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) = _
    have hFactor :
        B.vcomp (r3Hom B t3 t2 t1)
          (B.vcomp (B.vcomp R5 (B.vcomp R4 (B.vcomp R3 (B.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
        B.vcomp (B.vcomp (r3Hom B t3 t2 t1) (B.vcomp R5 (r4Inv B b1 d2 d4 t1)))
          (B.vcomp (B.vcomp (r4Hom B b1 d2 d4 t1) (B.vcomp R4 (r4Inv B b1 d2 d3 e1)))
            (B.vcomp (B.vcomp (r4Hom B b1 d2 d3 e1) (B.vcomp R3 (r5Inv B b1 b2 a_mid e2 e1)))
              (B.vcomp (B.vcomp (r5Hom B b1 b2 a_mid e2 e1) (B.vcomp R2 (r6Inv B e6 e5 s_mid a_mid e2 e1)))
                (B.vcomp (r6Hom B e6 e5 s_mid a_mid e2 e1) (B.vcomp R1 (r6Inv B e6 e5 e4 e3 e2 e1)))))) := by
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r4Inv B b1 d2 d4 t1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r4Inv B b1 d2 d3 e1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r5Inv B b1 b2 a_mid e2 e1), r5_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r6Inv B e6 e5 s_mid a_mid e2 e1), r6_inv_hom, B.id_vcomp]
    rw [hFactor, hr5, hr4, hr3, hr2, hr1]
    dsimp only [GPSTricategoryPre.ta1RHS]
    have hDropId : ∀ {u v : T.Hom₁ z' d} {p q : T.Hom₂ u v} (α : T.Hom₃ p q),
        T.vcomp₃ α (T.id₃ p) = α := fun α => B.vcomp_id α
    have hTassoc : ∀ {u v : T.Hom₁ z' d} {p q r s : T.Hom₂ u v}
        (α : T.Hom₃ r s) (β : T.Hom₃ q r) (γ : T.Hom₃ p q),
        T.vcomp₃ (T.vcomp₃ α β) γ = T.vcomp₃ α (T.vcomp₃ β γ) := fun α β γ => B.vcomp_assoc α β γ
    rw [hDropId]
    simp only [B.vcomp_assoc, hTassoc]
    have hSplit3 :
        B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom d2 d3 e1))
          (B.vcomp (B.hcomp (B.id₂ b1) (B.hcomp (T.pentHom h (T.comp₁ g f) x k) (B.id₂ e1)))
            (B.hcomp (B.id₂ b1) (B.vcomp (B.assocInv b2 (B.comp₁ a_mid e2) e1) (B.hcomp (B.id₂ b2) (B.assocInv a_mid e2 e1))))) =
        B.hcomp (B.id₂ b1)
          (B.vcomp (B.assocHom d2 d3 e1)
            (B.vcomp (B.hcomp (T.pentHom h (T.comp₁ g f) x k) (B.id₂ e1))
              (B.vcomp (B.assocInv b2 (B.comp₁ a_mid e2) e1) (B.hcomp (B.id₂ b2) (B.assocInv a_mid e2 e1))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [← hSplit3]
    simp only [B.vcomp_assoc]
    refine congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _)
      (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _)
        (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_))))))))))
    rw [B.interchange, B.id_vcomp]
  have h0 : B.vcomp (r3Hom B t3 t2 t1)
      (B.vcomp (S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
      B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) :=
    hLHS_conj.trans ((T.ta1_K5 h g f x k).trans hRHS_conj.symm)
  have h1 := congrArg (fun w => B.vcomp (r3Inv B t3 t2 t1)
    (B.vcomp w (r6Hom B e6 e5 e4 e3 e2 e1))) h0
  simp only [B.vcomp_assoc] at h1
  rw [← B.vcomp_assoc (r3Inv B t3 t2 t1), r3_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc (r3Inv B t3 t2 t1), r3_inv_hom, B.id_vcomp,
      r6_inv_hom, B.vcomp_id, B.vcomp_id] at h1
  exact h1

/-- Strip the three `eqToHom₂` wrappers emitted by `diag_vcomp_nat_app` / `diag_whisker*_nat_app`
without comparing the outer endpoints against `g0`/`g2`. -/
private theorem s2_diag_vcomp_heq (S : Strict2Cat)
    {x y : S.Obj}
    {f0 f1 f2 f3 f4 f5 g0 g1 g2 : S.Hom x y}
    {h1 : f4 = f5} {h2 : f2 = f3} {h3 : f0 = f1}
    {lhs : S.Hom2 f0 f5}
    {a : S.Hom2 f3 f4} {b : S.Hom2 f1 f2}
    {a' : S.Hom2 g1 g2} {b' : S.Hom2 g0 g1}
    (hEq : lhs = S.vcomp (S.eqToHom₂ h1) (S.vcomp a (S.vcomp (S.eqToHom₂ h2) (S.vcomp b (S.eqToHom₂ h3)))))
    (hf1 : f1 = g0) (hf3 : f3 = g1) (hf4 : f4 = g2)
    (ha : a ≍ a') (hb : b ≍ b') :
    lhs ≍ S.vcomp a' b' := by
  refine HEq.trans (heq_of_eq hEq) ?_
  refine HEq.trans (s2_vcomp_eqToHom₂_left_heq S _ _) ?_
  refine s2_vcomp_heq S (h3.trans hf1) hf3 hf4 ha ?_
  refine HEq.trans (s2_vcomp_eqToHom₂_left_heq S _ _) ?_
  exact HEq.trans (s2_vcomp_eqToHom₂_right_heq S _ _) hb

set_option maxHeartbeats 600000 in
theorem ωFwdRawInv_tgt_nat (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {z' z : T.Obj} (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z' d
    let S := strictifyBicat B
    let e1 := T.comp₂ (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) (T.id₂ k)
    let e2 := T.comp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.id₂ k)
    let e3 := T.comp₂ (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)) (T.id₂ k)
    let e4 := T.assoc₂ h (T.comp₁ g (T.comp₁ f x)) k
    let e5 := T.comp₂ (T.id₂ h) (T.assoc₂ g (T.comp₁ f x) k)
    let e6 := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
    let t1 := T.assoc₂ (T.comp₁ (T.comp₁ h g) f) x k
    let s_mid := T.comp₂ (T.id₂ h) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))
    let a_mid := T.assoc₂ h (T.comp₁ (T.comp₁ g f) x) k
    let b1 := T.comp₂ (T.id₂ h) (T.assoc₂ g f (T.comp₁ x k))
    let b2 := T.comp₂ (T.id₂ h) (T.assoc₂ (T.comp₁ g f) x k)
    let d2 := T.assoc₂ h (T.comp₁ g f) (T.comp₁ x k)
    let d3 := T.assoc₂ (T.comp₁ h (T.comp₁ g f)) x k
    let d4 := T.comp₂ (T.assoc₂ h g f) (T.id₂ (T.comp₁ x k))
    let s2 : B.Hom2 (B.comp₁ e6 (B.comp₁ e5 s_mid)) (B.comp₁ b1 b2) :=
      B.vcomp (T.comp2L_split h (T.assoc₂ g f (T.comp₁ x k)) (T.assoc₂ (T.comp₁ g f) x k))
        (B.vcomp (T.comp₃ (T.id₃ (T.id₂ h)) (T.pentHom g f x k))
          (B.vcomp (T.comp2L_merge h (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
              (T.vcomp₂ (T.assoc₂ g (T.comp₁ f x) k) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))))
            (B.hcomp (B.id₂ e6)
              (T.comp2L_merge h (T.assoc₂ g (T.comp₁ f x) k) (T.comp₂ (T.assoc₂ g f x) (T.id₂ k))))))
    let natM : B.Hom2 (B.comp₁ e4 e3) (B.comp₁ s_mid a_mid) :=
      (T.assoc z' z c d).toFun.natHom
        (a := ((h, T.comp₁ (T.comp₁ g f) x), k))
        (b := ((h, T.comp₁ g (T.comp₁ f x)), k))
        ((T.id₂ h, T.assoc₂ g f x), T.id₂ k)
    let natL_fwd : B.Hom2 (B.comp₁ d3 e1) (B.comp₁ d4 t1) :=
      (y2NatMod T z' z a d (T.assoc₂ h g f) k).app x
    let R1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
        (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil)))))) :=
      S.hcomp (S.id₂ (.cons e6 (.cons e5 .nil)))
        (S.hcomp (lift2 B natM) (S.id₂ (.cons e2 (.cons e1 .nil))))
    let R2 : S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))))
        (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) :=
      S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid (.cons e2 (.cons e1 .nil))))
    let R3 : S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))))
        (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1 .nil))
        (S.hcomp (lift32 B (T.pentHom h (T.comp₁ g f) x k)) (S.id₂ (.cons e1 .nil)))
    let R4 : S.Hom2 (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil))))
        (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil)))) :=
      S.hcomp (S.id₂ (.cons b1 (.cons d2 .nil))) (lift2 B natL_fwd)
    ((ωFwdRawTgt T h g f).nat k).app x ≍
      S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)) := by
  intro B S e1 e2 e3 e4 e5 e6 t1 s_mid a_mid b1 b2 d2 d3 d4 s2 natM natL_fwd R1 R2 R3 R4
  obtain ⟨_, _, _, hOuter⟩ := diag_vcomp_nat_app
    (Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f))
    ((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))) k x
  obtain ⟨_, _, _, hInner⟩ := diag_vcomp_nat_app
    (binCompRaw T h (T.comp₁ g f)) (y₂ T (T.assoc₂ h g f)) k x
  obtain ⟨_, _, _, hWL⟩ := diag_whiskerL_nat_app (y₁ T h) (binCompRaw T g f) k x
  have hY2 : ((y₂ T (T.assoc₂ h g f)).nat k).app x = lift2 B natL_fwd :=
    y2_nat_app T z' z a d (T.assoc₂ h g f) k x
  have hBC_hgf : ((binCompRaw T h (T.comp₁ g f)).nat k).app x =
      lift32 B (T.pentHom h (T.comp₁ g f) x k) := rfl
  have hY1_natM : ((y₁ T h).nat k).natHom (.cons (T.assoc₂ g f x) .nil) = lift2 B natM :=
    y1_nat_natHom_single T h k (T.assoc₂ g f x)
  have hMap_gf : ((y₁ T h).app z').mapHom2 (((binCompRaw T g f).nat k).app x) =
      lift32 B s2 :=
    strictifyMap_lift32 (gpsCompL T z' c d h) (T.pentHom g f x k)
  have hInner' : (((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))).nat k).app x ≍
      S.vcomp
        (S.hcomp (S.id₂ (.cons d2 .nil)) (lift2 B natL_fwd) :
          S.Hom2 (.cons d2 (.cons d3 (.cons e1 .nil))) (.cons d2 (.cons d4 (.cons t1 .nil))))
        (S.hcomp (lift32 B (T.pentHom h (T.comp₁ g f) x k)) (S.id₂ (.cons e1 .nil)) :
          S.Hom2 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))) (.cons d2 (.cons d3 (.cons e1 .nil)))) := by
    refine s2_diag_vcomp_heq S hInner rfl rfl rfl ?_ ?_
    · exact s2_hcomp_heq S rfl rfl rfl rfl (s2_id₂_heq S rfl) (heq_of_eq hY2)
    · exact s2_hcomp_heq S rfl rfl rfl rfl (heq_of_eq hBC_hgf) (s2_id₂_heq S rfl)
  have hWL' : ((Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)).nat k).app x ≍
      S.vcomp
        (S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid .nil)) :
          S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid .nil))))
                 (.cons b1 (.cons b2 (.cons a_mid .nil))))
        (S.hcomp (S.id₂ (.cons e6 (.cons e5 .nil))) (lift2 B natM) :
          S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 .nil))))
                 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid .nil))))) := by
    refine s2_diag_vcomp_heq S hWL rfl rfl rfl ?_ ?_
    · exact s2_hcomp_heq S rfl rfl rfl rfl (heq_of_eq hMap_gf) (s2_id₂_heq S rfl)
    · exact s2_hcomp_heq S rfl rfl rfl rfl (s2_id₂_heq S rfl) (heq_of_eq hY1_natM)
  have hDistL :
      (S.hcomp (S.id₂ (.cons b1 .nil))
        (S.vcomp
          (S.hcomp (S.id₂ (.cons d2 .nil)) (lift2 B natL_fwd) :
            S.Hom2 (.cons d2 (.cons d3 (.cons e1 .nil))) (.cons d2 (.cons d4 (.cons t1 .nil))))
          (S.hcomp (lift32 B (T.pentHom h (T.comp₁ g f) x k)) (S.id₂ (.cons e1 .nil)) :
            S.Hom2 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))) (.cons d2 (.cons d3 (.cons e1 .nil))))) :
        S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))))
               (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil))))) =
      S.vcomp R4 R3 := by
    let β1 : S.Hom2 (.cons d2 (.cons d3 (.cons e1 .nil))) (.cons d2 (.cons d4 (.cons t1 .nil))) :=
      S.hcomp (S.id₂ (.cons d2 .nil)) (lift2 B natL_fwd)
    let β2 : S.Hom2 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))) (.cons d2 (.cons d3 (.cons e1 .nil))) :=
      S.hcomp (lift32 B (T.pentHom h (T.comp₁ g f) x k)) (S.id₂ (.cons e1 .nil))
    have hI := (S.interchange (S.id₂ (.cons b1 .nil)) (S.id₂ (.cons b1 .nil)) β1 β2).symm
    rw [S.id_vcomp] at hI
    have hA := S.hcomp_assoc (S.id₂ (.cons b1 .nil)) (S.id₂ (.cons d2 .nil)) (lift2 B natL_fwd)
    rw [S.hcomp_id] at hA
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at hA
    rw [S.id_vcomp, S.vcomp_id] at hA
    exact hI.trans (congrArg (fun u => S.vcomp u R3) hA.symm)
  have hDistR :
      (S.hcomp
        (S.vcomp
          (S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid .nil)) :
            S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid .nil))))
                   (.cons b1 (.cons b2 (.cons a_mid .nil))))
          (S.hcomp (S.id₂ (.cons e6 (.cons e5 .nil))) (lift2 B natM) :
            S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 .nil))))
                   (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid .nil))))))
        (S.id₂ (.cons e2 (.cons e1 .nil))) :
        S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
               (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))))) =
      S.vcomp R2 R1 := by
    let α1 : S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid .nil))))
        (.cons b1 (.cons b2 (.cons a_mid .nil))) :=
      S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid .nil))
    let α2 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 .nil))))
        (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid .nil)))) :=
      S.hcomp (S.id₂ (.cons e6 (.cons e5 .nil))) (lift2 B natM)
    have hI := (S.interchange α1 α2 (S.id₂ (.cons e2 (.cons e1 .nil))) (S.id₂ (.cons e2 (.cons e1 .nil)))).symm
    rw [S.id_vcomp] at hI
    have hA1 := S.hcomp_assoc (lift32 B s2) (S.id₂ (.cons a_mid .nil)) (S.id₂ (.cons e2 (.cons e1 .nil)))
    rw [S.hcomp_id] at hA1
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at hA1
    rw [S.id_vcomp, S.vcomp_id] at hA1
    have hA2 := S.hcomp_assoc (S.id₂ (.cons e6 (.cons e5 .nil))) (lift2 B natM) (S.id₂ (.cons e2 (.cons e1 .nil)))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at hA2
    rw [S.id_vcomp, S.vcomp_id] at hA2
    exact hI.trans ((congrArg (fun u => S.vcomp u _) hA1).trans (congrArg (S.vcomp _) hA2))
  have hCombine : S.vcomp (S.vcomp R4 R3) (S.vcomp R2 R1) =
      S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)) := S.vcomp_assoc R4 R3 (S.vcomp R2 R1)
  have hId1 : ((Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)).app z').app (((gpsDiagData T).D a k).mapObj x) =
      .cons b1 .nil := rfl
  have hId2 : ((gpsDiagData T).D d k).mapHom
      ((((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))).app z).app x) =
      .cons e2 (.cons e1 .nil) := rfl
  have hPart1 : S.hcomp (S.id₂ (((Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)).app z').app (((gpsDiagData T).D a k).mapObj x)))
      ((((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))).nat k).app x) ≍ S.vcomp R4 R3 :=
    HEq.trans (s2_hcomp_heq S hId1 hId1 rfl rfl (s2_id₂_heq S hId1) hInner') (heq_of_eq hDistL)
  have hPart2 : S.hcomp (((Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)).nat k).app x)
      (S.id₂ (((gpsDiagData T).D d k).mapHom ((((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))).app z).app x))) ≍ S.vcomp R2 R1 :=
    HEq.trans (s2_hcomp_heq S rfl rfl hId2 hId2 hWL' (s2_id₂_heq S hId2)) (heq_of_eq hDistR)
  exact HEq.trans (s2_diag_vcomp_heq S hOuter
    (congrArg (S.comp₁ (.cons e6 (.cons e5 (.cons e4 (.cons e3 .nil))))) hId2)
    (congrArg (fun u => S.comp₁ u (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) hId1)
    (congrArg (fun u => S.comp₁ u (.cons d2 (.cons d4 (.cons t1 .nil)))) hId1)
    hPart1 hPart2) (heq_of_eq hCombine)

set_option maxHeartbeats 600000 in
theorem ωFwdRawInv_src_nat (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {z' z : T.Obj} (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z' d
    let S := strictifyBicat B
    let e4 := T.assoc₂ h (T.comp₁ g (T.comp₁ f x)) k
    let e5 := T.comp₂ (T.id₂ h) (T.assoc₂ g (T.comp₁ f x) k)
    let e6 := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
    let q1 := T.comp₂ (T.assoc₂ (T.comp₁ h g) f x) (T.id₂ k)
    let q2 := T.comp₂ (T.assoc₂ h g (T.comp₁ f x)) (T.id₂ k)
    let a1 := T.assoc₂ h g (T.comp₁ (T.comp₁ f x) k)
    let a2 := T.assoc₂ (T.comp₁ h g) (T.comp₁ f x) k
    let t3 := T.assoc₂ h g (T.comp₁ f (T.comp₁ x k))
    let t2 := T.assoc₂ (T.comp₁ h g) f (T.comp₁ x k)
    let t1 := T.assoc₂ (T.comp₁ (T.comp₁ h g) f) x k
    let c1 := T.comp₂ (T.id₂ (T.comp₁ h g)) (T.assoc₂ f x k)
    let P2 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil)))))
        (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))) :=
      S.hcomp (S.id₂ (.cons e6 .nil))
        (S.hcomp (lift32 B (T.pentHom h g (T.comp₁ f x) k)) (S.id₂ (.cons q1 .nil)))
    let P3 : S.Hom2 (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil))))
        (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil)))) :=
      S.hcomp (lift2 B (T.assocNatR h g (T.assoc₂ f x k))) (S.id₂ (.cons a2 (.cons q1 .nil)))
    let P4 : S.Hom2 (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil))))
        (.cons t3 (.cons t2 (.cons t1 .nil))) :=
      S.hcomp (S.id₂ (.cons t3 .nil)) (lift32 B (T.pentHom (T.comp₁ h g) f x k))
    (((s2TransportHom ((diagramGray (gpsDiagData T)).hom a d) rfl
      (Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) (y₁ T f)).symm
      ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp
        (binCompRaw T (T.comp₁ h g) f))).nat k).app x) ≍
    S.vcomp P4 (S.vcomp P3 P2) := by
  intro B S e4 e5 e6 q1 q2 a1 a2 t3 t2 t1 c1 P2 P3 P4
  have hTr := diag2_transportR_nat_app_heq
    (Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) (y₁ T f)).symm
    ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp (binCompRaw T (T.comp₁ h g) f))
    k x
  obtain ⟨_, _, _, hV⟩ := diag_vcomp_nat_app
    (Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)) (binCompRaw T (T.comp₁ h g) f) k x
  obtain ⟨hWR1, _, hWR3, hWR⟩ := diag_whiskerR_nat_app (binCompRaw T h g) (y₁ T f) k x
  have hNatInv : ((binCompRaw T h g).app z').natInv (.cons (T.assoc₂ f x k) .nil) =
      lift2 B (T.assocNatR h g (T.assoc₂ f x k)) :=
    binCompApp_natInv_single T h g z' (T.assoc₂ f x k)
  have hBC_hg : ((binCompRaw T h g).nat k).app (T.comp₁ f x) =
      lift32 B (T.pentHom h g (T.comp₁ f x) k) := rfl
  have hBC_hgf : ((binCompRaw T (T.comp₁ h g) f).nat k).app x =
      lift32 B (T.pentHom (T.comp₁ h g) f x k) := rfl
  have hWR' : ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).nat k).app x ≍
      S.vcomp
        (S.hcomp (lift2 B (T.assocNatR h g (T.assoc₂ f x k))) (S.id₂ (.cons a2 .nil)) :
          S.Hom2 (.cons e6 (.cons a1 (.cons a2 .nil))) (.cons t3 (.cons c1 (.cons a2 .nil))))
        (S.hcomp (S.id₂ (.cons e6 .nil)) (lift32 B (T.pentHom h g (T.comp₁ f x) k)) :
          S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 .nil)))) (.cons e6 (.cons a1 (.cons a2 .nil)))) := by
    refine s2_diag_vcomp_heq S hWR rfl rfl rfl ?_ ?_
    · exact s2_hcomp_heq S rfl rfl rfl rfl (heq_of_eq hNatInv) (s2_id₂_heq S rfl)
    · exact s2_hcomp_heq S rfl rfl rfl rfl (s2_id₂_heq S rfl) (heq_of_eq hBC_hg)
  have hDistWR :
      (S.hcomp
        (S.vcomp
          (S.hcomp (lift2 B (T.assocNatR h g (T.assoc₂ f x k))) (S.id₂ (.cons a2 .nil)) :
            S.Hom2 (.cons e6 (.cons a1 (.cons a2 .nil))) (.cons t3 (.cons c1 (.cons a2 .nil))))
          (S.hcomp (S.id₂ (.cons e6 .nil)) (lift32 B (T.pentHom h g (T.comp₁ f x) k)) :
            S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 .nil)))) (.cons e6 (.cons a1 (.cons a2 .nil)))))
        (S.id₂ (.cons q1 .nil)) :
        S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil)))))
               (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil))))) =
      S.vcomp P3 P2 := by
    let α1 : S.Hom2 (.cons e6 (.cons a1 (.cons a2 .nil))) (.cons t3 (.cons c1 (.cons a2 .nil))) :=
      S.hcomp (lift2 B (T.assocNatR h g (T.assoc₂ f x k))) (S.id₂ (.cons a2 .nil))
    let α2 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 .nil)))) (.cons e6 (.cons a1 (.cons a2 .nil))) :=
      S.hcomp (S.id₂ (.cons e6 .nil)) (lift32 B (T.pentHom h g (T.comp₁ f x) k))
    have hI := (S.interchange α1 α2 (S.id₂ (.cons q1 .nil)) (S.id₂ (.cons q1 .nil))).symm
    rw [S.id_vcomp] at hI
    have hA1 := S.hcomp_assoc (lift2 B (T.assocNatR h g (T.assoc₂ f x k))) (S.id₂ (.cons a2 .nil)) (S.id₂ (.cons q1 .nil))
    rw [S.hcomp_id] at hA1
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at hA1
    rw [S.id_vcomp, S.vcomp_id] at hA1
    have hA2 := S.hcomp_assoc (S.id₂ (.cons e6 .nil)) (lift32 B (T.pentHom h g (T.comp₁ f x) k)) (S.id₂ (.cons q1 .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at hA2
    rw [S.id_vcomp, S.vcomp_id] at hA2
    exact hI.trans ((congrArg (fun u => S.vcomp u _) hA1).trans (congrArg (S.vcomp _) hA2))
  have hVId1 : ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).app z').app (((gpsDiagData T).D a k).mapObj x) =
      .cons t3 .nil := rfl
  have hVId2 : ((gpsDiagData T).D d k).mapHom (((binCompRaw T (T.comp₁ h g) f).app z).app x) =
      .cons q1 .nil := rfl
  have hVId3 : S.comp₁ (((((y₁ T h).comp (y₁ T g)).comp (y₁ T f)).nat k).app x)
      (((gpsDiagData T).D d k).mapHom (((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).app z).app x)) =
      .cons e6 (.cons e5 (.cons e4 (.cons q2 .nil))) := hWR1
  refine HEq.trans hTr (s2_diag_vcomp_heq S hV
    ((congrArg (fun u => S.comp₁ u (((gpsDiagData T).D d k).mapHom (((binCompRaw T (T.comp₁ h g) f).app z).app x))) hVId3).trans
      (congrArg (S.comp₁ (.cons e6 (.cons e5 (.cons e4 (.cons q2 .nil))))) hVId2))
    (congrArg (fun u => S.comp₁ u (.cons c1 (.cons a2 (.cons q1 .nil)))) hVId1)
    (congrArg (fun u => S.comp₁ u (.cons t2 (.cons t1 .nil))) hVId1)
    ?_ ?_)
  · exact s2_hcomp_heq S hVId1 hVId1 rfl rfl (s2_id₂_heq S hVId1) (heq_of_eq hBC_hgf)
  · exact HEq.trans (s2_hcomp_heq S hVId3 hWR3.symm hVId2 hVId2 hWR' (s2_id₂_heq S hVId2)) (heq_of_eq hDistWR)

end TriDHTT
