/-
  TriDHTT — Forward Associativity Modification Naturality (`ωFwd_nat`, Part 2)
  Completes Section 4B.3 (LHS bicategorical evaluation) and Section 4B.4
  (strictified conjugation, `ωFwdInv_nat`, and `ωFwd_nat`).
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Coherence.GPSCoherenceFwdWNat

set_option autoImplicit false

namespace TriDHTT

/-! ### Section 4B.3: LHS Bicategorical Evaluation -/

private theorem bicat_triangle_inv_wnat2 (C : Bicategory) {w0 w1 w2 : C.Obj}
    (u : C.Hom w1 w2) (s : C.Hom w0 w1) :
    C.vcomp (C.assocInv u (C.id₁ w1) s) (C.hcomp (C.id₂ u) (C.leftUnitorInv s)) =
      C.hcomp (C.rightUnitorInv u) (C.id₂ s) := by
  have hT := C.triangle u s
  have h1 := congrArg (fun w => C.vcomp (C.assocInv u (C.id₁ w1) s)
    (C.vcomp (C.hcomp (C.id₂ u) (C.leftUnitorInv s))
      (C.vcomp w (C.hcomp (C.rightUnitorInv u) (C.id₂ s))))) hT
  simp only [C.vcomp_assoc] at h1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.leftUnitorInv s)) (C.hcomp (C.id₂ u) (C.leftUnitorHom s)),
      C.interchange, C.id_vcomp, C.leftUnitor_inv_hom, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.assocInv u (C.id₁ w1) s) (C.assocHom u (C.id₁ w1) s),
      C.assoc_inv_hom, C.id_vcomp] at h1
  rw [C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id] at h1
  exact h1.symm

/-- Collapses the 6-step outer associator + `m` wrapper (appearing on both LHS and RHS of
`ωFwdInv_nat`) into the 3-step `W_simple` wrapper applied to `B.comp₁ p q`. -/
private theorem w_outer_eq_w_simple (B : Bicategory) {w0 w1 w2 w3 w4 w5 : B.Obj}
    (c3 : B.Hom w4 w5) (c2 : B.Hom w3 w4) (c1 : B.Hom w2 w3)
    (u3 : B.Hom w2 w5) (p : B.Hom w1 w2) (q : B.Hom w0 w1)
    (m : B.Hom2 u3 (B.comp₁ c3 (B.comp₁ c2 c1))) :
    B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom c1 p q)))
      (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 (B.comp₁ c1 p) q))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 p)) q)
          (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 p)) (B.id₂ q))
            (B.vcomp (B.hcomp (B.assocHom c3 (B.comp₁ c2 c1) p) (B.id₂ q))
              (B.vcomp (B.hcomp (B.hcomp m (B.id₂ p)) (B.id₂ q))
                (B.assocInv u3 p q)))))) =
    B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 (B.comp₁ p q)))
      (B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) (B.comp₁ p q))
        (B.hcomp m (B.id₂ (B.comp₁ p q)))) := by
  -- Step 1: Naturality of `assocInv` pushes `m` past `assocInv u3 p q`
  have hM :
      B.vcomp (B.hcomp (B.hcomp m (B.id₂ p)) (B.id₂ q)) (B.assocInv u3 p q) =
      B.vcomp (B.assocInv (B.comp₁ c3 (B.comp₁ c2 c1)) p q) (B.hcomp m (B.id₂ (B.comp₁ p q))) := by
    rw [← B.hcomp_id p q]
    exact B.assocInv_natural m (B.id₂ p) (B.id₂ q)
  rw [hM]
  simp only [← B.vcomp_assoc]
  refine congrArg (fun w => B.vcomp w (B.hcomp m (B.id₂ (B.comp₁ p q)))) ?_
  simp only [B.vcomp_assoc]
  -- Step 2: Push `((id c3 ⋆ assocHom c2 c1 p) ⋆ id q)` past `assocHom c3 (c2 ∘ (c1 ∘ p)) q`
  have hNat1 :
      B.vcomp (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 p)) q)
        (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 p)) (B.id₂ q)) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.assocHom c2 c1 p) (B.id₂ q)))
        (B.assocHom c3 (B.comp₁ (B.comp₁ c2 c1) p) q) :=
    (B.assoc_natural (B.id₂ c3) (B.assocHom c2 c1 p) (B.id₂ q)).symm
  rw [← B.vcomp_assoc (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 p)) q), hNat1, B.vcomp_assoc]
  -- Step 3: Pentagon for `(c3, B.comp₁ c2 c1, p, q)`
  have hPent1 :
      B.vcomp (B.assocHom c3 (B.comp₁ (B.comp₁ c2 c1) p) q)
        (B.vcomp (B.hcomp (B.assocHom c3 (B.comp₁ c2 c1) p) (B.id₂ q))
          (B.assocInv (B.comp₁ c3 (B.comp₁ c2 c1)) p q)) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.assocInv (B.comp₁ c2 c1) p q))
        (B.assocHom c3 (B.comp₁ c2 c1) (B.comp₁ p q)) := by
    have hP := B.pentagon c3 (B.comp₁ c2 c1) p q
    have h1 := congrArg (fun w => B.vcomp (B.hcomp (B.id₂ c3) (B.assocInv (B.comp₁ c2 c1) p q))
      (B.vcomp w (B.assocInv (B.comp₁ c3 (B.comp₁ c2 c1)) p q))) hP
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.assocInv (B.comp₁ c2 c1) p q))
          (B.hcomp (B.id₂ c3) (B.assocHom (B.comp₁ c2 c1) p q)),
        B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp,
        B.assoc_hom_inv, B.vcomp_id] at h1
    exact h1
  rw [hPent1]
  -- Step 4: Inside `id c3 ⋆ (...)`, apply pentagon for `(c2, c1, p, q)`
  have hPent2 :
      B.vcomp (B.hcomp (B.id₂ c2) (B.assocHom c1 p q))
        (B.vcomp (B.assocHom c2 (B.comp₁ c1 p) q)
          (B.vcomp (B.hcomp (B.assocHom c2 c1 p) (B.id₂ q))
            (B.assocInv (B.comp₁ c2 c1) p q))) =
      B.assocHom c2 c1 (B.comp₁ p q) := by
    rw [← B.vcomp_assoc (B.assocHom c2 (B.comp₁ c1 p) q),
        ← B.vcomp_assoc (B.hcomp (B.id₂ c2) (B.assocHom c1 p q)),
        B.pentagon c2 c1 p q, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id]
  simp only [← B.vcomp_assoc]
  refine congrArg (fun w => B.vcomp w (B.assocHom c3 (B.comp₁ c2 c1) (B.comp₁ p q))) ?_
  rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  simp only [B.vcomp_assoc]
  exact congrArg (B.hcomp (B.id₂ c3)) hPent2

set_option maxHeartbeats 600000 in
/-- Evaluates `P = gpsCompL T z c d h₁` on `yonedaCompNatBicat T z β α x` into
`B.assocHom c2 c1 l1_1 ∘ (ωFwdM_split T β α x ⋆ id l1_1) ∘ T.comp2NatL ... (T.id₂ h₁) ...`. -/
private theorem ωFwdInv_nat_lhs_step4 (T : GPSTricategory) {a b c d z : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (h₁ : T.Hom₁ c d) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    let C := T.hom z c
    let P := gpsCompL T z c d h₁
    let c2_z := T.comp₂ β (T.id₂ (T.comp₁ f₂ x))
    let c1_z := T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))
    let l1_1_z := T.assoc₂ g₁ f₁ x
    let l1_2_z := T.assoc₂ g₂ f₂ x
    let lBA_z := T.comp₂ (T.comp₂ β α) (T.id₂ x)
    let c2 := T.comp₂ (T.id₂ h₁) c2_z
    let c1 := T.comp₂ (T.id₂ h₁) c1_z
    let l1_1 := T.comp₂ (T.id₂ h₁) l1_1_z
    B.vcomp (B.hcomp (B.id₂ c2) (P.mapCompInv c1_z l1_1_z))
      (B.vcomp (P.mapCompInv c2_z (C.comp₁ c1_z l1_1_z))
        (B.vcomp (P.mapHom2 (yonedaCompNatBicat T z β α x))
          (P.mapCompHom l1_2_z lBA_z))) =
    B.vcomp (B.assocHom c2 c1 l1_1)
      (B.vcomp (B.hcomp (ωFwdM_split T β α x) (B.id₂ l1_1))
        (T.comp2NatL l1_1_z l1_2_z (T.id₂ h₁) lBA_z (T.comp₂ β (T.comp₂ α (T.id₂ x)))
          ((T.assoc z a b c).toFun.natHom
            (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)))) := by
  intro B C P c2_z c1_z l1_1_z l1_2_z lBA_z c2 c1 l1_1
  let sp_z := gpsComp2Split T β (T.comp₂ α (T.id₂ x))
  let nat_z := (T.assoc z a b c).toFun.natHom
    (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)
  have hYcb : yonedaCompNatBicat T z β α x =
      C.vcomp (C.assocHom c2_z c1_z l1_1_z) (C.vcomp (C.hcomp sp_z (C.id₂ l1_1_z)) nat_z) := rfl
  have hAssocInv :
      (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ (P.mapHom c2_z)) (P.mapCompInv c1_z l1_1_z))
        ((T.hom z d).vcomp (P.mapCompInv c2_z (C.comp₁ c1_z l1_1_z))
          (P.mapHom2 (C.assocHom c2_z c1_z l1_1_z))) =
      (T.hom z d).vcomp ((T.hom z d).assocHom (P.mapHom c2_z) (P.mapHom c1_z) (P.mapHom l1_1_z))
        ((T.hom z d).vcomp ((T.hom z d).hcomp (P.mapCompInv c2_z c1_z) ((T.hom z d).id₂ (P.mapHom l1_1_z)))
          (P.mapCompInv (C.comp₁ c2_z c1_z) l1_1_z)) := by
    have hA := P.map_assoc c2_z c1_z l1_1_z
    have h1 := congrArg (fun m => (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ (P.mapHom c2_z)) (P.mapCompInv c1_z l1_1_z))
      ((T.hom z d).vcomp (P.mapCompInv c2_z (C.comp₁ c1_z l1_1_z))
        ((T.hom z d).vcomp m ((T.hom z d).vcomp ((T.hom z d).hcomp (P.mapCompInv c2_z c1_z) ((T.hom z d).id₂ (P.mapHom l1_1_z)))
          (P.mapCompInv (C.comp₁ c2_z c1_z) l1_1_z))))) hA
    simp only [(T.hom z d).vcomp_assoc] at h1
    rw [← (T.hom z d).vcomp_assoc (P.mapCompInv c2_z (C.comp₁ c1_z l1_1_z)) (P.mapCompHom c2_z (C.comp₁ c1_z l1_1_z)),
        P.mapComp_inv_hom, (T.hom z d).id_vcomp,
        ← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ (P.mapHom c2_z)) (P.mapCompInv c1_z l1_1_z))
          ((T.hom z d).hcomp ((T.hom z d).id₂ (P.mapHom c2_z)) (P.mapCompHom c1_z l1_1_z)),
        (T.hom z d).interchange, (T.hom z d).id_vcomp, P.mapComp_inv_hom, (T.hom z d).hcomp_id, (T.hom z d).id_vcomp] at h1
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp (P.mapCompHom c2_z c1_z) ((T.hom z d).id₂ (P.mapHom l1_1_z)))
          ((T.hom z d).hcomp (P.mapCompInv c2_z c1_z) ((T.hom z d).id₂ (P.mapHom l1_1_z))),
        (T.hom z d).interchange, (T.hom z d).id_vcomp, P.mapComp_hom_inv, (T.hom z d).hcomp_id, (T.hom z d).id_vcomp,
        P.mapComp_hom_inv, (T.hom z d).vcomp_id] at h1
    exact h1
  have hNatInv :
      (T.hom z d).vcomp (P.mapCompInv (C.comp₁ c2_z c1_z) l1_1_z) (P.mapHom2 (C.hcomp sp_z (C.id₂ l1_1_z))) =
      (T.hom z d).vcomp ((T.hom z d).hcomp (P.mapHom2 sp_z) ((T.hom z d).id₂ (P.mapHom l1_1_z)))
        (P.mapCompInv (T.comp₂ β (T.comp₂ α (T.id₂ x))) l1_1_z) := by
    have hN := P.mapCompInv_natural sp_z (C.id₂ l1_1_z)
    rw [P.map_id₂] at hN
    exact hN.symm
  have hComp2L :
      (T.hom z d).vcomp (P.mapCompInv (T.comp₂ β (T.comp₂ α (T.id₂ x))) l1_1_z)
        ((T.hom z d).vcomp (P.mapHom2 nat_z) (P.mapCompHom l1_2_z lBA_z)) =
      T.comp2NatL l1_1_z l1_2_z (T.id₂ h₁) lBA_z (T.comp₂ β (T.comp₂ α (T.id₂ x))) nat_z := by
    dsimp only [P, gpsCompL, Pseudofunctor.fixLeft, GPSTricategoryData.comp2NatL,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃]
    simp only [(T.hom z d).vcomp_assoc]
    refine congrArg ((T.hom z d).vcomp _) ?_
    rw [← (T.hom z d).vcomp_assoc ((T.comp z c d).mapHom2 _), ← (T.comp z c d).map_vcomp,
        ← (T.hom z d).vcomp_assoc ((T.comp z c d).mapHom2 _), ← (T.comp z c d).map_vcomp]
    refine congrArg (fun w => (T.hom z d).vcomp ((T.comp z c d).mapHom2 w) _) (Prod.ext ?_ ?_)
    · change (T.hom c d).vcomp ((T.hom c d).vcomp ((T.hom c d).leftUnitorInv (T.id₂ h₁)) ((T.hom c d).id₂ (T.id₂ h₁)))
          ((T.hom c d).leftUnitorHom (T.id₂ h₁)) =
        (T.hom c d).vcomp ((T.hom c d).rightUnitorInv (T.id₂ h₁)) ((T.hom c d).leftUnitorHom (T.id₂ h₁))
      rw [(T.hom c d).vcomp_id, (T.hom c d).leftUnitor_inv_hom,
          (T.hom c d).leftUnitor_id_eq_rightUnitor_id, (T.hom c d).rightUnitor_inv_hom]
    · change (T.hom z c).vcomp ((T.hom z c).vcomp ((T.hom z c).id₂ _) nat_z) ((T.hom z c).id₂ _) = nat_z
      rw [(T.hom z c).id_vcomp, (T.hom z c).vcomp_id]
  change (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ (P.mapHom c2_z)) (P.mapCompInv c1_z l1_1_z))
      ((T.hom z d).vcomp (P.mapCompInv c2_z (C.comp₁ c1_z l1_1_z))
        ((T.hom z d).vcomp (P.mapHom2 (yonedaCompNatBicat T z β α x))
          (P.mapCompHom l1_2_z lBA_z))) = _
  rw [hYcb, P.map_vcomp, P.map_vcomp]
  simp only [← (T.hom z d).vcomp_assoc]
  rw [(T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ (P.mapHom c2_z)) (P.mapCompInv c1_z l1_1_z)), hAssocInv]
  simp only [(T.hom z d).vcomp_assoc]
  rw [← (T.hom z d).vcomp_assoc (P.mapCompInv (C.comp₁ c2_z c1_z) l1_1_z), hNatInv, (T.hom z d).vcomp_assoc,
      ← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp (P.mapCompInv c2_z c1_z) ((T.hom z d).id₂ (P.mapHom l1_1_z))),
      (T.hom z d).interchange, (T.hom z d).id_vcomp, hComp2L]
  rfl

set_option maxHeartbeats 800000 in
/-- Middle square of the LHS: relates `(id c3 ⋆ T.comp2NatL (id h₁) nat_ba)` composed with
`natInv` and `gpsComp2Split` to `T.comp2NatL γ nat_ba`. -/
private theorem ωFwdInv_nat_lhs_sq2 (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let b2_mid := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.comp₂ α (T.id₂ x)))
    let l1_1 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₁ f₁ x)
    let l1_2 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x)
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let rG := T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
    let nat_ba := (T.assoc z a b c).toFun.natHom
      (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)
    let φ_g := T.comp2NatL (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x) γ
      (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) nat_ba
    let φ_h1 := T.comp2NatL (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x) (T.id₂ h₁)
      (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x))) nat_ba
    B.vcomp (B.assocHom c3 b2_mid l1_1)
      (B.vcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))) (B.id₂ l1_1)) φ_g) =
    B.vcomp (B.hcomp (B.id₂ c3) φ_h1)
      (B.vcomp (B.assocHom c3 l1_2 lBA)
        (B.vcomp (B.hcomp ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)) (B.id₂ lBA))
          (B.vcomp (B.assocInv l2 rG lBA)
            (B.hcomp (B.id₂ l2) (gpsComp2Split T γ (T.comp₂ (T.comp₂ β α) (T.id₂ x))))))) := by
  intro B c3 b2_mid l1_1 l1_2 lBA l2 rG nat_ba φ_g φ_h1
  let P := (T.hom c d).prod (T.hom z c)
  let F := T.comp z c d
  let D := T.hom z c
  let C := T.hom c d
  let s := T.comp₂ (T.comp₂ β α) (T.id₂ x)
  let s' := T.comp₂ β (T.comp₂ α (T.id₂ x))
  let u := T.assoc₂ g₂ f₂ x
  let t := T.assoc₂ g₁ f₁ x
  let e1 : P.Hom (h₁, T.comp₁ g₂ (T.comp₁ f₂ x)) (h₂, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
    (γ, T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
  let e2 : P.Hom (h₁, T.comp₁ g₁ (T.comp₁ f₁ x)) (h₁, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
    (T.id₂ h₁, s')
  let e3 : P.Hom (h₁, T.comp₁ (T.comp₁ g₁ f₁) x) (h₁, T.comp₁ g₁ (T.comp₁ f₁ x)) :=
    (T.id₂ h₁, t)
  let d2 : P.Hom (h₁, T.comp₁ (T.comp₁ g₂ f₂) x) (h₁, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
    (T.id₂ h₁, u)
  let d3 : P.Hom (h₁, T.comp₁ (T.comp₁ g₁ f₁) x) (h₁, T.comp₁ (T.comp₁ g₂ f₂) x) :=
    (T.id₂ h₁, s)
  let f1 : P.Hom (h₂, T.comp₁ (T.comp₁ g₂ f₂) x) (h₂, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
    (T.id₂ h₂, u)
  let f2 : P.Hom (h₁, T.comp₁ (T.comp₁ g₂ f₂) x) (h₂, T.comp₁ (T.comp₁ g₂ f₂) x) :=
    (γ, T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
  let bs : P.Hom (h₁, T.comp₁ (T.comp₁ g₁ f₁) x) (h₂, T.comp₁ (T.comp₁ g₂ f₂) x) := (γ, s)
  let bs' : P.Hom (h₁, T.comp₁ g₁ (T.comp₁ f₁ x)) (h₂, T.comp₁ g₂ (T.comp₁ f₂ x)) := (γ, s')
  let h3L := B.vcomp (F.mapCompHom e1 (P.comp₁ e2 e3)) (B.hcomp (B.id₂ c3) (F.mapCompHom e2 e3))
  suffices hMain :
      B.vcomp h3L
        (B.vcomp (B.assocHom c3 b2_mid l1_1)
          (B.vcomp (B.hcomp (gpsComp2Split T γ s') (B.id₂ l1_1)) φ_g)) =
      B.vcomp h3L
        (B.vcomp (B.hcomp (B.id₂ c3) φ_h1)
          (B.vcomp (B.assocHom c3 l1_2 lBA)
            (B.vcomp (B.hcomp ((gpsCompL₂ T z c d γ).natInv u) (B.id₂ lBA))
              (B.vcomp (B.assocInv l2 rG lBA)
                (B.hcomp (B.id₂ l2) (gpsComp2Split T γ s)))))) by
    let h3LInv := B.vcomp (B.hcomp (B.id₂ c3) (F.mapCompInv e2 e3)) (F.mapCompInv e1 (P.comp₁ e2 e3))
    have hCancel : B.vcomp h3LInv h3L = B.id₂ _ := by
      dsimp only [h3LInv, h3L]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (F.mapCompInv e1 (P.comp₁ e2 e3)),
          F.mapComp_inv_hom, B.id_vcomp, B.interchange, B.id_vcomp, F.mapComp_inv_hom, B.hcomp_id]
    have hRes := congrArg (B.vcomp h3LInv) hMain
    rw [← B.vcomp_assoc h3LInv h3L, hCancel, B.id_vcomp,
        ← B.vcomp_assoc h3LInv h3L, hCancel, B.id_vcomp] at hRes
    exact hRes
  let targetM : P.Hom2 (P.comp₁ f1 bs) (P.comp₁ e1 (P.comp₁ e2 e3)) :=
    (C.vcomp (C.assocHom γ (C.id₁ h₁) (C.id₁ h₁))
      (C.vcomp (C.hcomp (C.rightUnitorInv γ) (C.id₂ (C.id₁ h₁)))
        (C.vcomp (C.rightUnitorInv γ) (C.leftUnitorHom γ))),
     D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ g₂ (T.comp₁ f₂ x)))) nat_ba)
      (D.leftUnitorInv (D.comp₁ u s)))
  have hLHS :
      B.vcomp h3L
        (B.vcomp (B.assocHom c3 b2_mid l1_1)
          (B.vcomp (B.hcomp (gpsComp2Split T γ s') (B.id₂ l1_1)) φ_g)) =
      B.vcomp (F.mapHom2 targetM) (F.mapCompHom f1 bs) := by
    have hA1 : B.vcomp h3L (B.assocHom c3 b2_mid l1_1) =
        B.vcomp (F.mapHom2 (P.assocHom e1 e2 e3))
          (B.vcomp (F.mapCompHom (P.comp₁ e1 e2) e3)
            (B.hcomp (F.mapCompHom e1 e2) (B.id₂ l1_1))) := by
      dsimp only [h3L]; rw [B.vcomp_assoc]; exact (F.map_assoc e1 e2 e3).symm
    rw [← B.vcomp_assoc h3L, hA1]
    simp only [B.vcomp_assoc]
    have hSpCancel :
        B.vcomp (B.hcomp (F.mapCompHom e1 e2) (B.id₂ l1_1))
          (B.hcomp (gpsComp2Split T γ s') (B.id₂ l1_1)) =
        B.hcomp (F.mapHom2 ((C.rightUnitorInv γ, D.leftUnitorInv s') :
            P.Hom2 bs' (P.comp₁ e1 e2))) (B.id₂ l1_1) := by
      rw [B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp m (B.id₂ l1_1))
      dsimp only [gpsComp2Split, GPSTricategoryData.comp₃, F, e1, e2]
      rw [← B.vcomp_assoc, (T.comp z c d).mapComp_hom_inv, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (F.mapCompHom e1 e2) (B.id₂ l1_1)), hSpCancel]
    have hNat1 := (F.mapComp_natural
      ((C.rightUnitorInv γ, D.leftUnitorInv s') : P.Hom2 bs' (P.comp₁ e1 e2))
      (P.id₂ e3)).symm
    rw [F.map_id₂] at hNat1
    rw [← B.vcomp_assoc (F.mapCompHom (P.comp₁ e1 e2) e3), hNat1, B.vcomp_assoc]
    dsimp only [φ_g, GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, F, B]
    rw [← (T.hom z d).vcomp_assoc ((T.comp z c d).mapCompHom bs' e3),
        (T.comp z c d).mapComp_hom_inv, (T.hom z d).id_vcomp]
    simp only [← (T.hom z d).vcomp_assoc, ← (T.comp z c d).map_vcomp]
    refine congrArg (fun m => (T.hom z d).vcomp ((T.comp z c d).mapHom2 m) _) ?_
    apply Prod.ext
    · dsimp only [P, Bicategory.prod, targetM]
    · dsimp only [P, Bicategory.prod, targetM, e1, e2, e3]
      have hLUc : D.vcomp (D.assocHom (D.id₁ (T.comp₁ g₂ (T.comp₁ f₂ x))) s' t)
          (D.hcomp (D.leftUnitorInv s') (D.id₂ t)) = D.leftUnitorInv (D.comp₁ s' t) := by
        have h := (D.leftUnitor_comp s' t).symm
        have hA := congrArg (fun w => D.vcomp (D.assocHom (D.id₁ (T.comp₁ g₂ (T.comp₁ f₂ x))) s' t)
          (D.vcomp (D.hcomp (D.leftUnitorInv s') (D.id₂ t)) (D.vcomp w (D.leftUnitorInv (D.comp₁ s' t))))) h
        simp only [D.vcomp_assoc] at hA
        rw [← D.vcomp_assoc (D.hcomp (D.leftUnitorInv s') (D.id₂ t)), D.interchange, D.id_vcomp,
            D.leftUnitor_inv_hom, D.hcomp_id, D.id_vcomp,
            ← D.vcomp_assoc (D.assocHom _ _ _), D.assoc_hom_inv, D.id_vcomp,
            D.leftUnitor_hom_inv, D.vcomp_id] at hA
        exact hA.symm
      have hN := D.leftUnitor_natural nat_ba
      have hN2 := congrArg (fun w => D.vcomp (D.leftUnitorInv (D.comp₁ s' t))
        (D.vcomp w (D.leftUnitorInv (D.comp₁ u s)))) hN
      simp only [D.vcomp_assoc] at hN2
      rw [D.leftUnitor_hom_inv, D.vcomp_id,
          ← D.vcomp_assoc (D.leftUnitorInv (D.comp₁ s' t)), D.leftUnitor_inv_hom, D.id_vcomp] at hN2
      rw [← D.vcomp_assoc (D.assocHom _ s' t), hLUc]
      exact hN2
  have hRHS :
      B.vcomp h3L
        (B.vcomp (B.hcomp (B.id₂ c3) φ_h1)
          (B.vcomp (B.assocHom c3 l1_2 lBA)
            (B.vcomp (B.hcomp ((gpsCompL₂ T z c d γ).natInv u) (B.id₂ lBA))
              (B.vcomp (B.assocInv l2 rG lBA)
                (B.hcomp (B.id₂ l2) (gpsComp2Split T γ s)))))) =
      B.vcomp (F.mapHom2 targetM) (F.mapCompHom f1 bs) := by
    let m1 : P.Hom2 (P.comp₁ d2 d3) (P.comp₁ e2 e3) :=
      (C.vcomp (C.rightUnitorInv (C.id₁ h₁)) (C.leftUnitorHom (C.id₁ h₁)), nat_ba)
    have hStep1 :
        B.vcomp (B.hcomp (B.id₂ c3) (F.mapCompHom e2 e3)) (B.hcomp (B.id₂ c3) φ_h1) =
        B.vcomp (B.hcomp (B.id₂ c3) (F.mapHom2 m1)) (B.hcomp (B.id₂ c3) (F.mapCompHom d2 d3)) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp (B.id₂ c3) m)
      dsimp only [φ_h1, GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, F, m1]
      rw [← B.vcomp_assoc, ← B.vcomp_assoc, (T.comp z c d).mapComp_hom_inv, B.id_vcomp]
    dsimp only [B] at hStep1
    dsimp only [h3L, B]
    simp only [(T.hom z d).vcomp_assoc]
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ c3) (F.mapCompHom e2 e3)), hStep1,
        (T.hom z d).vcomp_assoc]
    have hNat1 := (F.mapComp_natural (P.id₂ e1) m1).symm
    rw [F.map_id₂] at hNat1
    rw [← (T.hom z d).vcomp_assoc (F.mapCompHom e1 (P.comp₁ e2 e3)), hNat1, (T.hom z d).vcomp_assoc]
    have hA1 := (F.map_assoc e1 d2 d3).symm
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ c3) (F.mapCompHom d2 d3)),
        ← (T.hom z d).vcomp_assoc (F.mapCompHom e1 (P.comp₁ d2 d3)), hA1]
    simp only [(T.hom z d).vcomp_assoc]
    let m2 : P.Hom2 (P.comp₁ f1 f2) (P.comp₁ e1 d2) :=
      (C.vcomp (C.rightUnitorInv γ) (C.leftUnitorHom γ),
       D.vcomp (D.leftUnitorInv u) (D.rightUnitorHom u))
    have hStep2 :
        (T.hom z d).vcomp ((T.hom z d).hcomp (F.mapCompHom e1 d2) ((T.hom z d).id₂ lBA))
          ((T.hom z d).hcomp ((gpsCompL₂ T z c d γ).natInv u) ((T.hom z d).id₂ lBA)) =
        (T.hom z d).vcomp ((T.hom z d).hcomp (F.mapHom2 m2) ((T.hom z d).id₂ lBA))
          ((T.hom z d).hcomp (F.mapCompHom f1 f2) ((T.hom z d).id₂ lBA)) := by
      erw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp m (B.id₂ lBA))
      dsimp only [gpsCompL₂, psNatWhiskerL, fixLeft₂, Pseudofunctor.fixLeft, F, m2, e1, d2, f1, f2]
      erw [← B.vcomp_assoc, ← B.vcomp_assoc, (T.comp z c d).mapComp_hom_inv, B.id_vcomp]; rfl
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp (F.mapCompHom e1 d2) ((T.hom z d).id₂ lBA)), hStep2]
    change (T.hom z d).vcomp (F.mapHom2 (P.hcomp (P.id₂ e1) m1))
      ((T.hom z d).vcomp (F.mapHom2 (P.assocHom e1 d2 d3))
        ((T.hom z d).vcomp (F.mapCompHom (P.comp₁ e1 d2) d3)
          ((T.hom z d).vcomp
            ((T.hom z d).vcomp ((T.hom z d).hcomp (F.mapHom2 m2) ((T.hom z d).id₂ lBA))
              ((T.hom z d).hcomp (F.mapCompHom f1 f2) ((T.hom z d).id₂ lBA)))
            ((T.hom z d).vcomp ((T.hom z d).assocInv l2 rG lBA)
              ((T.hom z d).hcomp ((T.hom z d).id₂ l2) (gpsComp2Split T γ s)))))) = _
    have hNat2 := (F.mapComp_natural m2 (P.id₂ d3)).symm
    rw [F.map_id₂] at hNat2
    simp only [(T.hom z d).vcomp_assoc]
    rw [← (T.hom z d).vcomp_assoc (F.mapCompHom (P.comp₁ e1 d2) d3), hNat2]
    simp only [(T.hom z d).vcomp_assoc]
    have hA2 :
        (T.hom z d).vcomp (F.mapCompHom (P.comp₁ f1 f2) d3)
          ((T.hom z d).vcomp ((T.hom z d).hcomp (F.mapCompHom f1 f2) ((T.hom z d).id₂ lBA)) ((T.hom z d).assocInv l2 rG lBA)) =
        (T.hom z d).vcomp (F.mapHom2 (P.assocInv f1 f2 d3))
          ((T.hom z d).vcomp (F.mapCompHom f1 (P.comp₁ f2 d3))
            ((T.hom z d).hcomp ((T.hom z d).id₂ l2) (F.mapCompHom f2 d3))) := by
      have hA := F.map_assoc f1 f2 d3
      have h1 := congrArg (fun m => (T.hom z d).vcomp (F.mapHom2 (P.assocInv f1 f2 d3))
        ((T.hom z d).vcomp m ((T.hom z d).assocInv l2 rG lBA))) hA
      simp only [(T.hom z d).vcomp_assoc] at h1
      rw [← (T.hom z d).vcomp_assoc (F.mapHom2 (P.assocInv f1 f2 d3)), ← F.map_vcomp, P.assoc_inv_hom,
          F.map_id₂, (T.hom z d).id_vcomp, (T.hom z d).assoc_hom_inv, (T.hom z d).vcomp_id] at h1
      exact h1
    erw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp (F.mapCompHom f1 f2) ((T.hom z d).id₂ lBA)),
        ← (T.hom z d).vcomp_assoc (F.mapCompHom (P.comp₁ f1 f2) d3), hA2]
    simp only [(T.hom z d).vcomp_assoc]
    let m3 : P.Hom2 bs (P.comp₁ f2 d3) := (C.rightUnitorInv γ, D.leftUnitorInv s)
    have hStep3 :
        (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ l2) (F.mapCompHom f2 d3))
          ((T.hom z d).hcomp ((T.hom z d).id₂ l2) (gpsComp2Split T γ s)) =
        (T.hom z d).hcomp ((T.hom z d).id₂ l2) (F.mapHom2 m3) := by
      rw [B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.hcomp (B.id₂ l2) m)
      dsimp only [gpsComp2Split, GPSTricategoryData.comp₃, F, m3, f2, d3]
      rw [← B.vcomp_assoc, (T.comp z c d).mapComp_hom_inv, B.id_vcomp]
    erw [hStep3]
    have hNat3 := (F.mapComp_natural (P.id₂ f1) m3).symm
    rw [F.map_id₂] at hNat3
    erw [hNat3]
    erw [← (T.hom z d).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp,
         ← (T.hom z d).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp,
         ← (T.hom z d).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp,
         ← (T.hom z d).vcomp_assoc (F.mapHom2 _), ← F.map_vcomp]
    refine congrArg (fun m => (T.hom z d).vcomp (F.mapHom2 m) _) ?_
    apply Prod.ext
    · dsimp only [P, Bicategory.prod, targetM, m1, m2, m3, e1, e2, e3, d2, d3, f1, f2]
      have hMid : C.vcomp (C.rightUnitorInv (C.id₁ h₁)) (C.leftUnitorHom (C.id₁ h₁)) =
          C.id₂ (C.comp₁ (C.id₁ h₁) (C.id₁ h₁)) := by
        rw [C.leftUnitor_id_eq_rightUnitor_id, C.rightUnitor_inv_hom]
      erw [hMid, C.hcomp_id, C.id_vcomp]
      simp only [(T.hom c d).vcomp_assoc]
      apply congrArg (C.vcomp (C.assocHom γ (C.id₁ h₁) (C.id₁ h₁)))
      have hSp : C.hcomp (C.vcomp (C.rightUnitorInv γ) (C.leftUnitorHom γ)) (C.id₂ (C.id₁ h₁)) =
          C.vcomp (C.hcomp (C.rightUnitorInv γ) (C.id₂ (C.id₁ h₁)))
            (C.hcomp (C.leftUnitorHom γ) (C.id₂ (C.id₁ h₁))) := by
        rw [C.interchange, C.id_vcomp]
      erw [hSp, C.vcomp_assoc]
      apply congrArg (C.vcomp (C.hcomp (C.rightUnitorInv γ) (C.id₂ (C.id₁ h₁))))
      erw [← C.vcomp_assoc, (C.leftUnitor_comp γ (C.id₁ h₁)).symm]
      exact (C.leftUnitor_natural (C.rightUnitorInv γ)).symm
    · dsimp only [P, Bicategory.prod, targetM, m1, m2, m3, e1, e2, e3, d2, d3, f1, f2]
      have hTail :
          D.vcomp (D.assocHom (D.id₁ (T.comp₁ g₂ (T.comp₁ f₂ x))) u s)
            (D.vcomp (D.hcomp (D.vcomp (D.leftUnitorInv u) (D.rightUnitorHom u)) (D.id₂ s))
              (D.vcomp (D.assocInv u (D.id₁ (T.comp₁ (T.comp₁ g₂ f₂) x)) s)
                (D.hcomp (D.id₂ u) (D.leftUnitorInv s)))) =
          D.leftUnitorInv (D.comp₁ u s) := by
        rw [bicat_triangle_inv_wnat2 D u s, D.interchange, D.id_vcomp, D.vcomp_assoc,
            D.rightUnitor_hom_inv, D.vcomp_id]
        have h := (D.leftUnitor_comp u s).symm
        have hA := congrArg (fun w => D.vcomp (D.assocHom (D.id₁ (T.comp₁ g₂ (T.comp₁ f₂ x))) u s)
          (D.vcomp (D.hcomp (D.leftUnitorInv u) (D.id₂ s)) (D.vcomp w (D.leftUnitorInv (D.comp₁ u s))))) h
        simp only [D.vcomp_assoc] at hA
        rw [← D.vcomp_assoc (D.hcomp (D.leftUnitorInv u) (D.id₂ s)), D.interchange, D.id_vcomp,
            D.leftUnitor_inv_hom, D.hcomp_id, D.id_vcomp,
            ← D.vcomp_assoc (D.assocHom _ _ _), D.assoc_hom_inv, D.id_vcomp,
            D.leftUnitor_hom_inv, D.vcomp_id] at hA
        exact hA.symm
      simp only [(T.hom z c).vcomp_assoc]
      exact congrArg (D.vcomp (D.hcomp (D.id₂ (D.id₁ (T.comp₁ g₂ (T.comp₁ f₂ x)))) nat_ba)) hTail
  rw [hLHS, hRHS]

set_option maxHeartbeats 600000 in
/-- Combines `ωFwdInv_nat_lhs_step4` and `ωFwdInv_nat_lhs_sq2` into the inner LHS identity
(before whiskering on the right by `b1T ∘ a1T`). -/
private theorem ωFwdInv_nat_lhs_inner (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    let P := gpsCompL T z c d h₁
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let l1_1 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₁ f₁ x)
    let l1_2 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x)
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let rG := T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
    let pNat : B.Hom2 (B.comp₁ l1_2 lBA) (B.comp₁ c2 (B.comp₁ c1 l1_1)) :=
      B.vcomp (B.hcomp (B.id₂ c2) (P.mapCompInv (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
        (B.vcomp (P.mapCompInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
            ((T.hom z c).comp₁ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
          (B.vcomp (P.mapHom2 (yonedaCompNatBicat T z β α x))
            (P.mapCompHom (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))))
    let φ_g := T.comp2NatL (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x) γ
      (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x)))
      ((T.assoc z a b c).toFun.natHom
        (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
    B.vcomp (B.hcomp (B.id₂ c3) pNat)
      (B.vcomp (B.assocHom c3 l1_2 lBA)
        (B.vcomp (B.hcomp ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)) (B.id₂ lBA))
          (B.vcomp (B.assocInv l2 rG lBA)
            (B.hcomp (B.id₂ l2) (gpsComp2Split T γ (T.comp₂ (T.comp₂ β α) (T.id₂ x))))))) =
    B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 l1_1))
      (B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) l1_1)
        (B.vcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ l1_1)) φ_g)) := by
  intro B P c3 c2 c1 l1_1 l1_2 lBA l2 rG pNat φ_g
  have h4 : pNat = B.vcomp (B.assocHom c2 c1 l1_1)
      (B.vcomp (B.hcomp (ωFwdM_split T β α x) (B.id₂ l1_1))
        (T.comp2NatL (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x) (T.id₂ h₁)
          (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x)))
          ((T.assoc z a b c).toFun.natHom
            (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x)))) :=
    ωFwdInv_nat_lhs_step4 T h₁ β α x
  rw [h4]
  have hSp : B.hcomp (B.id₂ c3)
        (B.vcomp (B.assocHom c2 c1 l1_1)
          (B.vcomp (B.hcomp (ωFwdM_split T β α x) (B.id₂ l1_1))
            (T.comp2NatL (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x) (T.id₂ h₁)
              (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x)))
              ((T.assoc z a b c).toFun.natHom
                (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 l1_1))
        (B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (ωFwdM_split T β α x) (B.id₂ l1_1)))
          (B.hcomp (B.id₂ c3)
            (T.comp2NatL (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x) (T.id₂ h₁)
              (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x)))
              ((T.assoc z a b c).toFun.natHom
                (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hSp]
  simp only [B.vcomp_assoc]
  congr 1
  rw [← ωFwdInv_nat_lhs_sq2 T γ β α x]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (ωFwdM_split T β α x) (B.id₂ l1_1))),
      B.assoc_natural (B.id₂ c3) (ωFwdM_split T β α x) (B.id₂ l1_1),
      B.vcomp_assoc,
      ← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ c3) (ωFwdM_split T β α x)) (B.id₂ l1_1)),
      B.interchange, B.id_vcomp]
  rfl

set_option maxHeartbeats 800000 in
/-- Full LHS bicategorical evaluation: relates the conjugated `(id ⋆ pentHom₁) ∘ ωFwdTgtNat`
to `W_simple (a1S ∘ b1S)`, `(id u3 ⋆ T.pentHom h₁ g₁ f₁ x)`, and `T.pentSrcNat γ β α (T.id₂ x)`. -/
private theorem ωFwdInv_nat_lhs_bicat (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    let P := gpsCompL T z c d h₁
    let assocNat := (T.assoc a b c d).toFun.natHom
      (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α)
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let b2T := T.assoc₂ h₂ (T.comp₁ g₂ f₂) x
    let a2T := T.comp₂ (T.assoc₂ h₂ g₂ f₂) (T.id₂ x)
    let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
    let u1 := T.comp₂ (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x)
    let u3 := T.comp₂ γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))
    let a1T := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
    let rG := T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let b1T := T.assoc₂ h₁ (T.comp₁ g₁ f₁) x
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let l1_2 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x)
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let l1_1 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₁ f₁ x)
    let a1S := T.assoc₂ h₁ g₁ (T.comp₁ f₁ x)
    let b1S := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
    let pNat : B.Hom2 (B.comp₁ l1_2 lBA) (B.comp₁ c2 (B.comp₁ c1 l1_1)) :=
      B.vcomp (B.hcomp (B.id₂ c2) (P.mapCompInv (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
        (B.vcomp (P.mapCompInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
            ((T.hom z c).comp₁ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
          (B.vcomp (P.mapHom2 (yonedaCompNatBicat T z β α x))
            (P.mapCompHom (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))))
    let L_pent : B.Hom2 (B.comp₁ c3 (B.comp₁ c2 (B.comp₁ c1 (B.comp₁ l1_1 (B.comp₁ b1T a1T)))))
        (B.comp₁ c3 (B.comp₁ c2 (B.comp₁ c1 (B.comp₁ a1S b1S)))) :=
      B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ c1) (T.pentHom h₁ g₁ f₁ x)))
    let L4 : B.Hom2 (B.comp₁ c3 (B.comp₁ l1_2 (B.comp₁ lBA (B.comp₁ b1T a1T))))
        (B.comp₁ c3 (B.comp₁ c2 (B.comp₁ c1 (B.comp₁ l1_1 (B.comp₁ b1T a1T))))) :=
      B.hcomp (B.id₂ c3)
        (B.vcomp (B.hcomp (B.id₂ c2) (B.assocHom c1 l1_1 (B.comp₁ b1T a1T)))
          (B.vcomp (B.assocHom c2 (B.comp₁ c1 l1_1) (B.comp₁ b1T a1T))
            (B.vcomp (B.hcomp pNat (B.id₂ (B.comp₁ b1T a1T)))
              (B.assocInv l1_2 lBA (B.comp₁ b1T a1T)))))
    let nInv : B.Hom2 (B.comp₁ l2 rG) (B.comp₁ c3 l1_2) :=
      (gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)
    let L3 : B.Hom2 (B.comp₁ l2 (B.comp₁ rG (B.comp₁ lBA (B.comp₁ b1T a1T))))
        (B.comp₁ c3 (B.comp₁ l1_2 (B.comp₁ lBA (B.comp₁ b1T a1T)))) :=
      B.vcomp (B.assocHom c3 l1_2 (B.comp₁ lBA (B.comp₁ b1T a1T)))
        (B.vcomp (B.hcomp nInv (B.id₂ (B.comp₁ lBA (B.comp₁ b1T a1T))))
          (B.assocInv l2 rG (B.comp₁ lBA (B.comp₁ b1T a1T))))
    let L2 : B.Hom2 (B.comp₁ l2 (B.comp₁ b2T (B.comp₁ u1 a1T)))
        (B.comp₁ l2 (B.comp₁ rG (B.comp₁ lBA (B.comp₁ b1T a1T)))) :=
      B.hcomp (B.id₂ l2)
        (B.vcomp (B.hcomp (B.id₂ rG) (B.assocHom lBA b1T a1T))
          (B.vcomp (B.assocHom rG (B.comp₁ lBA b1T) a1T)
            (B.vcomp (B.hcomp (yonedaCompNatBicat T z γ (T.comp₂ β α) x) (B.id₂ a1T))
              (B.assocInv b2T u1 a1T))))
    let L1 : B.Hom2 (B.comp₁ l2 (B.comp₁ b2T (B.comp₁ a2T u0)))
        (B.comp₁ l2 (B.comp₁ b2T (B.comp₁ u1 a1T))) :=
      B.hcomp (B.id₂ l2) (B.hcomp (B.id₂ b2T)
        (T.comp2NatR (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
          (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x) assocNat))
    B.vcomp L_pent (B.vcomp L4 (B.vcomp L3 (B.vcomp L2 L1))) =
    B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 (B.comp₁ a1S b1S)))
      (B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) (B.comp₁ a1S b1S))
        (B.vcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ (B.comp₁ a1S b1S)))
          (B.vcomp (B.hcomp (B.id₂ u3) (T.pentHom h₁ g₁ f₁ x))
            (B.vcomp (T.pentSrcNat γ β α (T.id₂ x))
              (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
                (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0))))))) := by
  intro B P assocNat l2 b2T a2T u0 u1 u3 a1T rG lBA b1T c3 l1_2 c2 c1 l1_1 a1S b1S pNat L_pent L4 nInv L3 L2 L1
  let K := B.comp₁ b1T a1T
  let u2 := T.comp₂ γ (T.comp₂ (T.comp₂ β α) (T.id₂ x))
  let spG := gpsComp2Split T γ (T.comp₂ (T.comp₂ β α) (T.id₂ x))
  let nat_g_ba := (T.assoc z a c d).toFun.natHom
    (a := ((h₁, T.comp₁ g₁ f₁), x)) (b := ((h₂, T.comp₁ g₂ f₂), x)) ((γ, T.comp₂ β α), T.id₂ x)
  let φ_g := T.comp2NatL (T.assoc₂ g₁ f₁ x) (T.assoc₂ g₂ f₂ x) γ
    (T.comp₂ (T.comp₂ β α) (T.id₂ x)) (T.comp₂ β (T.comp₂ α (T.id₂ x)))
    ((T.assoc z a b c).toFun.natHom
      (a := ((g₁, f₁), x)) (b := ((g₂, f₂), x)) ((β, α), T.id₂ x))
  let c2R := T.comp2NatR (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
    (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x) assocNat
  -- Step 1: Simplify `T.pentSrcNat γ β α (T.id₂ x) ∘ assocInv l2 (b2T ∘ a2T) u0 ∘ (id l2 ⋆ assocInv b2T a2T u0)`
  let tail4 := B.hcomp (B.id₂ l2)
    (B.vcomp (B.assocHom u2 b1T a1T) (B.vcomp (B.hcomp nat_g_ba (B.id₂ a1T)) (B.assocInv b2T u1 a1T)))
  have hPentSrc :
      B.vcomp (T.pentSrcNat γ β α (T.id₂ x))
        (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
          (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0))) =
      B.vcomp (B.assocHom u3 l1_1 K)
        (B.vcomp (B.hcomp φ_g (B.id₂ K))
          (B.vcomp (B.assocInv l2 u2 K)
            (B.vcomp tail4 L1))) := by
    change B.vcomp
        (B.vcomp (B.assocHom u3 l1_1 K)
          (B.vcomp (B.hcomp φ_g (B.id₂ K))
            (B.vcomp (B.assocInv l2 u2 K)
              (B.vcomp tail4
                (B.vcomp (B.hcomp (B.id₂ l2) (B.vcomp (B.hcomp (B.id₂ b2T) c2R) (B.assocHom b2T a2T u0)))
                  (B.assocHom l2 (B.comp₁ b2T a2T) u0))))))
        (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
          (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0))) = _
    simp only [B.vcomp_assoc]
    congr 1; congr 1; congr 1; congr 1
    rw [← B.vcomp_assoc (B.assocHom l2 (B.comp₁ b2T a2T) u0), B.assoc_hom_inv, B.id_vcomp,
        B.interchange, B.id_vcomp, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id]
  rw [hPentSrc]
  -- Step 2: Factor `L2` into `(id l2 ⋆ assocHom rG lBA K) ∘ (id l2 ⋆ (spG ⋆ id K)) ∘ tail4`
  have hL2 :
      L2 = B.vcomp (B.hcomp (B.id₂ l2) (B.assocHom rG lBA K))
        (B.vcomp (B.hcomp (B.id₂ l2) (B.hcomp spG (B.id₂ K))) tail4) := by
    dsimp only [L2, tail4, yonedaCompNatBicat, spG, nat_g_ba, K]
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    refine congrArg (B.hcomp (B.id₂ l2)) ?_
    have hSp : B.hcomp (B.vcomp (B.assocHom rG lBA b1T) (B.vcomp (B.hcomp spG (B.id₂ b1T)) nat_g_ba)) (B.id₂ a1T) =
        B.vcomp (B.hcomp (B.assocHom rG lBA b1T) (B.id₂ a1T))
          (B.vcomp (B.hcomp (B.hcomp spG (B.id₂ b1T)) (B.id₂ a1T)) (B.hcomp nat_g_ba (B.id₂ a1T))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hSp]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocHom rG (B.comp₁ lBA b1T) a1T),
        ← B.vcomp_assoc (B.hcomp (B.id₂ rG) (B.assocHom lBA b1T a1T)),
        B.pentagon rG lBA b1T a1T]
    simp only [B.vcomp_assoc]
    congr 1
    rw [← B.vcomp_assoc (B.assocHom (B.comp₁ rG lBA) b1T a1T),
        ← B.assoc_natural spG (B.id₂ b1T) (B.id₂ a1T),
        B.vcomp_assoc, B.hcomp_id b1T a1T]
  rw [hL2]
  -- Cancel `tail4 ∘ L1` on the right!
  simp only [← B.vcomp_assoc]
  refine congrArg (fun w => B.vcomp (B.vcomp w tail4) L1) ?_
  simp only [B.vcomp_assoc]
  -- Step 3: Factor `L4 ∘ L3 ∘ (id l2 ⋆ assocHom rG lBA K) ∘ (id l2 ⋆ (spG ⋆ id K))`
  -- by pulling `K` to the outside via `assoc_natural` and `pentagon`
  have hPushK :
      B.vcomp L4 (B.vcomp L3
        (B.vcomp (B.hcomp (B.id₂ l2) (B.assocHom rG lBA K))
          (B.hcomp (B.id₂ l2) (B.hcomp spG (B.id₂ K))))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom c1 l1_1 K)))
        (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 (B.comp₁ c1 l1_1) K))
          (B.vcomp (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 l1_1)) K)
            (B.vcomp (B.hcomp (B.vcomp (B.hcomp (B.id₂ c3) pNat)
                (B.vcomp (B.assocHom c3 l1_2 lBA)
                  (B.vcomp (B.hcomp nInv (B.id₂ lBA))
                    (B.vcomp (B.assocInv l2 rG lBA)
                      (B.hcomp (B.id₂ l2) spG))))) (B.id₂ K))
              (B.assocInv l2 u2 K)))) := by
    -- Split the `hcomp ... (id K)` on the RHS and push `K` through each step
    have hSpRHS :
        B.hcomp (B.vcomp (B.hcomp (B.id₂ c3) pNat)
          (B.vcomp (B.assocHom c3 l1_2 lBA)
            (B.vcomp (B.hcomp nInv (B.id₂ lBA))
              (B.vcomp (B.assocInv l2 rG lBA)
                (B.hcomp (B.id₂ l2) spG))))) (B.id₂ K) =
        B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) pNat) (B.id₂ K))
          (B.vcomp (B.hcomp (B.assocHom c3 l1_2 lBA) (B.id₂ K))
            (B.vcomp (B.hcomp (B.hcomp nInv (B.id₂ lBA)) (B.id₂ K))
              (B.vcomp (B.hcomp (B.assocInv l2 rG lBA) (B.id₂ K))
                (B.hcomp (B.hcomp (B.id₂ l2) spG) (B.id₂ K))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hSpRHS]
    simp only [B.vcomp_assoc]
    -- 3a. Push `(id l2 ⋆ spG) ⋆ id K` past `assocInv l2 u2 K`
    have hNatSpG :
        B.vcomp (B.hcomp (B.hcomp (B.id₂ l2) spG) (B.id₂ K)) (B.assocInv l2 u2 K) =
        B.vcomp (B.assocInv l2 (B.comp₁ rG lBA) K) (B.hcomp (B.id₂ l2) (B.hcomp spG (B.id₂ K))) :=
      B.assocInv_natural (B.id₂ l2) spG (B.id₂ K)
    rw [hNatSpG]
    -- 3b. Pentagon for `(l2, rG, lBA, K)`:
    have hPentL2 :
        B.vcomp (B.hcomp (B.assocInv l2 rG lBA) (B.id₂ K)) (B.assocInv l2 (B.comp₁ rG lBA) K) =
        B.vcomp (B.assocInv (B.comp₁ l2 rG) lBA K)
          (B.vcomp (B.assocInv l2 rG (B.comp₁ lBA K))
            (B.hcomp (B.id₂ l2) (B.assocHom rG lBA K))) := by
      have hP := B.pentagon l2 rG lBA K
      have h1 := congrArg (fun w => B.vcomp (B.assocInv (B.comp₁ l2 rG) lBA K)
        (B.vcomp (B.assocInv l2 rG (B.comp₁ lBA K))
          (B.vcomp w (B.vcomp (B.hcomp (B.assocInv l2 rG lBA) (B.id₂ K)) (B.assocInv l2 (B.comp₁ rG lBA) K))))) hP
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.assocInv l2 rG (B.comp₁ lBA K)) (B.assocHom l2 rG (B.comp₁ lBA K)),
          B.assoc_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (B.assocInv (B.comp₁ l2 rG) lBA K) (B.assocHom (B.comp₁ l2 rG) lBA K),
          B.assoc_inv_hom, B.id_vcomp] at h1
      rw [← B.vcomp_assoc (B.hcomp (B.assocHom l2 rG lBA) (B.id₂ K)) (B.hcomp (B.assocInv l2 rG lBA) (B.id₂ K)),
          B.interchange, B.id_vcomp, B.assoc_hom_inv, B.hcomp_id, B.id_vcomp,
          B.assoc_hom_inv, B.vcomp_id] at h1
      exact h1.symm
    rw [← B.vcomp_assoc (B.hcomp (B.assocInv l2 rG lBA) (B.id₂ K)) (B.assocInv l2 (B.comp₁ rG lBA) K), hPentL2]
    simp only [B.vcomp_assoc]
    -- 3c. Push `((nInv ⋆ id lBA) ⋆ id K)` past `assocInv (l2 ∘ rG) lBA K`
    have hNatInvK :
        B.vcomp (B.hcomp (B.hcomp nInv (B.id₂ lBA)) (B.id₂ K))
          (B.assocInv (B.comp₁ l2 rG) lBA K) =
        B.vcomp (B.assocInv (B.comp₁ c3 l1_2) lBA K)
          (B.hcomp nInv (B.id₂ (B.comp₁ lBA K))) := by
      rw [← B.hcomp_id lBA K]
      exact B.assocInv_natural nInv (B.id₂ lBA) (B.id₂ K)
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp nInv (B.id₂ lBA)) (B.id₂ K)),
        hNatInvK]
    simp only [B.vcomp_assoc]
    -- 3d. Split `L4` on the LHS and compare!
    dsimp only [L4, L3, K]
    have hL4sp :
        B.hcomp (B.id₂ c3)
          (B.vcomp (B.hcomp (B.id₂ c2) (B.assocHom c1 l1_1 (B.comp₁ b1T a1T)))
            (B.vcomp (B.assocHom c2 (B.comp₁ c1 l1_1) (B.comp₁ b1T a1T))
              (B.vcomp (B.hcomp pNat (B.id₂ (B.comp₁ b1T a1T)))
                (B.assocInv l1_2 lBA (B.comp₁ b1T a1T))))) =
        B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom c1 l1_1 (B.comp₁ b1T a1T))))
          (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 (B.comp₁ c1 l1_1) (B.comp₁ b1T a1T)))
            (B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp pNat (B.id₂ (B.comp₁ b1T a1T))))
              (B.hcomp (B.id₂ c3) (B.assocInv l1_2 lBA (B.comp₁ b1T a1T))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hL4sp]
    simp only [B.vcomp_assoc]
    congr 1; congr 1
    -- 3e. Push `(id c3 ⋆ pNat) ⋆ id K` past `assocHom c3 (c2 ∘ (c1 ∘ l1_1)) K`
    have hNatP :
        B.vcomp (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 l1_1)) (B.comp₁ b1T a1T))
          (B.hcomp (B.hcomp (B.id₂ c3) pNat) (B.id₂ (B.comp₁ b1T a1T))) =
        B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp pNat (B.id₂ (B.comp₁ b1T a1T))))
          (B.assocHom c3 (B.comp₁ l1_2 lBA) (B.comp₁ b1T a1T)) :=
      (B.assoc_natural (B.id₂ c3) pNat (B.id₂ (B.comp₁ b1T a1T))).symm
    rw [← B.vcomp_assoc (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 l1_1)) (B.comp₁ b1T a1T)), hNatP, B.vcomp_assoc]
    congr 1
    -- 3f. Pentagon for `(c3, l1_2, lBA, K)`:
    -- `(id c3 ⋆ assocInv l1_2 lBA K) ∘ assocHom c3 l1_2 (lBA ∘ K) = assocHom c3 (l1_2 ∘ lBA) K ∘ (assocHom c3 l1_2 lBA ⋆ id K) ∘ assocInv (c3 ∘ l1_2) lBA K`
    have hPentC3 :
        B.vcomp (B.hcomp (B.id₂ c3) (B.assocInv l1_2 lBA (B.comp₁ b1T a1T)))
          (B.assocHom c3 l1_2 (B.comp₁ lBA (B.comp₁ b1T a1T))) =
        B.vcomp (B.assocHom c3 (B.comp₁ l1_2 lBA) (B.comp₁ b1T a1T))
          (B.vcomp (B.hcomp (B.assocHom c3 l1_2 lBA) (B.id₂ (B.comp₁ b1T a1T)))
            (B.assocInv (B.comp₁ c3 l1_2) lBA (B.comp₁ b1T a1T))) := by
      have hP := B.pentagon c3 l1_2 lBA (B.comp₁ b1T a1T)
      have h1 := congrArg (fun w => B.vcomp (B.hcomp (B.id₂ c3) (B.assocInv l1_2 lBA (B.comp₁ b1T a1T)))
        (B.vcomp w (B.assocInv (B.comp₁ c3 l1_2) lBA (B.comp₁ b1T a1T)))) hP
      simp only [B.vcomp_assoc] at h1
      rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.assocInv l1_2 lBA (B.comp₁ b1T a1T)))
            (B.hcomp (B.id₂ c3) (B.assocHom l1_2 lBA (B.comp₁ b1T a1T))),
          B.interchange, B.id_vcomp, B.assoc_inv_hom, B.hcomp_id, B.id_vcomp,
          B.assoc_hom_inv, B.vcomp_id] at h1
      exact h1.symm
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.assocInv l1_2 lBA (B.comp₁ b1T a1T))), hPentC3]
    simp only [B.vcomp_assoc]
  have hIn : B.vcomp (B.hcomp (B.id₂ c3) pNat)
        (B.vcomp (B.assocHom c3 l1_2 lBA)
          (B.vcomp (B.hcomp nInv (B.id₂ lBA))
            (B.vcomp (B.assocInv l2 rG lBA)
              (B.hcomp (B.id₂ l2) spG)))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 l1_1))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) l1_1)
          (B.vcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ l1_1)) φ_g)) :=
    ωFwdInv_nat_lhs_inner T γ β α x
  rw [hPushK, hIn]
  -- Split `((id c3 ⋆ assocHom c2 c1 l1_1) ∘ assocHom c3 (c2 ∘ c1) l1_1 ∘ (ωFwdM3 ⋆ id l1_1) ∘ φ_g) ⋆ id K`
  have hSpInner :
      B.hcomp (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 l1_1))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) l1_1)
          (B.vcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ l1_1)) φ_g))) (B.id₂ K) =
      B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 l1_1)) (B.id₂ K))
        (B.vcomp (B.hcomp (B.assocHom c3 (B.comp₁ c2 c1) l1_1) (B.id₂ K))
          (B.vcomp (B.hcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ l1_1)) (B.id₂ K))
            (B.hcomp φ_g (B.id₂ K)))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  rw [hSpInner]
  -- Step 4: Apply `w_outer_eq_w_simple` for `(p, q) = (l1_1, K)`!
  have hW := congrArg (fun w => B.vcomp w (B.assocHom u3 l1_1 K))
    (w_outer_eq_w_simple B c3 c2 c1 u3 l1_1 K (ωFwdM3 T γ β α x))
  simp only [B.vcomp_assoc] at hW
  rw [B.assoc_inv_hom, B.vcomp_id] at hW
  simp only [← B.vcomp_assoc]
  refine congrArg (fun w => B.vcomp (B.vcomp w (B.hcomp φ_g (B.id₂ K))) (B.assocInv l2 u2 K)) ?_
  simp only [B.vcomp_assoc]
  rw [hW]
  -- Step 5: Naturality of `W_simple` pushes `L_pent` through `ωFwdM3`, `assocHom c3 (c2 ∘ c1) _`, `id c3 ⋆ assocHom c2 c1 _`!
  dsimp only [L_pent]
  have hN1 :
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ c1) (T.pentHom h₁ g₁ f₁ x))))
        (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 (B.comp₁ l1_1 K))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 (B.comp₁ a1S b1S)))
        (B.hcomp (B.id₂ c3) (B.hcomp (B.hcomp (B.id₂ c2) (B.id₂ c1)) (T.pentHom h₁ g₁ f₁ x))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    exact congrArg (B.hcomp (B.id₂ c3)) (B.assoc_natural (B.id₂ c2) (B.id₂ c1) (T.pentHom h₁ g₁ f₁ x))
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ c1) (T.pentHom h₁ g₁ f₁ x)))),
      hN1, B.vcomp_assoc]
  congr 1
  rw [B.hcomp_id c2 c1]
  have hN2 :
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ (B.comp₁ c2 c1)) (T.pentHom h₁ g₁ f₁ x)))
        (B.assocHom c3 (B.comp₁ c2 c1) (B.comp₁ l1_1 K)) =
      B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) (B.comp₁ a1S b1S))
        (B.hcomp (B.hcomp (B.id₂ c3) (B.id₂ (B.comp₁ c2 c1))) (T.pentHom h₁ g₁ f₁ x)) :=
    B.assoc_natural (B.id₂ c3) (B.id₂ (B.comp₁ c2 c1)) (T.pentHom h₁ g₁ f₁ x)
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ (B.comp₁ c2 c1)) (T.pentHom h₁ g₁ f₁ x))),
      hN2, B.vcomp_assoc]
  congr 1
  rw [B.hcomp_id c3 (B.comp₁ c2 c1),
      ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ c3 (B.comp₁ c2 c1))) (T.pentHom h₁ g₁ f₁ x)),
      B.interchange, B.id_vcomp, B.vcomp_id,
      ← B.vcomp_assoc (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ (B.comp₁ a1S b1S))),
      B.interchange, B.vcomp_id, B.id_vcomp]

/-! ### Section 4B.4: Strictified Conjugation, `ωFwdInv_nat`, and `ωFwd_nat` -/

set_option maxHeartbeats 800000 in
/-- Strictified naturality identity for `ωFwdInv` in `strictifyBicat (T.hom z d)`,
obtained by conjugating both sides by `r5Hom_w` and `r4Inv` and applying `T.pent_nat`. -/
private theorem ωFwdInv_nat_strict (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let P := gpsCompL T z c d h₁
    let assocNat := (T.assoc a b c d).toFun.natHom
      (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α)
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let b2T := T.assoc₂ h₂ (T.comp₁ g₂ f₂) x
    let a2T := T.comp₂ (T.assoc₂ h₂ g₂ f₂) (T.id₂ x)
    let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
    let u1 := T.comp₂ (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x)
    let a1T := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
    let rG := T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let b1T := T.assoc₂ h₁ (T.comp₁ g₁ f₁) x
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let l1_2 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x)
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let l1_1 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₁ f₁ x)
    let a2S := T.assoc₂ h₂ g₂ (T.comp₁ f₂ x)
    let b2S := T.assoc₂ (T.comp₁ h₂ g₂) f₂ x
    let rA := T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x))
    let lA := T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))
    let b1S := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
    let a1_2 := T.assoc₂ h₁ g₁ (T.comp₁ f₂ x)
    let a1S := T.assoc₂ h₁ g₁ (T.comp₁ f₁ x)
    let pNat : B.Hom2 (B.comp₁ l1_2 lBA) (B.comp₁ c2 (B.comp₁ c1 l1_1)) :=
      B.vcomp (B.hcomp (B.id₂ c2) (P.mapCompInv (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
        (B.vcomp (P.mapCompInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
            ((T.hom z c).comp₁ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
          (B.vcomp (P.mapHom2 (yonedaCompNatBicat T z β α x))
            (P.mapCompHom (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))))
    let m1 : S.Hom2 (.cons l2 (.cons b2T (.cons a2T (.cons u0 .nil))))
        (.cons l2 (.cons b2T (.cons u1 (.cons a1T .nil)))) :=
      S.hcomp (S.id₂ (.cons l2 .nil))
        (S.hcomp (S.id₂ (.cons b2T .nil))
          (lift2 B (T.comp2NatR (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
            (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x) assocNat)))
    let m2 : S.Hom2 (.cons l2 (.cons b2T (.cons u1 (.cons a1T .nil))))
        (.cons l2 (.cons rG (.cons lBA (.cons b1T (.cons a1T .nil))))) :=
      S.hcomp (S.id₂ (.cons l2 .nil))
        (S.hcomp (lift23 B (yonedaCompNatBicat T z γ (T.comp₂ β α) x)) (S.id₂ (.cons a1T .nil)))
    let m3 : S.Hom2 (.cons l2 (.cons rG (.cons lBA (.cons b1T (.cons a1T .nil)))))
        (.cons c3 (.cons l1_2 (.cons lBA (.cons b1T (.cons a1T .nil))))) :=
      S.hcomp (lift2 B ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)))
        (S.id₂ (.cons lBA (.cons b1T (.cons a1T .nil))))
    let m4 : S.Hom2 (.cons c3 (.cons l1_2 (.cons lBA (.cons b1T (.cons a1T .nil)))))
        (.cons c3 (.cons c2 (.cons c1 (.cons l1_1 (.cons b1T (.cons a1T .nil)))))) :=
      S.hcomp (S.id₂ (.cons c3 .nil))
        (S.hcomp (lift23 B pNat) (S.id₂ (.cons b1T (.cons a1T .nil))))
    let n1 : S.Hom2 (.cons a2S (.cons b2S (.cons u0 .nil)))
        (.cons a2S (.cons rA (.cons lA (.cons b1S .nil)))) :=
      S.hcomp (S.id₂ (.cons a2S .nil))
        (lift23 B (yonedaCompNatBicat T z (T.comp₂ γ β) α x))
    let n2 : S.Hom2 (.cons a2S (.cons rA (.cons lA (.cons b1S .nil))))
        (.cons c3 (.cons c2 (.cons a1_2 (.cons lA (.cons b1S .nil))))) :=
      S.hcomp
        (S.hcomp (lift23 B (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x))) (S.id₂ (.cons lA .nil)))
        (S.id₂ (.cons b1S .nil))
    let n3 : S.Hom2 (.cons c3 (.cons c2 (.cons a1_2 (.cons lA (.cons b1S .nil)))))
        (.cons c3 (.cons c2 (.cons c1 (.cons a1S (.cons b1S .nil))))) :=
      S.hcomp (S.id₂ (.cons c3 (.cons c2 .nil)))
        (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x))))
          (S.id₂ (.cons b1S .nil)))
    S.vcomp
      (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x)))
      (S.vcomp m4 (S.vcomp m3 (S.vcomp m2 m1))) =
    S.vcomp
      (S.vcomp n3 (S.vcomp n2 n1))
      (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil))) := by
  intro B S P assocNat l2 b2T a2T u0 u1 a1T rG lBA b1T c3 l1_2 c2 c1 l1_1 a2S b2S rA lA b1S a1_2 a1S pNat m1 m2 m3 m4 n1 n2 n3
  -- Conjugate both sides in `B` by `r5Hom_w B c3 c2 c1 a1S b1S` (left) and `r4Inv B l2 b2T a2T u0` (right)
  suffices hConj :
      B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
        (B.vcomp
          (S.vcomp
            (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x)))
            (S.vcomp m4 (S.vcomp m3 (S.vcomp m2 m1))))
          (r4Inv B l2 b2T a2T u0)) =
      B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
        (B.vcomp
          (S.vcomp
            (S.vcomp n3 (S.vcomp n2 n1))
            (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil))))
          (r4Inv B l2 b2T a2T u0)) by
    have h1 := congrArg (fun w => B.vcomp (r5Inv_w B c3 c2 c1 a1S b1S) (B.vcomp w (r4Hom B l2 b2T a2T u0))) hConj
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (r5Inv_w B c3 c2 c1 a1S b1S), r5_inv_hom_w, B.id_vcomp,
        ← B.vcomp_assoc (r5Inv_w B c3 c2 c1 a1S b1S), r5_inv_hom_w, B.id_vcomp,
        r4_inv_hom, B.vcomp_id, B.vcomp_id] at h1
    exact h1
  -- Evaluate conjugated LHS as `L_pent ∘ L4 ∘ L3 ∘ L2 ∘ L1` in `B`
  have hLHS_conj :
      B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
        (B.vcomp
          (S.vcomp
            (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x)))
            (S.vcomp m4 (S.vcomp m3 (S.vcomp m2 m1))))
          (r4Inv B l2 b2T a2T u0)) =
      B.vcomp
        (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ c1) (T.pentHom h₁ g₁ f₁ x))))
        (B.vcomp
          (B.hcomp (B.id₂ c3)
            (B.vcomp (B.hcomp (B.id₂ c2) (B.assocHom c1 l1_1 (B.comp₁ b1T a1T)))
              (B.vcomp (B.assocHom c2 (B.comp₁ c1 l1_1) (B.comp₁ b1T a1T))
                (B.vcomp (B.hcomp pNat (B.id₂ (B.comp₁ b1T a1T)))
                  (B.assocInv l1_2 lBA (B.comp₁ b1T a1T))))))
          (B.vcomp
            (B.vcomp (B.assocHom c3 l1_2 (B.comp₁ lBA (B.comp₁ b1T a1T)))
              (B.vcomp (B.hcomp ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)) (B.id₂ (B.comp₁ lBA (B.comp₁ b1T a1T))))
                (B.assocInv l2 rG (B.comp₁ lBA (B.comp₁ b1T a1T)))))
            (B.vcomp
              (B.hcomp (B.id₂ l2)
                (B.vcomp (B.hcomp (B.id₂ rG) (B.assocHom lBA b1T a1T))
                  (B.vcomp (B.assocHom rG (B.comp₁ lBA b1T) a1T)
                    (B.vcomp (B.hcomp (yonedaCompNatBicat T z γ (T.comp₂ β α) x) (B.id₂ a1T))
                      (B.assocInv b2T u1 a1T)))))
              (B.hcomp (B.id₂ l2) (B.hcomp (B.id₂ b2T)
                (T.comp2NatR (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
                  (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x) assocNat)))))) := by
    have hP : B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
        (B.vcomp (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x)))
          (r6Inv_w B c3 c2 c1 l1_1 b1T a1T)) =
        B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ c1) (T.pentHom h₁ g₁ f₁ x))) := by
      erw [s2_hcomp_id3_split_w B c3 c2 c1 (lift32 B (T.pentHom h₁ g₁ f₁ x))]
      exact (r_conj_hcomp_id_left_w B c3 (p := .cons c2 (.cons c1 (.cons l1_1 (.cons b1T (.cons a1T .nil)))))
          (q := .cons c2 (.cons c1 (.cons a1S (.cons b1S .nil))))
          (r4Hom B c2 c1 a1S b1S) (r5Inv_w B c2 c1 l1_1 b1T a1T) _).trans
        (congrArg (B.hcomp (B.id₂ c3))
          ((r_conj_hcomp_id_left_w B c2 (p := .cons c1 (.cons l1_1 (.cons b1T (.cons a1T .nil))))
              (q := .cons c1 (.cons a1S (.cons b1S .nil)))
              (r3Hom B c1 a1S b1S) (r4Inv B c1 l1_1 b1T a1T) _).trans
            (congrArg (B.hcomp (B.id₂ c2))
              ((r_conj_hcomp_id_left_w B c1 (p := .cons l1_1 (.cons b1T (.cons a1T .nil)))
                  (q := .cons a1S (.cons b1S .nil))
                  (r2Hom B a1S b1S) (r3Inv B l1_1 b1T a1T) _).trans
                (congrArg (B.hcomp (B.id₂ c1)) (r2_conj_lift32_w B (T.pentHom h₁ g₁ f₁ x)))))))
    have hM4 : B.vcomp (r6Hom_w B c3 c2 c1 l1_1 b1T a1T)
        (B.vcomp m4 (r5Inv_w B c3 l1_2 lBA b1T a1T)) =
        B.hcomp (B.id₂ c3)
          (B.vcomp (B.hcomp (B.id₂ c2) (B.assocHom c1 l1_1 (B.comp₁ b1T a1T)))
            (B.vcomp (B.assocHom c2 (B.comp₁ c1 l1_1) (B.comp₁ b1T a1T))
              (B.vcomp (B.hcomp pNat (B.id₂ (B.comp₁ b1T a1T)))
                (B.assocInv l1_2 lBA (B.comp₁ b1T a1T))))) := by
      exact (r_conj_hcomp_id_left_w B c3 (p := .cons l1_2 (.cons lBA (.cons b1T (.cons a1T .nil))))
          (q := .cons c2 (.cons c1 (.cons l1_1 (.cons b1T (.cons a1T .nil)))))
          (r5Hom_w B c2 c1 l1_1 b1T a1T) (r4Inv B l1_2 lBA b1T a1T) _).trans
        (congrArg (B.hcomp (B.id₂ c3)) (r_conj_hcomp_lift23_right_w B pNat
          (.cons b1T (.cons a1T .nil)) (B.comp₁ b1T a1T) (r2Hom B b1T a1T) (r2Inv B b1T a1T)
          (r2_hom_inv B b1T a1T) (r2_inv_hom B b1T a1T)))
    have hM3 : B.vcomp (r5Hom_w B c3 l1_2 lBA b1T a1T)
        (B.vcomp m3 (r5Inv_w B l2 rG lBA b1T a1T)) =
        B.vcomp (B.assocHom c3 l1_2 (B.comp₁ lBA (B.comp₁ b1T a1T)))
          (B.vcomp (B.hcomp ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)) (B.id₂ (B.comp₁ lBA (B.comp₁ b1T a1T))))
            (B.assocInv l2 rG (B.comp₁ lBA (B.comp₁ b1T a1T)))) := by
      dsimp only [m3, r5Hom_w, r5Inv_w, r4Hom, r4Inv]
      exact r_conj_hcomp_lift2_right_w B ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x))
        (.cons lBA (.cons b1T (.cons a1T .nil))) (B.comp₁ lBA (B.comp₁ b1T a1T))
        (r3Hom B lBA b1T a1T) (r3Inv B lBA b1T a1T)
        (r3_hom_inv B lBA b1T a1T) (r3_inv_hom B lBA b1T a1T)
    have hM2 : B.vcomp (r5Hom_w B l2 rG lBA b1T a1T)
        (B.vcomp m2 (r4Inv B l2 b2T u1 a1T)) =
        B.hcomp (B.id₂ l2)
          (B.vcomp (B.hcomp (B.id₂ rG) (B.assocHom lBA b1T a1T))
            (B.vcomp (B.assocHom rG (B.comp₁ lBA b1T) a1T)
              (B.vcomp (B.hcomp (yonedaCompNatBicat T z γ (T.comp₂ β α) x) (B.id₂ a1T))
                (B.assocInv b2T u1 a1T)))) := by
      exact (r_conj_hcomp_id_left_w B l2 (p := .cons b2T (.cons u1 (.cons a1T .nil)))
          (q := .cons rG (.cons lBA (.cons b1T (.cons a1T .nil))))
          (r4Hom B rG lBA b1T a1T) (r3Inv B b2T u1 a1T) _).trans
        (congrArg (B.hcomp (B.id₂ l2)) (r_conj_hcomp_lift23_right_w B (yonedaCompNatBicat T z γ (T.comp₂ β α) x)
          (.cons a1T .nil) a1T (B.rightUnitorHom a1T) (B.rightUnitorInv a1T)
          (B.rightUnitor_hom_inv a1T) (B.rightUnitor_inv_hom a1T)))
    have hM1 : B.vcomp (r4Hom B l2 b2T u1 a1T)
        (B.vcomp m1 (r4Inv B l2 b2T a2T u0)) =
        B.hcomp (B.id₂ l2) (B.hcomp (B.id₂ b2T)
          (T.comp2NatR (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
            (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x) assocNat)) := by
      exact (r_conj_hcomp_id_left_w B l2 (p := .cons b2T (.cons a2T (.cons u0 .nil)))
          (q := .cons b2T (.cons u1 (.cons a1T .nil)))
          (r3Hom B b2T u1 a1T) (r3Inv B b2T a2T u0) _).trans
        (congrArg (B.hcomp (B.id₂ l2))
          ((r_conj_hcomp_id_left_w B b2T (p := .cons a2T (.cons u0 .nil)) (q := .cons u1 (.cons a1T .nil))
              (r2Hom B u1 a1T) (r2Inv B a2T u0) _).trans
            (congrArg (B.hcomp (B.id₂ b2T)) (r2_conj_lift2 B _))))
    calc B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
          (B.vcomp (S.vcomp (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x)))
            (S.vcomp m4 (S.vcomp m3 (S.vcomp m2 m1)))) (r4Inv B l2 b2T a2T u0))
      _ = B.vcomp
            (B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
              (B.vcomp (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x)))
                (r6Inv_w B c3 c2 c1 l1_1 b1T a1T)))
            (B.vcomp
              (B.vcomp (r6Hom_w B c3 c2 c1 l1_1 b1T a1T) (B.vcomp m4 (r5Inv_w B c3 l1_2 lBA b1T a1T)))
              (B.vcomp
                (B.vcomp (r5Hom_w B c3 l1_2 lBA b1T a1T) (B.vcomp m3 (r5Inv_w B l2 rG lBA b1T a1T)))
                (B.vcomp
                  (B.vcomp (r5Hom_w B l2 rG lBA b1T a1T) (B.vcomp m2 (r4Inv B l2 b2T u1 a1T)))
                  (B.vcomp (r4Hom B l2 b2T u1 a1T) (B.vcomp m1 (r4Inv B l2 b2T a2T u0)))))) := by
          change B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
            (B.vcomp (B.vcomp (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x)))
              (B.vcomp m4 (B.vcomp m3 (B.vcomp m2 m1)))) (r4Inv B l2 b2T a2T u0)) = _
          simp only [B.vcomp_assoc]
          rw [← B.vcomp_assoc (r6Inv_w B c3 c2 c1 l1_1 b1T a1T), r6_inv_hom_w, B.id_vcomp,
              ← B.vcomp_assoc (r5Inv_w B c3 l1_2 lBA b1T a1T), r5_inv_hom_w, B.id_vcomp,
              ← B.vcomp_assoc (r5Inv_w B l2 rG lBA b1T a1T), r5_inv_hom_w, B.id_vcomp,
              ← B.vcomp_assoc (r4Inv B l2 b2T u1 a1T), r4_inv_hom, B.id_vcomp]
      _ = _ := by rw [hP, hM4, hM3, hM2, hM1]
  -- Evaluate conjugated RHS as `C3 ∘ C2 ∘ C1 ∘ (assocHom ∘ (pentHom₂ ⋆ id u0) ∘ ...)` in `B`
  have hRHS_conj :
      B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
        (B.vcomp
          (S.vcomp
            (S.vcomp n3 (S.vcomp n2 n1))
            (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil))))
          (r4Inv B l2 b2T a2T u0)) =
      B.vcomp
        (B.vcomp
          (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2)
            (B.vcomp (B.assocHom c1 a1S b1S)
              (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x))) (B.id₂ b1S))
                (B.assocInv a1_2 lA b1S)))))
          (B.vcomp
            (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (B.comp₁ lA b1S)))
              (B.vcomp (B.assocHom c3 (B.comp₁ c2 a1_2) (B.comp₁ lA b1S))
                (B.vcomp (B.hcomp (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x)) (B.id₂ (B.comp₁ lA b1S)))
                  (B.assocInv a2S rA (B.comp₁ lA b1S)))))
            (B.hcomp (B.id₂ a2S) (yonedaCompNatBicat T z (T.comp₂ γ β) α x))))
        (B.vcomp (B.assocHom a2S b2S u0)
          (B.vcomp (B.hcomp (T.pentHom h₂ g₂ f₂ x) (B.id₂ u0))
            (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
              (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0))))) := by
    have hN3 : B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
        (B.vcomp n3 (r5Inv_w B c3 c2 a1_2 lA b1S)) =
        B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2)
          (B.vcomp (B.assocHom c1 a1S b1S)
            (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x))) (B.id₂ b1S))
              (B.assocInv a1_2 lA b1S)))) := by
      dsimp only [n3]
      erw [s2_hcomp_id2_split_w B c3 c2 _]
      exact (r_conj_hcomp_id_left_w B c3 (p := .cons c2 (.cons a1_2 (.cons lA (.cons b1S .nil))))
          (q := .cons c2 (.cons c1 (.cons a1S (.cons b1S .nil))))
          (r4Hom B c2 c1 a1S b1S) (r4Inv B c2 a1_2 lA b1S) _).trans
        (congrArg (B.hcomp (B.id₂ c3))
          ((r_conj_hcomp_id_left_w B c2 (p := .cons a1_2 (.cons lA (.cons b1S .nil)))
              (q := .cons c1 (.cons a1S (.cons b1S .nil)))
              (r3Hom B c1 a1S b1S) (r3Inv B a1_2 lA b1S) _).trans
            (congrArg (B.hcomp (B.id₂ c2))
              (r_conj_hcomp_lift2_right_w B ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x)))
                (.cons b1S .nil) b1S (B.rightUnitorHom b1S) (B.rightUnitorInv b1S)
                (B.rightUnitor_hom_inv b1S) (B.rightUnitor_inv_hom b1S)))))
    have hN2 : B.vcomp (r5Hom_w B c3 c2 a1_2 lA b1S)
        (B.vcomp n2 (r4Inv B a2S rA lA b1S)) =
        B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (B.comp₁ lA b1S)))
          (B.vcomp (B.assocHom c3 (B.comp₁ c2 a1_2) (B.comp₁ lA b1S))
            (B.vcomp (B.hcomp (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x)) (B.id₂ (B.comp₁ lA b1S)))
              (B.assocInv a2S rA (B.comp₁ lA b1S)))) := by
      have hn2_eq : n2 = S.hcomp (lift23 B (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x)))
          (S.id₂ (.cons lA (.cons b1S .nil))) := by
        have hA := S.hcomp_assoc (lift23 B (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x)))
          (S.id₂ (.cons lA .nil)) (S.id₂ (.cons b1S .nil))
        simp only [S.eqToHom₂_refl, S.id_vcomp, S.vcomp_id, S.hcomp_id] at hA
        exact hA
      rw [hn2_eq]
      dsimp only [r5Hom_w, r4Inv, r4Hom, r3Inv, r3Hom]
      exact r_conj_hcomp_lift23_right_w B (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x))
        (.cons lA (.cons b1S .nil)) (B.comp₁ lA b1S)
        (r2Hom B lA b1S) (r2Inv B lA b1S)
        (r2_hom_inv B lA b1S) (r2_inv_hom B lA b1S)
    have hN1 : B.vcomp (r4Hom B a2S rA lA b1S)
        (B.vcomp n1 (r3Inv B a2S b2S u0)) =
        B.hcomp (B.id₂ a2S) (yonedaCompNatBicat T z (T.comp₂ γ β) α x) := by
      dsimp only [n1, r4Hom, r3Inv]
      erw [r_conj_hcomp_id_left_w B a2S]
      exact congrArg (B.hcomp (B.id₂ a2S)) (r3_conj_lift23_w B (yonedaCompNatBicat T z (T.comp₂ γ β) α x))
    have hP2 : B.vcomp (r3Hom B a2S b2S u0)
        (B.vcomp (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil)))
          (r4Inv B l2 b2T a2T u0)) =
        B.vcomp (B.assocHom a2S b2S u0)
          (B.vcomp (B.hcomp (T.pentHom h₂ g₂ f₂ x) (B.id₂ u0))
            (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
              (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0)))) :=
      r3_conj_hcomp_lift32_id_w B (T.pentHom h₂ g₂ f₂ x) u0
    calc B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
          (B.vcomp (S.vcomp (S.vcomp n3 (S.vcomp n2 n1))
            (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil))))
            (r4Inv B l2 b2T a2T u0))
      _ = B.vcomp
            (B.vcomp
              (B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S) (B.vcomp n3 (r5Inv_w B c3 c2 a1_2 lA b1S)))
              (B.vcomp
                (B.vcomp (r5Hom_w B c3 c2 a1_2 lA b1S) (B.vcomp n2 (r4Inv B a2S rA lA b1S)))
                (B.vcomp (r4Hom B a2S rA lA b1S) (B.vcomp n1 (r3Inv B a2S b2S u0)))))
            (B.vcomp (r3Hom B a2S b2S u0)
              (B.vcomp (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil)))
                (r4Inv B l2 b2T a2T u0))) := by
          change B.vcomp (r5Hom_w B c3 c2 c1 a1S b1S)
            (B.vcomp (B.vcomp (B.vcomp n3 (B.vcomp n2 n1))
              (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil))))
              (r4Inv B l2 b2T a2T u0)) = _
          simp only [B.vcomp_assoc]
          rw [← B.vcomp_assoc (r5Inv_w B c3 c2 a1_2 lA b1S), r5_inv_hom_w, B.id_vcomp,
              ← B.vcomp_assoc (r4Inv B a2S rA lA b1S), r4_inv_hom, B.id_vcomp,
              ← B.vcomp_assoc (r3Inv B a2S b2S u0), r3_inv_hom, B.id_vcomp]
      _ = _ := by rw [hN3, hN2, hN1, hP2]
  rw [hLHS_conj, hRHS_conj]
  erw [ωFwdInv_nat_lhs_bicat T γ β α x, ωFwdInv_nat_rhs_bicat T γ β α x]
  -- Collapse RHS `W_outer` via `w_outer_eq_w_simple`, cancel `assocInv a2S b2S u0 ∘ assocHom a2S b2S u0`, and apply `T.pent_nat`!
  have hWR := w_outer_eq_w_simple B c3 c2 c1 (T.comp₂ γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))) a1S b1S (ωFwdM3 T γ β α x)
  dsimp only [B]
  simp only [(T.hom z d).vcomp_assoc]
  rw [← (T.hom z d).vcomp_assoc ((T.hom z d).assocInv a2S b2S u0) ((T.hom z d).assocHom a2S b2S u0),
      (T.hom z d).assoc_inv_hom, (T.hom z d).id_vcomp]
  have hRHS_simp :
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom c1 a1S b1S)))
        (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 (B.comp₁ c1 a1S) b1S))
          (B.vcomp (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 a1S)) b1S)
            (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 a1S)) (B.id₂ b1S))
              (B.vcomp (B.hcomp (B.assocHom c3 (B.comp₁ c2 c1) a1S) (B.id₂ b1S))
                (B.vcomp (B.hcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ a1S)) (B.id₂ b1S))
                  (B.vcomp (B.assocInv (T.comp₂ γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))) a1S b1S)
                    (B.vcomp (T.pentTgtNat γ β α (T.id₂ x))
                      (B.vcomp (B.hcomp (T.pentHom h₂ g₂ f₂ x) (B.id₂ u0))
                        (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
                          (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0))))))))))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 (B.comp₁ a1S b1S)))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) (B.comp₁ a1S b1S))
          (B.vcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ (B.comp₁ a1S b1S)))
            (B.vcomp (T.pentTgtNat γ β α (T.id₂ x))
              (B.vcomp (B.hcomp (T.pentHom h₂ g₂ f₂ x) (B.id₂ u0))
                (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
                  (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0))))))) := by
    have h1 := congrArg (fun w => B.vcomp w
      (B.vcomp (T.pentTgtNat γ β α (T.id₂ x))
        (B.vcomp (B.hcomp (T.pentHom h₂ g₂ f₂ x) (B.id₂ u0))
          (B.vcomp (B.assocInv l2 (B.comp₁ b2T a2T) u0)
            (B.hcomp (B.id₂ l2) (B.assocInv b2T a2T u0)))))) hWR
    simp only [B.vcomp_assoc] at h1
    exact h1
  rw [hRHS_simp]
  congr 1; congr 1; congr 1
  dsimp only [B]
  simp only [← (T.hom z d).vcomp_assoc]
  refine congrArg (fun w => (T.hom z d).vcomp ((T.hom z d).vcomp w ((T.hom z d).assocInv l2 ((T.hom z d).comp₁ b2T a2T) u0))
    ((T.hom z d).hcomp ((T.hom z d).id₂ l2) ((T.hom z d).assocInv b2T a2T u0))) ?_
  exact T.pent_nat γ β α (T.id₂ x)

/-- Modification naturality of `ωFwdInv` along arbitrary triples of 2-cells `(γ, β, α)` in `T`. -/
theorem ωFwdInv_nat (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let C := (st T).hom a d
    C.vcomp (C.hcomp (C.id₂ (ωFwdU3 T γ β α)) (ωFwdInv T h₁ g₁ f₁)) (ωFwdTgtNat T γ β α) =
      C.vcomp (ωFwdSrcNat T γ β α)
        (C.hcomp (ωFwdInv T h₂ g₂ f₂) (C.id₂ (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))) := by
  intro C
  refine st_hom2_ext_fwd T _ _ fun z x => ?_
  let B := T.hom z d; let S := strictifyBicat B
  let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
  let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
  let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
  let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
  let b2T := T.assoc₂ h₂ (T.comp₁ g₂ f₂) x
  let a2T := T.comp₂ (T.assoc₂ h₂ g₂ f₂) (T.id₂ x)
  let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
  let l1_1 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₁ f₁ x)
  let b1T := T.assoc₂ h₁ (T.comp₁ g₁ f₁) x
  let a1T := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
  let a2S := T.assoc₂ h₂ g₂ (T.comp₁ f₂ x)
  let b2S := T.assoc₂ (T.comp₁ h₂ g₂) f₂ x
  let a1S := T.assoc₂ h₁ g₁ (T.comp₁ f₁ x)
  let b1S := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
  have hSrc : (((((st T).hom a d).comp₁ (ωFwdTgt T h₂ g₂ f₂)
      (y₂_st T (T.comp₂ (T.comp₂ γ β) α))).1.app z).app x) =
      .cons l2 (.cons b2T (.cons a2T (.cons u0 .nil))) :=
    eq_of_heq (st_comp₁_app_app_heq_gen T (ωFwdTgt T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)) z x
      rfl rfl rfl (heq_of_eq (ωFwdTgt_app_app_eq T h₂ g₂ f₂ x)) HEq.rfl)
  have hMidL : (((((st T).hom a d).comp₁ (ωFwdU3 T γ β α) (ωFwdTgt T h₁ g₁ f₁)).1.app z).app x) =
      .cons c3 (.cons c2 (.cons c1 (.cons l1_1 (.cons b1T (.cons a1T .nil))))) :=
    eq_of_heq (st_comp₁_app_app_heq_gen T (ωFwdU3 T γ β α) (ωFwdTgt T h₁ g₁ f₁) z x
      rfl rfl rfl (ωFwdU3_app_app_heq T γ β α x) (heq_of_eq (ωFwdTgt_app_app_eq T h₁ g₁ f₁ x)))
  have hMidR : (((((st T).hom a d).comp₁ (ωFwdSrc T h₂ g₂ f₂)
      (y₂_st T (T.comp₂ (T.comp₂ γ β) α))).1.app z).app x) =
      .cons a2S (.cons b2S (.cons u0 .nil)) :=
    eq_of_heq (st_comp₁_app_app_heq_gen T (ωFwdSrc T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)) z x
      rfl rfl rfl (heq_of_eq (ωFwdSrc_app_app_eq T h₂ g₂ f₂ x)) HEq.rfl)
  have hTgt : (((((st T).hom a d).comp₁ (ωFwdU3 T γ β α) (ωFwdSrc T h₁ g₁ f₁)).1.app z).app x) =
      .cons c3 (.cons c2 (.cons c1 (.cons a1S (.cons b1S .nil)))) :=
    eq_of_heq (st_comp₁_app_app_heq_gen T (ωFwdU3 T γ β α) (ωFwdSrc T h₁ g₁ f₁) z x
      rfl rfl rfl (ωFwdU3_app_app_heq T γ β α x) (heq_of_eq (ωFwdSrc_app_app_eq T h₁ g₁ f₁ x)))
  have hWL : HEq ((((C.hcomp (C.id₂ (ωFwdU3 T γ β α)) (ωFwdInv T h₁ g₁ f₁)).app z).app x))
      (S.hcomp (S.id₂ (.cons c3 (.cons c2 (.cons c1 .nil)))) (lift32 B (T.pentHom h₁ g₁ f₁ x))) :=
    st_hcomp_idL_app_app_heq T (ωFwdU3 T γ β α) (ωFwdInv T h₁ g₁ f₁) z x rfl rfl rfl
      (ωFwdU3_app_app_heq T γ β α x)
      (heq_of_eq (ωFwdTgt_app_app_eq T h₁ g₁ f₁ x))
      (heq_of_eq (ωFwdSrc_app_app_eq T h₁ g₁ f₁ x))
      (ωFwdInv_app_app_heq T h₁ g₁ f₁ x)
  have hWR : HEq ((((C.hcomp (ωFwdInv T h₂ g₂ f₂) (C.id₂ (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))).app z).app x))
      (S.hcomp (lift32 B (T.pentHom h₂ g₂ f₂ x)) (S.id₂ (.cons u0 .nil))) :=
    st_hcomp_idR_app_app_heq T (ωFwdInv T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)) z x rfl rfl rfl
      (heq_of_eq (ωFwdTgt_app_app_eq T h₂ g₂ f₂ x))
      (heq_of_eq (ωFwdSrc_app_app_eq T h₂ g₂ f₂ x))
      HEq.rfl (ωFwdInv_app_app_heq T h₂ g₂ f₂ x)
  have hL : HEq (((C.vcomp (C.hcomp (C.id₂ (ωFwdU3 T γ β α)) (ωFwdInv T h₁ g₁ f₁))
      (ωFwdTgtNat T γ β α)).app z).app x) _ :=
    (st_vcomp_app_app_heq T _ _ z x).trans
      (s2_vcomp_heq S hSrc hMidL hTgt hWL (ωFwdTgtNat_app_app_heq T γ β α z x))
  have hR : HEq (((C.vcomp (ωFwdSrcNat T γ β α)
      (C.hcomp (ωFwdInv T h₂ g₂ f₂) (C.id₂ (y₂_st T (T.comp₂ (T.comp₂ γ β) α))))).app z).app x) _ :=
    (st_vcomp_app_app_heq T _ _ z x).trans
      (s2_vcomp_heq S hSrc hMidR hTgt (ωFwdSrcNat_app_app_heq T γ β α z x) hWR)
  exact eq_of_heq (hL.trans ((heq_of_eq (ωFwdInv_nat_strict T γ β α x)).trans hR.symm))

private theorem s2_nat_of_inv (C : Strict2Cat) {x0 x0' x1 x2 : C.Obj}
    {u3 : C.Hom x1 x2} {u0 : C.Hom x0 x0'}
    {s1 t1 : C.Hom x0 x1} {s2 t2 : C.Hom x0' x2}
    (w1 : C.Hom2 s1 t1) (w1Inv : C.Hom2 t1 s1)
    (w2 : C.Hom2 s2 t2) (w2Inv : C.Hom2 t2 s2)
    (natS : C.Hom2 (C.comp₁ s2 u0) (C.comp₁ u3 s1))
    (natT : C.Hom2 (C.comp₁ t2 u0) (C.comp₁ u3 t1))
    (h1 : C.vcomp w1 w1Inv = C.id₂ t1)
    (h2 : C.vcomp w2Inv w2 = C.id₂ s2)
    (hInv : C.vcomp (C.hcomp (C.id₂ u3) w1Inv) natT = C.vcomp natS (C.hcomp w2Inv (C.id₂ u0))) :
    C.vcomp (C.hcomp (C.id₂ u3) w1) natS = C.vcomp natT (C.hcomp w2 (C.id₂ u0)) := by
  have hEq := congrArg (fun m => C.vcomp (C.hcomp (C.id₂ u3) w1) (C.vcomp m (C.hcomp w2 (C.id₂ u0)))) hInv
  have hL : C.vcomp (C.hcomp (C.id₂ u3) w1) (C.vcomp (C.vcomp (C.hcomp (C.id₂ u3) w1Inv) natT) (C.hcomp w2 (C.id₂ u0))) =
      C.vcomp natT (C.hcomp w2 (C.id₂ u0)) := by
    rw [← C.vcomp_assoc, ← C.vcomp_assoc, C.interchange, C.id_vcomp, h1, C.hcomp_id, C.id_vcomp]
  have hR : C.vcomp (C.hcomp (C.id₂ u3) w1) (C.vcomp (C.vcomp natS (C.hcomp w2Inv (C.id₂ u0))) (C.hcomp w2 (C.id₂ u0))) =
      C.vcomp (C.hcomp (C.id₂ u3) w1) natS := by
    rw [C.vcomp_assoc natS, C.interchange, C.id_vcomp, h2, C.hcomp_id, C.vcomp_id]
  exact hR.symm.trans (hEq.symm.trans hL)

/-- Modification naturality of `ωFwd` along arbitrary triples of 2-cells `(γ, β, α)` in `T`. -/
theorem ωFwd_nat (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let C := (st T).hom a d
    C.vcomp (C.hcomp (C.id₂ (ωFwdU3 T γ β α)) (ωFwd T h₁ g₁ f₁)) (ωFwdSrcNat T γ β α) =
      C.vcomp (ωFwdTgtNat T γ β α)
        (C.hcomp (ωFwd T h₂ g₂ f₂) (C.id₂ (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))) :=
  s2_nat_of_inv ((st T).hom a d)
    (ωFwd T h₁ g₁ f₁) (ωFwdInv T h₁ g₁ f₁)
    (ωFwd T h₂ g₂ f₂) (ωFwdInv T h₂ g₂ f₂)
    (ωFwdSrcNat T γ β α) (ωFwdTgtNat T γ β α)
    (ωFwd_hom_inv T h₁ g₁ f₁) (ωFwd_inv_hom T h₂ g₂ f₂)
    (ωFwdInv_nat T γ β α)

end TriDHTT
