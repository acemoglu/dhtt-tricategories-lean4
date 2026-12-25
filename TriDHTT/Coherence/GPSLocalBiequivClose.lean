/-
  TriDHTT — Closing `TriDHTT.stLocalBiequiv`
  - Section A: `CubeCoh` invariance under invertible `Diag3Cell` (`CubeCoh_of_iso`,
    `cubeEdgeCoh_of_iso`, `cubeCompCoh_of_iso`, `gpsNat2CellPred_of_iso`,
    `gpsNatCompPred_of_iso`).
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSLocalBiequivEnd

set_option autoImplicit false

namespace TriDHTT

/-! ## Section A: `CubeCoh` Invariance under Invertible `Diag3Cell` -/

section CubeCohIso

/-- Naturality of `Strict2Mod.inter` in its left argument. -/
theorem strict2Mod_inter_nat_left {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    {β₁ β₂ : Strict2PsNat G₁ G₂} (n : Strict2Mod β₁ β₂) (α : Strict2PsNat F₁ F₂) :
    let P := PsNat2Cat A C
    P.vcomp (P.hcomp (P.id₂ (α.whiskerL G₂)) (n.whiskerR F₁)) (Strict2Mod.inter β₁ α) =
    P.vcomp (Strict2Mod.inter β₂ α) (P.hcomp (n.whiskerR F₂) (P.id₂ (α.whiskerL G₁))) :=
  Strict2Mod.ext fun x => (n.naturality (α.app x)).symm

/-- Naturality of `Strict2Mod.inter` in its right argument. -/
theorem strict2Mod_inter_nat_right {A B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} {F₁ F₂ : Strict2Functor A B}
    (β : Strict2PsNat G₁ G₂) {α₁ α₂ : Strict2PsNat F₁ F₂} (m : Strict2Mod α₁ α₂) :
    let P := PsNat2Cat A C
    P.vcomp (P.hcomp (m.whiskerL G₂) (P.id₂ (β.whiskerR F₁))) (Strict2Mod.inter β α₁) =
    P.vcomp (Strict2Mod.inter β α₂) (P.hcomp (P.id₂ (β.whiskerR F₂)) (m.whiskerL G₁)) :=
  Strict2Mod.ext fun x => (β.nat_naturality (m.app x)).symm

/-- Abstract 2-categorical core for invariance of `CubeCoh` under an invertible 3-cell. -/
private theorem cube_iso_core (P : Strict2Cat)
    {u1 u2 w1 w2 v1 v2 y1 y2 : P.Obj}
    {n22 : P.Hom w2 y2} {n21 : P.Hom w1 y1}
    {n12 : P.Hom u2 v2} {n11 : P.Hom u1 v1}
    {sa2 : P.Hom v2 y2} {sa1 : P.Hom v1 y1}
    {sb2 : P.Hom u2 w2} {sb1 : P.Hom u1 w1}
    {tz1 tz2 : P.Hom u1 u2} {tz1' tz2' : P.Hom v1 v2}
    {d2tz1 d2tz2 : P.Hom w1 w2} {d2tz1' d2tz2' : P.Hom y1 y2}
    (φ1 : P.Hom2 (P.comp₁ n21 sb1) (P.comp₁ sa1 n11))
    (φ2 : P.Hom2 (P.comp₁ n22 sb2) (P.comp₁ sa2 n12))
    (m1_1 : P.Hom2 (P.comp₁ n12 tz1) (P.comp₁ tz1' n11))
    (m1_2 : P.Hom2 (P.comp₁ n12 tz2) (P.comp₁ tz2' n11))
    (m2_1 : P.Hom2 (P.comp₁ n22 d2tz1) (P.comp₁ d2tz1' n21))
    (m2_2 : P.Hom2 (P.comp₁ n22 d2tz2) (P.comp₁ d2tz2' n21))
    (iA1 : P.Hom2 (P.comp₁ d2tz1' sa1) (P.comp₁ sa2 tz1'))
    (iA2 : P.Hom2 (P.comp₁ d2tz2' sa1) (P.comp₁ sa2 tz2'))
    (iB1 : P.Hom2 (P.comp₁ sb2 tz1) (P.comp₁ d2tz1 sb1))
    (iB2 : P.Hom2 (P.comp₁ sb2 tz2) (P.comp₁ d2tz2 sb1))
    (az : P.Hom2 tz1 tz2) (azInv : P.Hom2 tz2 tz1)
    (az_hom_inv : P.vcomp az azInv = P.id₂ tz2)
    (az' : P.Hom2 tz1' tz2')
    (ad2z : P.Hom2 d2tz1 d2tz2)
    (ad2z' : P.Hom2 d2tz1' d2tz2')
    (hm1 : P.vcomp (P.hcomp az' (P.id₂ n11)) m1_1 = P.vcomp m1_2 (P.hcomp (P.id₂ n12) az))
    (hm2 : P.vcomp (P.hcomp ad2z' (P.id₂ n21)) m2_1 = P.vcomp m2_2 (P.hcomp (P.id₂ n22) ad2z))
    (hiA : P.vcomp (P.hcomp (P.id₂ sa2) az') iA1 = P.vcomp iA2 (P.hcomp ad2z' (P.id₂ sa1)))
    (hiB : P.vcomp (P.hcomp ad2z (P.id₂ sb1)) iB1 = P.vcomp iB2 (P.hcomp (P.id₂ sb2) az))
    (h1 :
      P.vcomp (P.hcomp (P.id₂ sa2) m1_1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz1))
          (P.vcomp (P.hcomp φ2 (P.id₂ tz1)) (P.eqToHom₂ (P.assoc₁ n22 sb2 tz1).symm))) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 tz1' n11))
        (P.vcomp (P.hcomp iA1 (P.id₂ n11))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz1' sa1 n11).symm)
            (P.vcomp (P.hcomp (P.id₂ d2tz1') φ1)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz1' n21 sb1))
                (P.vcomp (P.hcomp m2_1 (P.id₂ sb1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2tz1 sb1).symm)
                    (P.hcomp (P.id₂ n22) iB1)))))))) :
    P.vcomp (P.hcomp (P.id₂ sa2) m1_2)
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz2))
        (P.vcomp (P.hcomp φ2 (P.id₂ tz2)) (P.eqToHom₂ (P.assoc₁ n22 sb2 tz2).symm))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 tz2' n11))
      (P.vcomp (P.hcomp iA2 (P.id₂ n11))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz2' sa1 n11).symm)
          (P.vcomp (P.hcomp (P.id₂ d2tz2') φ1)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz2' n21 sb1))
              (P.vcomp (P.hcomp m2_2 (P.id₂ sb1))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2tz2 sb1).symm)
                  (P.hcomp (P.id₂ n22) iB2))))))) := by
  -- Helper: pull an `hcomp` across `eqToHom₂ (P.assoc₁ ...)`
  have hAssocL : ∀ {a b c d : P.Obj} {h : P.Hom c d} {g : P.Hom b c} {f1 f2 : P.Hom a b}
      (α : P.Hom2 f1 f2),
      P.vcomp (P.hcomp (P.id₂ h) (P.hcomp (P.id₂ g) α)) (P.eqToHom₂ (P.assoc₁ h g f1)) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ h g f2)) (P.hcomp (P.id₂ (P.comp₁ h g)) α) := by
    intro a b c d h g f1 f2 α
    have := (P.hcomp_assoc (P.id₂ h) (P.id₂ g) α).symm
    rw [P.hcomp_id] at this
    exact this
  have hAssocL' : ∀ {a b c d : P.Obj} {h : P.Hom c d} {g : P.Hom b c} {f1 f2 : P.Hom a b}
      (α : P.Hom2 f1 f2),
      P.vcomp (P.hcomp (P.id₂ (P.comp₁ h g)) α) (P.eqToHom₂ (P.assoc₁ h g f1).symm) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ h g f2).symm) (P.hcomp (P.id₂ h) (P.hcomp (P.id₂ g) α)) := by
    intro a b c d h g f1 f2 α
    have hEq := hAssocL (h := h) (g := g) α
    have h1 := congrArg (fun t => P.vcomp (P.eqToHom₂ (P.assoc₁ h g f2).symm)
      (P.vcomp t (P.eqToHom₂ (P.assoc₁ h g f1).symm))) hEq
    simp only [P.vcomp_assoc, s2_eqToHom₂_symm_right P, P.vcomp_id] at h1
    rw [← P.vcomp_assoc (P.eqToHom₂ (P.assoc₁ h g f2).symm) (P.eqToHom₂ (P.assoc₁ h g f2)),
        s2_eqToHom₂_symm_left P, P.id_vcomp] at h1
    exact h1.symm
  have hAssocM : ∀ {a b c d : P.Obj} {h : P.Hom c d} {g1 g2 : P.Hom b c} {f : P.Hom a b}
      (β : P.Hom2 g1 g2),
      P.vcomp (P.hcomp (P.id₂ h) (P.hcomp β (P.id₂ f))) (P.eqToHom₂ (P.assoc₁ h g1 f)) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ h g2 f)) (P.hcomp (P.hcomp (P.id₂ h) β) (P.id₂ f)) := by
    intro a b c d h g1 g2 f β
    exact (P.hcomp_assoc (P.id₂ h) β (P.id₂ f)).symm
  have hAssocR : ∀ {a b c d : P.Obj} {h1 h2 : P.Hom c d} {g : P.Hom b c} {f : P.Hom a b}
      (γ : P.Hom2 h1 h2),
      P.vcomp (P.hcomp γ (P.id₂ (P.comp₁ g f))) (P.eqToHom₂ (P.assoc₁ h1 g f)) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ h2 g f)) (P.hcomp (P.hcomp γ (P.id₂ g)) (P.id₂ f)) := by
    intro a b c d h1 h2 g f γ
    have := (P.hcomp_assoc γ (P.id₂ g) (P.id₂ f)).symm
    rw [P.hcomp_id] at this
    exact this
  have hAssocR' : ∀ {a b c d : P.Obj} {h1 h2 : P.Hom c d} {g : P.Hom b c} {f : P.Hom a b}
      (γ : P.Hom2 h1 h2),
      P.vcomp (P.hcomp (P.hcomp γ (P.id₂ g)) (P.id₂ f)) (P.eqToHom₂ (P.assoc₁ h1 g f).symm) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ h2 g f).symm) (P.hcomp γ (P.id₂ (P.comp₁ g f))) := by
    intro a b c d h1 h2 g f γ
    have hEq := hAssocR (g := g) (f := f) γ
    have h1 := congrArg (fun t => P.vcomp (P.eqToHom₂ (P.assoc₁ h2 g f).symm)
      (P.vcomp t (P.eqToHom₂ (P.assoc₁ h1 g f).symm))) hEq
    simp only [P.vcomp_assoc, s2_eqToHom₂_symm_right P, P.vcomp_id] at h1
    rw [← P.vcomp_assoc (P.eqToHom₂ (P.assoc₁ h2 g f).symm) (P.eqToHom₂ (P.assoc₁ h2 g f)),
        s2_eqToHom₂_symm_left P, P.id_vcomp] at h1
    exact h1.symm
  have hAssocM' : ∀ {a b c d : P.Obj} {h : P.Hom c d} {g1 g2 : P.Hom b c} {f : P.Hom a b}
      (β : P.Hom2 g1 g2),
      P.vcomp (P.hcomp (P.hcomp (P.id₂ h) β) (P.id₂ f)) (P.eqToHom₂ (P.assoc₁ h g1 f).symm) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ h g2 f).symm) (P.hcomp (P.id₂ h) (P.hcomp β (P.id₂ f))) := by
    intro a b c d h g1 g2 f β
    have hEq := hAssocM (h := h) (f := f) β
    have h1 := congrArg (fun t => P.vcomp (P.eqToHom₂ (P.assoc₁ h g2 f).symm)
      (P.vcomp t (P.eqToHom₂ (P.assoc₁ h g1 f).symm))) hEq
    simp only [P.vcomp_assoc, s2_eqToHom₂_symm_right P, P.vcomp_id] at h1
    rw [← P.vcomp_assoc (P.eqToHom₂ (P.assoc₁ h g2 f).symm) (P.eqToHom₂ (P.assoc₁ h g2 f)),
        s2_eqToHom₂_symm_left P, P.id_vcomp] at h1
    exact h1.symm
  -- Push `top` through LHS
  let top := P.hcomp (P.id₂ sa2) (P.hcomp az' (P.id₂ n11))
  let bot := P.hcomp (P.id₂ n22) (P.hcomp (P.id₂ sb2) az)
  have hLHS :
      P.vcomp top
        (P.vcomp (P.hcomp (P.id₂ sa2) m1_1)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz1))
            (P.vcomp (P.hcomp φ2 (P.id₂ tz1)) (P.eqToHom₂ (P.assoc₁ n22 sb2 tz1).symm)))) =
      P.vcomp
        (P.vcomp (P.hcomp (P.id₂ sa2) m1_2)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz2))
            (P.vcomp (P.hcomp φ2 (P.id₂ tz2)) (P.eqToHom₂ (P.assoc₁ n22 sb2 tz2).symm))))
        bot := by
    dsimp only [top, bot]
    rw [← P.vcomp_assoc (P.hcomp (P.id₂ sa2) (P.hcomp az' (P.id₂ n11))) (P.hcomp (P.id₂ sa2) m1_1),
        P.interchange, P.id_vcomp, hm1, ← P.id_vcomp (P.id₂ sa2), ← P.interchange,
        P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.id₂ sa2) (P.hcomp (P.id₂ n12) az)) (P.eqToHom₂ (P.assoc₁ sa2 n12 tz1)),
        hAssocL az, P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.id₂ (P.comp₁ sa2 n12)) az) (P.hcomp φ2 (P.id₂ tz1)),
        P.interchange, P.id_vcomp, P.vcomp_id, ← P.vcomp_id φ2, ← P.id_vcomp az, ← P.interchange,
        P.vcomp_assoc, hAssocL' az]
    simp only [P.vcomp_assoc, P.id_vcomp, P.vcomp_id]
  -- Push `top` through RHS
  have hRHS :
      P.vcomp top
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 tz1' n11))
          (P.vcomp (P.hcomp iA1 (P.id₂ n11))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz1' sa1 n11).symm)
              (P.vcomp (P.hcomp (P.id₂ d2tz1') φ1)
                (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz1' n21 sb1))
                  (P.vcomp (P.hcomp m2_1 (P.id₂ sb1))
                    (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2tz1 sb1).symm)
                      (P.hcomp (P.id₂ n22) iB1)))))))) =
      P.vcomp
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 tz2' n11))
          (P.vcomp (P.hcomp iA2 (P.id₂ n11))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz2' sa1 n11).symm)
              (P.vcomp (P.hcomp (P.id₂ d2tz2') φ1)
                (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz2' n21 sb1))
                  (P.vcomp (P.hcomp m2_2 (P.id₂ sb1))
                    (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2tz2 sb1).symm)
                      (P.hcomp (P.id₂ n22) iB2))))))))
        bot := by
    dsimp only [top, bot]
    rw [← P.vcomp_assoc (P.hcomp (P.id₂ sa2) (P.hcomp az' (P.id₂ n11))) (P.eqToHom₂ (P.assoc₁ sa2 tz1' n11)),
        hAssocM az', P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.hcomp (P.id₂ sa2) az') (P.id₂ n11)) (P.hcomp iA1 (P.id₂ n11)),
        P.interchange, P.id_vcomp, hiA, ← P.id_vcomp (P.id₂ n11), ← P.interchange, P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.hcomp ad2z' (P.id₂ sa1)) (P.id₂ n11)) (P.eqToHom₂ (P.assoc₁ d2tz1' sa1 n11).symm),
        hAssocR' ad2z', P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp ad2z' (P.id₂ (P.comp₁ sa1 n11))) (P.hcomp (P.id₂ d2tz1') φ1),
        P.interchange, P.vcomp_id, P.id_vcomp, ← P.id_vcomp ad2z', ← P.vcomp_id φ1, ← P.interchange, P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp ad2z' (P.id₂ (P.comp₁ n21 sb1))) (P.eqToHom₂ (P.assoc₁ d2tz1' n21 sb1)),
        hAssocR ad2z', P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.hcomp ad2z' (P.id₂ n21)) (P.id₂ sb1)) (P.hcomp m2_1 (P.id₂ sb1)),
        P.interchange, P.id_vcomp, hm2, ← P.id_vcomp (P.id₂ sb1), ← P.interchange, P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.hcomp (P.id₂ n22) ad2z) (P.id₂ sb1)) (P.eqToHom₂ (P.assoc₁ n22 d2tz1 sb1).symm),
        hAssocM' ad2z, P.vcomp_assoc,
        P.interchange, P.id_vcomp, hiB, ← P.id_vcomp (P.id₂ n22), ← P.interchange]
    simp only [P.vcomp_assoc, P.id_vcomp, P.vcomp_id]
  have hEq :
      P.vcomp
        (P.vcomp (P.hcomp (P.id₂ sa2) m1_2)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 tz2))
            (P.vcomp (P.hcomp φ2 (P.id₂ tz2)) (P.eqToHom₂ (P.assoc₁ n22 sb2 tz2).symm))))
        bot =
      P.vcomp
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 tz2' n11))
          (P.vcomp (P.hcomp iA2 (P.id₂ n11))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz2' sa1 n11).symm)
              (P.vcomp (P.hcomp (P.id₂ d2tz2') φ1)
                (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz2' n21 sb1))
                  (P.vcomp (P.hcomp m2_2 (P.id₂ sb1))
                    (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2tz2 sb1).symm)
                      (P.hcomp (P.id₂ n22) iB2))))))))
        bot :=
    hLHS.symm.trans ((congrArg (P.vcomp top) h1).trans hRHS)
  -- Right-cancel `bot` using `azInv`
  let botInv := P.hcomp (P.id₂ n22) (P.hcomp (P.id₂ sb2) azInv)
  have hBotInv : P.vcomp bot botInv = P.id₂ (P.comp₁ n22 (P.comp₁ sb2 tz2)) := by
    dsimp only [bot, botInv]
    rw [P.interchange, P.id_vcomp, P.interchange, P.id_vcomp, az_hom_inv, P.hcomp_id, P.hcomp_id]
  have hCancel := congrArg (fun t => P.vcomp t botInv) hEq
  simp only [P.vcomp_assoc, hBotInv, P.vcomp_id] at hCancel
  exact hCancel

/-- `CubeCoh` is invariant under an invertible `Diag3Cell` whenever `S.m₁` and `S.m₂` satisfy
the perturbation law for `α`. -/
theorem CubeCoh_of_iso {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    (φ₁ : CubePhi S F₁) (φ₂ : CubePhi S F₂)
    {θ η : Diag2Cell F₁ F₂} (α : Diag3Cell θ η)
    (αInvZ : Strict2Mod (η.app z) (θ.app z))
    (hInvZ : (α.app z).vcomp αInvZ = Strict2Mod.id (η.app z))
    (hm1 : (PsNat2Cat (Δ.K a z) (Δ.K b z'')).vcomp
        ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).hcomp ((α.app z'').whiskerR (S.D₁ a))
          ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).id₂ (S.nat₁ F₁))) (S.m₁ θ) =
      (PsNat2Cat (Δ.K a z) (Δ.K b z'')).vcomp (S.m₁ η)
        ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).hcomp
          ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).id₂ (S.nat₁ F₂)) ((α.app z).whiskerL (S.D₁ b))))
    (hm2 : (PsNat2Cat (Δ.K a z) (Δ.K b z'')).vcomp
        ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).hcomp ((α.app z'').whiskerR (S.D₂ a))
          ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).id₂ (S.nat₂ F₁))) (S.m₂ θ) =
      (PsNat2Cat (Δ.K a z) (Δ.K b z'')).vcomp (S.m₂ η)
        ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).hcomp
          ((PsNat2Cat (Δ.K a z) (Δ.K b z'')).id₂ (S.nat₂ F₂)) ((α.app z).whiskerL (S.D₂ b))))
    (hθ : CubeCoh S φ₁ φ₂ θ) :
    CubeCoh S φ₁ φ₂ η := by
  let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
  have haz : P.vcomp ((α.app z).whiskerL (S.D₁ b)) (αInvZ.whiskerL (S.D₁ b)) =
      P.id₂ ((η.app z).whiskerL (S.D₁ b)) :=
    Strict2Mod.ext fun x => by
      change (Δ.K b z'').vcomp ((S.D₁ b).mapHom2 ((α.app z).app x)) ((S.D₁ b).mapHom2 (αInvZ.app x)) =
        (Δ.K b z'').id₂ ((S.D₁ b).mapHom ((η.app z).app x))
      rw [← (S.D₁ b).map_vcomp]
      have hx := congrArg (fun m => m.app x) hInvZ
      dsimp only [Strict2Mod.vcomp, Strict2Mod.id] at hx
      rw [hx, (S.D₁ b).map_id₂]
  exact cube_iso_core P φ₁ φ₂ (S.m₁ θ) (S.m₁ η) (S.m₂ θ) (S.m₂ η)
    (Strict2Mod.inter (θ.app z'') (S.σ a)) (Strict2Mod.inter (η.app z'') (S.σ a))
    (Strict2Mod.inter (S.σ b) (θ.app z)) (Strict2Mod.inter (S.σ b) (η.app z))
    ((α.app z).whiskerL (S.D₁ b)) (αInvZ.whiskerL (S.D₁ b)) haz
    ((α.app z'').whiskerR (S.D₁ a))
    ((α.app z).whiskerL (S.D₂ b))
    ((α.app z'').whiskerR (S.D₂ a))
    hm1 hm2
    (strict2Mod_inter_nat_left (α.app z'') (S.σ a))
    (strict2Mod_inter_nat_right (S.σ b) (α.app z))
    hθ

/-- `CubeCoh` for `cubeEdgeSpec` is invariant under an invertible `Diag3Cell`. -/
theorem cubeEdgeCoh_of_iso {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    (φ₁ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F₁) (φ₂ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F₂)
    {θ η : Diag2Cell F₁ F₂} (α : Diag3Cell θ η)
    (αInvZ : Strict2Mod (η.app z) (θ.app z))
    (hInvZ : (α.app z).vcomp αInvZ = Strict2Mod.id (η.app z))
    (hθ : CubeCoh (cubeEdgeSpec e₁ e₂ σ) φ₁ φ₂ θ) :
    CubeCoh (cubeEdgeSpec e₁ e₂ σ) φ₁ φ₂ η :=
  CubeCoh_of_iso (cubeEdgeSpec e₁ e₂ σ) φ₁ φ₂ α αInvZ hInvZ (α.pert e₁) (α.pert e₂) hθ

/-- `cubeCompSpec`'s `m₁` satisfies the perturbation law for any `Diag3Cell α`. -/
theorem cubeCompSpec_m1_pert {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    {θ η : Diag2Cell F₁ F₂} (α : Diag3Cell θ η) :
    let S := cubeCompSpec e' e e₁₂ σ
    let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
    P.vcomp (P.hcomp ((α.app z'').whiskerR (S.D₁ a)) (P.id₂ (S.nat₁ F₁))) (S.m₁ θ) =
    P.vcomp (S.m₁ η) (P.hcomp (P.id₂ (S.nat₁ F₂)) ((α.app z).whiskerL (S.D₁ b))) := by
  intro S P
  -- Helper: conjugation of a 2-cell perturbation square by `eqToHom₂` wrappers
  have hConj : ∀ {u1 u2 v1 v2 : P.Obj}
      {f2 : P.Hom u2 v2} {f1 : P.Hom u1 v1}
      {t1 t2 : P.Hom u1 u2} {t1' t2' : P.Hom v1 v2}
      {s1 s2 : P.Hom u1 v2} {r1 r2 : P.Hom u1 v2}
      (a0 : P.Hom2 t1 t2) (a1 : P.Hom2 t1' t2')
      (m1 : P.Hom2 s1 r1) (m2 : P.Hom2 s2 r2)
      (hs1 : P.comp₁ f2 t1 = s1) (hs2 : P.comp₁ f2 t2 = s2)
      (hr1 : r1 = P.comp₁ t1' f1) (hr2 : r2 = P.comp₁ t2' f1)
      (h : P.vcomp (P.vcomp (P.eqToHom₂ hr2.symm) (P.vcomp (P.hcomp a1 (P.id₂ f1)) (P.eqToHom₂ hr1))) m1 =
           P.vcomp m2 (P.vcomp (P.eqToHom₂ hs2) (P.vcomp (P.hcomp (P.id₂ f2) a0) (P.eqToHom₂ hs1.symm)))),
      P.vcomp (P.hcomp a1 (P.id₂ f1))
        (P.vcomp (P.eqToHom₂ hr1) (P.vcomp m1 (P.eqToHom₂ hs1))) =
      P.vcomp (P.vcomp (P.eqToHom₂ hr2) (P.vcomp m2 (P.eqToHom₂ hs2)))
        (P.hcomp (P.id₂ f2) a0) := by
    intro u1 u2 v1 v2 f2 f1 t1 t2 t1' t2' s1 s2 r1 r2 a0 a1 m1 m2 hs1 hs2 hr1 hr2 h
    subst hs1; subst hs2; subst hr1; subst hr2
    simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp, P.vcomp_id] at h ⊢
    exact h
  -- Whisker `α.pert e'` on the right by `Δ.D a e` (for any proof of the eqToHom₂ equalities)
  have hpE' :
      ∀ (hr1 : (((θ.app z'').whiskerR (Δ.D a e')).vcomp (F₁.nat e')).whiskerR (Δ.D a e) =
          P.comp₁ ((θ.app z'').whiskerR ((Δ.D a e').comp (Δ.D a e))) ((F₁.nat e').whiskerR (Δ.D a e)))
        (hs1 : P.comp₁ ((F₂.nat e').whiskerR (Δ.D a e)) (((θ.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)) =
          ((F₂.nat e').vcomp ((θ.app z').whiskerL (Δ.D b e'))).whiskerR (Δ.D a e))
        (hr2 : (((η.app z'').whiskerR (Δ.D a e')).vcomp (F₁.nat e')).whiskerR (Δ.D a e) =
          P.comp₁ ((η.app z'').whiskerR ((Δ.D a e').comp (Δ.D a e))) ((F₁.nat e').whiskerR (Δ.D a e)))
        (hs2 : P.comp₁ ((F₂.nat e').whiskerR (Δ.D a e)) (((η.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)) =
          ((F₂.nat e').vcomp ((η.app z').whiskerL (Δ.D b e'))).whiskerR (Δ.D a e)),
      P.vcomp (P.hcomp ((α.app z'').whiskerR (S.D₁ a)) (P.id₂ ((F₁.nat e').whiskerR (Δ.D a e))))
        (P.vcomp (P.eqToHom₂ hr1) (P.vcomp ((θ.nat e').whiskerR (Δ.D a e)) (P.eqToHom₂ hs1))) =
      P.vcomp (P.vcomp (P.eqToHom₂ hr2) (P.vcomp ((η.nat e').whiskerR (Δ.D a e)) (P.eqToHom₂ hs2)))
        (P.hcomp (P.id₂ ((F₂.nat e').whiskerR (Δ.D a e))) (((α.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e))) := by
    intro hr1 hs1 hr2 hs2
    refine hConj (((α.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)) ((α.app z'').whiskerR (S.D₁ a))
      ((θ.nat e').whiskerR (Δ.D a e)) ((η.nat e').whiskerR (Δ.D a e)) hs1 hs2 hr1 hr2 ?_
    apply Strict2Mod.ext; intro x
    let K := Δ.K b z''
    dsimp only [S, cubeCompSpec, P, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2Mod.whiskerL, Strict2Mod.whiskerR]
    repeat erw [PsNat2Cat_eqToHom₂_app]
    repeat erw [Strict2CatCore.eqToHom₂_refl]
    repeat erw [K.id_vcomp]
    repeat erw [K.vcomp_id]
    exact congrArg (fun m => m.app ((Δ.D a e).mapObj x)) (α.pert e')
  -- Whisker `α.pert e` on the left by `Δ.D b e'`
  have hpE :
      ∀ (hr1 : (((θ.app z').whiskerR (Δ.D a e)).vcomp (F₁.nat e)).whiskerL (Δ.D b e') =
          P.comp₁ (((θ.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)) ((F₁.nat e).whiskerL (Δ.D b e')))
        (hs1 : P.comp₁ ((F₂.nat e).whiskerL (Δ.D b e')) ((θ.app z).whiskerL ((Δ.D b e').comp (Δ.D b e))) =
          ((F₂.nat e).vcomp ((θ.app z).whiskerL (Δ.D b e))).whiskerL (Δ.D b e'))
        (hr2 : (((η.app z').whiskerR (Δ.D a e)).vcomp (F₁.nat e)).whiskerL (Δ.D b e') =
          P.comp₁ (((η.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)) ((F₁.nat e).whiskerL (Δ.D b e')))
        (hs2 : P.comp₁ ((F₂.nat e).whiskerL (Δ.D b e')) ((η.app z).whiskerL ((Δ.D b e').comp (Δ.D b e))) =
          ((F₂.nat e).vcomp ((η.app z).whiskerL (Δ.D b e))).whiskerL (Δ.D b e')),
      P.vcomp (P.hcomp (((α.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)) (P.id₂ ((F₁.nat e).whiskerL (Δ.D b e'))))
        (P.vcomp (P.eqToHom₂ hr1) (P.vcomp ((θ.nat e).whiskerL (Δ.D b e')) (P.eqToHom₂ hs1))) =
      P.vcomp (P.vcomp (P.eqToHom₂ hr2) (P.vcomp ((η.nat e).whiskerL (Δ.D b e')) (P.eqToHom₂ hs2)))
        (P.hcomp (P.id₂ ((F₂.nat e).whiskerL (Δ.D b e'))) ((α.app z).whiskerL (S.D₁ b))) := by
    intro hr1 hs1 hr2 hs2
    refine hConj ((α.app z).whiskerL (S.D₁ b)) (((α.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e))
      ((θ.nat e).whiskerL (Δ.D b e')) ((η.nat e).whiskerL (Δ.D b e')) hs1 hs2 hr1 hr2 ?_
    apply Strict2Mod.ext; intro x
    let K := Δ.K b z''
    dsimp only [P, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
      Strict2Mod.whiskerL, Strict2Mod.whiskerR]
    repeat erw [PsNat2Cat_eqToHom₂_app]
    have h0 := congrArg (fun m => (Δ.D b e').mapHom2 (m.app x)) (α.pert e)
    erw [(Δ.D b e').map_vcomp, (Δ.D b e').map_vcomp, (Δ.D b e').map_hcomp, (Δ.D b e').map_hcomp,
        (Δ.D b e').map_id₂, (Δ.D b e').map_id₂] at h0
    exact h0
  -- Combine `hpE'` and `hpE` via the 2-step strip lemma in `P`
  have hStrip : ∀ {o0 o1 o2 o3 o0' o1' : P.Obj}
      {f2' : P.Hom o1' o3} {f2 : P.Hom o0' o1'} {f1' : P.Hom o1 o2} {f1 : P.Hom o0 o1}
      {t1 t2 : P.Hom o0 o0'} {t1' t2' : P.Hom o1 o1'} {t1'' t2'' : P.Hom o2 o3}
      {a0 : P.Hom2 t1 t2} {a1 : P.Hom2 t1' t2'} {a2 : P.Hom2 t1'' t2''}
      {mE1 : P.Hom2 (P.comp₁ f2 t1) (P.comp₁ t1' f1)}
      {mE2 : P.Hom2 (P.comp₁ f2 t2) (P.comp₁ t2' f1)}
      {mE'1 : P.Hom2 (P.comp₁ f2' t1') (P.comp₁ t1'' f1')}
      {mE'2 : P.Hom2 (P.comp₁ f2' t2') (P.comp₁ t2'' f1')}
      (h1 : P.vcomp (P.hcomp a2 (P.id₂ f1')) mE'1 = P.vcomp mE'2 (P.hcomp (P.id₂ f2') a1))
      (h2 : P.vcomp (P.hcomp a1 (P.id₂ f1)) mE1 = P.vcomp mE2 (P.hcomp (P.id₂ f2) a0))
      (p1 : P.comp₁ (P.comp₁ t1'' f1') f1 = P.comp₁ t1'' (P.comp₁ f1' f1))
      (p2 : P.comp₁ f2' (P.comp₁ t1' f1) = P.comp₁ (P.comp₁ f2' t1') f1)
      (p3 : P.comp₁ (P.comp₁ f2' f2) t1 = P.comp₁ f2' (P.comp₁ f2 t1))
      (q1 : P.comp₁ (P.comp₁ t2'' f1') f1 = P.comp₁ t2'' (P.comp₁ f1' f1))
      (q2 : P.comp₁ f2' (P.comp₁ t2' f1) = P.comp₁ (P.comp₁ f2' t2') f1)
      (q3 : P.comp₁ (P.comp₁ f2' f2) t2 = P.comp₁ f2' (P.comp₁ f2 t2)),
      P.vcomp (P.hcomp a2 (P.id₂ (P.comp₁ f1' f1)))
        (P.vcomp (P.eqToHom₂ p1)
          (P.vcomp (P.hcomp mE'1 (P.id₂ f1))
            (P.vcomp (P.eqToHom₂ p2)
              (P.vcomp (P.hcomp (P.id₂ f2') mE1) (P.eqToHom₂ p3))))) =
      P.vcomp (P.eqToHom₂ q1)
        (P.vcomp (P.hcomp mE'2 (P.id₂ f1))
          (P.vcomp (P.eqToHom₂ q2)
            (P.vcomp (P.hcomp (P.id₂ f2') mE2)
              (P.vcomp (P.eqToHom₂ q3)
                (P.hcomp (P.id₂ (P.comp₁ f2' f2)) a0))))) := by
    intro o0 o1 o2 o3 o0' o1' f2' f2 f1' f1 t1 t2 t1' t2' t1'' t2'' a0 a1 a2 mE1 mE2 mE'1 mE'2 h1 h2 p1 p2 p3 q1 q2 q3
    have hR1 : P.vcomp (P.hcomp a2 (P.id₂ (P.comp₁ f1' f1))) (P.eqToHom₂ p1) =
        P.vcomp (P.eqToHom₂ q1) (P.hcomp (P.hcomp a2 (P.id₂ f1')) (P.id₂ f1)) := by
      have := (P.hcomp_assoc a2 (P.id₂ f1') (P.id₂ f1)).symm
      rw [P.hcomp_id] at this; exact this
    have hM : P.vcomp (P.hcomp (P.hcomp (P.id₂ f2') a1) (P.id₂ f1)) (P.eqToHom₂ p2) =
        P.vcomp (P.eqToHom₂ q2) (P.hcomp (P.id₂ f2') (P.hcomp a1 (P.id₂ f1))) := by
      have hA := (P.hcomp_assoc (P.id₂ f2') a1 (P.id₂ f1)).symm
      have hB := congrArg (fun t => P.vcomp (P.eqToHom₂ q2) (P.vcomp t (P.eqToHom₂ p2))) hA
      simp only [P.vcomp_assoc, s2_eqToHom₂_symm_right P, P.vcomp_id] at hB
      rw [← P.vcomp_assoc (P.eqToHom₂ q2) (P.eqToHom₂ _), s2_eqToHom₂_symm_left P, P.id_vcomp] at hB
      exact hB.symm
    have hL : P.vcomp (P.hcomp (P.id₂ f2') (P.hcomp (P.id₂ f2) a0)) (P.eqToHom₂ p3) =
        P.vcomp (P.eqToHom₂ q3) (P.hcomp (P.id₂ (P.comp₁ f2' f2)) a0) := by
      have := (P.hcomp_assoc (P.id₂ f2') (P.id₂ f2) a0).symm
      rw [P.hcomp_id] at this; exact this
    rw [← P.vcomp_assoc (P.hcomp a2 _) (P.eqToHom₂ p1), hR1, P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.hcomp a2 (P.id₂ f1')) (P.id₂ f1)) (P.hcomp mE'1 (P.id₂ f1)),
        P.interchange, P.id_vcomp, h1, ← P.id_vcomp (P.id₂ f1), ← P.interchange, P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.hcomp (P.id₂ f2') a1) (P.id₂ f1)) (P.eqToHom₂ p2), hM, P.vcomp_assoc,
        ← P.vcomp_assoc (P.hcomp (P.id₂ f2') (P.hcomp a1 (P.id₂ f1))) (P.hcomp (P.id₂ f2') mE1),
        P.interchange, P.id_vcomp, h2, ← P.id_vcomp (P.id₂ f2'), ← P.interchange, P.vcomp_assoc,
        hL]
    simp only [P.id_vcomp]
  have hWR : ∀ {A B C D : Strict2Cat} {F₁ F₂ : Strict2Functor C D}
      (α : Strict2PsNat F₁ F₂) (G : Strict2Functor B C) (H : Strict2Functor A B),
      (α.whiskerR G).whiskerR H = α.whiskerR (G.comp H) := fun _ _ _ => rfl
  have hWLWR : ∀ {A B C D : Strict2Cat} {F₁ F₂ : Strict2Functor B C}
      (G : Strict2Functor C D) (α : Strict2PsNat F₁ F₂) (H : Strict2Functor A B),
      (α.whiskerR H).whiskerL G = (α.whiskerL G).whiskerR H := fun _ _ _ => rfl
  have hWLC : ∀ {A B C D : Strict2Cat} {F₁ F₂ : Strict2Functor A B}
      (G : Strict2Functor C D) (H : Strict2Functor B C) (α : Strict2PsNat F₁ F₂),
      (α.whiskerL H).whiskerL G = α.whiskerL (G.comp H) := by
    intro A B C D F₁ F₂ G H α
    symm
    refine Strict2PsNat.ext (fun _ => rfl) (fun _ => ?_)
    dsimp only [Strict2PsNat.whiskerL, Strict2Functor.comp]
    simp only [G.map_vcomp, G.map_eqToHom₂, D.vcomp_assoc]
    repeat erw [s2_eqToHom₂_vcomp_assoc D]
    repeat erw [s2_eqToHom₂_vcomp_left D]
  have hM1 : ∀ (ξ : Diag2Cell F₁ F₂),
      S.m₁ ξ =
        P.vcomp (P.eqToHom₂ (P.assoc₁ ((ξ.app z'').whiskerR (S.D₁ a)) ((F₁.nat e').whiskerR (Δ.D a e)) ((F₁.nat e).whiskerL (Δ.D b e'))))
          (P.vcomp (P.hcomp
              (P.vcomp (P.eqToHom₂ ((Strict2PsNat.whiskerR_vcomp ((ξ.app z'').whiskerR (Δ.D a e')) (F₁.nat e') (Δ.D a e)).trans (congrArg (fun t => Strict2PsNat.vcomp t ((F₁.nat e').whiskerR (Δ.D a e))) (hWR (ξ.app z'') (Δ.D a e') (Δ.D a e)))))
                (P.vcomp ((ξ.nat e').whiskerR (Δ.D a e))
                  (P.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (F₂.nat e') ((ξ.app z').whiskerL (Δ.D b e')) (Δ.D a e)).symm)))
              (P.id₂ ((F₁.nat e).whiskerL (Δ.D b e'))))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ ((F₂.nat e').whiskerR (Δ.D a e)) (((ξ.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)) ((F₁.nat e).whiskerL (Δ.D b e'))).symm)
              (P.vcomp (P.hcomp (P.id₂ ((F₂.nat e').whiskerR (Δ.D a e)))
                  (P.vcomp (P.eqToHom₂ ((Strict2PsNat.whiskerL_vcomp (Δ.D b e') ((ξ.app z').whiskerR (Δ.D a e)) (F₁.nat e)).trans (congrArg (fun t => Strict2PsNat.vcomp t ((F₁.nat e).whiskerL (Δ.D b e'))) (hWLWR (Δ.D b e') (ξ.app z') (Δ.D a e)))))
                    (P.vcomp ((ξ.nat e).whiskerL (Δ.D b e'))
                      (P.eqToHom₂ ((congrArg (Strict2PsNat.vcomp ((F₂.nat e).whiskerL (Δ.D b e'))) (hWLC (Δ.D b e') (Δ.D b e) (ξ.app z)).symm).trans (Strict2PsNat.whiskerL_vcomp (Δ.D b e') (F₂.nat e) ((ξ.app z).whiskerL (Δ.D b e))).symm)))))
                (P.eqToHom₂ (P.assoc₁ ((F₂.nat e').whiskerR (Δ.D a e)) ((F₂.nat e).whiskerL (Δ.D b e')) ((ξ.app z).whiskerL (S.D₁ b))))))) := fun ξ =>
    Strict2Mod.ext fun x => by
      dsimp only [S, cubeCompSpec, P, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
        Strict2Mod.whiskerL, Strict2Mod.whiskerR]
      repeat erw [PsNat2Cat_eqToHom₂_app]
      rfl
  rw [hM1 θ, hM1 η]
  erw [P.vcomp_assoc, P.vcomp_assoc, P.vcomp_assoc, P.vcomp_assoc]
  exact hStrip
    (hpE'
      ((Strict2PsNat.whiskerR_vcomp _ _ _).trans (congrArg (fun t => Strict2PsNat.vcomp t _) (hWR _ _ _)))
      (Strict2PsNat.whiskerR_vcomp _ _ _).symm
      ((Strict2PsNat.whiskerR_vcomp _ _ _).trans (congrArg (fun t => Strict2PsNat.vcomp t _) (hWR _ _ _)))
      (Strict2PsNat.whiskerR_vcomp _ _ _).symm)
    (hpE
      ((Strict2PsNat.whiskerL_vcomp _ _ _).trans (congrArg (fun t => Strict2PsNat.vcomp t _) (hWLWR _ _ _)))
      ((congrArg (Strict2PsNat.vcomp _) (hWLC _ _ _).symm).trans (Strict2PsNat.whiskerL_vcomp _ _ _).symm)
      ((Strict2PsNat.whiskerL_vcomp _ _ _).trans (congrArg (fun t => Strict2PsNat.vcomp t _) (hWLWR _ _ _)))
      ((congrArg (Strict2PsNat.vcomp _) (hWLC _ _ _).symm).trans (Strict2PsNat.whiskerL_vcomp _ _ _).symm))
    (P.assoc₁ _ _ _) (P.assoc₁ _ _ _).symm (P.assoc₁ _ _ _)
    (P.assoc₁ _ _ _) (P.assoc₁ _ _ _).symm (P.assoc₁ _ _ _)

/-- `CubeCoh` for `cubeCompSpec` is invariant under an invertible `Diag3Cell`. -/
theorem cubeCompCoh_of_iso {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    (φ₁ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₁) (φ₂ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₂)
    {θ η : Diag2Cell F₁ F₂} (α : Diag3Cell θ η)
    (αInvZ : Strict2Mod (η.app z) (θ.app z))
    (hInvZ : (α.app z).vcomp αInvZ = Strict2Mod.id (η.app z))
    (hθ : CubeCoh (cubeCompSpec e' e e₁₂ σ) φ₁ φ₂ θ) :
    CubeCoh (cubeCompSpec e' e e₁₂ σ) φ₁ φ₂ η :=
  CubeCoh_of_iso (cubeCompSpec e' e e₁₂ σ) φ₁ φ₂ α αInvZ hInvZ
    (cubeCompSpec_m1_pert e' e e₁₂ σ α) (α.pert e₁₂) hθ

/-- `gpsNat2CellPred` is closed under invertible `Diag3Cell`s. -/
theorem gpsNat2CellPred_of_iso (T : GPSTricategory) {a b : T.Obj} {p q : Path₁ T a b}
    {θ η : Diag2Cell (eval1G T p) (eval1G T q)}
    (α : Diag3Cell θ η)
    (αInv : ∀ z : T.Obj, Strict2Mod (η.app z) (θ.app z))
    (hInv : ∀ z : T.Obj, (α.app z).vcomp (αInv z) = Strict2Mod.id (η.app z))
    (hθ : (gpsNat2CellPred T).P θ) :
    (gpsNat2CellPred T).P η :=
  fun z' z _ _ Φ =>
    cubeEdgeCoh_of_iso (Δ := gpsDiagData T) _ _ (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ))
      (gpsNat2CellPhiPath T z' z Φ p) (gpsNat2CellPhiPath T z' z Φ q)
      α (αInv z) (hInv z) (hθ z' z Φ)

/-- `gpsNatCompPred` is closed under invertible `Diag3Cell`s. -/
theorem gpsNatCompPred_of_iso (T : GPSTricategory) {a b : T.Obj} {p q : Path₁ T a b}
    {θ η : Diag2Cell (eval1G T p) (eval1G T q)}
    (α : Diag3Cell θ η)
    (αInv : ∀ z : T.Obj, Strict2Mod (η.app z) (θ.app z))
    (hInv : ∀ z : T.Obj, (α.app z).vcomp (αInv z) = Strict2Mod.id (η.app z))
    (hθ : (gpsNatCompPred T).P θ) :
    (gpsNatCompPred T).P η :=
  fun z'' z' z k' k =>
    cubeCompCoh_of_iso (Δ := gpsDiagData T) k' k (T.comp₁ k k')
      (fun c => gpsCompRCompStrict T z'' z' z c k' k)
      (gpsNatCompPhiPath T z'' z' z k' k p) (gpsNatCompPhiPath T z'' z' z k' k q)
      α (αInv z) (hInv z) (hθ z'' z' z k' k)

/-! ### Section A.2: Left-Cancellation & Adjoint-Inverse Closure for `CubeCoh` -/

/-- Tail reassociation helper (local copy of `cube_vcomp_reassoc`) for `cube_cancel_left_core`. -/
private theorem cube_cancel_reassoc (P : Strict2Cat)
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

/-- Abstract left-cancellation for `CubeCoh` in any `Strict2Cat P`: given `CubeCoh` for `θ₂`
and for `θ₂ • θ₁`, together with inverses for `m2_2`, `iA2`, `iB2` and a left quasi-inverse
for `d2_t2z'`, deduce `CubeCoh` for `θ₁`. -/
private theorem cube_cancel_left_core (P : Strict2Cat)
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
    (m2_2_inv : P.Hom2 (P.comp₁ d2_t2z' n22) (P.comp₁ n23 d2_t2z))
    (hm2_2_inv : P.vcomp m2_2 m2_2_inv = P.id₂ (P.comp₁ d2_t2z' n22))
    (iA2_inv : P.Hom2 (P.comp₁ sa3 t2z') (P.comp₁ d2_t2z' sa2))
    (hiA2_inv : P.vcomp iA2_inv iA2 = P.id₂ (P.comp₁ d2_t2z' sa2))
    (iB2_inv : P.Hom2 (P.comp₁ d2_t2z sb2) (P.comp₁ sb3 t2z))
    (hiB2_inv : P.vcomp iB2 iB2_inv = P.id₂ (P.comp₁ d2_t2z sb2))
    (qL : P.Hom y3 y2)
    (uHom : P.Hom2 (P.id₁ y2) (P.comp₁ qL d2_t2z'))
    (uInv : P.Hom2 (P.comp₁ qL d2_t2z') (P.id₁ y2))
    (hu_inv_hom : P.vcomp uInv uHom = P.id₂ (P.id₁ y2))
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
    (hComp :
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
                    (P.hcomp (P.id₂ n23) iB)))))))) :
    P.vcomp (P.hcomp (P.id₂ sa2) m1_1)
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
                  (P.hcomp (P.id₂ n22) iB1))))))) := by
  let L1 : P.Hom2 (P.comp₁ n22 (P.comp₁ sb2 t1z)) (P.comp₁ sa2 (P.comp₁ t1z' n11)) :=
    P.vcomp (P.hcomp (P.id₂ sa2) m1_1)
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 n12 t1z))
        (P.vcomp (P.hcomp φ2 (P.id₂ t1z))
          (P.eqToHom₂ (P.assoc₁ n22 sb2 t1z).symm)))
  let R1 : P.Hom2 (P.comp₁ n22 (P.comp₁ sb2 t1z)) (P.comp₁ sa2 (P.comp₁ t1z' n11)) :=
    P.vcomp (P.eqToHom₂ (P.assoc₁ sa2 t1z' n11))
      (P.vcomp (P.hcomp iA1 (P.id₂ n11))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t1z' sa1 n11).symm)
          (P.vcomp (P.hcomp (P.id₂ d2_t1z') φ1)
            (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t1z' n21 sb1))
              (P.vcomp (P.hcomp m2_1 (P.id₂ sb1))
                (P.vcomp (P.eqToHom₂ (P.assoc₁ n22 d2_t1z sb1).symm)
                  (P.hcomp (P.id₂ n22) iB1)))))))
  -- Define invertible `A` (top) and `B` (bottom) factors
  let A : P.Hom2 (P.comp₁ d2_t2z' (P.comp₁ sa2 (P.comp₁ t1z' n11)))
      (P.comp₁ sa3 (P.comp₁ (P.comp₁ t2z' t1z') n11)) :=
    P.vcomp (P.eqToHom₂ ((P.assoc₁ sa3 t2z' (P.comp₁ t1z' n11)).trans
        (congrArg (P.comp₁ sa3) (P.assoc₁ t2z' t1z' n11).symm)))
      (P.vcomp (P.hcomp iA2 (P.id₂ (P.comp₁ t1z' n11)))
        (P.eqToHom₂ (P.assoc₁ d2_t2z' sa2 (P.comp₁ t1z' n11)).symm))
  let B : P.Hom2 (P.comp₁ n23 (P.comp₁ sb3 (P.comp₁ t2z t1z)))
      (P.comp₁ d2_t2z' (P.comp₁ n22 (P.comp₁ sb2 t1z))) :=
    P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ sb2 t1z)))
      (P.vcomp (P.hcomp m2_2 (P.id₂ (P.comp₁ sb2 t1z)))
        (P.vcomp (P.eqToHom₂ ((congrArg (fun u => P.comp₁ u t1z) (P.assoc₁ n23 d2_t2z sb2).symm).trans
            (P.assoc₁ (P.comp₁ n23 d2_t2z) sb2 t1z)))
          (P.vcomp (P.hcomp (P.hcomp (P.id₂ n23) iB2) (P.id₂ t1z))
            (P.eqToHom₂ ((congrArg (P.comp₁ n23) (P.assoc₁ sb3 t2z t1z).symm).trans
              (P.assoc₁ n23 (P.comp₁ sb3 t2z) t1z).symm)))))
  -- Step 1: `LHS(hComp) = A ∘ (id d2_t2z' ⊗ L1) ∘ B` (using `h2`)
  have hLHS :
      P.vcomp (P.hcomp (P.id₂ sa3)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' t1z' n11).symm)
            (P.vcomp (P.hcomp (P.id₂ t2z') m1_1)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ t2z' n12 t1z))
                (P.vcomp (P.hcomp m1_2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ n13 t2z t1z).symm))))))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 n13 (P.comp₁ t2z t1z)))
          (P.vcomp (P.hcomp φ3 (P.id₂ (P.comp₁ t2z t1z)))
            (P.eqToHom₂ (P.assoc₁ n23 sb3 (P.comp₁ t2z t1z)).symm))) =
      P.vcomp A (P.vcomp (P.hcomp (P.id₂ d2_t2z') L1) B) := by
    dsimp only [A, B, L1]
    simp only [s2_hcomp_id_vcomp, s2_hcomp_id_eqToHom₂, P.vcomp_assoc]
    have h2R := congrArg (fun z => P.hcomp z (P.id₂ t1z)) h2
    simp only [s2_hcomp_vcomp_id, s2_hcomp_eqToHom₂_id] at h2R
    have h2R_tail := congrArg (fun z => P.vcomp z (P.eqToHom₂ (congrArg (fun x => P.comp₁ x t1z) (P.assoc₁ n23 sb3 t2z)))) h2R
    simp only [P.vcomp_assoc] at h2R_tail
    rw [s2_eqToHom₂_symm_right, P.vcomp_id] at h2R_tail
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
    rw [show P.hcomp φ3 (P.id₂ (P.comp₁ t2z t1z)) =
        P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ sa3 n13) t2z t1z))
          (P.vcomp (P.hcomp (P.hcomp φ3 (P.id₂ t2z)) (P.id₂ t1z))
            (P.eqToHom₂ (P.assoc₁ (P.comp₁ n23 sb3) t2z t1z).symm)) by
      rw [← P.hcomp_id t2z t1z]; exact s2_hcomp_assoc_R P φ3 (P.id₂ t2z) (P.id₂ t1z)]
    rw [s2_hcomp_assoc_R P (P.id₂ sa3) m1_2 (P.id₂ t1z)]
    simp only [P.vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_left]
    have hre2R : ∀ {f0 : P.Hom u1 y3}
        (tail : P.Hom2 f0 (P.comp₁ (P.comp₁ (P.comp₁ n23 sb3) t2z) t1z))
        (h : P.comp₁ (P.comp₁ (P.comp₁ sa3 n13) t2z) t1z = P.comp₁ (P.comp₁ sa3 (P.comp₁ n13 t2z)) t1z),
        P.vcomp (P.hcomp (P.hcomp (P.id₂ sa3) m1_2) (P.id₂ t1z))
          (P.vcomp (P.eqToHom₂ h) (P.vcomp (P.hcomp (P.hcomp φ3 (P.id₂ t2z)) (P.id₂ t1z)) tail)) =
        P.vcomp (P.vcomp (P.hcomp (P.hcomp (P.id₂ sa3) m1_2) (P.id₂ t1z))
          (P.vcomp (P.eqToHom₂ (congrArg (fun x => P.comp₁ x t1z) (P.assoc₁ sa3 n13 t2z)))
            (P.hcomp (P.hcomp φ3 (P.id₂ t2z)) (P.id₂ t1z)))) tail := by
      intro _ tail _; simp only [P.vcomp_assoc]
    rw [hre2R, h2R_tail]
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
    rw [s2_hcomp_assoc_L P m2_2 (P.id₂ sb2) (P.id₂ t1z), P.hcomp_id sb2 t1z]
    simp only [P.vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_left]
  -- Step 2: `A ∘ (id d2_t2z' ⊗ R1) ∘ B = RHS(hComp)`
  have hRHS :
      P.vcomp A (P.vcomp (P.hcomp (P.id₂ d2_t2z') R1) B) =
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
      P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 (P.comp₁ t2z' t1z') n11))
        (P.vcomp (P.hcomp iA (P.id₂ n11))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ d2_t2z' d2_t1z') sa1 n11).symm)
            (P.vcomp (P.hcomp (P.id₂ (P.comp₁ d2_t2z' d2_t1z')) φ1)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ (P.comp₁ d2_t2z' d2_t1z') n21 sb1))
                (P.vcomp (P.hcomp m2 (P.id₂ sb1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ n23 (P.comp₁ d2_t2z d2_t1z) sb1).symm)
                    (P.hcomp (P.id₂ n23) iB))))))) := by
    dsimp only [A, B, R1]
    simp only [s2_hcomp_id_vcomp, s2_hcomp_vcomp_id, s2_hcomp_id_eqToHom₂, s2_hcomp_eqToHom₂_id, P.vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_left]
    have hslideB :
        P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ n22) iB1))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ sb2 t1z)))
            (P.hcomp m2_2 (P.id₂ (P.comp₁ sb2 t1z)))) =
        P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ d2_t1z sb1)))
          (P.vcomp (P.hcomp m2_2 (P.id₂ (P.comp₁ d2_t1z sb1)))
            (P.hcomp (P.id₂ (P.comp₁ n23 d2_t2z)) iB1)) := by
      rw [s2_hcomp_assoc_R P (P.id₂ d2_t2z') (P.id₂ n22) iB1, P.hcomp_id d2_t2z' n22]
      simp only [P.vcomp_assoc]
      repeat rw [s2_eqToHom₂_vcomp_assoc]
      have hrefl : ∀ {a b : P.Obj} {f : P.Hom a b} (h : f = f), P.eqToHom₂ h = P.id₂ f := fun _ => rfl
      rw [hrefl, P.id_vcomp, ← s2_hcomp_slide P m2_2 iB1]
    rw [show P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ n22) iB1))
          (P.vcomp (P.eqToHom₂ _) (P.vcomp (P.hcomp m2_2 (P.id₂ (P.comp₁ sb2 t1z))) _)) =
        P.vcomp (P.vcomp (P.hcomp (P.id₂ d2_t2z') (P.hcomp (P.id₂ n22) iB1))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ sb2 t1z)))
            (P.hcomp m2_2 (P.id₂ (P.comp₁ sb2 t1z))))) _ by
      simp only [P.vcomp_assoc]; rfl]
    rw [hslideB]
    simp only [P.vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_assoc]
    repeat rw [s2_eqToHom₂_vcomp_left]
    exact cube_cancel_reassoc P φ1 m2_2 m2_1 iA2 iA1 iB2 iB1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Step 3: `A ∘ (id d2_t2z' ⊗ L1) ∘ B = A ∘ (id d2_t2z' ⊗ R1) ∘ B`
  have hAB : P.vcomp A (P.vcomp (P.hcomp (P.id₂ d2_t2z') L1) B) =
      P.vcomp A (P.vcomp (P.hcomp (P.id₂ d2_t2z') R1) B) :=
    hLHS.symm.trans (hComp.trans hRHS.symm)
  -- Step 4: Left-cancel `A` using `iA2_inv`
  let AInv : P.Hom2 (P.comp₁ sa3 (P.comp₁ (P.comp₁ t2z' t1z') n11))
      (P.comp₁ d2_t2z' (P.comp₁ sa2 (P.comp₁ t1z' n11))) :=
    P.vcomp (P.eqToHom₂ (P.assoc₁ d2_t2z' sa2 (P.comp₁ t1z' n11)))
      (P.vcomp (P.hcomp iA2_inv (P.id₂ (P.comp₁ t1z' n11)))
        (P.eqToHom₂ ((P.assoc₁ sa3 t2z' (P.comp₁ t1z' n11)).trans
          (congrArg (P.comp₁ sa3) (P.assoc₁ t2z' t1z' n11).symm)).symm))
  have hAInv : P.vcomp AInv A = P.id₂ (P.comp₁ d2_t2z' (P.comp₁ sa2 (P.comp₁ t1z' n11))) := by
    dsimp only [A, AInv]
    simp only [P.vcomp_assoc]
    rw [← P.vcomp_assoc (P.eqToHom₂ _) (P.eqToHom₂ _), s2_eqToHom₂_symm_left P, P.id_vcomp,
        ← P.vcomp_assoc (P.hcomp iA2_inv _) (P.hcomp iA2 _), P.interchange, hiA2_inv, P.id_vcomp,
        P.hcomp_id, P.id_vcomp, s2_eqToHom₂_symm_left P]
  have hB : P.vcomp (P.hcomp (P.id₂ d2_t2z') L1) B = P.vcomp (P.hcomp (P.id₂ d2_t2z') R1) B := by
    have h := congrArg (P.vcomp AInv) hAB
    rw [← P.vcomp_assoc AInv A, ← P.vcomp_assoc AInv A, hAInv, P.id_vcomp, P.id_vcomp] at h
    exact h
  -- Step 5: Right-cancel `B` using `m2_2_inv` and `iB2_inv`
  let BInv : P.Hom2 (P.comp₁ d2_t2z' (P.comp₁ n22 (P.comp₁ sb2 t1z)))
      (P.comp₁ n23 (P.comp₁ sb3 (P.comp₁ t2z t1z))) :=
    P.vcomp (P.eqToHom₂ ((congrArg (P.comp₁ n23) (P.assoc₁ sb3 t2z t1z).symm).trans
        (P.assoc₁ n23 (P.comp₁ sb3 t2z) t1z).symm).symm)
      (P.vcomp (P.hcomp (P.hcomp (P.id₂ n23) iB2_inv) (P.id₂ t1z))
        (P.vcomp (P.eqToHom₂ ((congrArg (fun u => P.comp₁ u t1z) (P.assoc₁ n23 d2_t2z sb2).symm).trans
            (P.assoc₁ (P.comp₁ n23 d2_t2z) sb2 t1z)).symm)
          (P.vcomp (P.hcomp m2_2_inv (P.id₂ (P.comp₁ sb2 t1z)))
            (P.eqToHom₂ (P.assoc₁ d2_t2z' n22 (P.comp₁ sb2 t1z)).symm))))
  have hBInv : P.vcomp B BInv = P.id₂ (P.comp₁ d2_t2z' (P.comp₁ n22 (P.comp₁ sb2 t1z))) := by
    dsimp only [B, BInv]
    simp only [P.vcomp_assoc]
    rw [← P.vcomp_assoc (P.eqToHom₂ _) (P.eqToHom₂ _), s2_eqToHom₂_symm_right P, P.id_vcomp,
        ← P.vcomp_assoc (P.hcomp (P.hcomp (P.id₂ n23) iB2) _) (P.hcomp (P.hcomp (P.id₂ n23) iB2_inv) _),
        P.interchange, P.interchange, P.id_vcomp, hiB2_inv, P.id_vcomp, P.hcomp_id, P.hcomp_id, P.id_vcomp,
        ← P.vcomp_assoc (P.eqToHom₂ _) (P.eqToHom₂ _), s2_eqToHom₂_symm_right P, P.id_vcomp,
        ← P.vcomp_assoc (P.hcomp m2_2 _) (P.hcomp m2_2_inv _), P.interchange, hm2_2_inv, P.id_vcomp,
        P.hcomp_id, P.id_vcomp, s2_eqToHom₂_symm_right P]
  have hWhisk : P.hcomp (P.id₂ d2_t2z') L1 = P.hcomp (P.id₂ d2_t2z') R1 := by
    have h := congrArg (fun t => P.vcomp t BInv) hB
    simp only [P.vcomp_assoc, hBInv, P.vcomp_id] at h
    exact h
  -- Step 6: Cancel left whiskering by `d2_t2z'` using `qL` and `uHom`/`uInv`
  have hQ := congrArg (fun t => P.hcomp (P.id₂ qL) t) hWhisk
  have hConjU : ∀ {x : P.Obj} {f g : P.Hom x y2} (α : P.Hom2 f g),
      P.vcomp (P.eqToHom₂ (P.id_comp₁ g))
        (P.vcomp (P.hcomp uInv (P.id₂ g))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ qL d2_t2z' g).symm)
            (P.vcomp (P.hcomp (P.id₂ qL) (P.hcomp (P.id₂ d2_t2z') α))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ qL d2_t2z' f))
                (P.vcomp (P.hcomp uHom (P.id₂ f)) (P.eqToHom₂ (P.id_comp₁ f).symm)))))) = α := by
    intro x f g α
    rw [s2_hcomp_assoc_R P (P.id₂ qL) (P.id₂ d2_t2z') α, P.hcomp_id qL d2_t2z']
    simp only [P.vcomp_assoc]
    rw [← P.vcomp_assoc (P.eqToHom₂ _) (P.eqToHom₂ _), s2_eqToHom₂_symm_left P, P.id_vcomp,
        ← P.vcomp_assoc (P.eqToHom₂ _) (P.eqToHom₂ _), s2_eqToHom₂_symm_left P, P.id_vcomp,
        ← P.vcomp_assoc (P.hcomp uInv (P.id₂ g)) (P.hcomp (P.id₂ (P.comp₁ qL d2_t2z')) α),
        P.interchange, P.vcomp_id, P.id_vcomp,
        ← P.vcomp_assoc (P.hcomp uInv α) (P.hcomp uHom (P.id₂ f)),
        P.interchange, hu_inv_hom, P.vcomp_id]
    have hId : P.vcomp (P.eqToHom₂ (P.id_comp₁ g))
        (P.vcomp (P.hcomp (P.id₂ (P.id₁ y2)) α) (P.eqToHom₂ (P.id_comp₁ f).symm)) = α := by
      have h1 := P.id_hcomp α
      have h2 := congrArg (fun t => P.vcomp t (P.eqToHom₂ (P.id_comp₁ f).symm)) h1
      simp only [P.vcomp_assoc, s2_eqToHom₂_symm_right P, P.vcomp_id] at h2
      exact h2
    exact hId
  exact (hConjU L1).symm.trans ((congrArg (fun t =>
    P.vcomp (P.eqToHom₂ (P.id_comp₁ _))
      (P.vcomp (P.hcomp uInv (P.id₂ _))
        (P.vcomp (P.eqToHom₂ (P.assoc₁ qL d2_t2z' _).symm)
          (P.vcomp t
            (P.vcomp (P.eqToHom₂ (P.assoc₁ qL d2_t2z' _))
              (P.vcomp (P.hcomp uHom (P.id₂ _)) (P.eqToHom₂ (P.id_comp₁ _).symm))))))) hQ).trans (hConjU R1))

/-- General adjoint-inverse closure for `CubeCoh`: if `θ` satisfies `CubeCoh`, `θ • η` satisfies
`CubeCoh`, `S.m₂ θ` is invertible, and `η.app z''` is a left quasi-inverse of `θ.app z''`,
then `η` satisfies `CubeCoh`. -/
theorem CubeCoh_of_adj_inv {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    (φ₁ : CubePhi S F₁) (φ₂ : CubePhi S F₂)
    (θ : Diag2Cell F₁ F₂) (η : Diag2Cell F₂ F₁)
    (hθ : CubeCoh S φ₁ φ₂ θ)
    (hComp : CubeCoh S φ₂ φ₂ (θ.vcomp η))
    (m2Inv : (PsNat2Cat (Δ.K a z) (Δ.K b z'')).Hom2
        (((θ.app z'').whiskerR (S.D₂ a)).vcomp (S.nat₂ F₁))
        ((S.nat₂ F₂).vcomp ((θ.app z).whiskerL (S.D₂ b))))
    (hm2Inv : (PsNat2Cat (Δ.K a z) (Δ.K b z'')).vcomp (S.m₂ θ) m2Inv =
        (PsNat2Cat (Δ.K a z) (Δ.K b z'')).id₂ (((θ.app z'').whiskerR (S.D₂ a)).vcomp (S.nat₂ F₁)))
    (uHom : Strict2Mod (Strict2PsNat.id (F₁.app z'')) ((η.app z'').vcomp (θ.app z'')))
    (uInv : Strict2Mod ((η.app z'').vcomp (θ.app z'')) (Strict2PsNat.id (F₁.app z'')))
    (hu_inv_hom : uInv.vcomp uHom = Strict2Mod.id (Strict2PsNat.id (F₁.app z'')))
    (hm1 : S.m₁ (θ.vcomp η) =
      let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
      P.vcomp (P.eqToHom₂ ((Strict2PsNat.vcomp_assoc ((θ.app z'').whiskerR (S.D₁ a)) ((η.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₂)).symm.trans
          (congrArg (fun t => t.vcomp (S.nat₁ F₂)) (Strict2PsNat.whiskerR_vcomp (θ.app z'') (η.app z'') (S.D₁ a)).symm)))
        (P.vcomp (P.hcomp (Strict2Mod.id ((θ.app z'').whiskerR (S.D₁ a))) (S.m₁ η))
          (P.vcomp (P.eqToHom₂ (Strict2PsNat.vcomp_assoc ((θ.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₁) ((η.app z).whiskerL (S.D₁ b))))
            (P.vcomp (P.hcomp (S.m₁ θ) (Strict2Mod.id ((η.app z).whiskerL (S.D₁ b))))
              (P.eqToHom₂ ((congrArg (Strict2PsNat.vcomp (S.nat₁ F₂)) (Strict2PsNat.whiskerL_vcomp (S.D₁ b) (θ.app z) (η.app z))).trans
                (Strict2PsNat.vcomp_assoc (S.nat₁ F₂) ((θ.app z).whiskerL (S.D₁ b)) ((η.app z).whiskerL (S.D₁ b))).symm))))))
    (hm2 : S.m₂ (θ.vcomp η) =
      let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
      P.vcomp (P.eqToHom₂ ((Strict2PsNat.vcomp_assoc ((θ.app z'').whiskerR (S.D₂ a)) ((η.app z'').whiskerR (S.D₂ a)) (S.nat₂ F₂)).symm.trans
          (congrArg (fun t => t.vcomp (S.nat₂ F₂)) (Strict2PsNat.whiskerR_vcomp (θ.app z'') (η.app z'') (S.D₂ a)).symm)))
        (P.vcomp (P.hcomp (Strict2Mod.id ((θ.app z'').whiskerR (S.D₂ a))) (S.m₂ η))
          (P.vcomp (P.eqToHom₂ (Strict2PsNat.vcomp_assoc ((θ.app z'').whiskerR (S.D₂ a)) (S.nat₂ F₁) ((η.app z).whiskerL (S.D₂ b))))
            (P.vcomp (P.hcomp (S.m₂ θ) (Strict2Mod.id ((η.app z).whiskerL (S.D₂ b))))
              (P.eqToHom₂ ((congrArg (Strict2PsNat.vcomp (S.nat₂ F₂)) (Strict2PsNat.whiskerL_vcomp (S.D₂ b) (θ.app z) (η.app z))).trans
                (Strict2PsNat.vcomp_assoc (S.nat₂ F₂) ((θ.app z).whiskerL (S.D₂ b)) ((η.app z).whiskerL (S.D₂ b))).symm)))))) :
    CubeCoh S φ₂ φ₁ η := by
  let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
  have hunwrap : ∀ {u1 u3 w1 w3 v1 v3 y1 y3 : P.Obj}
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
                        (P.vcomp iB (P.eqToHom₂ (congrArg (P.comp₁ sb3) htz))))))))))) →
      P.vcomp (P.hcomp (P.id₂ sa3) m1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 n13 tz0))
          (P.vcomp (P.hcomp φ3 (P.id₂ tz0)) (P.eqToHom₂ (P.assoc₁ n23 sb3 tz0).symm))) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ sa3 tz0' n11))
        (P.vcomp (P.hcomp iA (P.id₂ n11))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz0' sa1 n11).symm)
            (P.vcomp (P.hcomp (P.id₂ d2tz0') φ1)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ d2tz0' n21 sb1))
                (P.vcomp (P.hcomp m2 (P.id₂ sb1))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ n23 d2tz0 sb1).symm) (P.hcomp (P.id₂ n23) iB))))))) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htz htz' hd2tz hd2tz' _ _ _ _ _ _ h
    subst htz; subst htz'; subst hd2tz; subst hd2tz'
    simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp, P.vcomp_id] at h
    exact h
  have hComp' :
      let m1 := P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₁ a)) ((η.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₂)).symm)
                  (P.vcomp (P.hcomp (P.id₂ ((θ.app z'').whiskerR (S.D₁ a))) (S.m₁ η))
                    (P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₁) ((η.app z).whiskerL (S.D₁ b))))
                      (P.vcomp (P.hcomp (S.m₁ θ) (P.id₂ ((η.app z).whiskerL (S.D₁ b))))
                        (P.eqToHom₂ (P.assoc₁ (S.nat₁ F₂) ((θ.app z).whiskerL (S.D₁ b)) ((η.app z).whiskerL (S.D₁ b))).symm))))
      let m2 := P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₂ a)) ((η.app z'').whiskerR (S.D₂ a)) (S.nat₂ F₂)).symm)
                  (P.vcomp (P.hcomp (P.id₂ ((θ.app z'').whiskerR (S.D₂ a))) (S.m₂ η))
                    (P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₂ a)) (S.nat₂ F₁) ((η.app z).whiskerL (S.D₂ b))))
                      (P.vcomp (P.hcomp (S.m₂ θ) (P.id₂ ((η.app z).whiskerL (S.D₂ b))))
                        (P.eqToHom₂ (P.assoc₁ (S.nat₂ F₂) ((θ.app z).whiskerL (S.D₂ b)) ((η.app z).whiskerL (S.D₂ b))).symm))))
      let iA := P.vcomp (P.eqToHom₂ (P.assoc₁ ((S.σ a).whiskerL (F₂.app z'')) ((θ.app z'').whiskerR (S.D₁ a)) ((η.app z'').whiskerR (S.D₁ a))))
                  (P.vcomp (P.hcomp (Strict2Mod.inter (θ.app z'') (S.σ a)) (P.id₂ ((η.app z'').whiskerR (S.D₁ a))))
                    (P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₂ a)) ((S.σ a).whiskerL (F₁.app z'')) ((η.app z'').whiskerR (S.D₁ a))).symm)
                      (P.vcomp (P.hcomp (P.id₂ ((θ.app z'').whiskerR (S.D₂ a))) (Strict2Mod.inter (η.app z'') (S.σ a)))
                        (P.eqToHom₂ (P.assoc₁ ((θ.app z'').whiskerR (S.D₂ a)) ((η.app z'').whiskerR (S.D₂ a)) ((S.σ a).whiskerL (F₂.app z'')))))))
      let iB := P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z).whiskerL (S.D₂ b)) ((η.app z).whiskerL (S.D₂ b)) ((S.σ b).whiskerR (F₂.app z))).symm)
                  (P.vcomp (P.hcomp (P.id₂ ((θ.app z).whiskerL (S.D₂ b))) (Strict2Mod.inter (S.σ b) (η.app z)))
                    (P.vcomp (P.eqToHom₂ (P.assoc₁ ((θ.app z).whiskerL (S.D₂ b)) ((S.σ b).whiskerR (F₁.app z)) ((η.app z).whiskerL (S.D₁ b))))
                      (P.vcomp (P.hcomp (Strict2Mod.inter (S.σ b) (θ.app z)) (P.id₂ ((η.app z).whiskerL (S.D₁ b))))
                        (P.eqToHom₂ (P.assoc₁ ((S.σ b).whiskerR (F₂.app z)) ((θ.app z).whiskerL (S.D₁ b)) ((η.app z).whiskerL (S.D₁ b))).symm))))
      P.vcomp (P.hcomp (P.id₂ ((S.σ a).whiskerL (F₂.app z''))) m1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ ((S.σ a).whiskerL (F₂.app z'')) (S.nat₁ F₂) (((θ.app z).whiskerL (S.D₁ b)).vcomp ((η.app z).whiskerL (S.D₁ b)))))
          (P.vcomp (P.hcomp φ₂ (P.id₂ (((θ.app z).whiskerL (S.D₁ b)).vcomp ((η.app z).whiskerL (S.D₁ b)))))
            (P.eqToHom₂ (P.assoc₁ (S.nat₂ F₂) ((S.σ b).whiskerR (F₂.app z)) (((θ.app z).whiskerL (S.D₁ b)).vcomp ((η.app z).whiskerL (S.D₁ b)))).symm))) =
      P.vcomp (P.eqToHom₂ (P.assoc₁ ((S.σ a).whiskerL (F₂.app z'')) (((θ.app z'').whiskerR (S.D₁ a)).vcomp ((η.app z'').whiskerR (S.D₁ a))) (S.nat₁ F₂)))
        (P.vcomp (P.hcomp iA (P.id₂ (S.nat₁ F₂)))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ (((θ.app z'').whiskerR (S.D₂ a)).vcomp ((η.app z'').whiskerR (S.D₂ a))) ((S.σ a).whiskerL (F₂.app z'')) (S.nat₁ F₂)).symm)
            (P.vcomp (P.hcomp (P.id₂ (((θ.app z'').whiskerR (S.D₂ a)).vcomp ((η.app z'').whiskerR (S.D₂ a)))) φ₂)
              (P.vcomp (P.eqToHom₂ (P.assoc₁ (((θ.app z'').whiskerR (S.D₂ a)).vcomp ((η.app z'').whiskerR (S.D₂ a))) (S.nat₂ F₂) ((S.σ b).whiskerR (F₂.app z))))
                (P.vcomp (P.hcomp m2 (P.id₂ ((S.σ b).whiskerR (F₂.app z))))
                  (P.vcomp (P.eqToHom₂ (P.assoc₁ (S.nat₂ F₂) (((θ.app z).whiskerL (S.D₂ b)).vcomp ((η.app z).whiskerL (S.D₂ b))) ((S.σ b).whiskerR (F₂.app z))).symm)
                    (P.hcomp (P.id₂ (S.nat₂ F₂)) iB))))))) := by
    refine hunwrap (Strict2PsNat.whiskerL_vcomp (S.D₁ b) (θ.app z) (η.app z))
      (Strict2PsNat.whiskerR_vcomp (θ.app z'') (η.app z'') (S.D₁ a))
      (Strict2PsNat.whiskerL_vcomp (S.D₂ b) (θ.app z) (η.app z))
      (Strict2PsNat.whiskerR_vcomp (θ.app z'') (η.app z'') (S.D₂ a))
      φ₂ φ₂ _ _ _ _ ?_
    have hInterL := s2Mod_inter_vcomp_left (θ.app z'') (η.app z'') (S.σ a)
    have hInterR := s2Mod_inter_vcomp_right (S.σ b) (θ.app z) (η.app z)
    dsimp only [CubeCoh] at hComp
    rw [hm1, hm2] at hComp
    dsimp only [Diag2Cell.vcomp] at hComp
    rw [hInterL, hInterR] at hComp
    simp only [P.vcomp_assoc, s2_eqToHom₂_vcomp_assoc P, s2_eqToHom₂_vcomp_left P] at hComp ⊢
    exact hComp
  have hIdR : (Strict2PsNat.id (F₁.app z'')).whiskerR (S.D₂ a) = P.id₁ ((F₁.app z'').comp (S.D₂ a)) :=
    Strict2PsNat.whiskerR_id (F₁.app z'') (S.D₂ a)
  have hCompR : ((η.app z'').vcomp (θ.app z'')).whiskerR (S.D₂ a) =
      P.comp₁ ((η.app z'').whiskerR (S.D₂ a)) ((θ.app z'').whiskerR (S.D₂ a)) :=
    Strict2PsNat.whiskerR_vcomp (η.app z'') (θ.app z'') (S.D₂ a)
  let uHomR : P.Hom2 (P.id₁ ((F₁.app z'').comp (S.D₂ a)))
      (P.comp₁ ((η.app z'').whiskerR (S.D₂ a)) ((θ.app z'').whiskerR (S.D₂ a))) :=
    P.vcomp (P.eqToHom₂ hCompR) (P.vcomp (uHom.whiskerR (S.D₂ a)) (P.eqToHom₂ hIdR.symm))
  let uInvR : P.Hom2 (P.comp₁ ((η.app z'').whiskerR (S.D₂ a)) ((θ.app z'').whiskerR (S.D₂ a)))
      (P.id₁ ((F₁.app z'').comp (S.D₂ a))) :=
    P.vcomp (P.eqToHom₂ hIdR) (P.vcomp (uInv.whiskerR (S.D₂ a)) (P.eqToHom₂ hCompR.symm))
  have huR : P.vcomp uInvR uHomR = P.id₂ (P.id₁ ((F₁.app z'').comp (S.D₂ a))) := by
    dsimp only [uHomR, uInvR]
    simp only [P.vcomp_assoc]
    rw [← P.vcomp_assoc (P.eqToHom₂ hCompR.symm) (P.eqToHom₂ hCompR), s2_eqToHom₂_symm_left P, P.id_vcomp]
    have hV : P.vcomp (uInv.whiskerR (S.D₂ a)) (uHom.whiskerR (S.D₂ a)) =
        P.id₂ ((Strict2PsNat.id (F₁.app z'')).whiskerR (S.D₂ a)) :=
      Strict2Mod.ext fun x => congrArg (fun m => m.app ((S.D₂ a).mapObj x)) hu_inv_hom
    rw [← P.vcomp_assoc (uInv.whiskerR (S.D₂ a)) (uHom.whiskerR (S.D₂ a)), hV, P.id_vcomp,
        s2_eqToHom₂_symm_right P]
  exact cube_cancel_left_core P φ₂ φ₁ φ₂
    (S.m₁ θ) (S.m₁ η) (S.m₂ θ) (S.m₂ η)
    (Strict2Mod.inter (θ.app z'') (S.σ a)) (Strict2Mod.inter (η.app z'') (S.σ a))
    (Strict2Mod.inter (S.σ b) (θ.app z)) (Strict2Mod.inter (S.σ b) (η.app z))
    m2Inv hm2Inv
    (Strict2Mod.interInv (θ.app z'') (S.σ a)) (Diag2Cell.strict2Mod_inter_inv_hom (θ.app z'') (S.σ a))
    (Strict2Mod.interInv (S.σ b) (θ.app z)) (Diag2Cell.strict2Mod_inter_hom_inv (S.σ b) (θ.app z))
    ((η.app z'').whiskerR (S.D₂ a)) uHomR uInvR huR
    hθ hComp'

/-- Adjoint-inverse closure for `gpsNat2CellPred`. -/
theorem gpsNat2CellPred_of_adj_inv (T : GPSTricategory) {a b : T.Obj} {p q : Path₁ T a b}
    (θ : Diag2Cell (eval1G T p) (eval1G T q))
    (η : Diag2Cell (eval1G T q) (eval1G T p))
    (hθ : (gpsNat2CellPred T).P θ)
    (counitInv : Diag3Cell (Diag2Cell.id (eval1G T q)) (θ.vcomp η))
    (counit : Diag3Cell (θ.vcomp η) (Diag2Cell.id (eval1G T q)))
    (hcounit : ∀ z : T.Obj, (counitInv.app z).vcomp (counit.app z) = Strict2Mod.id ((θ.vcomp η).app z))
    (unitHom : ∀ z : T.Obj, Strict2Mod (Strict2PsNat.id ((eval1G T p).app z)) ((η.app z).vcomp (θ.app z)))
    (unitInv : ∀ z : T.Obj, Strict2Mod ((η.app z).vcomp (θ.app z)) (Strict2PsNat.id ((eval1G T p).app z)))
    (hunit : ∀ z : T.Obj, (unitInv z).vcomp (unitHom z) = Strict2Mod.id (Strict2PsNat.id ((eval1G T p).app z)))
    (hnatInv : ∀ {z' z : T.Obj} (k : T.Hom₁ z' z),
      let P := PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z')
      Σ' (mInv : P.Hom2 (((θ.app z').whiskerR ((gpsDiagData T).D a k)).vcomp ((eval1G T p).nat k))
          (((eval1G T q).nat k).vcomp ((θ.app z).whiskerL ((gpsDiagData T).D b k)))),
        P.vcomp (θ.nat k) mInv = P.id₂ (((θ.app z').whiskerR ((gpsDiagData T).D a k)).vcomp ((eval1G T p).nat k))) :
    (gpsNat2CellPred T).P η := by
  have hComp : (gpsNat2CellPred T).P (θ.vcomp η) :=
    gpsNat2CellPred_of_iso T counitInv (fun z => counit.app z) hcounit ((gpsNat2CellPred T).P_id q)
  intro z' z k k' Φ
  obtain ⟨mInv, hmInv⟩ := hnatInv k'
  exact CubeCoh_of_adj_inv (gpsNat2CellSpec T z' z Φ)
    (gpsNat2CellPhiPath T z' z Φ p) (gpsNat2CellPhiPath T z' z Φ q)
    θ η (hθ z' z Φ) (hComp z' z Φ)
    mInv hmInv (unitHom z') (unitInv z') (hunit z') rfl rfl

private theorem s2_eqToHom₂_eq_id_close (B : Strict2Cat) {a b : B.Obj} {f : B.Hom a b}
    (h : f = f) : B.eqToHom₂ h = B.id₂ f := rfl

private theorem s2psnat_vcomp_app_close {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (β : Strict2PsNat G H) (α : Strict2PsNat F G) (x : A.Obj) :
    (β.vcomp α).app x = B.comp₁ (β.app x) (α.app x) := rfl
private theorem s2psnat_id_app_close {A B : Strict2Cat} (F : Strict2Functor A B) (x : A.Obj) :
    (Strict2PsNat.id F).app x = B.id₁ (F.mapObj x) := rfl
private theorem s2psnat_whiskerL_app_close {A B C : Strict2Cat} (H : Strict2Functor B C)
    {F G : Strict2Functor A B} (α : Strict2PsNat F G) (x : A.Obj) :
    (α.whiskerL H).app x = H.mapHom (α.app x) := rfl
private theorem s2psnat_whiskerR_app_close {A B C : Strict2Cat} {F G : Strict2Functor B C}
    (α : Strict2PsNat F G) (H : Strict2Functor A B) (x : A.Obj) :
    (α.whiskerR H).app x = α.app (H.mapObj x) := rfl
private theorem s2fun_comp_obj_close {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B) (x : A.Obj) :
    (G.comp F).mapObj x = G.mapObj (F.mapObj x) := rfl
private theorem s2fun_comp_hom_close {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B) {x y : A.Obj} (f : A.Hom x y) :
    (G.comp F).mapHom f = G.mapHom (F.mapHom f) := rfl
private theorem s2fun_comp_hom2_close {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B) {x y : A.Obj} {f g : A.Hom x y} (α : A.Hom2 f g) :
    (G.comp F).mapHom2 α = G.mapHom2 (F.mapHom2 α) := rfl

local macro "s2_psnat_app_close" : tactic => `(tactic| (
  dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.inter, Strict2Mod.interInv]
  repeat rw [PsNat2Cat_eqToHom₂_app]
  simp only [s2psnat_vcomp_app_close, s2psnat_id_app_close,
    s2psnat_whiskerL_app_close, s2psnat_whiskerR_app_close,
    s2fun_comp_obj_close, s2fun_comp_hom_close, s2fun_comp_hom2_close]
))

local macro "s2_eq_norm_close" B:term : tactic => `(tactic| (
  simp only [s2_hcomp_id_vcomp $B, s2_hcomp_id_eqToHom₂ $B,
    s2_hcomp_vcomp_id $B, s2_hcomp_eqToHom₂_id $B,
    ($B).vcomp_assoc, s2_eqToHom₂_vcomp_assoc $B, s2_eqToHom₂_vcomp_left $B,
    s2_eqToHom₂_eq_id_close $B, ($B).id_vcomp, ($B).vcomp_id]
))

private theorem s2_vcomp_2x2_grid_close (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 : B.Obj}
    {t1z : B.Hom x0 x1} {t2z : B.Hom x1 x2}
    {f1 : B.Hom x0 x3} {f2 : B.Hom x1 x4} {f3 : B.Hom x2 x5}
    {t1' : B.Hom x3 x4} {t2' : B.Hom x4 x5}
    {f1' : B.Hom x3 x6} {f2' : B.Hom x4 x7} {f3' : B.Hom x5 x8}
    {t1'' : B.Hom x6 x7} {t2'' : B.Hom x7 x8}
    (m2' : B.Hom2 (B.comp₁ f3' t2') (B.comp₁ t2'' f2'))
    (m1' : B.Hom2 (B.comp₁ f2' t1') (B.comp₁ t1'' f1'))
    (m2 : B.Hom2 (B.comp₁ f3 t2z) (B.comp₁ t2' f2))
    (m1 : B.Hom2 (B.comp₁ f2 t1z) (B.comp₁ t1' f1))
    (hL1 : B.comp₁ (B.comp₁ f3' f3) (B.comp₁ t2z t1z) = B.comp₁ f3' (B.comp₁ f3 (B.comp₁ t2z t1z)))
    (hL2 : B.comp₁ f3 (B.comp₁ t2z t1z) = B.comp₁ (B.comp₁ f3 t2z) t1z)
    (hL3 : B.comp₁ (B.comp₁ t2' f2) t1z = B.comp₁ t2' (B.comp₁ f2 t1z))
    (hL4 : B.comp₁ t2' (B.comp₁ t1' f1) = B.comp₁ (B.comp₁ t2' t1') f1)
    (hL5 : B.comp₁ f3' (B.comp₁ (B.comp₁ t2' t1') f1) = B.comp₁ (B.comp₁ f3' (B.comp₁ t2' t1')) f1)
    (hL6 : B.comp₁ f3' (B.comp₁ t2' t1') = B.comp₁ (B.comp₁ f3' t2') t1')
    (hL7 : B.comp₁ (B.comp₁ t2'' f2') t1' = B.comp₁ t2'' (B.comp₁ f2' t1'))
    (hL8 : B.comp₁ t2'' (B.comp₁ t1'' f1') = B.comp₁ (B.comp₁ t2'' t1'') f1')
    (hL9 : B.comp₁ (B.comp₁ (B.comp₁ t2'' t1'') f1') f1 = B.comp₁ (B.comp₁ t2'' t1'') (B.comp₁ f1' f1))
    (hR1 : B.comp₁ (B.comp₁ f3' f3) (B.comp₁ t2z t1z) = B.comp₁ (B.comp₁ (B.comp₁ f3' f3) t2z) t1z)
    (hR2 : B.comp₁ (B.comp₁ f3' f3) t2z = B.comp₁ f3' (B.comp₁ f3 t2z))
    (hR3 : B.comp₁ f3' (B.comp₁ t2' f2) = B.comp₁ (B.comp₁ f3' t2') f2)
    (hR4 : B.comp₁ (B.comp₁ t2'' f2') f2 = B.comp₁ t2'' (B.comp₁ f2' f2))
    (hR5 : B.comp₁ (B.comp₁ t2'' (B.comp₁ f2' f2)) t1z = B.comp₁ t2'' (B.comp₁ (B.comp₁ f2' f2) t1z))
    (hR6 : B.comp₁ (B.comp₁ f2' f2) t1z = B.comp₁ f2' (B.comp₁ f2 t1z))
    (hR7 : B.comp₁ f2' (B.comp₁ t1' f1) = B.comp₁ (B.comp₁ f2' t1') f1)
    (hR8 : B.comp₁ (B.comp₁ t1'' f1') f1 = B.comp₁ t1'' (B.comp₁ f1' f1))
    (hR9 : B.comp₁ t2'' (B.comp₁ t1'' (B.comp₁ f1' f1)) = B.comp₁ (B.comp₁ t2'' t1'') (B.comp₁ f1' f1)) :
    B.vcomp (B.eqToHom₂ hL9)
      (B.vcomp
        (B.hcomp
          (B.vcomp (B.eqToHom₂ hL8)
            (B.vcomp (B.hcomp (B.id₂ t2'') m1')
              (B.vcomp (B.eqToHom₂ hL7)
                (B.vcomp (B.hcomp m2' (B.id₂ t1')) (B.eqToHom₂ hL6)))))
          (B.id₂ f1))
        (B.vcomp (B.eqToHom₂ hL5)
          (B.vcomp
            (B.hcomp (B.id₂ f3')
              (B.vcomp (B.eqToHom₂ hL4)
                (B.vcomp (B.hcomp (B.id₂ t2') m1)
                  (B.vcomp (B.eqToHom₂ hL3)
                    (B.vcomp (B.hcomp m2 (B.id₂ t1z)) (B.eqToHom₂ hL2))))))
            (B.eqToHom₂ hL1)))) =
    B.vcomp (B.eqToHom₂ hR9)
      (B.vcomp
        (B.hcomp (B.id₂ t2'')
          (B.vcomp (B.eqToHom₂ hR8)
            (B.vcomp (B.hcomp m1' (B.id₂ f1))
              (B.vcomp (B.eqToHom₂ hR7)
                (B.vcomp (B.hcomp (B.id₂ f2') m1) (B.eqToHom₂ hR6))))))
        (B.vcomp (B.eqToHom₂ hR5)
          (B.vcomp
            (B.hcomp
              (B.vcomp (B.eqToHom₂ hR4)
                (B.vcomp (B.hcomp m2' (B.id₂ f2))
                  (B.vcomp (B.eqToHom₂ hR3)
                    (B.vcomp (B.hcomp (B.id₂ f3') m2) (B.eqToHom₂ hR2)))))
              (B.id₂ t1z))
            (B.eqToHom₂ hR1)))) := by
  s2_eq_norm_close B
  rw [s2_hcomp_assoc_L B (B.id₂ t2'') m1' (B.id₂ f1),
      s2_hcomp_assoc_L B m2' (B.id₂ t1') (B.id₂ f1),
      s2_hcomp_assoc_R B (B.id₂ f3') (B.id₂ t2') m1,
      s2_hcomp_assoc_R B (B.id₂ t2'') (B.id₂ f2') m1,
      s2_hcomp_assoc_L B m2' (B.id₂ f2) (B.id₂ t1z),
      s2_hcomp_assoc_L B (B.id₂ f3') m2 (B.id₂ t1z)]
  s2_eq_norm_close B
  rw [← B.vcomp_assoc (B.hcomp m2' (B.hcomp (B.id₂ t1') (B.id₂ f1))), B.interchange,
      B.hcomp_id, B.hcomp_id, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ t2'') (B.id₂ f2')) m1), B.interchange,
      B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id]

private theorem s2_vcomp_2x2_grid_wrap_close (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 : B.Obj}
    {t1z : B.Hom x0 x1} {t2z : B.Hom x1 x2}
    {f1 : B.Hom x0 x3} {f2 : B.Hom x1 x4} {f3 : B.Hom x2 x5}
    {t1' : B.Hom x3 x4} {t2' : B.Hom x4 x5}
    {f1' : B.Hom x3 x6} {f2' : B.Hom x4 x7} {f3' : B.Hom x5 x8}
    {t1'' : B.Hom x6 x7} {t2'' : B.Hom x7 x8}
    {s1a s1b : B.Hom x0 x4} {s2a s2b : B.Hom x1 x5}
    (m2' : B.Hom2 (B.comp₁ f3' t2') (B.comp₁ t2'' f2'))
    (m1' : B.Hom2 (B.comp₁ f2' t1') (B.comp₁ t1'' f1'))
    (m2 : B.Hom2 s2a s2b) (m1 : B.Hom2 s1a s1b)
    (ps2a : B.comp₁ f3 t2z = s2a) (ps2b : s2b = B.comp₁ t2' f2)
    (ps1a : B.comp₁ f2 t1z = s1a) (ps1b : s1b = B.comp₁ t1' f1)
    {u1 u2 : B.Hom x0 x8}
    {a1 a2 a3 a4 : B.Hom x0 x5} {b1 b2 : B.Hom x3 x8}
    {c1 c2 : B.Hom x0 x7} {d1 d2 : B.Hom x1 x8}
    (pL9 : B.comp₁ b2 f1 = u2) (pL8 : B.comp₁ t2'' (B.comp₁ t1'' f1') = b2)
    (pL7 : B.comp₁ (B.comp₁ t2'' f2') t1' = B.comp₁ t2'' (B.comp₁ f2' t1'))
    (pL6 : b1 = B.comp₁ (B.comp₁ f3' t2') t1')
    (pL5 : B.comp₁ f3' a4 = B.comp₁ b1 f1) (pL4 : a3 = a4)
    (pL3a : B.comp₁ t2' s1b = a3) (pL3b : B.comp₁ s2b t1z = B.comp₁ t2' s1a)
    (pL2 : a2 = B.comp₁ s2a t1z) (pL1a : a1 = a2) (pL1 : u1 = B.comp₁ f3' a1)
    (pR9 : B.comp₁ t2'' c2 = u2) (pR8 : B.comp₁ (B.comp₁ t1'' f1') f1 = c2)
    {r1a r1b : B.Hom x0 x4} {r2a r2b : B.Hom x1 x5}
    (pR7 : B.comp₁ f2' r1b = B.comp₁ (B.comp₁ f2' t1') f1) (pR7a : s1b = r1b) (pR7b : r1a = s1a) (pR6 : c1 = B.comp₁ f2' r1a)
    (pR5 : B.comp₁ d2 t1z = B.comp₁ t2'' c1) (pR4 : B.comp₁ (B.comp₁ t2'' f2') f2 = d2)
    (pR3 : B.comp₁ f3' r2b = B.comp₁ (B.comp₁ f3' t2') f2) (pR3a : s2b = r2b) (pR3b : r2a = s2a) (pR2 : d1 = B.comp₁ f3' r2a)
    (pR1 : u1 = B.comp₁ d1 t1z)
    (hu1 : u1 = B.comp₁ (B.comp₁ f3' f3) (B.comp₁ t2z t1z))
    (hu2 : B.comp₁ (B.comp₁ t2'' t1'') (B.comp₁ f1' f1) = u2) :
    B.vcomp (B.eqToHom₂ pL9)
      (B.vcomp
        (B.hcomp
          (B.vcomp (B.eqToHom₂ pL8)
            (B.vcomp (B.hcomp (B.id₂ t2'') m1')
              (B.vcomp (B.eqToHom₂ pL7)
                (B.vcomp (B.hcomp m2' (B.id₂ t1')) (B.eqToHom₂ pL6)))))
          (B.id₂ f1))
        (B.vcomp (B.eqToHom₂ pL5)
          (B.vcomp
            (B.hcomp (B.id₂ f3')
              (B.vcomp (B.eqToHom₂ pL4)
                (B.vcomp
                  (B.vcomp (B.eqToHom₂ pL3a)
                    (B.vcomp (B.hcomp (B.id₂ t2') m1)
                      (B.vcomp (B.eqToHom₂ pL3b)
                        (B.vcomp (B.hcomp m2 (B.id₂ t1z)) (B.eqToHom₂ pL2)))))
                  (B.eqToHom₂ pL1a))))
            (B.eqToHom₂ pL1)))) =
    B.vcomp (B.eqToHom₂ pR9)
      (B.vcomp
        (B.hcomp (B.id₂ t2'')
          (B.vcomp (B.eqToHom₂ pR8)
            (B.vcomp (B.hcomp m1' (B.id₂ f1))
              (B.vcomp (B.eqToHom₂ pR7)
                (B.vcomp (B.hcomp (B.id₂ f2') (B.vcomp (B.eqToHom₂ pR7a) (B.vcomp m1 (B.eqToHom₂ pR7b)))) (B.eqToHom₂ pR6))))))
        (B.vcomp (B.eqToHom₂ pR5)
          (B.vcomp
            (B.hcomp
              (B.vcomp (B.eqToHom₂ pR4)
                (B.vcomp (B.hcomp m2' (B.id₂ f2))
                  (B.vcomp (B.eqToHom₂ pR3)
                    (B.vcomp (B.hcomp (B.id₂ f3') (B.vcomp (B.eqToHom₂ pR3a) (B.vcomp m2 (B.eqToHom₂ pR3b)))) (B.eqToHom₂ pR2)))))
              (B.id₂ t1z))
            (B.eqToHom₂ pR1)))) := by
  cases ps2a; cases ps2b; cases ps1a; cases ps1b
  cases pR7a; cases pR7b; cases pR3a; cases pR3b
  cases pL4; cases pL1a; cases pL8; cases pL6; cases pL3a; cases pL2
  cases pR8; cases pR6; cases pR4; cases pR2; cases hu1; cases hu2
  have h := s2_vcomp_2x2_grid_close B m2' m1' m2 m1
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _) (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
  s2_eq_norm_close B
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B] at h
  exact h

/-- Vertical-composition decomposition of `m1` for `cubeCompSpec`. -/
theorem cubeCompSpec_m1_vcomp {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} {F₁ F₂ F₃ : Diag1Cell Δ a b}
    (θ₂ : Diag2Cell F₂ F₃) (θ₁ : Diag2Cell F₁ F₂) :
    let S := cubeCompSpec e' e e₁₂ σ
    let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
    S.m₁ (θ₂.vcomp θ₁) =
      P.vcomp (P.eqToHom₂ ((Strict2PsNat.vcomp_assoc ((θ₂.app z'').whiskerR (S.D₁ a)) ((θ₁.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₁)).symm.trans
          (congrArg (fun t => t.vcomp (S.nat₁ F₁)) (Strict2PsNat.whiskerR_vcomp (θ₂.app z'') (θ₁.app z'') (S.D₁ a)).symm)))
        (P.vcomp (P.hcomp (Strict2Mod.id ((θ₂.app z'').whiskerR (S.D₁ a))) (S.m₁ θ₁))
          (P.vcomp (P.eqToHom₂ (Strict2PsNat.vcomp_assoc ((θ₂.app z'').whiskerR (S.D₁ a)) (S.nat₁ F₂) ((θ₁.app z).whiskerL (S.D₁ b))))
            (P.vcomp (P.hcomp (S.m₁ θ₂) (Strict2Mod.id ((θ₁.app z).whiskerL (S.D₁ b))))
              (P.eqToHom₂ ((congrArg (Strict2PsNat.vcomp (S.nat₁ F₃)) (Strict2PsNat.whiskerL_vcomp (S.D₁ b) (θ₂.app z) (θ₁.app z))).trans
                (Strict2PsNat.vcomp_assoc (S.nat₁ F₃) ((θ₂.app z).whiskerL (S.D₁ b)) ((θ₁.app z).whiskerL (S.D₁ b))).symm))))) := by
  refine Strict2Mod.ext fun x => ?_
  let B := Δ.K b z''
  have hD2 : ∀ {u0 u1 u3 u4 : (Δ.K b z').Obj}
      {a : (Δ.K b z').Hom u3 u4} {b1 b2 : (Δ.K b z').Hom u0 u3}
      {c1 c2 : (Δ.K b z').Hom u1 u4} {d : (Δ.K b z').Hom u0 u1}
      {s1 s2 : (Δ.K b z').Hom u0 u4}
      (m1 : (Δ.K b z').Hom2 b1 b2) (m2 : (Δ.K b z').Hom2 c1 c2)
      (p1 : (Δ.K b z').comp₁ a b2 = s2) (p2 : (Δ.K b z').comp₁ c2 d = (Δ.K b z').comp₁ a b1)
      (p3 : s1 = (Δ.K b z').comp₁ c1 d),
      (Δ.D b e').mapHom2 ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ p1)
        ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((Δ.K b z').id₂ a) m1)
          ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ p2)
            ((Δ.K b z').vcomp ((Δ.K b z').hcomp m2 ((Δ.K b z').id₂ d))
              ((Δ.K b z').eqToHom₂ p3))))) =
      B.vcomp (B.eqToHom₂ (((Δ.D b e').map_comp₁ a b2).symm.trans (congrArg (Δ.D b e').mapHom p1)))
        (B.vcomp (B.hcomp (B.id₂ ((Δ.D b e').mapHom a)) ((Δ.D b e').mapHom2 m1))
          (B.vcomp (B.eqToHom₂ (((Δ.D b e').map_comp₁ c2 d).symm.trans ((congrArg (Δ.D b e').mapHom p2).trans ((Δ.D b e').map_comp₁ a b1))))
            (B.vcomp (B.hcomp ((Δ.D b e').mapHom2 m2) (B.id₂ ((Δ.D b e').mapHom d)))
              (B.eqToHom₂ ((congrArg (Δ.D b e').mapHom p3).trans ((Δ.D b e').map_comp₁ c1 d)))))) := by
    intro u0 u1 u3 u4 a b1 b2 c1 c2 d s1 s2 m1 m2 p1 p2 p3
    dsimp only [B]
    simp only [(Δ.D b e').map_vcomp, (Δ.D b e').map_hcomp, (Δ.D b e').map_id₂, (Δ.D b e').map_eqToHom₂,
      (Δ.K b z'').vcomp_assoc, s2_eqToHom₂_vcomp_assoc (Δ.K b z''), s2_eqToHom₂_vcomp_left (Δ.K b z'')]
  dsimp only [cubeCompSpec, Diag2Cell.vcomp]
  s2_psnat_app_close
  repeat erw [PsNat2Cat_eqToHom₂_app]
  erw [hD2]
  repeat erw [s2_eqToHom₂_eq_id_close B]
  repeat erw [B.id_vcomp]
  repeat erw [B.vcomp_id]
  exact s2_vcomp_2x2_grid_wrap_close B
    ((θ₂.nat e').app ((Δ.D a e).mapObj x))
    ((θ₁.nat e').app ((Δ.D a e).mapObj x))
    ((Δ.D b e').mapHom2 ((θ₂.nat e).app x))
    ((Δ.D b e').mapHom2 ((θ₁.nat e).app x))
    ((Δ.D b e').map_comp₁ _ _).symm ((Δ.D b e').map_comp₁ _ _)
    ((Δ.D b e').map_comp₁ _ _).symm ((Δ.D b e').map_comp₁ _ _)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (congrArg (B.comp₁ _) (((Δ.D b e').comp (Δ.D b e)).map_comp₁ _ _)) rfl

/-- Adjoint-inverse closure for `gpsNatCompPred`. -/
theorem gpsNatCompPred_of_adj_inv (T : GPSTricategory) {a b : T.Obj} {p q : Path₁ T a b}
    (θ : Diag2Cell (eval1G T p) (eval1G T q))
    (η : Diag2Cell (eval1G T q) (eval1G T p))
    (hθ : (gpsNatCompPred T).P θ)
    (counitInv : Diag3Cell (Diag2Cell.id (eval1G T q)) (θ.vcomp η))
    (counit : Diag3Cell (θ.vcomp η) (Diag2Cell.id (eval1G T q)))
    (hcounit : ∀ z : T.Obj, (counitInv.app z).vcomp (counit.app z) = Strict2Mod.id ((θ.vcomp η).app z))
    (unitHom : ∀ z : T.Obj, Strict2Mod (Strict2PsNat.id ((eval1G T p).app z)) ((η.app z).vcomp (θ.app z)))
    (unitInv : ∀ z : T.Obj, Strict2Mod ((η.app z).vcomp (θ.app z)) (Strict2PsNat.id ((eval1G T p).app z)))
    (hunit : ∀ z : T.Obj, (unitInv z).vcomp (unitHom z) = Strict2Mod.id (Strict2PsNat.id ((eval1G T p).app z)))
    (hnatInv : ∀ {z' z : T.Obj} (k : T.Hom₁ z' z),
      let P := PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z')
      Σ' (mInv : P.Hom2 (((θ.app z').whiskerR ((gpsDiagData T).D a k)).vcomp ((eval1G T p).nat k))
          (((eval1G T q).nat k).vcomp ((θ.app z).whiskerL ((gpsDiagData T).D b k)))),
        P.vcomp (θ.nat k) mInv = P.id₂ (((θ.app z').whiskerR ((gpsDiagData T).D a k)).vcomp ((eval1G T p).nat k))) :
    (gpsNatCompPred T).P η := by
  have hComp : (gpsNatCompPred T).P (θ.vcomp η) :=
    gpsNatCompPred_of_iso T counitInv (fun z => counit.app z) hcounit ((gpsNatCompPred T).P_id q)
  intro z'' z' z k' k
  obtain ⟨mInv, hmInv⟩ := hnatInv (T.comp₁ k k')
  exact CubeCoh_of_adj_inv (gpsNatCompSpec T z'' z' z k' k)
    (gpsNatCompPhiPath T z'' z' z k' k p) (gpsNatCompPhiPath T z'' z' z k' k q)
    θ η (hθ z'' z' z k' k) (hComp z'' z' z k' k)
    mInv hmInv (unitHom z'') (unitInv z'') (hunit z'')
    (cubeCompSpec_m1_vcomp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
      (fun c => gpsCompRCompStrict T z'' z' z c k' k) θ η) rfl

end CubeCohIso

/-! ## Section B.0: Generic Strictification Toolkit (`mkBicatPath`, `strictifyMapIdTo`/`From`) -/

section LocalBiequivToolkit

/-- Build a `Strict2Mod` out of `strictifyBicat A` by checking naturality only on
single-edge paths `BicatPath1.cons α .nil`. -/
def Strict2Mod.mkBicatPath {A : Bicategory} {B : Strict2Cat}
    {F G : Strict2Functor (strictifyBicat A) B}
    {θ η : Strict2PsNat F G}
    (app : ∀ a : A.Obj, B.Hom2 (θ.app a) (η.app a))
    (nat_single : ∀ {a b : A.Obj} (α : A.Hom a b),
      B.vcomp (η.natHom (.cons α .nil)) (B.hcomp (app b) (B.id₂ (F.mapHom (.cons α .nil)))) =
        B.vcomp (B.hcomp (B.id₂ (G.mapHom (.cons α .nil))) (app a)) (θ.natHom (.cons α .nil))) :
    Strict2Mod θ η where
  app := app
  naturality := by
    have hNil : ∀ (a : A.Obj),
        B.vcomp (η.natHom (.nil : BicatPath1 A a a)) (B.hcomp (app a) (B.id₂ (F.mapHom .nil))) =
          B.vcomp (B.hcomp (B.id₂ (G.mapHom .nil)) (app a)) (θ.natHom .nil) := by
      intro a
      have hθ := θ.nat_id a
      have hη := η.nat_id a
      have hθ' : θ.natHom .nil =
          B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ.app a)) (G.map_id₁ a)).trans (B.id_comp₁ (θ.app a))).symm)
            (B.eqToHom₂ ((congrArg (B.comp₁ (θ.app a)) (F.map_id₁ a)).trans (B.comp₁_id (θ.app a)))) := by
        have h1 := congrArg (fun t => B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ.app a)) (G.map_id₁ a)).trans (B.id_comp₁ (θ.app a))).symm)
          (B.vcomp t (B.eqToHom₂ ((congrArg (B.comp₁ (θ.app a)) (F.map_id₁ a)).trans (B.comp₁_id (θ.app a)))))) hθ
        simp only [B.vcomp_assoc] at h1
        rw [← B.vcomp_assoc (B.eqToHom₂ _), s2_eqToHom₂_symm_left B, B.id_vcomp,
            s2_eqToHom₂_symm_left B, B.vcomp_id, B.id_vcomp] at h1
        exact h1
      have hη' : η.natHom .nil =
          B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (η.app a)) (G.map_id₁ a)).trans (B.id_comp₁ (η.app a))).symm)
            (B.eqToHom₂ ((congrArg (B.comp₁ (η.app a)) (F.map_id₁ a)).trans (B.comp₁_id (η.app a)))) := by
        have h1 := congrArg (fun t => B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (η.app a)) (G.map_id₁ a)).trans (B.id_comp₁ (η.app a))).symm)
          (B.vcomp t (B.eqToHom₂ ((congrArg (B.comp₁ (η.app a)) (F.map_id₁ a)).trans (B.comp₁_id (η.app a)))))) hη
        simp only [B.vcomp_assoc] at h1
        rw [← B.vcomp_assoc (B.eqToHom₂ _), s2_eqToHom₂_symm_left B, B.id_vcomp,
            s2_eqToHom₂_symm_left B, B.vcomp_id, B.id_vcomp] at h1
        exact h1
      rw [hθ', hη']
      have hAux : ∀ {gn : B.Hom (G.mapObj a) (G.mapObj a)} {fn : B.Hom (F.mapObj a) (F.mapObj a)}
          (hG : gn = B.id₁ (G.mapObj a)) (hF : fn = B.id₁ (F.mapObj a)),
          B.vcomp
            (B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (η.app a)) hG).trans (B.id_comp₁ (η.app a))).symm)
              (B.eqToHom₂ ((congrArg (B.comp₁ (η.app a)) hF).trans (B.comp₁_id (η.app a)))))
            (B.hcomp (app a) (B.id₂ fn)) =
          B.vcomp (B.hcomp (B.id₂ gn) (app a))
            (B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ.app a)) hG).trans (B.id_comp₁ (θ.app a))).symm)
              (B.eqToHom₂ ((congrArg (B.comp₁ (θ.app a)) hF).trans (B.comp₁_id (θ.app a))))) := by
        intro gn fn hG hF
        cases hG; cases hF
        have hNatL : ∀ {u v : B.Obj} {f₁ f₂ : B.Hom u v} (m : B.Hom2 f₁ f₂),
            B.vcomp (B.eqToHom₂ (B.id_comp₁ f₂).symm) (B.vcomp m (B.eqToHom₂ (B.id_comp₁ f₁))) =
              B.hcomp (B.id₂ (B.id₁ v)) m := by
          intro u v f₁ f₂ m
          have h := B.id_hcomp m
          have h' := congrArg (fun t => B.vcomp (B.eqToHom₂ (B.id_comp₁ f₂).symm) t) h
          rw [← B.vcomp_assoc, s2_eqToHom₂_symm_left B, B.id_vcomp] at h'
          exact h'.symm
        have hNatR : ∀ {u v : B.Obj} {f₁ f₂ : B.Hom u v} (m : B.Hom2 f₁ f₂),
            B.vcomp (B.eqToHom₂ (B.comp₁_id f₂).symm) (B.vcomp m (B.eqToHom₂ (B.comp₁_id f₁))) =
              B.hcomp m (B.id₂ (B.id₁ u)) := by
          intro u v f₁ f₂ m
          have h := B.hcomp_id_right m
          have h' := congrArg (fun t => B.vcomp (B.eqToHom₂ (B.comp₁_id f₂).symm) t) h
          rw [← B.vcomp_assoc, s2_eqToHom₂_symm_left B, B.id_vcomp] at h'
          exact h'.symm
        rw [← hNatL (app a), ← hNatR (app a)]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.eqToHom₂ (B.comp₁_id (η.app a))), s2_eqToHom₂_symm_right B, B.id_vcomp]
        rw [← B.vcomp_assoc (B.eqToHom₂ (B.id_comp₁ (θ.app a))), s2_eqToHom₂_symm_right B, B.id_vcomp]
      exact hAux (G.map_id₁ a) (F.map_id₁ a)
    have hComp : ∀ {a b c : A.Obj} (g : BicatPath1 A b c) (f : BicatPath1 A a b),
        (B.vcomp (η.natHom g) (B.hcomp (app c) (B.id₂ (F.mapHom g))) =
          B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (app b)) (θ.natHom g)) →
        (B.vcomp (η.natHom f) (B.hcomp (app b) (B.id₂ (F.mapHom f))) =
          B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (app a)) (θ.natHom f)) →
        B.vcomp (η.natHom (g.append f)) (B.hcomp (app c) (B.id₂ (F.mapHom (g.append f)))) =
          B.vcomp (B.hcomp (B.id₂ (G.mapHom (g.append f))) (app a)) (θ.natHom (g.append f)) := by
      intro a b c g f hg hf
      have hθc := θ.nat_comp g f
      have hηc := η.nat_comp g f
      have hθ' : θ.natHom (g.append f) =
          B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ.app a)) (G.map_comp₁ g f)).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (θ.app a))).symm)
            (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (θ.natHom f))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (θ.app b) (F.mapHom f)))
                (B.vcomp (B.hcomp (θ.natHom g) (B.id₂ (F.mapHom f)))
                  (B.eqToHom₂ ((B.assoc₁ (θ.app c) (F.mapHom g) (F.mapHom f)).trans (congrArg (B.comp₁ (θ.app c)) (F.map_comp₁ g f).symm)).symm)))) := by
        have h1 := congrArg (fun t => B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ.app a)) (G.map_comp₁ g f)).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (θ.app a))).symm)
          (B.vcomp t (B.eqToHom₂ ((B.assoc₁ (θ.app c) (F.mapHom g) (F.mapHom f)).trans (congrArg (B.comp₁ (θ.app c)) (F.map_comp₁ g f).symm)).symm))) hθc
        simp only [B.vcomp_assoc] at h1
        rw [← B.vcomp_assoc (B.eqToHom₂ _), s2_eqToHom₂_symm_left B, B.id_vcomp,
            s2_eqToHom₂_symm_right B, B.vcomp_id] at h1
        exact h1
      have hη' : η.natHom (g.append f) =
          B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (η.app a)) (G.map_comp₁ g f)).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (η.app a))).symm)
            (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (η.natHom f))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (η.app b) (F.mapHom f)))
                (B.vcomp (B.hcomp (η.natHom g) (B.id₂ (F.mapHom f)))
                  (B.eqToHom₂ ((B.assoc₁ (η.app c) (F.mapHom g) (F.mapHom f)).trans (congrArg (B.comp₁ (η.app c)) (F.map_comp₁ g f).symm)).symm)))) := by
        have h1 := congrArg (fun t => B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (η.app a)) (G.map_comp₁ g f)).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (η.app a))).symm)
          (B.vcomp t (B.eqToHom₂ ((B.assoc₁ (η.app c) (F.mapHom g) (F.mapHom f)).trans (congrArg (B.comp₁ (η.app c)) (F.map_comp₁ g f).symm)).symm))) hηc
        simp only [B.vcomp_assoc] at h1
        rw [← B.vcomp_assoc (B.eqToHom₂ _), s2_eqToHom₂_symm_left B, B.id_vcomp,
            s2_eqToHom₂_symm_right B, B.vcomp_id] at h1
        exact h1
      have hAux : ∀ {ggf : B.Hom (G.mapObj a) (G.mapObj c)} {fgf : B.Hom (F.mapObj a) (F.mapObj c)}
          (hG : ggf = B.comp₁ (G.mapHom g) (G.mapHom f))
          (hF : fgf = B.comp₁ (F.mapHom g) (F.mapHom f)),
          B.vcomp
            (B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (η.app a)) hG).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (η.app a))).symm)
              (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (η.natHom f))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (η.app b) (F.mapHom f)))
                  (B.vcomp (B.hcomp (η.natHom g) (B.id₂ (F.mapHom f)))
                    (B.eqToHom₂ ((B.assoc₁ (η.app c) (F.mapHom g) (F.mapHom f)).trans (congrArg (B.comp₁ (η.app c)) hF.symm)).symm)))))
            (B.hcomp (app c) (B.id₂ fgf)) =
          B.vcomp (B.hcomp (B.id₂ ggf) (app a))
            (B.vcomp (B.eqToHom₂ ((congrArg (fun x => B.comp₁ x (θ.app a)) hG).trans (B.assoc₁ (G.mapHom g) (G.mapHom f) (θ.app a))).symm)
              (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (θ.natHom f))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (θ.app b) (F.mapHom f)))
                  (B.vcomp (B.hcomp (θ.natHom g) (B.id₂ (F.mapHom f)))
                    (B.eqToHom₂ ((B.assoc₁ (θ.app c) (F.mapHom g) (F.mapHom f)).trans (congrArg (B.comp₁ (θ.app c)) hF.symm)).symm))))) := by
        intro ggf fgf hG hF
        cases hG; cases hF
        simp only [B.vcomp_assoc]
        rw [← B.hcomp_id (F.mapHom g) (F.mapHom f), s2_hcomp_assoc_R B (app c) (B.id₂ (F.mapHom g)) (B.id₂ (F.mapHom f))]
        rw [← B.hcomp_id (G.mapHom g) (G.mapHom f), s2_hcomp_assoc_L B (B.id₂ (G.mapHom g)) (B.id₂ (G.mapHom f)) (app a)]
        simp only [B.vcomp_assoc]
        repeat rw [s2_eqToHom₂_vcomp_assoc B]
        have hrefl : ∀ {u v : B.Obj} {k : B.Hom u v} (h : k = k), B.eqToHom₂ h = B.id₂ k := fun _ => rfl
        rw [hrefl, B.id_vcomp]
        rw [← B.vcomp_assoc (B.hcomp (η.natHom g) (B.id₂ (F.mapHom f))), B.interchange, B.id_vcomp, hg,
            s2_hcomp_vcomp_id B]
        simp only [B.vcomp_assoc]
        have hMid : B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (η.app b) (F.mapHom f)))
            (B.hcomp (B.hcomp (B.id₂ (G.mapHom g)) (app b)) (B.id₂ (F.mapHom f))) =
            B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (B.hcomp (app b) (B.id₂ (F.mapHom f))))
              (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (θ.app b) (F.mapHom f))) := by
          rw [s2_hcomp_assoc_L B (B.id₂ (G.mapHom g)) (app b) (B.id₂ (F.mapHom f))]
          rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (η.app b) (F.mapHom f))),
              s2_eqToHom₂_symm_right B, B.id_vcomp]
        rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (η.app b) (F.mapHom f))), hMid]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom g)) (η.natHom f)), B.interchange, B.id_vcomp, hf,
            s2_hcomp_id_vcomp B]
        simp only [B.vcomp_assoc]
        rw [hrefl, B.id_vcomp]
      rw [hθ', hη']
      exact hAux (G.map_comp₁ g f) (F.map_comp₁ g f)
    intro a b p
    induction p with
    | nil => exact hNil a
    | cons α q ih =>
      exact hComp (.cons α .nil) q (nat_single α) ih

theorem BicatPath1.map_id {B : Bicategory} {x y : B.Obj} :
    ∀ (p : BicatPath1 B x y), p.map (Pseudofunctor.id B) = p
  | .nil => rfl
  | .cons f p => congrArg (BicatPath1.cons f) (BicatPath1.map_id p)

private theorem bicat_hcomp_id_eqToHom2B {B : Bicategory} {x y z : B.Obj}
    (f : B.Hom y z) {q p : BicatPath1 B x y} (h : q = p) :
    B.hcomp (B.id₂ f) (eqToHom2B B (congrArg BicatPath1.eval₁ h)) =
      eqToHom2B B (congrArg BicatPath1.eval₁ (congrArg (BicatPath1.cons f) h)) := by
  cases h; exact B.hcomp_id f q.eval₁

theorem evalMapHom_id {B : Bicategory} {x y : B.Obj} :
    ∀ (p : BicatPath1 B x y),
      evalMapHom (Pseudofunctor.id B) p =
        eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.map_id p))
  | .nil => rfl
  | .cons f p => by
    dsimp only [evalMapHom, Pseudofunctor.id, BicatPath1.map_id]
    rw [B.id_vcomp, evalMapHom_id p]
    exact bicat_hcomp_id_eqToHom2B f (BicatPath1.map_id p)

theorem evalMapInv_id {B : Bicategory} {x y : B.Obj} :
    ∀ (p : BicatPath1 B x y),
      evalMapInv (Pseudofunctor.id B) p =
        eqToHom2B B (congrArg BicatPath1.eval₁ (BicatPath1.map_id p)).symm
  | .nil => rfl
  | .cons f p => by
    dsimp only [evalMapInv, Pseudofunctor.id, BicatPath1.map_id]
    rw [B.vcomp_id, evalMapInv_id p]
    exact bicat_hcomp_id_eqToHom2B f (BicatPath1.map_id p).symm

private theorem strictifyMap_id_mapHom2 {B : Bicategory} {x y : B.Obj}
    {p q : BicatPath1 B x y} (Φ : (strictifyBicat B).Hom2 p q) :
    (strictifyMap (Pseudofunctor.id B)).mapHom2 Φ =
      (strictifyBicat B).vcomp ((strictifyBicat B).eqToHom₂ (BicatPath1.map_id q).symm)
        ((strictifyBicat B).vcomp Φ ((strictifyBicat B).eqToHom₂ (BicatPath1.map_id p))) := by
  dsimp only [strictifyMap, Pseudofunctor.id]
  rw [evalMapHom_id p, evalMapInv_id q, strictifyBicat_eqToHom₂' B, strictifyBicat_eqToHom₂' B]

/-- Canonical strict 2-pseudonatural isomorphism `strictifyMap (Pseudofunctor.id B) ⇒ Strict2Functor.id (strictifyBicat B)`. -/
def strictifyMapIdTo (B : Bicategory) :
    Strict2PsNat (strictifyMap (Pseudofunctor.id B)) (Strict2Functor.id (strictifyBicat B)) where
  app x := BicatPath1.nil
  natHom {x y} p :=
    (strictifyBicat B).eqToHom₂ ((BicatPath1.map_id p).trans (BicatPath1.append_nil p).symm)
  natInv {x y} p :=
    (strictifyBicat B).eqToHom₂ ((BicatPath1.map_id p).trans (BicatPath1.append_nil p).symm).symm
  nat_inv_hom p := s2_eqToHom₂_symm_left (strictifyBicat B) _
  nat_hom_inv p := s2_eqToHom₂_symm_right (strictifyBicat B) _
  nat_naturality {x y} {p q} Φ := by
    let S := strictifyBicat B
    rw [strictifyMap_id_mapHom2 Φ]
    have hL : ∀ {u v : S.Obj} {f₁ f₂ : S.Hom u v} (m : S.Hom2 f₁ f₂),
        S.hcomp (S.id₂ (S.id₁ v)) m =
          S.vcomp (S.eqToHom₂ (S.id_comp₁ f₂).symm) (S.vcomp m (S.eqToHom₂ (S.id_comp₁ f₁))) := by
      intro u v f₁ f₂ m
      have h := S.id_hcomp m
      have h' := congrArg (fun t => S.vcomp (S.eqToHom₂ (S.id_comp₁ f₂).symm) t) h
      rw [← S.vcomp_assoc, s2_eqToHom₂_symm_left S, S.id_vcomp] at h'
      exact h'
    have hR : ∀ {u v : S.Obj} {f₁ f₂ : S.Hom u v} (m : S.Hom2 f₁ f₂),
        S.hcomp m (S.id₂ (S.id₁ u)) =
          S.vcomp (S.eqToHom₂ (S.comp₁_id f₂).symm) (S.vcomp m (S.eqToHom₂ (S.comp₁_id f₁))) := by
      intro u v f₁ f₂ m
      have h := S.hcomp_id_right m
      have h' := congrArg (fun t => S.vcomp (S.eqToHom₂ (S.comp₁_id f₂).symm) t) h
      rw [← S.vcomp_assoc, s2_eqToHom₂_symm_left S, S.id_vcomp] at h'
      exact h'
    change S.vcomp (S.eqToHom₂ _) (S.hcomp (S.id₂ (S.id₁ y)) (S.vcomp (S.eqToHom₂ _) (S.vcomp Φ (S.eqToHom₂ _)))) =
      S.vcomp (S.hcomp Φ (S.id₂ (S.id₁ x))) (S.eqToHom₂ _)
    erw [hL, hR]
    repeat erw [S.vcomp_assoc]
    repeat erw [s2_eqToHom₂_vcomp_assoc S]
    repeat erw [s2_eqToHom₂_vcomp_left S]
  nat_id x := by
    repeat erw [s2_eqToHom₂_vcomp_assoc (strictifyBicat B)]
    repeat erw [s2_eqToHom₂_vcomp_left (strictifyBicat B)]
    rfl
  nat_comp {x y z} g f := by
    let S := strictifyBicat B
    change S.vcomp (S.eqToHom₂ _) (S.vcomp (S.eqToHom₂ _) (S.eqToHom₂ _)) =
      S.vcomp (S.hcomp (S.id₂ g) (S.eqToHom₂ _))
        (S.vcomp (S.eqToHom₂ _) (S.hcomp (S.eqToHom₂ _) (S.id₂ (f.map (Pseudofunctor.id B)))))
    erw [s2_hcomp_id_eqToHom₂ S, s2_hcomp_eqToHom₂_id S]
    repeat erw [s2_eqToHom₂_vcomp_assoc S]
    repeat erw [s2_eqToHom₂_vcomp_left S]

/-- Canonical strict 2-pseudonatural isomorphism `Strict2Functor.id (strictifyBicat B) ⇒ strictifyMap (Pseudofunctor.id B)`. -/
def strictifyMapIdFrom (B : Bicategory) :
    Strict2PsNat (Strict2Functor.id (strictifyBicat B)) (strictifyMap (Pseudofunctor.id B)) where
  app x := BicatPath1.nil
  natHom {x y} p :=
    (strictifyBicat B).eqToHom₂ ((BicatPath1.map_id p).symm.trans (BicatPath1.append_nil (p.map (Pseudofunctor.id B))).symm)
  natInv {x y} p :=
    (strictifyBicat B).eqToHom₂ ((BicatPath1.map_id p).symm.trans (BicatPath1.append_nil (p.map (Pseudofunctor.id B))).symm).symm
  nat_inv_hom p := s2_eqToHom₂_symm_left (strictifyBicat B) _
  nat_hom_inv p := s2_eqToHom₂_symm_right (strictifyBicat B) _
  nat_naturality {x y} {p q} Φ := by
    let S := strictifyBicat B
    rw [strictifyMap_id_mapHom2 Φ]
    have hL : ∀ {u v : S.Obj} {f₁ f₂ : S.Hom u v} (m : S.Hom2 f₁ f₂),
        S.hcomp (S.id₂ (S.id₁ v)) m =
          S.vcomp (S.eqToHom₂ (S.id_comp₁ f₂).symm) (S.vcomp m (S.eqToHom₂ (S.id_comp₁ f₁))) := by
      intro u v f₁ f₂ m
      have h := S.id_hcomp m
      have h' := congrArg (fun t => S.vcomp (S.eqToHom₂ (S.id_comp₁ f₂).symm) t) h
      rw [← S.vcomp_assoc, s2_eqToHom₂_symm_left S, S.id_vcomp] at h'
      exact h'
    have hR : ∀ {u v : S.Obj} {f₁ f₂ : S.Hom u v} (m : S.Hom2 f₁ f₂),
        S.hcomp m (S.id₂ (S.id₁ u)) =
          S.vcomp (S.eqToHom₂ (S.comp₁_id f₂).symm) (S.vcomp m (S.eqToHom₂ (S.comp₁_id f₁))) := by
      intro u v f₁ f₂ m
      have h := S.hcomp_id_right m
      have h' := congrArg (fun t => S.vcomp (S.eqToHom₂ (S.comp₁_id f₂).symm) t) h
      rw [← S.vcomp_assoc, s2_eqToHom₂_symm_left S, S.id_vcomp] at h'
      exact h'
    change S.vcomp (S.eqToHom₂ _) (S.hcomp (S.id₂ (S.id₁ y)) Φ) =
      S.vcomp (S.hcomp (S.vcomp (S.eqToHom₂ _) (S.vcomp Φ (S.eqToHom₂ _))) (S.id₂ (S.id₁ x))) (S.eqToHom₂ _)
    erw [hL, hR]
    repeat erw [S.vcomp_assoc]
    repeat erw [s2_eqToHom₂_vcomp_assoc S]
    repeat erw [s2_eqToHom₂_vcomp_left S]
  nat_id x := by
    repeat erw [s2_eqToHom₂_vcomp_assoc (strictifyBicat B)]
    repeat erw [s2_eqToHom₂_vcomp_left (strictifyBicat B)]
    rfl
  nat_comp {x y z} g f := by
    let S := strictifyBicat B
    change S.vcomp (S.eqToHom₂ _) (S.vcomp (S.eqToHom₂ _) (S.eqToHom₂ _)) =
      S.vcomp (S.hcomp (S.id₂ (g.map (Pseudofunctor.id B))) (S.eqToHom₂ _))
        (S.vcomp (S.eqToHom₂ _) (S.hcomp (S.eqToHom₂ _) (S.id₂ f)))
    erw [s2_hcomp_id_eqToHom₂ S, s2_hcomp_eqToHom₂_id S]
    repeat erw [s2_eqToHom₂_vcomp_assoc S]
    repeat erw [s2_eqToHom₂_vcomp_left S]

/-- Pointwise inverse of a `Strict2Mod` is automatically a `Strict2Mod`. -/
def Strict2Mod.invOfPointwise {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} (m : Strict2Mod θ η)
    (invApp : (a : A.Obj) → B.Hom2 (η.app a) (θ.app a))
    (inv_hom : ∀ a, B.vcomp (invApp a) (m.app a) = B.id₂ (θ.app a))
    (hom_inv : ∀ a, B.vcomp (m.app a) (invApp a) = B.id₂ (η.app a)) :
    Strict2Mod η θ where
  app := invApp
  naturality {a b} f := by
    have hm := m.naturality f
    have h1 := congrArg (fun t => B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (invApp a))
      (B.vcomp t (B.hcomp (invApp b) (B.id₂ (F.mapHom f))))) hm
    simp only [B.vcomp_assoc] at h1
    rw [B.interchange, hom_inv b, B.id_vcomp, B.hcomp_id, B.vcomp_id] at h1
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom f)) (invApp a)), B.interchange,
        B.id_vcomp, inv_hom a, B.hcomp_id, B.id_vcomp] at h1
    exact h1.symm

end LocalBiequivToolkit

/-! ## Section B.1: `stLeftUnit` (`[id₁ a] ≃ []` in `st T`) -/

section StLeftUnit

private abbrev gpsLeftUnitSrc (T : GPSTricategory) (z a : T.Obj) :
    Pseudofunctor (T.hom z a) (T.hom z a) :=
  (T.comp z a a).comp
    (((T.unit a).prod (Pseudofunctor.id (T.hom z a))).comp
      (Pseudofunctor.leftUnitInsert (T.hom z a)))

private def gpsLeftUnitIsoHom (T : GPSTricategory) {z a : T.Obj}
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    T.Hom₃ ((gpsCompL T z a a (T.id₁ a)).mapHom α) ((gpsLeftUnitSrc T z a).mapHom α) :=
  T.comp₃ ((T.unit a).mapIdHom ()) (T.id₃ α)

private def gpsLeftUnitIsoInv (T : GPSTricategory) {z a : T.Obj}
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    T.Hom₃ ((gpsLeftUnitSrc T z a).mapHom α) ((gpsCompL T z a a (T.id₁ a)).mapHom α) :=
  T.comp₃ ((T.unit a).mapIdInv ()) (T.id₃ α)

private theorem gpsLeftUnitIso_inv_hom (T : GPSTricategory) {z a : T.Obj}
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (T.hom z a).vcomp (gpsLeftUnitIsoInv T α) (gpsLeftUnitIsoHom T α) =
      (T.hom z a).id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α) := by
  dsimp only [gpsLeftUnitIsoInv, gpsLeftUnitIsoHom, GPSTricategoryData.comp₃]
  erw [← (T.comp z a a).map_vcomp]
  have hP : ((T.hom a a).prod (T.hom z a)).vcomp
      (a := (T.id₁ a, x)) (b := (T.id₁ a, y))
      (f := (T.id₂ (T.id₁ a), α)) (g := ((T.unit a).mapHom (), α)) (h := (T.id₂ (T.id₁ a), α))
      ((T.unit a).mapIdInv (), (T.hom z a).id₂ α) ((T.unit a).mapIdHom (), (T.hom z a).id₂ α) =
      ((T.hom a a).prod (T.hom z a)).id₂ (a := (T.id₁ a, x)) (b := (T.id₁ a, y)) (T.id₂ (T.id₁ a), α) :=
    Prod.ext ((T.unit a).mapId_inv_hom ()) ((T.hom z a).id_vcomp _)
  erw [hP, (T.comp z a a).map_id₂]; rfl

private theorem gpsLeftUnitIso_hom_inv (T : GPSTricategory) {z a : T.Obj}
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (T.hom z a).vcomp (gpsLeftUnitIsoHom T α) (gpsLeftUnitIsoInv T α) =
      (T.hom z a).id₂ ((gpsLeftUnitSrc T z a).mapHom α) := by
  dsimp only [gpsLeftUnitIsoInv, gpsLeftUnitIsoHom, GPSTricategoryData.comp₃]
  erw [← (T.comp z a a).map_vcomp]
  have hP : ((T.hom a a).prod (T.hom z a)).vcomp
      (a := (T.id₁ a, x)) (b := (T.id₁ a, y))
      (f := ((T.unit a).mapHom (), α)) (g := (T.id₂ (T.id₁ a), α)) (h := ((T.unit a).mapHom (), α))
      ((T.unit a).mapIdHom (), (T.hom z a).id₂ α) ((T.unit a).mapIdInv (), (T.hom z a).id₂ α) =
      ((T.hom a a).prod (T.hom z a)).id₂ (a := (T.id₁ a, x)) (b := (T.id₁ a, y)) ((T.unit a).mapHom (), α) :=
    Prod.ext ((T.unit a).mapId_hom_inv ()) ((T.hom z a).id_vcomp _)
  erw [hP, (T.comp z a a).map_id₂]

private theorem gpsLeftUnitIso_naturality (T : GPSTricategory) {z a : T.Obj}
    {x y : T.Hom₁ z a} {α₁ α₂ : T.Hom₂ x y} (Γ : T.Hom₃ α₁ α₂) :
    (T.hom z a).vcomp ((gpsLeftUnitSrc T z a).mapHom2 Γ) (gpsLeftUnitIsoHom T α₁) =
      (T.hom z a).vcomp (gpsLeftUnitIsoHom T α₂) ((gpsCompL T z a a (T.id₁ a)).mapHom2 Γ) := by
  dsimp only [gpsLeftUnitIsoHom, GPSTricategoryData.comp₃, gpsLeftUnitSrc, gpsCompL,
    Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.leftUnitInsert,
    Pseudofunctor.fixLeft]
  erw [← (T.comp z a a).map_vcomp, ← (T.comp z a a).map_vcomp]
  refine congrArg (T.comp z a a).mapHom2 (Prod.ext ?_ ?_)
  · dsimp only [Bicategory.prod]
    erw [(T.unit a).map_id₂ (), (T.hom a a).id_vcomp, (T.hom a a).vcomp_id]
  · dsimp only [Bicategory.prod]
    erw [(T.hom z a).vcomp_id, (T.hom z a).id_vcomp]

private theorem gpsLeftUnitIso_mapId (T : GPSTricategory) {z a : T.Obj} (x : T.Hom₁ z a) :
    (T.hom z a).vcomp (gpsLeftUnitIsoHom T ((T.hom z a).id₁ x))
        ((gpsCompL T z a a (T.id₁ a)).mapIdHom x) =
      (gpsLeftUnitSrc T z a).mapIdHom x := by
  dsimp only [gpsLeftUnitIsoHom, GPSTricategoryData.comp₃, gpsLeftUnitSrc, gpsCompL,
    Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.leftUnitInsert,
    Pseudofunctor.fixLeft]
  erw [← (T.hom z a).vcomp_assoc, ← (T.comp z a a).map_vcomp]
  refine congrArg (fun t => (T.hom z a).vcomp ((T.comp z a a).mapHom2 t) ((T.comp z a a).mapIdHom (T.id₁ a, x)))
    (Prod.ext ?_ ?_)
  · dsimp only [Bicategory.prod]
    erw [(T.unit a).map_id₂ (), (T.hom a a).id_vcomp, (T.hom a a).vcomp_id]
  · rfl

private theorem gpsUnit_mapComp_unit (T : GPSTricategory) (a : T.Obj) :
    let B₁ := T.hom a a
    let U := T.unit a
    B₁.vcomp (U.mapCompHom () ()) (B₁.hcomp (U.mapIdHom ()) (U.mapIdHom ())) =
      B₁.vcomp (U.mapIdHom ()) (B₁.leftUnitorHom (T.id₂ (T.id₁ a))) := by
  dsimp only
  let B₁ := T.hom a a
  let U := T.unit a
  have hLU := U.map_leftUnitor (a := ()) (b := ()) ()
  dsimp only [Bicategory.terminal] at hLU
  rw [U.map_id₂ (), B₁.id_vcomp] at hLU
  have h3 := congrArg (fun t => B₁.vcomp t (B₁.hcomp (B₁.id₂ (T.id₂ (T.id₁ a))) (U.mapIdHom ()))) hLU
  rw [B₁.vcomp_assoc, B₁.interchange, B₁.vcomp_id, B₁.id_vcomp] at h3
  exact h3.trans (B₁.leftUnitor_natural (U.mapIdHom ())).symm

private theorem gpsLeftUnitIso_mapComp (T : GPSTricategory) {z a : T.Obj}
    {x y w : T.Hom₁ z a} (β : T.Hom₂ y w) (α : T.Hom₂ x y) :
    (T.hom z a).vcomp (gpsLeftUnitIsoHom T (T.vcomp₂ β α))
        ((gpsCompL T z a a (T.id₁ a)).mapCompHom β α) =
      (T.hom z a).vcomp ((gpsLeftUnitSrc T z a).mapCompHom β α)
        ((T.hom z a).hcomp (gpsLeftUnitIsoHom T β) (gpsLeftUnitIsoHom T α)) := by
  let B := T.hom z a
  let B₁ := T.hom a a
  let U := T.unit a
  dsimp only [gpsLeftUnitIsoHom, GPSTricategoryData.comp₃, gpsLeftUnitSrc, gpsCompL,
    Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.leftUnitInsert,
    Pseudofunctor.fixLeft]
  have hNat := (T.comp z a a).mapComp_natural
    (a := (T.id₁ a, x)) (b := (T.id₁ a, y)) (c := (T.id₁ a, w))
    (g₁ := (T.id₂ (T.id₁ a), β)) (g₂ := (U.mapHom (), β))
    (f₁ := (T.id₂ (T.id₁ a), α)) (f₂ := (U.mapHom (), α))
    (U.mapIdHom (), B.id₂ β) (U.mapIdHom (), B.id₂ α)
  erw [B.vcomp_assoc, ← hNat, ← B.vcomp_assoc, ← (T.comp z a a).map_vcomp]
  erw [← B.vcomp_assoc, ← (T.comp z a a).map_vcomp]
  refine congrArg (fun t => B.vcomp ((T.comp z a a).mapHom2 (a := (T.id₁ a, x)) (b := (T.id₁ a, w)) t)
    ((T.comp z a a).mapCompHom (a := (T.id₁ a, x)) (b := (T.id₁ a, y)) (c := (T.id₁ a, w))
      (T.id₂ (T.id₁ a), β) (T.id₂ (T.id₁ a), α))) (Prod.ext ?_ ?_)
  · dsimp only [Bicategory.prod]
    erw [U.map_id₂ (), B₁.id_vcomp, gpsUnit_mapComp_unit T a]
  · dsimp only [Bicategory.prod]
    erw [B.id_vcomp, B.hcomp_id, B.id_vcomp]

/-- Generic `nat_comp` transport when precomposing a pseudonatural transformation with a
2-iso between pseudofunctors agreeing on objects. -/
theorem bicat_psNat_preIso_comp (B : Bicategory)
    {x0 x1 x2 y0 y1 y2 : B.Obj}
    {fβ gβ : B.Hom x1 x2} {fα gα : B.Hom x0 x1} {fβα gβα : B.Hom x0 x2}
    {hβ : B.Hom y1 y2} {hα : B.Hom y0 y1} {hβα : B.Hom y0 y2}
    {t0 : B.Hom x0 y0} {t1 : B.Hom x1 y1} {t2 : B.Hom x2 y2}
    (iβ : B.Hom2 fβ gβ) (iα : B.Hom2 fα gα) (iβα : B.Hom2 fβα gβα)
    (cF : B.Hom2 (B.comp₁ fβ fα) fβα) (cG : B.Hom2 (B.comp₁ gβ gα) gβα)
    (cH : B.Hom2 (B.comp₁ hβ hα) hβα)
    (nβ : B.Hom2 (B.comp₁ t2 gβ) (B.comp₁ hβ t1))
    (nα : B.Hom2 (B.comp₁ t1 gα) (B.comp₁ hα t0))
    (nβα : B.Hom2 (B.comp₁ t2 gβα) (B.comp₁ hβα t0))
    (hComp : B.vcomp iβα cF = B.vcomp cG (B.hcomp iβ iα))
    (hNat : B.vcomp nβα (B.hcomp (B.id₂ t2) cG) =
      B.vcomp (B.hcomp cH (B.id₂ t0))
        (B.vcomp (B.assocInv hβ hα t0)
          (B.vcomp (B.hcomp (B.id₂ hβ) nα)
            (B.vcomp (B.assocHom hβ t1 gα)
              (B.vcomp (B.hcomp nβ (B.id₂ gα))
                (B.assocInv t2 gβ gα)))))) :
    B.vcomp (B.vcomp nβα (B.hcomp (B.id₂ t2) iβα)) (B.hcomp (B.id₂ t2) cF) =
      B.vcomp (B.hcomp cH (B.id₂ t0))
        (B.vcomp (B.assocInv hβ hα t0)
          (B.vcomp (B.hcomp (B.id₂ hβ) (B.vcomp nα (B.hcomp (B.id₂ t1) iα)))
            (B.vcomp (B.assocHom hβ t1 fα)
              (B.vcomp (B.hcomp (B.vcomp nβ (B.hcomp (B.id₂ t2) iβ)) (B.id₂ fα))
                (B.assocInv t2 fβ fα))))) := by
  have hSp : B.hcomp (B.id₂ t2) (B.vcomp cG (B.hcomp iβ iα)) =
      B.vcomp (B.hcomp (B.id₂ t2) cG) (B.hcomp (B.id₂ t2) (B.hcomp iβ iα)) := by
    rw [B.interchange, B.id_vcomp]
  rw [B.vcomp_assoc, B.interchange, B.id_vcomp, hComp, hSp,
      ← B.vcomp_assoc, hNat]
  simp only [B.vcomp_assoc]
  refine congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_)
  rw [← B.assocInv_natural (B.id₂ t2) iβ iα]
  have h1 : B.vcomp (B.hcomp nβ (B.id₂ gα)) (B.hcomp (B.hcomp (B.id₂ t2) iβ) iα) =
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ hβ t1)) iα)
        (B.hcomp (B.vcomp nβ (B.hcomp (B.id₂ t2) iβ)) (B.id₂ fα)) := by
    rw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp nβ (B.id₂ gα)), h1]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocHom hβ t1 gα), ← B.hcomp_id hβ t1,
      ← B.assoc_natural (B.id₂ hβ) (B.id₂ t1) iα]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ hβ) nα), B.interchange, B.id_vcomp]

/-- Generic `nat_comp` transport when postcomposing a pseudonatural transformation with a
2-iso between pseudofunctors agreeing on objects. -/
theorem bicat_psNat_postIso_comp (B : Bicategory)
    {x0 x1 x2 y0 y1 y2 : B.Obj}
    {fβ : B.Hom x1 x2} {fα : B.Hom x0 x1} {fβα : B.Hom x0 x2}
    {gβ hβ : B.Hom y1 y2} {gα hα : B.Hom y0 y1} {gβα hβα : B.Hom y0 y2}
    {t0 : B.Hom x0 y0} {t1 : B.Hom x1 y1} {t2 : B.Hom x2 y2}
    (iβ : B.Hom2 gβ hβ) (iα : B.Hom2 gα hα) (iβα : B.Hom2 gβα hβα)
    (cF : B.Hom2 (B.comp₁ fβ fα) fβα) (cG : B.Hom2 (B.comp₁ gβ gα) gβα)
    (cH : B.Hom2 (B.comp₁ hβ hα) hβα)
    (nβ : B.Hom2 (B.comp₁ t2 fβ) (B.comp₁ gβ t1))
    (nα : B.Hom2 (B.comp₁ t1 fα) (B.comp₁ gα t0))
    (nβα : B.Hom2 (B.comp₁ t2 fβα) (B.comp₁ gβα t0))
    (hComp : B.vcomp iβα cG = B.vcomp cH (B.hcomp iβ iα))
    (hNat : B.vcomp nβα (B.hcomp (B.id₂ t2) cF) =
      B.vcomp (B.hcomp cG (B.id₂ t0))
        (B.vcomp (B.assocInv gβ gα t0)
          (B.vcomp (B.hcomp (B.id₂ gβ) nα)
            (B.vcomp (B.assocHom gβ t1 fα)
              (B.vcomp (B.hcomp nβ (B.id₂ fα))
                (B.assocInv t2 fβ fα)))))) :
    B.vcomp (B.vcomp (B.hcomp iβα (B.id₂ t0)) nβα) (B.hcomp (B.id₂ t2) cF) =
      B.vcomp (B.hcomp cH (B.id₂ t0))
        (B.vcomp (B.assocInv hβ hα t0)
          (B.vcomp (B.hcomp (B.id₂ hβ) (B.vcomp (B.hcomp iα (B.id₂ t0)) nα))
            (B.vcomp (B.assocHom hβ t1 fα)
              (B.vcomp (B.hcomp (B.vcomp (B.hcomp iβ (B.id₂ t1)) nβ) (B.id₂ fα))
                (B.assocInv t2 fβ fα))))) := by
  have hSp : B.hcomp (B.vcomp cH (B.hcomp iβ iα)) (B.id₂ t0) =
      B.vcomp (B.hcomp cH (B.id₂ t0)) (B.hcomp (B.hcomp iβ iα) (B.id₂ t0)) := by
    rw [B.interchange, B.id_vcomp]
  rw [B.vcomp_assoc, hNat]
  rw [← B.vcomp_assoc (B.hcomp iβα (B.id₂ t0)), B.interchange, hComp, B.id_vcomp, hSp]
  simp only [B.vcomp_assoc]
  refine congrArg (B.vcomp _) ?_
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp iβ iα) (B.id₂ t0)),
      B.assocInv_natural iβ iα (B.id₂ t0)]
  simp only [B.vcomp_assoc]
  refine congrArg (B.vcomp _) ?_
  have h1 : B.vcomp (B.hcomp iβ (B.hcomp iα (B.id₂ t0))) (B.hcomp (B.id₂ gβ) nα) =
      B.vcomp (B.hcomp (B.id₂ hβ) (B.vcomp (B.hcomp iα (B.id₂ t0)) nα))
        (B.hcomp iβ (B.id₂ (B.comp₁ t1 fα))) := by
    rw [B.interchange, B.interchange, B.vcomp_id, B.id_vcomp, B.vcomp_id]
  rw [← B.vcomp_assoc (B.hcomp iβ (B.hcomp iα (B.id₂ t0))), h1]
  simp only [B.vcomp_assoc]
  refine congrArg (B.vcomp _) ?_
  rw [← B.vcomp_assoc (B.hcomp iβ (B.id₂ (B.comp₁ t1 fα))), ← B.hcomp_id t1 fα,
      B.assoc_natural iβ (B.id₂ t1) (B.id₂ fα)]
  simp only [B.vcomp_assoc]
  refine congrArg (B.vcomp _) ?_
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp iβ (B.id₂ t1)) (B.id₂ fα)),
      B.interchange, B.id_vcomp]

/-- Left unitor pseudonatural transformation `gpsCompL T z a a (T.id₁ a) ⇒ id`. -/
def gpsLeftUnitorPsNat (T : GPSTricategory) (z a : T.Obj) :
    PseudonaturalTrans (gpsCompL T z a a (T.id₁ a)) (Pseudofunctor.id (T.hom z a)) where
  app x := (T.leftUnitor z a).toFun.app x
  natHom {x y} α := T.leftUnitorNat α
  natInv {x y} α :=
    (T.hom z a).vcomp
      ((T.hom z a).hcomp ((T.hom z a).id₂ (T.leftUnitor₂ y)) (gpsLeftUnitIsoInv T α))
      ((T.leftUnitor z a).toFun.natInv α)
  nat_inv_hom {x y} α := by
    dsimp only [GPSTricategoryData.leftUnitorNat]
    erw [(T.hom z a).vcomp_assoc, ← (T.hom z a).vcomp_assoc ((T.leftUnitor z a).toFun.natInv α),
        (T.leftUnitor z a).toFun.nat_inv_hom α, (T.hom z a).id_vcomp, (T.hom z a).interchange,
        (T.hom z a).id_vcomp, gpsLeftUnitIso_inv_hom T α, (T.hom z a).hcomp_id]; rfl
  nat_hom_inv {x y} α := by
    dsimp only [GPSTricategoryData.leftUnitorNat]
    erw [(T.hom z a).vcomp_assoc, ← (T.hom z a).vcomp_assoc ((T.hom z a).hcomp _ (gpsLeftUnitIsoHom T α)),
        (T.hom z a).interchange, (T.hom z a).id_vcomp, gpsLeftUnitIso_hom_inv T α,
        (T.hom z a).hcomp_id, (T.hom z a).id_vcomp, (T.leftUnitor z a).toFun.nat_hom_inv α]; rfl
  nat_naturality {x y} {α₁ α₂} Γ := by
    dsimp only [GPSTricategoryData.leftUnitorNat]
    erw [← (T.hom z a).vcomp_assoc, (T.leftUnitor z a).toFun.nat_naturality Γ,
        (T.hom z a).vcomp_assoc, (T.hom z a).vcomp_assoc]
    refine congrArg ((T.hom z a).vcomp _) ?_
    erw [(T.hom z a).interchange, (T.hom z a).interchange,
        (T.hom z a).id_vcomp, gpsLeftUnitIso_naturality T Γ]; rfl
  nat_id x := by
    have h := (T.leftUnitor z a).toFun.nat_id x
    dsimp only [GPSTricategoryData.leftUnitorNat]
    erw [(T.hom z a).vcomp_assoc, (T.hom z a).interchange,
        (T.hom z a).id_vcomp, gpsLeftUnitIso_mapId T x]
    exact h
  nat_comp {x y w} β α :=
    bicat_psNat_preIso_comp (T.hom z a)
      (gpsLeftUnitIsoHom T β) (gpsLeftUnitIsoHom T α) (gpsLeftUnitIsoHom T (T.vcomp₂ β α))
      ((gpsCompL T z a a (T.id₁ a)).mapCompHom β α)
      ((gpsLeftUnitSrc T z a).mapCompHom β α)
      ((Pseudofunctor.id (T.hom z a)).mapCompHom β α)
      ((T.leftUnitor z a).toFun.natHom β)
      ((T.leftUnitor z a).toFun.natHom α)
      ((T.leftUnitor z a).toFun.natHom (T.vcomp₂ β α))
      (gpsLeftUnitIso_mapComp T β α)
      ((T.leftUnitor z a).toFun.nat_comp β α)

/-- Inverse left unitor pseudonatural transformation `id ⇒ gpsCompL T z a a (T.id₁ a)`. -/
def gpsLeftUnitorPsNatInv (T : GPSTricategory) (z a : T.Obj) :
    PseudonaturalTrans (Pseudofunctor.id (T.hom z a)) (gpsCompL T z a a (T.id₁ a)) where
  app x := (T.leftUnitor z a).invFun.app x
  natHom {x y} α :=
    (T.hom z a).vcomp
      ((T.hom z a).hcomp (gpsLeftUnitIsoInv T α) ((T.hom z a).id₂ ((T.leftUnitor z a).invFun.app x)))
      ((T.leftUnitor z a).invFun.natHom α)
  natInv {x y} α :=
    (T.hom z a).vcomp
      ((T.leftUnitor z a).invFun.natInv α)
      ((T.hom z a).hcomp (gpsLeftUnitIsoHom T α) ((T.hom z a).id₂ ((T.leftUnitor z a).invFun.app x)))
  nat_inv_hom {x y} α := by
    erw [(T.hom z a).vcomp_assoc, ← (T.hom z a).vcomp_assoc ((T.hom z a).hcomp (gpsLeftUnitIsoHom T α) _),
        (T.hom z a).interchange, gpsLeftUnitIso_hom_inv T α, (T.hom z a).id_vcomp,
        (T.hom z a).hcomp_id, (T.hom z a).id_vcomp, (T.leftUnitor z a).invFun.nat_inv_hom α]; rfl
  nat_hom_inv {x y} α := by
    erw [(T.hom z a).vcomp_assoc, ← (T.hom z a).vcomp_assoc ((T.leftUnitor z a).invFun.natHom α),
        (T.leftUnitor z a).invFun.nat_hom_inv α, (T.hom z a).id_vcomp, (T.hom z a).interchange,
        gpsLeftUnitIso_inv_hom T α, (T.hom z a).id_vcomp, (T.hom z a).hcomp_id]
  nat_naturality {x y} {α₁ α₂} Γ := by
    have hNatInv : (T.hom z a).vcomp ((gpsCompL T z a a (T.id₁ a)).mapHom2 Γ) (gpsLeftUnitIsoInv T α₁) =
        (T.hom z a).vcomp (gpsLeftUnitIsoInv T α₂) ((gpsLeftUnitSrc T z a).mapHom2 Γ) := by
      have h1 := congrArg (fun t => (T.hom z a).vcomp (gpsLeftUnitIsoInv T α₂)
        ((T.hom z a).vcomp t (gpsLeftUnitIsoInv T α₁))) (gpsLeftUnitIso_naturality T Γ)
      erw [(T.hom z a).vcomp_assoc ((gpsLeftUnitSrc T z a).mapHom2 Γ),
          gpsLeftUnitIso_hom_inv T α₁, (T.hom z a).vcomp_id] at h1
      erw [← (T.hom z a).vcomp_assoc (gpsLeftUnitIsoInv T α₂),
          ← (T.hom z a).vcomp_assoc (gpsLeftUnitIsoInv T α₂),
          gpsLeftUnitIso_inv_hom T α₂, (T.hom z a).id_vcomp] at h1
      exact h1.symm
    have hSp : (T.hom z a).hcomp
        ((T.hom z a).vcomp (gpsLeftUnitIsoInv T α₂) ((gpsLeftUnitSrc T z a).mapHom2 Γ))
        ((T.hom z a).id₂ ((T.leftUnitor z a).invFun.app x)) =
      (T.hom z a).vcomp
        ((T.hom z a).hcomp (gpsLeftUnitIsoInv T α₂) ((T.hom z a).id₂ ((T.leftUnitor z a).invFun.app x)))
        ((T.hom z a).hcomp ((gpsLeftUnitSrc T z a).mapHom2 Γ) ((T.hom z a).id₂ ((T.leftUnitor z a).invFun.app x))) := by
      erw [(T.hom z a).interchange, (T.hom z a).id_vcomp]
    erw [← (T.hom z a).vcomp_assoc ((T.hom z a).hcomp _ _), (T.hom z a).interchange,
        (T.hom z a).id_vcomp, hNatInv, hSp, (T.hom z a).vcomp_assoc,
        (T.leftUnitor z a).invFun.nat_naturality Γ, ← (T.hom z a).vcomp_assoc]; rfl
  nat_id x := by
    have h := (T.leftUnitor z a).invFun.nat_id x
    have hIdInv : (T.hom z a).vcomp (gpsLeftUnitIsoInv T ((T.hom z a).id₁ x))
        ((gpsLeftUnitSrc T z a).mapIdHom x) = (gpsCompL T z a a (T.id₁ a)).mapIdHom x := by
      have h1 := congrArg (fun t => (T.hom z a).vcomp (gpsLeftUnitIsoInv T ((T.hom z a).id₁ x)) t)
        (gpsLeftUnitIso_mapId T x)
      erw [← (T.hom z a).vcomp_assoc, gpsLeftUnitIso_inv_hom T _, (T.hom z a).id_vcomp] at h1
      exact h1.symm
    erw [(T.hom z a).vcomp_assoc, ← h,
        ← (T.hom z a).vcomp_assoc ((T.hom z a).hcomp (gpsLeftUnitIsoInv T _) _),
        (T.hom z a).interchange, hIdInv, (T.hom z a).id_vcomp]; rfl
  nat_comp {x y w} β α := by
    have hCompInv : (T.hom z a).vcomp (gpsLeftUnitIsoInv T ((T.hom z a).comp₁ β α))
        ((gpsLeftUnitSrc T z a).mapCompHom β α) =
        (T.hom z a).vcomp ((gpsCompL T z a a (T.id₁ a)).mapCompHom β α)
          ((T.hom z a).hcomp (gpsLeftUnitIsoInv T β) (gpsLeftUnitIsoInv T α)) := by
      have h1 := congrArg (fun t => (T.hom z a).vcomp (gpsLeftUnitIsoInv T ((T.hom z a).comp₁ β α))
        ((T.hom z a).vcomp t ((T.hom z a).hcomp (gpsLeftUnitIsoInv T β) (gpsLeftUnitIsoInv T α))))
        (gpsLeftUnitIso_mapComp T β α)
      erw [← (T.hom z a).vcomp_assoc (gpsLeftUnitIsoInv T _),
          ← (T.hom z a).vcomp_assoc (gpsLeftUnitIsoInv T _),
          gpsLeftUnitIso_inv_hom T _, (T.hom z a).id_vcomp] at h1
      erw [(T.hom z a).vcomp_assoc ((gpsLeftUnitSrc T z a).mapCompHom β α),
          (T.hom z a).interchange, gpsLeftUnitIso_hom_inv T β, gpsLeftUnitIso_hom_inv T α,
          (T.hom z a).hcomp_id, (T.hom z a).vcomp_id] at h1
      exact h1.symm
    exact bicat_psNat_postIso_comp (T.hom z a)
      (gpsLeftUnitIsoInv T β) (gpsLeftUnitIsoInv T α) (gpsLeftUnitIsoInv T (T.vcomp₂ β α))
      ((Pseudofunctor.id (T.hom z a)).mapCompHom β α)
      ((gpsLeftUnitSrc T z a).mapCompHom β α)
      ((gpsCompL T z a a (T.id₁ a)).mapCompHom β α)
      ((T.leftUnitor z a).invFun.natHom β)
      ((T.leftUnitor z a).invFun.natHom α)
      ((T.leftUnitor z a).invFun.natHom (T.vcomp₂ β α))
      hCompInv
      ((T.leftUnitor z a).invFun.nat_comp β α)

/-- Canonical 2-edge-to-1-edge lift in `strictifyBicat C`. -/
def lift21 (C : Bicategory) {w0 w1 w2 : C.Obj}
    {u : C.Hom w1 w2} {v : C.Hom w0 w1} {c : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ u v) c) :
    (strictifyBicat C).Hom2 (.cons u (.cons v .nil)) (.cons c .nil) :=
  C.vcomp (C.hcomp m (C.id₂ (C.id₁ w0))) (C.assocInv u v (C.id₁ w0))

/-- Canonical 1-edge-to-2-edge lift in `strictifyBicat C`. -/
def lift12 (C : Bicategory) {w0 w1 w2 : C.Obj}
    {c : C.Hom w0 w2} {u : C.Hom w1 w2} {v : C.Hom w0 w1}
    (m : C.Hom2 c (C.comp₁ u v)) :
    (strictifyBicat C).Hom2 (.cons c .nil) (.cons u (.cons v .nil)) :=
  C.vcomp (C.assocHom u v (C.id₁ w0)) (C.hcomp m (C.id₂ (C.id₁ w0)))

theorem lift21_lift12 (C : Bicategory) {w0 w1 w2 : C.Obj}
    {u : C.Hom w1 w2} {v : C.Hom w0 w1} {c : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ u v) c) (mInv : C.Hom2 c (C.comp₁ u v))
    (h : C.vcomp m mInv = C.id₂ c) :
    (strictifyBicat C).vcomp (lift21 C m) (lift12 C mInv) =
      (strictifyBicat C).id₂ (.cons c .nil) := by
  change C.vcomp (C.vcomp (C.hcomp m (C.id₂ (C.id₁ w0))) (C.assocInv u v (C.id₁ w0)))
    (C.vcomp (C.assocHom u v (C.id₁ w0)) (C.hcomp mInv (C.id₂ (C.id₁ w0)))) =
    C.id₂ (C.comp₁ c (C.id₁ w0))
  rw [C.vcomp_assoc, ← C.vcomp_assoc (C.assocInv u v (C.id₁ w0)), C.assoc_inv_hom,
      C.id_vcomp, C.interchange, h, C.id_vcomp, C.hcomp_id]

theorem lift12_lift21 (C : Bicategory) {w0 w1 w2 : C.Obj}
    {u : C.Hom w1 w2} {v : C.Hom w0 w1} {c : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ u v) c) (mInv : C.Hom2 c (C.comp₁ u v))
    (h : C.vcomp mInv m = C.id₂ (C.comp₁ u v)) :
    (strictifyBicat C).vcomp (lift12 C mInv) (lift21 C m) =
      (strictifyBicat C).id₂ (.cons u (.cons v .nil)) := by
  change C.vcomp (C.vcomp (C.assocHom u v (C.id₁ w0)) (C.hcomp mInv (C.id₂ (C.id₁ w0))))
    (C.vcomp (C.hcomp m (C.id₂ (C.id₁ w0))) (C.assocInv u v (C.id₁ w0))) =
    C.id₂ (C.comp₁ u (C.comp₁ v (C.id₁ w0)))
  rw [C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp mInv _), C.interchange, h, C.id_vcomp,
      C.hcomp_id, C.id_vcomp, C.assoc_hom_inv]

/-- Image of `lift2 B m` under `strictifyMap P` is `lift2 C` of the `mapComp`-conjugated 2-cell. -/
theorem strictifyMap_lift2 {B C : Bicategory} (P : Pseudofunctor B C)
    {x y₁ y₂ z : B.Obj}
    {u : B.Hom y₁ z} {v : B.Hom x y₁} {u' : B.Hom y₂ z} {v' : B.Hom x y₂}
    (m : B.Hom2 (B.comp₁ u v) (B.comp₁ u' v')) :
    (strictifyMap P).mapHom2 (lift2 B m) =
      lift2 C (C.vcomp (P.mapCompInv u' v') (C.vcomp (P.mapHom2 m) (P.mapCompHom u v))) := by
  dsimp only [strictifyMap, evalMapInv, evalMapHom]
  rw [lift2_eq_rightUnitor B m, lift2_eq_rightUnitor C, P.map_vcomp, P.map_vcomp]
  have hR_from : C.vcomp (C.hcomp (C.id₂ (P.mapHom v')) (P.mapIdInv x))
      (C.vcomp (P.mapCompInv v' (B.id₁ x)) (P.mapHom2 (B.rightUnitorInv v'))) =
      C.rightUnitorInv (P.mapHom v') := by
    have h := P.map_rightUnitor v'
    have h1 := congrArg (fun t => C.vcomp (C.hcomp (C.id₂ (P.mapHom v')) (P.mapIdInv x))
      (C.vcomp (P.mapCompInv v' (B.id₁ x))
        (C.vcomp (P.mapHom2 (B.rightUnitorInv v'))
          (C.vcomp t (C.rightUnitorInv (P.mapHom v')))))) h
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (P.mapHom2 (B.rightUnitorInv v')), ← P.map_vcomp, B.rightUnitor_inv_hom,
        P.map_id₂, C.id_vcomp, ← C.vcomp_assoc (P.mapCompInv v' (B.id₁ x)), P.mapComp_inv_hom,
        C.id_vcomp, ← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom v')) _), C.interchange,
        C.id_vcomp, P.mapId_inv_hom x, C.hcomp_id, C.id_vcomp] at h1
    rw [C.rightUnitor_hom_inv, C.vcomp_id] at h1
    exact h1.symm
  have hNatInv : C.vcomp (P.mapCompInv u' (B.comp₁ v' (B.id₁ x)))
      (P.mapHom2 (B.hcomp (B.id₂ u') (B.rightUnitorInv v'))) =
      C.vcomp (C.hcomp (C.id₂ (P.mapHom u')) (P.mapHom2 (B.rightUnitorInv v')))
        (P.mapCompInv u' v') := by
    have h := P.mapComp_natural (B.id₂ u') (B.rightUnitorInv v')
    have h1 := congrArg (fun t => C.vcomp (P.mapCompInv u' (B.comp₁ v' (B.id₁ x)))
      (C.vcomp t (P.mapCompInv u' v'))) h
    simp only [C.vcomp_assoc] at h1
    rw [P.map_id₂, P.mapComp_hom_inv, C.vcomp_id, ← C.vcomp_assoc (P.mapCompInv u' _),
        P.mapComp_inv_hom, C.id_vcomp] at h1
    exact h1
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (P.mapCompInv u' _), hNatInv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom u')) _), C.interchange, C.id_vcomp,
      C.vcomp_assoc, hR_from]
  refine congrArg (C.vcomp _) (congrArg (C.vcomp _) (congrArg (C.vcomp _) ?_))
  rw [← C.vcomp_assoc (P.mapHom2 (B.hcomp (B.id₂ u) (B.rightUnitorHom v))),
      P.mapComp_natural (B.id₂ u) (B.rightUnitorHom v), P.map_id₂]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp _) ?_
  rw [C.interchange, C.id_vcomp, P.map_rightUnitor v]

theorem lift21_eq_rightUnitor (C : Bicategory) {w0 w1 w2 : C.Obj}
    {u : C.Hom w1 w2} {v : C.Hom w0 w1} {c : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ u v) c) :
    lift21 C m = C.vcomp (C.rightUnitorInv c) (C.vcomp m (r2Hom C u v)) := by
  dsimp only [lift21, r2Hom]
  have hNat : C.vcomp (C.rightUnitorInv c) m =
      C.vcomp (C.hcomp m (C.id₂ (C.id₁ w0))) (C.rightUnitorInv (C.comp₁ u v)) := by
    have h := C.rightUnitor_natural m
    have h1 := congrArg (fun t => C.vcomp (C.rightUnitorInv c)
      (C.vcomp t (C.rightUnitorInv (C.comp₁ u v)))) h
    simp only [C.vcomp_assoc] at h1
    rw [C.rightUnitor_hom_inv, C.vcomp_id, ← C.vcomp_assoc (C.rightUnitorInv c),
        C.rightUnitor_inv_hom, C.id_vcomp] at h1
    exact h1
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.rightUnitorInv_comp u v,
      C.vcomp_assoc, C.interchange, C.id_vcomp, C.rightUnitor_inv_hom, C.hcomp_id, C.vcomp_id]

theorem lift12_eq_rightUnitor (C : Bicategory) {w0 w1 w2 : C.Obj}
    {c : C.Hom w0 w2} {u : C.Hom w1 w2} {v : C.Hom w0 w1}
    (m : C.Hom2 c (C.comp₁ u v)) :
    lift12 C m = C.vcomp (r2Inv C u v) (C.vcomp m (C.rightUnitorHom c)) := by
  dsimp only [lift12, r2Inv]
  rw [C.rightUnitor_natural m]
  have h1 : C.vcomp (C.hcomp (C.id₂ u) (C.rightUnitorInv v)) (C.rightUnitorHom (C.comp₁ u v)) =
      C.assocHom u v (C.id₁ w0) := by
    have h := C.rightUnitorInv_comp u v
    have h' := congrArg (fun t => C.vcomp (C.assocHom u v (C.id₁ w0))
      (C.vcomp t (C.rightUnitorHom (C.comp₁ u v)))) h
    simp only [C.vcomp_assoc] at h'
    rw [C.rightUnitor_inv_hom, C.vcomp_id, ← C.vcomp_assoc (C.assocHom u v _),
        C.assoc_hom_inv, C.id_vcomp] at h'
    exact h'.symm
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u) _), h1]

theorem r2_conj_lift2 (C : Bicategory) {w0 w1 w1' w2 : C.Obj}
    {u : C.Hom w1 w2} {v : C.Hom w0 w1} {u' : C.Hom w1' w2} {v' : C.Hom w0 w1'}
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    C.vcomp (r2Hom C u' v') (C.vcomp (lift2 C m) (r2Inv C u v)) = m := by
  rw [lift2_eq_rightUnitor C m]
  dsimp only [r2Hom, r2Inv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u') _), C.interchange, C.id_vcomp, C.rightUnitor_hom_inv,
      C.hcomp_id, C.id_vcomp, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id]

theorem r2_conj_hcomp_id_lift21 (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    (γ : C.Hom w2 w3) {u : C.Hom w1 w2} {v : C.Hom w0 w1} {c : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ u v) c) :
    C.vcomp (r2Hom C γ c)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons γ .nil)) (lift21 C m))
        (r3Inv C γ u v)) =
      C.hcomp (C.id₂ γ) m := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r2Hom, r3Inv]
  rw [lift21_eq_rightUnitor C m]
  have hTriR : C.vcomp (C.hcomp (C.id₂ γ) (C.leftUnitorHom (C.comp₁ c (C.id₁ w0))))
      (C.assocHom γ (C.id₁ w2) (C.comp₁ c (C.id₁ w0))) =
      C.hcomp (C.rightUnitorHom γ) (C.id₂ _) := C.triangle γ _
  have hTriL : C.vcomp (C.assocInv γ (C.id₁ w2) (C.comp₁ u (C.comp₁ v (C.id₁ w0))))
      (C.hcomp (C.id₂ γ) (C.leftUnitorInv (C.comp₁ u (C.comp₁ v (C.id₁ w0))))) =
      C.hcomp (C.rightUnitorInv γ) (C.id₂ _) := by
    have h0 := C.triangle γ (C.comp₁ u (C.comp₁ v (C.id₁ w0)))
    have hInv : C.vcomp (C.hcomp (C.rightUnitorHom γ) (C.id₂ (C.comp₁ u (C.comp₁ v (C.id₁ w0)))))
        (C.vcomp (C.assocInv γ (C.id₁ w2) (C.comp₁ u (C.comp₁ v (C.id₁ w0))))
          (C.hcomp (C.id₂ γ) (C.leftUnitorInv (C.comp₁ u (C.comp₁ v (C.id₁ w0)))))) =
        C.id₂ (C.comp₁ γ (C.comp₁ u (C.comp₁ v (C.id₁ w0)))) := by
      rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom γ _ _), C.assoc_hom_inv,
          C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
    have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv γ) (C.id₂ _))) hInv
    rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
        C.id_vcomp, C.vcomp_id] at hFinal
    exact hFinal
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ γ) (C.leftUnitorHom _)), hTriR]
  rw [← C.vcomp_assoc (C.assocInv γ (C.id₁ w2) _), hTriL]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom γ) _), C.interchange, C.vcomp_id,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom γ) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  congr 1
  simp only [C.vcomp_assoc, C.id_vcomp]
  rw [← C.vcomp_assoc (C.rightUnitorHom c), C.rightUnitor_hom_inv, C.id_vcomp]
  dsimp only [r2Hom]
  rw [C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id]

theorem r2_conj_hcomp_lift21_id (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    {u : C.Hom w2 w3} {v : C.Hom w1 w2} {c : C.Hom w1 w3}
    (m : C.Hom2 (C.comp₁ u v) c) (α : C.Hom w0 w1) :
    C.vcomp (r2Hom C c α)
      (C.vcomp ((strictifyBicat C).hcomp (lift21 C m) ((strictifyBicat C).id₂ (.cons α .nil)))
        (r3Inv C u v α)) =
      C.vcomp (C.hcomp m (C.id₂ α)) (C.assocInv u v α) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r2Hom, r3Inv]
  rw [lift21_eq_rightUnitor C m]
  have hTriC : C.vcomp (C.hcomp (C.id₂ c) (C.rightUnitorHom α))
      (C.vcomp (C.hcomp (C.id₂ c) (C.leftUnitorHom (C.comp₁ α (C.id₁ w0))))
        (C.assocHom c (C.id₁ w1) (C.comp₁ α (C.id₁ w0)))) =
      C.hcomp (C.rightUnitorHom c) (C.rightUnitorHom α) := by
    rw [C.triangle c (C.comp₁ α (C.id₁ w0)), C.interchange, C.id_vcomp, C.vcomp_id]
  have hStepUV : C.vcomp (C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorHom α)))
      (C.vcomp (C.hcomp (C.id₂ u) (C.vcomp (C.hcomp (C.id₂ v) (C.leftUnitorHom (C.comp₁ α (C.id₁ w0))))
        (C.assocHom v (C.id₁ w1) (C.comp₁ α (C.id₁ w0)))))
        (C.assocHom u (C.comp₁ v (C.id₁ w1)) (C.comp₁ α (C.id₁ w0)))) =
      C.vcomp (C.assocHom u v α)
        (C.hcomp (r2Hom C u v) (C.rightUnitorHom α)) := by
    dsimp only [r2Hom]
    rw [C.triangle v (C.comp₁ α (C.id₁ w0)), ← C.vcomp_assoc, C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ u) (C.rightUnitorHom v) (C.rightUnitorHom α)
  have hStepUVInv : C.vcomp (C.assocInv u (C.comp₁ v (C.id₁ w1)) (C.comp₁ α (C.id₁ w0)))
      (C.vcomp (C.hcomp (C.id₂ u) (C.vcomp (C.assocInv v (C.id₁ w1) (C.comp₁ α (C.id₁ w0)))
        (C.hcomp (C.id₂ v) (C.leftUnitorInv (C.comp₁ α (C.id₁ w0))))))
        (C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorInv α)))) =
      C.vcomp (C.hcomp (r2Inv C u v) (C.rightUnitorInv α)) (C.assocInv u v α) := by
    have hInv : C.vcomp
        (C.vcomp (C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorHom α)))
          (C.vcomp (C.hcomp (C.id₂ u) (C.vcomp (C.hcomp (C.id₂ v) (C.leftUnitorHom (C.comp₁ α (C.id₁ w0))))
            (C.assocHom v (C.id₁ w1) (C.comp₁ α (C.id₁ w0)))))
            (C.assocHom u (C.comp₁ v (C.id₁ w1)) (C.comp₁ α (C.id₁ w0)))))
        (C.vcomp (C.assocInv u (C.comp₁ v (C.id₁ w1)) (C.comp₁ α (C.id₁ w0)))
          (C.vcomp (C.hcomp (C.id₂ u) (C.vcomp (C.assocInv v (C.id₁ w1) (C.comp₁ α (C.id₁ w0)))
            (C.hcomp (C.id₂ v) (C.leftUnitorInv (C.comp₁ α (C.id₁ w0))))))
            (C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorInv α))))) =
        C.id₂ (C.comp₁ u (C.comp₁ v α)) := by
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.assocHom u _ _), C.assoc_hom_inv, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.vcomp (C.hcomp (C.id₂ v) (C.leftUnitorHom _)) _)),
          C.interchange, C.id_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom v _ _),
          C.assoc_hom_inv, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_assoc,
          ← C.vcomp_assoc (C.hcomp (C.id₂ v) (C.leftUnitorHom _))]
      have hL : C.vcomp (C.hcomp (C.id₂ v) (C.leftUnitorHom (C.comp₁ α (C.id₁ w0))))
          (C.hcomp (C.id₂ v) (C.leftUnitorInv (C.comp₁ α (C.id₁ w0)))) =
          C.id₂ (C.comp₁ v (C.comp₁ α (C.id₁ w0))) := by
        rw [C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
      have hR : C.vcomp (C.hcomp (C.id₂ v) (C.rightUnitorHom α))
          (C.hcomp (C.id₂ v) (C.rightUnitorInv α)) =
          C.id₂ (C.comp₁ v α) := by
        rw [C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id]
      rw [hL, C.id_vcomp, C.interchange, C.id_vcomp, hR, C.hcomp_id]
    rw [hStepUV] at hInv
    have h1 := congrArg (C.vcomp (C.vcomp (C.hcomp (r2Inv C u v) (C.rightUnitorInv α)) (C.assocInv u v α))) hInv
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (C.assocInv u v α), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (r2Inv C u v) _), C.interchange, r2_inv_hom,
        C.rightUnitor_inv_hom, C.hcomp_id, C.id_vcomp, C.vcomp_id] at h1
    exact h1
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ c) (C.rightUnitorHom α)),
      ← C.vcomp_assoc (C.vcomp (C.hcomp (C.id₂ c) (C.rightUnitorHom α)) _),
      C.vcomp_assoc (C.hcomp (C.id₂ c) (C.rightUnitorHom α)),
      hTriC, hStepUVInv]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom c) _), C.interchange,
      C.vcomp_id, ← C.vcomp_assoc (C.hcomp _ (C.rightUnitorHom α)), C.interchange,
      C.rightUnitor_hom_inv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.rightUnitorHom c), C.rightUnitor_hom_inv, C.id_vcomp,
      r2_hom_inv, C.vcomp_id]

/-- Lift a bicategory naturality equation for `m : u ∘ v ⇒ c` to `strictifyBicat C`. -/
theorem s2_lift21_nat_of_bicat (C : Bicategory)
    {w0 w1 w2 y0 y1 y2 : C.Obj}
    {u1 : C.Hom w1 w2} {v1 : C.Hom w0 w1} {c1 : C.Hom w0 w2}
    {u2 : C.Hom y1 y2} {v2 : C.Hom y0 y1} {c2 : C.Hom y0 y2}
    {α : C.Hom w0 y0} {β : C.Hom w1 y1} {γ : C.Hom w2 y2}
    (m1 : C.Hom2 (C.comp₁ u1 v1) c1) (m2 : C.Hom2 (C.comp₁ u2 v2) c2)
    (tNat : C.Hom2 (C.comp₁ c2 α) (C.comp₁ γ c1))
    (sNat1 : C.Hom2 (C.comp₁ v2 α) (C.comp₁ β v1))
    (sNat2 : C.Hom2 (C.comp₁ u2 β) (C.comp₁ γ u1))
    (hBicat :
      C.vcomp tNat (C.hcomp m2 (C.id₂ α)) =
        C.vcomp (C.hcomp (C.id₂ γ) m1)
          (C.vcomp (C.assocHom γ u1 v1)
            (C.vcomp (C.hcomp sNat2 (C.id₂ v1))
              (C.vcomp (C.assocInv u2 β v1)
                (C.vcomp (C.hcomp (C.id₂ u2) sNat1) (C.assocHom u2 v2 α)))))) :
    let S := strictifyBicat C
    (S.vcomp (lift2 C tNat)
      (S.hcomp (lift21 C m2) (S.id₂ (.cons α .nil))) :
        S.Hom2 (.cons u2 (.cons v2 (.cons α .nil))) (.cons γ (.cons c1 .nil))) =
      S.vcomp
        (S.hcomp (S.id₂ (.cons γ .nil)) (lift21 C m1) :
          S.Hom2 (.cons γ (.cons u1 (.cons v1 .nil))) (.cons γ (.cons c1 .nil)))
        (S.vcomp
          (S.hcomp (lift2 C sNat2) (S.id₂ (.cons v1 .nil)) :
            S.Hom2 (.cons u2 (.cons β (.cons v1 .nil))) (.cons γ (.cons u1 (.cons v1 .nil))))
          (S.hcomp (S.id₂ (.cons u2 .nil)) (lift2 C sNat1) :
            S.Hom2 (.cons u2 (.cons v2 (.cons α .nil))) (.cons u2 (.cons β (.cons v1 .nil))))) := by
  let S := strictifyBicat C
  have hLHS :
      C.vcomp (r2Hom C γ c1)
        (C.vcomp (S.vcomp (lift2 C tNat) (S.hcomp (lift21 C m2) (S.id₂ (.cons α .nil))))
          (r3Inv C u2 v2 α)) =
      C.vcomp tNat (C.vcomp (C.hcomp m2 (C.id₂ α)) (C.assocInv u2 v2 α)) := by
    calc C.vcomp (r2Hom C γ c1)
            (C.vcomp (C.vcomp (lift2 C tNat) (S.hcomp (lift21 C m2) (S.id₂ (.cons α .nil))))
              (r3Inv C u2 v2 α))
        = C.vcomp (C.vcomp (r2Hom C γ c1) (C.vcomp (lift2 C tNat) (r2Inv C c2 α)))
            (C.vcomp (r2Hom C c2 α)
              (C.vcomp (S.hcomp (lift21 C m2) (S.id₂ (.cons α .nil))) (r3Inv C u2 v2 α))) := by
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r2Inv C c2 α) (r2Hom C c2 α), r2_inv_hom, C.id_vcomp]
      _ = C.vcomp tNat (C.vcomp (C.hcomp m2 (C.id₂ α)) (C.assocInv u2 v2 α)) := by
            rw [r2_conj_lift2 C tNat, r2_conj_hcomp_lift21_id C m2 α]
  let rhs : S.Hom2 (.cons u2 (.cons v2 (.cons α .nil))) (.cons γ (.cons c1 .nil)) :=
    S.vcomp
      (S.hcomp (S.id₂ (.cons γ .nil)) (lift21 C m1) :
        S.Hom2 (.cons γ (.cons u1 (.cons v1 .nil))) (.cons γ (.cons c1 .nil)))
      (S.vcomp
        (S.hcomp (lift2 C sNat2) (S.id₂ (.cons v1 .nil)) :
          S.Hom2 (.cons u2 (.cons β (.cons v1 .nil))) (.cons γ (.cons u1 (.cons v1 .nil))))
        (S.hcomp (S.id₂ (.cons u2 .nil)) (lift2 C sNat1) :
          S.Hom2 (.cons u2 (.cons v2 (.cons α .nil))) (.cons u2 (.cons β (.cons v1 .nil)))))
  have hRHS :
      C.vcomp (r2Hom C γ c1) (C.vcomp rhs (r3Inv C u2 v2 α)) =
      C.vcomp (C.hcomp (C.id₂ γ) m1)
        (C.vcomp (C.assocHom γ u1 v1)
          (C.vcomp (C.hcomp sNat2 (C.id₂ v1))
            (C.vcomp (C.assocInv u2 β v1) (C.hcomp (C.id₂ u2) sNat1)))) := by
    calc C.vcomp (r2Hom C γ c1) (C.vcomp rhs (r3Inv C u2 v2 α))
        = C.vcomp (C.vcomp (r2Hom C γ c1) (C.vcomp (S.hcomp (S.id₂ (.cons γ .nil)) (lift21 C m1)) (r3Inv C γ u1 v1)))
            (C.vcomp (C.vcomp (r3Hom C γ u1 v1) (C.vcomp (S.hcomp (lift2 C sNat2) (S.id₂ (.cons v1 .nil))) (r3Inv C u2 β v1)))
              (C.vcomp (r3Hom C u2 β v1) (C.vcomp (S.hcomp (S.id₂ (.cons u2 .nil)) (lift2 C sNat1)) (r3Inv C u2 v2 α)))) := by
            dsimp only [rhs]
            change C.vcomp _ (C.vcomp (C.vcomp _ (C.vcomp _ _)) _) = _
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r3Inv C γ u1 v1) (r3Hom C γ u1 v1), r3_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C u2 β v1) (r3Hom C u2 β v1), r3_inv_hom, C.id_vcomp]
      _ = _ := by
            rw [r2_conj_hcomp_id_lift21 C γ m1, r3_conj_hcomp_lift2_id C v1 sNat2,
                r3_conj_hcomp_id_lift2 C u2 sNat1]
            simp only [C.vcomp_assoc]
  have hBicat' :
      C.vcomp tNat (C.vcomp (C.hcomp m2 (C.id₂ α)) (C.assocInv u2 v2 α)) =
      C.vcomp (C.hcomp (C.id₂ γ) m1)
        (C.vcomp (C.assocHom γ u1 v1)
          (C.vcomp (C.hcomp sNat2 (C.id₂ v1))
            (C.vcomp (C.assocInv u2 β v1) (C.hcomp (C.id₂ u2) sNat1)))) := by
    have h1 := congrArg (fun t => C.vcomp t (C.assocInv u2 v2 α)) hBicat
    simp only [C.vcomp_assoc] at h1
    rw [C.assoc_hom_inv, C.vcomp_id] at h1
    exact h1
  have hEq := hLHS.trans (hBicat'.trans hRHS.symm)
  have hFinal := congrArg (fun t => C.vcomp (r2Inv C γ c1) (C.vcomp t (r3Hom C u2 v2 α))) hEq
  simp only [C.vcomp_assoc] at hFinal
  rw [← C.vcomp_assoc (r2Inv C γ c1) (r2Hom C γ c1), r2_inv_hom, C.id_vcomp,
      r3_inv_hom, C.vcomp_id] at hFinal
  rw [← C.vcomp_assoc (r2Inv C γ c1) (r2Hom C γ c1), r2_inv_hom, C.id_vcomp, C.vcomp_id] at hFinal
  exact hFinal

/-- `(strictifyPsNat η).natHom (.cons α .nil)` equals `lift2 C (η.natHom α)`. -/
theorem strictifyPsNat_natHom_single {B C : Bicategory} {G₁ G₂ : Pseudofunctor B C}
    (η : PseudonaturalTrans G₁ G₂) {x y : B.Obj} (α : B.Hom x y) :
    (strictifyPsNat η).natHom (.cons α .nil) = lift2 C (η.natHom α) := by
  change
    C.vcomp (BicatPath1.evalCompHom C (.cons (G₂.mapHom α) .nil) (.cons (η.app x) .nil))
      (C.vcomp (C.hcomp (evalMapInv G₂ (.cons α .nil)) (C.rightUnitorInv (η.app x)))
        (C.vcomp (η.natHom (B.comp₁ α (B.id₁ x)))
          (C.vcomp (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom G₁ (.cons α .nil)))
            (BicatPath1.evalCompInv C (.cons (η.app y) .nil) (.cons (G₁.mapHom α) .nil))))) =
      lift2 C (η.natHom α)
  dsimp only [BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
  rw [evalMapInv_single G₂ α, evalMapHom_single G₁ α, lift2_eq_rightUnitor]
  have hTri2 : C.vcomp (C.hcomp (C.id₂ (G₂.mapHom α)) (C.leftUnitorHom (C.comp₁ (η.app x) (C.id₁ (G₁.mapObj x)))))
      (C.assocHom (G₂.mapHom α) (C.id₁ (G₂.mapObj x)) (C.comp₁ (η.app x) (C.id₁ (G₁.mapObj x)))) =
      C.hcomp (C.rightUnitorHom (G₂.mapHom α)) (C.id₂ _) := C.triangle _ _
  have hTri1 : C.vcomp (C.assocInv (η.app y) (C.id₁ (G₁.mapObj y)) (C.comp₁ (G₁.mapHom α) (C.id₁ (G₁.mapObj x))))
      (C.hcomp (C.id₂ (η.app y)) (C.leftUnitorInv (C.comp₁ (G₁.mapHom α) (C.id₁ (G₁.mapObj x))))) =
      C.hcomp (C.rightUnitorInv (η.app y)) (C.id₂ _) := by
    have h0 := C.triangle (η.app y) (C.comp₁ (G₁.mapHom α) (C.id₁ (G₁.mapObj x)))
    have hInv : C.vcomp (C.hcomp (C.rightUnitorHom (η.app y)) (C.id₂ (C.comp₁ (G₁.mapHom α) (C.id₁ (G₁.mapObj x)))))
        (C.vcomp (C.assocInv (η.app y) (C.id₁ (G₁.mapObj y)) (C.comp₁ (G₁.mapHom α) (C.id₁ (G₁.mapObj x))))
          (C.hcomp (C.id₂ (η.app y)) (C.leftUnitorInv (C.comp₁ (G₁.mapHom α) (C.id₁ (G₁.mapObj x)))))) =
        C.id₂ _ := by
      rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom _ _ _), C.assoc_hom_inv,
          C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
    have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv (η.app y)) (C.id₂ _))) hInv
    rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
        C.id_vcomp, C.vcomp_id] at hFinal
    exact hFinal
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G₂.mapHom α)) (C.leftUnitorHom _)), hTri2, hTri1]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (G₂.mapHom α)) _),
      C.interchange, ← C.vcomp_assoc (C.rightUnitorHom (G₂.mapHom α)),
      C.rightUnitor_hom_inv, C.id_vcomp, C.id_vcomp]
  rw [C.interchange, C.vcomp_assoc, C.rightUnitor_hom_inv, C.vcomp_id]
  have hNat := η.nat_naturality (B.rightUnitorInv α)
  have h1 := congrArg (fun t => C.vcomp (C.hcomp (G₂.mapHom2 (B.rightUnitorHom α)) (C.rightUnitorInv (η.app x)))
    (C.vcomp t (C.hcomp (C.id₂ (η.app y)) (C.rightUnitorHom (G₁.mapHom α))))) hNat
  simp only [C.vcomp_assoc] at h1
  rw [← C.vcomp_assoc (C.hcomp (G₂.mapHom2 (B.rightUnitorHom α)) _), C.interchange,
      ← G₂.map_vcomp, B.rightUnitor_hom_inv, G₂.map_id₂, C.vcomp_id] at h1
  rw [C.interchange, C.id_vcomp] at h1
  exact h1.symm

/-- Image of `lift2 (T.hom z a) m` under `strictifyMap (gpsCompR T z' z a k)` is
`lift2 (T.hom z' a) (T.comp2NatR ... (T.id₂ k) m)`. -/
theorem strictifyMap_gpsCompR_lift2 (T : GPSTricategory) {z' z a : T.Obj}
    (k : T.Hom₁ z' z)
    {g₁ g₂ g₁' g₂' : T.Hom₁ z a}
    (θ₁ : T.Hom₂ g₁ g₁') (θ₂ : T.Hom₂ g₂ g₂')
    (β : T.Hom₂ g₁ g₂) (β' : T.Hom₂ g₁' g₂')
    (m : T.Hom₃ (T.vcomp₂ θ₂ β) (T.vcomp₂ β' θ₁)) :
    (strictifyMap (gpsCompR T z' z a k)).mapHom2 (lift2 (T.hom z a) m) =
      lift2 (T.hom z' a) (T.comp2NatR θ₁ θ₂ β β' (T.id₂ k) m) := by
  rw [strictifyMap_lift2 (gpsCompR T z' z a k) m]
  refine congrArg (lift2 (T.hom z' a)) ?_
  dsimp only [gpsCompR, Pseudofunctor.comp, Pseudofunctor.fixRight, GPSTricategoryData.comp2NatR,
    GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃]
  simp only [(T.hom z' a).vcomp_assoc]
  refine congrArg ((T.hom z' a).vcomp _) ?_
  rw [← (T.hom z' a).vcomp_assoc ((T.comp z' z a).mapHom2 _), ← (T.comp z' z a).map_vcomp,
      ← (T.hom z' a).vcomp_assoc ((T.comp z' z a).mapHom2 _), ← (T.comp z' z a).map_vcomp]
  refine congrArg (fun t => (T.hom z' a).vcomp ((T.comp z' z a).mapHom2 t) _) ?_
  refine Prod.ext ?_ ?_
  · change (T.hom z a).vcomp ((T.hom z a).vcomp ((T.hom z a).id₂ _) m) ((T.hom z a).id₂ _) = m
    rw [(T.hom z a).id_vcomp, (T.hom z a).vcomp_id]
  · change (T.hom z' z).vcomp ((T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv (T.id₂ k)) ((T.hom z' z).id₂ _))
        ((T.hom z' z).leftUnitorHom (T.id₂ k)) =
      (T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv (T.id₂ k)) ((T.hom z' z).leftUnitorHom (T.id₂ k))
    rw [(T.hom z' z).vcomp_id, (T.hom z' z).leftUnitorInv_id_eq_rightUnitorInv_id k]

/-- Pointwise component of `lUnitRaw : Diag2Cell (y₁ T (T.id₁ a)) (Diag1Cell.id _ a)`. -/
def lUnitApp (T : GPSTricategory) (a z : T.Obj) :
    Strict2PsNat ((y₁ T (T.id₁ a)).app z) (Strict2Functor.id ((gpsDiagData T).K a z)) :=
  (strictifyMapIdTo (T.hom z a)).vcomp (strictifyPsNat (gpsLeftUnitorPsNat T z a))

theorem s2_psnat_vcomp_natHom {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (η : Strict2PsNat G H) (θ : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y) :
    (η.vcomp θ).natHom f =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (H.mapHom f) (η.app x) (θ.app x)))
        (B.vcomp (B.hcomp (η.natHom f) (B.id₂ (θ.app x)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (η.app y) (G.mapHom f) (θ.app x)).symm)
            (B.vcomp (B.hcomp (B.id₂ (η.app y)) (θ.natHom f))
              (B.eqToHom₂ (B.assoc₁ (η.app y) (θ.app y) (F.mapHom f)))))) := rfl

theorem s2_psnat_vcomp_idL {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (η : Strict2PsNat G H) (θ : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y)
    {p₁ : B.comp₁ (η.app y) (G.mapHom f) = B.comp₁ (H.mapHom f) (η.app x)}
    (hnat : η.natHom f = B.eqToHom₂ p₁)
    (pS : B.comp₁ ((η.vcomp θ).app y) (F.mapHom f) = B.comp₁ (η.app y) (B.comp₁ (θ.app y) (F.mapHom f)))
    (pT : B.comp₁ (η.app y) (B.comp₁ (G.mapHom f) (θ.app x)) = B.comp₁ (H.mapHom f) ((η.vcomp θ).app x)) :
    (η.vcomp θ).natHom f =
      B.vcomp (B.eqToHom₂ pT) (B.vcomp (B.hcomp (B.id₂ (η.app y)) (θ.natHom f)) (B.eqToHom₂ pS)) := by
  rw [s2_psnat_vcomp_natHom η θ f, hnat, s2_hcomp_eqToHom₂_id B]
  simp only [s2_eqToHom₂_vcomp_assoc B]
  rfl

theorem s2_psnat_vcomp_idR {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (η : Strict2PsNat G H) (θ : Strict2PsNat F G) {x y : A.Obj} (f : A.Hom x y)
    {p₁ : B.comp₁ (θ.app y) (F.mapHom f) = B.comp₁ (G.mapHom f) (θ.app x)}
    (hnat : θ.natHom f = B.eqToHom₂ p₁)
    (pS : B.comp₁ ((η.vcomp θ).app y) (F.mapHom f) = B.comp₁ (B.comp₁ (η.app y) (G.mapHom f)) (θ.app x))
    (pT : B.comp₁ (B.comp₁ (H.mapHom f) (η.app x)) (θ.app x) = B.comp₁ (H.mapHom f) ((η.vcomp θ).app x)) :
    (η.vcomp θ).natHom f =
      B.vcomp (B.eqToHom₂ pT) (B.vcomp (B.hcomp (η.natHom f) (B.id₂ (θ.app x))) (B.eqToHom₂ pS)) := by
  rw [s2_psnat_vcomp_natHom η θ f, hnat, s2_hcomp_id_eqToHom₂ B]
  simp only [s2_eqToHom₂_vcomp_left B]
  rfl

theorem s2_hcomp_id_left_eq (B : Strict2Cat) {x y : B.Obj} {f g : B.Hom x y} (m : B.Hom2 f g) :
    B.hcomp (B.id₂ (B.id₁ y)) m =
      B.vcomp (B.eqToHom₂ (B.id_comp₁ g).symm) (B.vcomp m (B.eqToHom₂ (B.id_comp₁ f))) := by
  have h := B.id_hcomp m
  have h' := congrArg (fun t => B.vcomp (B.eqToHom₂ (B.id_comp₁ g).symm) t) h
  rw [← B.vcomp_assoc, s2_eqToHom₂_symm_left B, B.id_vcomp] at h'
  exact h'

theorem s2_hcomp_id_right_eq (B : Strict2Cat) {x y : B.Obj} {f g : B.Hom x y} (m : B.Hom2 f g) :
    B.hcomp m (B.id₂ (B.id₁ x)) =
      B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm) (B.vcomp m (B.eqToHom₂ (B.comp₁_id f))) := by
  have h := B.hcomp_id_right m
  have h' := congrArg (fun t => B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm) t) h
  rw [← B.vcomp_assoc, s2_eqToHom₂_symm_left B, B.id_vcomp] at h'
  exact h'

theorem lUnitApp_natHom_single (T : GPSTricategory) (a z : T.Obj)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (lUnitApp T a z).natHom (.cons α .nil) =
      lift2 (T.hom z a) (T.leftUnitorNat α) := by
  let S := strictifyBicat (T.hom z a)
  have hNat : (strictifyMapIdTo (T.hom z a)).natHom (.cons α .nil) =
      S.eqToHom₂ (rfl : BicatPath1.append .nil (.cons α .nil) = BicatPath1.append (.cons α .nil) .nil) := by
    dsimp only [strictifyMapIdTo]
    rfl
  have h1 := s2_psnat_vcomp_idL (strictifyMapIdTo (T.hom z a))
    (strictifyPsNat (gpsLeftUnitorPsNat T z a)) (.cons α .nil) hNat rfl rfl
  change ((strictifyMapIdTo (T.hom z a)).vcomp
    (strictifyPsNat (gpsLeftUnitorPsNat T z a))).natHom (.cons α .nil) = _
  rw [h1, strictifyPsNat_natHom_single (gpsLeftUnitorPsNat T z a) α]
  erw [s2_hcomp_id_left_eq S]
  repeat erw [s2_eqToHom₂_eq_id_close S]
  repeat erw [S.id_vcomp]
  repeat erw [S.vcomp_id]
  rfl

theorem y1_nat_natHom_single (T : GPSTricategory) {z' z a b : T.Obj}
    (f : T.Hom₁ a b) (k : T.Hom₁ z' z) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    ((y₁ T f).nat k).natHom (.cons α .nil) =
      lift2 (T.hom z' b) ((gpsAssocPsNat T z' z a b f k).natHom α) := by
  let S := strictifyBicat (T.hom z' b)
  let B := T.hom z' b
  have hTo : (strictifyMapCompTo (gpsCompR T z' z b k) (gpsCompL T z a b f)).natHom (.cons α .nil) =
      S.eqToHom₂ (rfl : BicatPath1.append .nil (.cons (T.comp₂ (T.comp₂ (T.id₂ f) α) (T.id₂ k)) .nil) =
        BicatPath1.append (.cons (T.comp₂ (T.comp₂ (T.id₂ f) α) (T.id₂ k)) .nil) .nil) := by
    dsimp only [strictifyMapCompTo]
    rw [compEvalHom_single, s2_eqToHom₂_eq_id_close S]
    exact B.id_vcomp _
  have hFrom : (strictifyMapCompFrom (gpsCompL T z' a b f) (gpsCompR T z' z a k)).natHom (.cons α .nil) =
      S.eqToHom₂ (rfl : BicatPath1.append .nil (.cons (T.comp₂ (T.id₂ f) (T.comp₂ α (T.id₂ k))) .nil) =
        BicatPath1.append (.cons (T.comp₂ (T.id₂ f) (T.comp₂ α (T.id₂ k))) .nil) .nil) := by
    dsimp only [strictifyMapCompFrom]
    have hInv : compEvalInv (gpsCompL T z' a b f) (gpsCompR T z' z a k) (.cons α .nil) =
        B.id₂ (B.comp₁ (T.comp₂ (T.id₂ f) (T.comp₂ α (T.id₂ k))) (B.id₁ _)) := by
      have h0 := compEval_inv_hom (gpsCompL T z' a b f) (gpsCompR T z' z a k) (.cons α .nil)
      rw [compEvalHom_single, B.vcomp_id] at h0
      exact h0
    rw [hInv, s2_eqToHom₂_eq_id_close S]
    exact B.id_vcomp _
  have h1 := s2_psnat_vcomp_idL
    (strictifyMapCompFrom (gpsCompL T z' a b f) (gpsCompR T z' z a k))
    ((strictifyPsNat (gpsAssocPsNat T z' z a b f k)).vcomp
      (strictifyMapCompTo (gpsCompR T z' z b k) (gpsCompL T z a b f)))
    (.cons α .nil) hFrom rfl rfl
  have h2 := s2_psnat_vcomp_idR
    (strictifyPsNat (gpsAssocPsNat T z' z a b f k))
    (strictifyMapCompTo (gpsCompR T z' z b k) (gpsCompL T z a b f))
    (.cons α .nil) hTo rfl (BicatPath1.append_nil _).symm
  change ((strictifyMapCompFrom (gpsCompL T z' a b f) (gpsCompR T z' z a k)).vcomp
    ((strictifyPsNat (gpsAssocPsNat T z' z a b f k)).vcomp
      (strictifyMapCompTo (gpsCompR T z' z b k) (gpsCompL T z a b f)))).natHom (.cons α .nil) = _
  rw [h1, h2, strictifyPsNat_natHom_single (gpsAssocPsNat T z' z a b f k) α]
  erw [s2_hcomp_id_left_eq S, s2_hcomp_id_right_eq S]
  repeat erw [s2_eqToHom₂_eq_id_close S]
  repeat erw [S.id_vcomp]
  repeat erw [S.vcomp_id]

/-- Inverse naturality modification of `lUnitRaw` along `k : T.Hom₁ z' z`. -/
def lUnitNatInv (T : GPSTricategory) (a : T.Obj) {z' z : T.Obj} (k : T.Hom₁ z' z) :
    Strict2Mod
      (((lUnitApp T a z').whiskerR ((gpsDiagData T).D a k)).vcomp ((y₁ T (T.id₁ a)).nat k))
      (((Diag1Cell.id (gpsDiagData T) a).nat k).vcomp ((lUnitApp T a z).whiskerL ((gpsDiagData T).D a k))) :=
  Strict2Mod.mkBicatPath
    (fun x => lift21 (T.hom z' a) (T.lamHom x k))
    (fun {x y} α => by
      let S := strictifyBicat (T.hom z' a)
      let B := T.hom z' a
      have hTgt :
          ((((Diag1Cell.id (gpsDiagData T) a).nat k).vcomp
            ((lUnitApp T a z).whiskerL ((gpsDiagData T).D a k))).natHom (.cons α .nil)) =
          lift2 B (T.lamTgtNat α (T.id₂ k)) := by
        have hIdNat : ((Diag1Cell.id (gpsDiagData T) a).nat k).natHom (.cons α .nil) =
            S.eqToHom₂ (rfl : BicatPath1.append .nil (.cons (T.comp₂ α (T.id₂ k)) .nil) =
              BicatPath1.append (.cons (T.comp₂ α (T.id₂ k)) .nil) .nil) := rfl
        have hEq := s2_psnat_vcomp_idL ((Diag1Cell.id (gpsDiagData T) a).nat k)
          ((lUnitApp T a z).whiskerL ((gpsDiagData T).D a k)) (.cons α .nil) hIdNat rfl rfl
        erw [hEq, s2_hcomp_id_left_eq ((gpsDiagData T).K a z')]
        dsimp only [Strict2PsNat.whiskerL]
        erw [lUnitApp_natHom_single T a z α, strictifyMap_gpsCompR_lift2 T k]
        repeat erw [s2_eqToHom₂_eq_id_close S]
        repeat erw [S.id_vcomp]
        repeat erw [S.vcomp_id]
        rfl
      have hSrc :
          ((((lUnitApp T a z').whiskerR ((gpsDiagData T).D a k)).vcomp
            ((y₁ T (T.id₁ a)).nat k)).natHom (.cons α .nil)) =
          (S.vcomp
            (S.hcomp (lift2 B (T.leftUnitorNat (T.comp₂ α (T.id₂ k))))
              (S.id₂ (.cons (T.assoc₂ (T.id₁ a) x k) .nil)))
            (S.hcomp (S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ y k)) .nil))
              (lift2 B ((T.assoc z' z a a).toFun.natHom
                (a := ((T.id₁ a, x), k)) (b := ((T.id₁ a, y), k)) ((T.id₂ (T.id₁ a), α), T.id₂ k)))) :
            S.Hom2
              (.cons (T.leftUnitor₂ (T.comp₁ y k)) (.cons (T.assoc₂ (T.id₁ a) y k)
                (.cons (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ a)) α) (T.id₂ k)) .nil)))
              (.cons (T.comp₂ α (T.id₂ k)) (.cons (T.leftUnitor₂ (T.comp₁ x k))
                (.cons (T.assoc₂ (T.id₁ a) x k) .nil)))) := by
        erw [s2_psnat_vcomp_natHom ((lUnitApp T a z').whiskerR ((gpsDiagData T).D a k))
            ((y₁ T (T.id₁ a)).nat k) (.cons α .nil)]
        dsimp only [Strict2PsNat.whiskerR]
        erw [lUnitApp_natHom_single T a z' (T.comp₂ α (T.id₂ k)),
            y1_nat_natHom_single T (T.id₁ a) k α,
            s2_eqToHom₂_eq_id_close S, s2_eqToHom₂_eq_id_close S, s2_eqToHom₂_eq_id_close S,
            S.vcomp_id, S.id_vcomp, S.id_vcomp]
        rfl
      have hMain := s2_lift21_nat_of_bicat B (T.lamHom x k) (T.lamHom y k)
        (T.lamTgtNat α (T.id₂ k))
        ((T.assoc z' z a a).toFun.natHom (a := ((T.id₁ a, x), k)) (b := ((T.id₁ a, y), k))
          ((T.id₂ (T.id₁ a), α), T.id₂ k))
        (T.leftUnitorNat (T.comp₂ α (T.id₂ k)))
        (T.lam_nat α (T.id₂ k)).symm
      erw [hTgt, hSrc]
      exact hMain)

/-- Naturality modification of `lUnitRaw` along `k : T.Hom₁ z' z` (pointwise inverse of `lUnitNatInv`). -/
def lUnitNat (T : GPSTricategory) (a : T.Obj) {z' z : T.Obj} (k : T.Hom₁ z' z) :
    Strict2Mod
      (((Diag1Cell.id (gpsDiagData T) a).nat k).vcomp ((lUnitApp T a z).whiskerL ((gpsDiagData T).D a k)))
      (((lUnitApp T a z').whiskerR ((gpsDiagData T).D a k)).vcomp ((y₁ T (T.id₁ a)).nat k)) :=
  Strict2Mod.invOfPointwise (lUnitNatInv T a k)
    (fun x => lift12 (T.hom z' a) (T.lamInv x k))
    (fun x => lift12_lift21 (T.hom z' a) (T.lamHom x k) (T.lamInv x k) (T.lam_inv_hom x k))
    (fun x => lift21_lift12 (T.hom z' a) (T.lamHom x k) (T.lamInv x k) (T.lam_hom_inv x k))

/-- Raw `Diag2Cell` from `y₁ T (T.id₁ a)` to `Diag1Cell.id (gpsDiagData T) a`. -/
def lUnitRaw (T : GPSTricategory) (a : T.Obj) :
    Diag2Cell (y₁ T (T.id₁ a)) (Diag1Cell.id (gpsDiagData T) a) where
  app z := lUnitApp T a z
  nat k := lUnitNat T a k
  natInv k := lUnitNatInv T a k
  nat_inv_hom k := Strict2Mod.ext fun x =>
    lift21_lift12 (T.hom _ a) (T.lamHom x k) (T.lamInv x k) (T.lam_hom_inv x k)
  nat_hom_inv k := Strict2Mod.ext fun x =>
    lift12_lift21 (T.hom _ a) (T.lamHom x k) (T.lamInv x k) (T.lam_inv_hom x k)

/-- Relating `(gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x)` to `T.lamTgtNat (T.id₂ x) Φ`
precomposed with `(T.comp z a a).mapIdHom (T.id₁ a, x)`. -/
theorem gpsCompR2_natInv_leftUnitor (T : GPSTricategory) (z' z a : T.Obj)
    {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') (x : T.Hom₁ z a) :
    (gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x) =
      (T.hom z' a).vcomp (T.lamTgtNat (T.id₂ x) Φ)
        ((T.hom z' a).hcomp ((T.hom z' a).id₂ (T.lamTgt x k'))
          (T.comp₃ ((T.comp z a a).mapIdHom (T.id₁ a, x)) ((T.hom z' z).id₂ Φ))) := by
  let B := T.hom z' a
  let Ba := T.hom z a
  let Bz := T.hom z' z
  have hId : Ba.vcomp (T.leftUnitorNat (T.id₂ x))
      (Ba.hcomp (Ba.id₂ (T.leftUnitor₂ x)) ((T.comp z a a).mapIdHom (T.id₁ a, x))) =
      Ba.vcomp (Ba.leftUnitorInv (T.leftUnitor₂ x)) (Ba.rightUnitorHom (T.leftUnitor₂ x)) := by
    have h0 := (T.leftUnitor z a).toFun.nat_id x
    have h1 : Ba.vcomp (T.leftUnitorNat (T.id₂ x))
        (Ba.hcomp (Ba.id₂ (T.leftUnitor₂ x)) ((T.comp z a a).mapIdHom (T.id₁ a, x))) =
        Ba.vcomp ((T.leftUnitor z a).toFun.natHom (T.id₂ x))
          (Ba.hcomp (Ba.id₂ (T.leftUnitor₂ x))
            (Ba.vcomp (T.comp₃ ((T.unit a).mapIdHom ()) (Ba.id₂ (T.id₂ x)))
              ((T.comp z a a).mapIdHom (T.id₁ a, x)))) := by
      dsimp only [GPSTricategoryData.leftUnitorNat, GPSTricategoryData.vcomp₃,
        GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
      rw [Ba.vcomp_assoc, Ba.interchange, Ba.id_vcomp]
    rw [h1]
    have hMapId :
        (((T.comp z a a).comp
            (((T.unit a).prod (Pseudofunctor.id (T.hom z a))).comp
              (Pseudofunctor.leftUnitInsert (T.hom z a)))).mapIdHom x) =
        Ba.vcomp (T.comp₃ ((T.unit a).mapIdHom ()) (Ba.id₂ (T.id₂ x)))
          ((T.comp z a a).mapIdHom (T.id₁ a, x)) := by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
        Pseudofunctor.leftUnitInsert, GPSTricategoryData.comp₃]
      rw [(T.unit a).map_id₂, (T.hom a a).id_vcomp, Ba.id_vcomp]
    rw [← hMapId]
    have h' := h0.symm
    dsimp only [Pseudofunctor.id] at h'
    rw [(T.hom z a).hcomp_id] at h'
    exact h'.trans ((T.hom z a).id_vcomp _)
  dsimp only [gpsCompR₂, psNatWhiskerL, fixRight₂, GPSTricategoryData.lamTgtNat,
    GPSTricategoryData.comp2NatR, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃, GPSTricategoryData.lamTgt]
  rw [(T.hom z' a).vcomp_assoc]
  refine congrArg ((T.hom z' a).vcomp _) ?_
  let P := (T.hom z a).prod (T.hom z' z)
  let g₀ : P.Hom (T.comp₁ (T.id₁ a) x, k') (x, k') := (T.leftUnitor₂ x, T.id₂ k')
  let f₁₀ : P.Hom (T.comp₁ (T.id₁ a) x, k) (T.comp₁ (T.id₁ a) x, k') := (T.id₂ (T.comp₁ (T.id₁ a) x), Φ)
  let f₂₀ : P.Hom (T.comp₁ (T.id₁ a) x, k) (T.comp₁ (T.id₁ a) x, k') := (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x), Φ)
  have hNat := (T.comp z' z a).mapComp_natural (P.id₂ g₀)
    (((T.comp z a a).mapIdHom (T.id₁ a, x), (T.hom z' z).id₂ Φ) : P.Hom2 f₁₀ f₂₀)
  have hIdR : (T.comp z' z a).mapHom2 (P.id₂ g₀) =
      B.id₂ ((T.comp z' z a).mapHom g₀) :=
    (T.comp z' z a).map_id₂ g₀
  rw [hIdR] at hNat
  erw [B.vcomp_assoc ((T.comp z' z a).mapHom2 _), ← hNat, ← B.vcomp_assoc ((T.comp z' z a).mapHom2 _),
       ← (T.comp z' z a).map_vcomp]
  refine congrArg (fun t => B.vcomp ((T.comp z' z a).mapHom2 t) _) ?_
  refine Prod.ext ?_ ?_
  · exact hId.symm
  · change Bz.vcomp (Bz.rightUnitorInv Φ) (Bz.leftUnitorHom Φ) =
      Bz.vcomp (Bz.vcomp (Bz.rightUnitorInv Φ) (Bz.leftUnitorHom Φ)) (Bz.hcomp (Bz.id₂ (T.id₂ k')) (Bz.id₂ Φ))
    rw [Bz.hcomp_id, Bz.vcomp_id]

private theorem psNat2Cat_eqToHom₂_app {C D : Strict2Cat} {F G : Strict2Functor C D}
    {α β : Strict2PsNat F G} (h : α = β) (x : C.Obj) :
    ((PsNat2Cat C D).eqToHom₂ h).app x =
      D.eqToHom₂ (congrArg (fun (γ : Strict2PsNat F G) => γ.app x) h) := by
  cases h; rfl

private theorem lUnitRaw_nat2Cell_bicat (T : GPSTricategory) (a z' z : T.Obj)
    {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') (x : T.Hom₁ z a) :
    let B := T.hom z' a
    B.vcomp ((gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x))
      (B.hcomp (T.lamHom x k') (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ))) =
    B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ x) Φ)) (T.lamHom x k))
      (B.vcomp (B.assocHom (T.comp₂ (T.id₂ x) Φ) (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k))
        (B.vcomp (B.hcomp (T.leftUnitorNat (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.id₁ a) x k)))
          (B.vcomp (B.assocInv (T.leftUnitor₂ (T.comp₁ x k')) (T.comp₂ (T.id₂ (T.id₁ a)) (T.comp₂ (T.id₂ x) Φ)) (T.assoc₂ (T.id₁ a) x k))
            (B.vcomp (B.hcomp (B.id₂ (T.leftUnitor₂ (T.comp₁ x k'))) ((gpsNat2CellMod T z' z a a (T.id₁ a) Φ).app x))
              (B.assocHom (T.leftUnitor₂ (T.comp₁ x k')) (T.assoc₂ (T.id₁ a) x k') (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ)))))) := by
  let B := T.hom z' a
  let mId : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ)
      (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x)) Φ) :=
    T.comp₃ ((T.comp z a a).mapIdHom (T.id₁ a, x)) ((T.hom z' z).id₂ Φ)
  have hLam := (T.lam_nat (T.id₂ x) Φ).symm
  have hPost := congrArg (fun t => B.vcomp t (B.hcomp (B.id₂ (T.vcomp₂ (T.leftUnitor₂ (T.comp₁ x k')) (T.assoc₂ (T.id₁ a) x k'))) mId)) hLam
  have hL : B.vcomp (B.vcomp (T.lamTgtNat (T.id₂ x) Φ)
        (B.hcomp (T.lamHom x k') (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x)) Φ))))
        (B.hcomp (B.id₂ (T.vcomp₂ (T.leftUnitor₂ (T.comp₁ x k')) (T.assoc₂ (T.id₁ a) x k'))) mId) =
      B.vcomp ((gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x))
        (B.hcomp (T.lamHom x k') (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ))) := by
    dsimp only [B]
    rw [gpsCompR2_natInv_leftUnitor T z' z a Φ x]
    refine Eq.trans ((T.hom z' a).vcomp_assoc _ _ _) (Eq.trans ?_ ((T.hom z' a).vcomp_assoc _ _ _).symm)
    refine congrArg ((T.hom z' a).vcomp (T.lamTgtNat (T.id₂ x) Φ)) ?_
    erw [(T.hom z' a).interchange, (T.hom z' a).interchange,
         (T.hom z' a).vcomp_id, (T.hom z' a).id_vcomp,
         (T.hom z' a).id_vcomp, (T.hom z' a).vcomp_id]
  erw [hL] at hPost
  refine hPost.trans ?_
  dsimp only [B, GPSTricategoryData.lamSrcNat, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
  repeat erw [(T.hom z' a).vcomp_assoc]
  refine congrArg ((T.hom z' a).vcomp _) (congrArg ((T.hom z' a).vcomp _)
    (congrArg ((T.hom z' a).vcomp _) (congrArg ((T.hom z' a).vcomp _) ?_)))
  erw [← (T.hom z' a).hcomp_id (T.leftUnitor₂ (T.comp₁ x k')) (T.assoc₂ (T.id₁ a) x k')]
  erw [← (T.hom z' a).assoc_natural ((T.hom z' a).id₂ (T.leftUnitor₂ (T.comp₁ x k')))
    ((T.hom z' a).id₂ (T.assoc₂ (T.id₁ a) x k')) mId]
  erw [← (T.hom z' a).vcomp_assoc ((T.hom z' a).hcomp ((T.hom z' a).id₂ (T.leftUnitor₂ (T.comp₁ x k'))) _),
       (T.hom z' a).interchange, (T.hom z' a).id_vcomp]
  rfl

private theorem s2_cube_lhs_id (D : Strict2Cat) {X Y Z : D.Obj} {f g : D.Hom X Y}
    (α : D.Hom2 f g) {u : D.Hom Z Y} {v : D.Hom X Z}
    (h1 : D.comp₁ u v = f) (h2 : f = D.comp₁ u v) :
    D.vcomp α (D.vcomp (D.eqToHom₂ h1) (D.vcomp (D.hcomp (D.id₂ u) (D.id₂ v)) (D.eqToHom₂ h2))) = α := by
  cases h1
  rw [s2_eqToHom₂_eq_id_close D, D.hcomp_id, D.id_vcomp, D.vcomp_id, D.vcomp_id]

private theorem s2_cube_rhs_strip (B : Bicategory) {X Y : B.Obj}
    {f g k₁ k₂ k₃ : BicatPath1 B X Y}
    (a : (strictifyBicat B).Hom2 k₁ g) (b : (strictifyBicat B).Hom2 k₂ k₁)
    (c : (strictifyBicat B).Hom2 k₃ k₂) (d : (strictifyBicat B).Hom2 f k₃)
    (h3 : g = g) (h4 : k₁ = k₁) (h5 : k₂ = k₂) (h6 : k₃ = k₃) :
    (strictifyBicat B).vcomp ((strictifyBicat B).eqToHom₂ h3)
      ((strictifyBicat B).vcomp a ((strictifyBicat B).vcomp ((strictifyBicat B).eqToHom₂ h4)
        ((strictifyBicat B).vcomp b ((strictifyBicat B).vcomp ((strictifyBicat B).eqToHom₂ h5)
          ((strictifyBicat B).vcomp c ((strictifyBicat B).vcomp ((strictifyBicat B).eqToHom₂ h6)
            ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ ((strictifyBicat B).id₁ Y)) d))))))) =
    (strictifyBicat B).vcomp a ((strictifyBicat B).vcomp b ((strictifyBicat B).vcomp c d)) := by
  rw [s2_eqToHom₂_eq_id_close (strictifyBicat B) h3,
      s2_eqToHom₂_eq_id_close (strictifyBicat B) h4,
      s2_eqToHom₂_eq_id_close (strictifyBicat B) h5,
      s2_eqToHom₂_eq_id_close (strictifyBicat B) h6,
      (strictifyBicat B).id_vcomp, (strictifyBicat B).id_vcomp,
      (strictifyBicat B).id_vcomp, (strictifyBicat B).id_vcomp,
      s2_hcomp_id_left_eq (strictifyBicat B),
      s2_eqToHom₂_eq_id_close (strictifyBicat B),
      s2_eqToHom₂_eq_id_close (strictifyBicat B),
      (strictifyBicat B).id_vcomp, (strictifyBicat B).vcomp_id]

/-- Eliminates all 6 `PsNat2Cat.eqToHom₂` coercions in `CubeCoh` at an object `x` without `erw`. -/
theorem CubeCoh_of_eqToHom₂ {Δ : DiagData} {a b : Δ.Obj} {z z'' : Δ.I}
    (S : CubeSpec Δ z z'') {F₁ F₂ : Diag1Cell Δ a b}
    (φ₁ : CubePhi S F₁) (φ₂ : CubePhi S F₂) (θ : Diag2Cell F₁ F₂)
    (h : ∀ x : (Δ.K a z).Obj,
      ∀ (h1 h2 h3 h4 h5 h6),
        (Δ.K b z'').vcomp
          ((Δ.K b z'').hcomp ((Δ.K b z'').id₂ ((F₂.app z'').mapHom ((S.σ a).app x))) ((S.m₁ θ).app x))
          ((Δ.K b z'').vcomp ((Δ.K b z'').eqToHom₂ h1)
            ((Δ.K b z'').vcomp
              ((Δ.K b z'').hcomp (φ₂.app x) ((Δ.K b z'').id₂ ((S.D₁ b).mapHom ((θ.app z).app x))))
              ((Δ.K b z'').eqToHom₂ h2))) =
        (Δ.K b z'').vcomp ((Δ.K b z'').eqToHom₂ h3)
          ((Δ.K b z'').vcomp
            ((Δ.K b z'').hcomp ((θ.app z'').natHom ((S.σ a).app x)) ((Δ.K b z'').id₂ ((S.nat₁ F₁).app x)))
            ((Δ.K b z'').vcomp ((Δ.K b z'').eqToHom₂ h4)
              ((Δ.K b z'').vcomp
                ((Δ.K b z'').hcomp ((Δ.K b z'').id₂ ((θ.app z'').app ((S.D₂ a).mapObj x))) (φ₁.app x))
                ((Δ.K b z'').vcomp ((Δ.K b z'').eqToHom₂ h5)
                  ((Δ.K b z'').vcomp
                    ((Δ.K b z'').hcomp ((S.m₂ θ).app x) ((Δ.K b z'').id₂ ((S.σ b).app ((F₁.app z).mapObj x))))
                    ((Δ.K b z'').vcomp ((Δ.K b z'').eqToHom₂ h6)
                      ((Δ.K b z'').hcomp ((Δ.K b z'').id₂ ((S.nat₂ F₂).app x)) ((S.σ b).natHom ((θ.app z).app x)))))))))) :
    CubeCoh S φ₁ φ₂ θ := by
  refine Strict2Mod.ext fun x => ?_
  dsimp only [CubeCoh, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.inter,
    Strict2PsNat.whiskerL, Strict2PsNat.whiskerR]
  erw [psNat2Cat_eqToHom₂_app, psNat2Cat_eqToHom₂_app, psNat2Cat_eqToHom₂_app,
       psNat2Cat_eqToHom₂_app, psNat2Cat_eqToHom₂_app, psNat2Cat_eqToHom₂_app]
  exact h x _ _ _ _ _ _

/-- Edge-cube coherence (`gpsNat2CellPred`) for `lUnitRaw T a`. -/
theorem lUnitRaw_nat2Cell (T : GPSTricategory) (a : T.Obj)
    (z' z : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') :
    CubeCoh (gpsNat2CellSpec T z' z Φ)
      (gpsNat2CellPhi_y1 T z' z Φ (T.id₁ a))
      (cubeEdgePhiId (Δ := gpsDiagData T) k k' (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ)) a)
      (lUnitRaw T a) := by
  refine CubeCoh_of_eqToHom₂ _ _ _ _ fun (x : T.Hom₁ z a) h1 h2 h3 h4 h5 h6 => ?_
  let S := strictifyBicat (T.hom z' a)
  let B := T.hom z' a
  have hS2 := s2_lift21_nat_of_bicat B (T.lamHom x k) (T.lamHom x k')
    ((gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x))
    ((gpsNat2CellMod T z' z a a (T.id₁ a) Φ).app x)
    (T.leftUnitorNat (T.comp₂ (T.id₂ x) Φ))
    (lUnitRaw_nat2Cell_bicat T a z' z Φ x)
  have hInvHom :
      S.vcomp (lift2 B ((gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x)))
        (lift2 B ((gpsCompR₂ T z' z a Φ).natHom (T.leftUnitor₂ x))) =
      S.id₂ (.cons (T.comp₂ (T.id₂ x) Φ) (.cons (T.lamTgt x k) .nil)) := by
    change B.vcomp (lift2 B _) (lift2 B _) = B.id₂ _
    dsimp only [lift2]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp ((gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x)) _),
        B.interchange, (gpsCompR₂ T z' z a Φ).nat_inv_hom, B.id_vcomp, B.hcomp_id,
        B.id_vcomp, B.assoc_hom_inv]
  have hLInv : S.vcomp (lift12 B (T.lamInv x k)) (lift21 B (T.lamHom x k)) =
      S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ x k)) (.cons (T.assoc₂ (T.id₁ a) x k) .nil)) :=
    lift12_lift21 B (T.lamHom x k) (T.lamInv x k) (T.lam_inv_hom x k)
  have hRInv : S.vcomp (lift21 B (T.lamHom x k')) (lift12 B (T.lamInv x k')) =
      S.id₂ (.cons (T.lamTgt x k') .nil) :=
    lift21_lift12 B (T.lamHom x k') (T.lamInv x k') (T.lam_hom_inv x k')
  let lStep : S.Hom2 (.cons (T.comp₂ (T.id₂ x) Φ) (.cons (T.lamTgt x k) .nil))
      (.cons (T.comp₂ (T.id₂ x) Φ) (.cons (T.leftUnitor₂ (T.comp₁ x k)) (.cons (T.assoc₂ (T.id₁ a) x k) .nil))) :=
    S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ x) Φ) .nil)) (lift12 B (T.lamInv x k))
  let rStep : S.Hom2 (.cons (T.lamTgt x k') (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ) .nil))
      (.cons (T.leftUnitor₂ (T.comp₁ x k')) (.cons (T.assoc₂ (T.id₁ a) x k') (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ) .nil))) :=
    S.hcomp (lift12 B (T.lamInv x k')) (S.id₂ (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ) .nil))
  let natStep : S.Hom2 (.cons (T.comp₂ (T.id₂ x) Φ) (.cons (T.lamTgt x k) .nil))
      (.cons (T.lamTgt x k') (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ) .nil)) :=
    lift2 B ((gpsCompR₂ T z' z a Φ).natHom (T.leftUnitor₂ x))
  let phiStep : S.Hom2 (.cons (T.leftUnitor₂ (T.comp₁ x k')) (.cons (T.assoc₂ (T.id₁ a) x k') (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ) .nil)))
      (.cons (T.leftUnitor₂ (T.comp₁ x k')) (.cons (T.comp₂ (T.id₂ (T.id₁ a)) (T.comp₂ (T.id₂ x) Φ)) (.cons (T.assoc₂ (T.id₁ a) x k) .nil))) :=
    S.hcomp (S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ x k')) .nil))
      (lift2 B ((gpsNat2CellMod T z' z a a (T.id₁ a) Φ).app x :
        B.Hom2 (B.comp₁ (T.assoc₂ (T.id₁ a) x k') (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ))
          (B.comp₁ (T.comp₂ (T.id₂ (T.id₁ a)) (T.comp₂ (T.id₂ x) Φ)) (T.assoc₂ (T.id₁ a) x k))))
  let luStep : S.Hom2 (.cons (T.leftUnitor₂ (T.comp₁ x k')) (.cons (T.comp₂ (T.id₂ (T.id₁ a)) (T.comp₂ (T.id₂ x) Φ)) (.cons (T.assoc₂ (T.id₁ a) x k) .nil)))
      (.cons (T.comp₂ (T.id₂ x) Φ) (.cons (T.leftUnitor₂ (T.comp₁ x k)) (.cons (T.assoc₂ (T.id₁ a) x k) .nil))) :=
    S.hcomp (lift2 B (T.leftUnitorNat (T.comp₂ (T.id₂ x) Φ))) (S.id₂ (.cons (T.assoc₂ (T.id₁ a) x k) .nil))
  have h1eq := congrArg (fun t => S.vcomp lStep (S.vcomp t (S.vcomp rStep natStep))) hS2
  have hLHS :
      S.vcomp lStep (S.vcomp
        (S.vcomp (lift2 B ((gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x)))
          (S.hcomp (lift21 B (T.lamHom x k')) (S.id₂ (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ a) x)) Φ) .nil))))
        (S.vcomp rStep natStep)) = lStep := by
    erw [S.vcomp_assoc (lift2 B ((gpsCompR₂ T z' z a Φ).natInv (T.leftUnitor₂ x))),
         ← S.vcomp_assoc (S.hcomp (lift21 B (T.lamHom x k')) _)]
    dsimp only [rStep, natStep]
    erw [S.interchange, hRInv, S.id_vcomp, S.hcomp_id, S.id_vcomp, hInvHom, S.vcomp_id]
  have hRHS :
      S.vcomp lStep (S.vcomp
        (S.vcomp (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ x) Φ) .nil)) (lift21 B (T.lamHom x k)))
          (S.vcomp luStep phiStep))
        (S.vcomp rStep natStep)) =
      S.vcomp luStep (S.vcomp phiStep (S.vcomp rStep natStep)) := by
    erw [← S.vcomp_assoc lStep, ← S.vcomp_assoc lStep]
    dsimp only [lStep]
    erw [S.interchange, hLInv, S.id_vcomp, S.hcomp_id, S.id_vcomp, S.vcomp_assoc]
  erw [hLHS, hRHS] at h1eq
  dsimp only [gpsNat2CellSpec, cubeEdgeSpec, cubeEdgePhiId,
    Strict2Mod.id, Strict2PsNat.id, Diag1Cell.id, lUnitRaw, lUnitNat, lUnitNatInv,
    Strict2Mod.invOfPointwise]
  erw [gpsNat2CellPhi_y1_app T z' z a a Φ (T.id₁ a) x,
       lUnitApp_natHom_single T a z' (T.comp₂ (T.id₂ x) Φ),
       strictifyPsNat_natHom_single (gpsCompR₂ T z' z a Φ) (T.leftUnitor₂ x)]
  exact (s2_cube_lhs_id S lStep h1 h2).trans (h1eq.trans (s2_cube_rhs_strip B luStep phiStep rStep natStep h3 h4 h5 h6).symm)

/-! #### `lUnitRaw_natComp` (Composition-Cube Coherence via `TA2`) -/

/-- `(strictifyMapCompTo Q P).natHom (.cons f .nil)` is an `eqToHom₂` in `strictifyBicat C`. -/
theorem strictifyMapCompTo_natHom_single {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (f : A.Hom x y) :
    (strictifyMapCompTo Q P).natHom (.cons f .nil) =
      (strictifyBicat C).eqToHom₂
        (BicatPath1.append_nil (.cons (Q.mapHom (P.mapHom f)) .nil)).symm := by
  dsimp only [strictifyMapCompTo]
  rw [compEvalHom_single Q P f]
  erw [C.vcomp_id]
  exact (strictifyBicat_eqToHom₂' C _).symm

/-- `(gpsCompRCompStrict T z'' z' z c k' k).natHom (.cons α .nil)` simplifies to `lift2`. -/
theorem gpsCompRCompStrict_natHom_single (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z c} (α : T.Hom₂ x y) :
    (gpsCompRCompStrict T z'' z' z c k' k).natHom (.cons α .nil) =
      lift2 (T.hom z'' c) ((gpsCompRComp T z'' z' z c k' k).natHom α) := by
  let S := strictifyBicat (T.hom z'' c)
  have h1 := s2_psnat_vcomp_idR (strictifyPsNat (gpsCompRComp T z'' z' z c k' k))
    (strictifyMapCompTo (gpsCompR T z'' z' c k') (gpsCompR T z' z c k))
    (.cons α .nil)
    (strictifyMapCompTo_natHom_single (gpsCompR T z'' z' c k') (gpsCompR T z' z c k) α)
    rfl rfl
  change ((strictifyPsNat (gpsCompRComp T z'' z' z c k' k)).vcomp
    (strictifyMapCompTo (gpsCompR T z'' z' c k') (gpsCompR T z' z c k))).natHom (.cons α .nil) = _
  rw [h1, strictifyPsNat_natHom_single (gpsCompRComp T z'' z' z c k' k) α]
  change S.vcomp (S.id₂ _)
    (S.vcomp (S.hcomp (lift2 (T.hom z'' c) ((gpsCompRComp T z'' z' z c k' k).natHom α)) (S.id₂ (S.id₁ _)))
      (S.id₂ _)) = _
  rw [S.id_vcomp, S.vcomp_id,
      s2_hcomp_id_right_eq S, s2_eqToHom₂_eq_id_close S, s2_eqToHom₂_eq_id_close S,
      S.id_vcomp, S.vcomp_id]

/-- `(strictifyMap P).mapHom2 (lift12 B m)` equals `lift12 C (P.mapCompInv f1 f2 • P.mapHom2 m)`. -/
theorem strictifyMap_lift12 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} {g : B.Hom w0 w2} {f1 : B.Hom w1 w2} {f2 : B.Hom w0 w1}
    (m : B.Hom2 g (B.comp₁ f1 f2)) :
    (strictifyMap P).mapHom2 (lift12 B m) =
      lift12 C (C.vcomp (P.mapCompInv f1 f2) (P.mapHom2 m)) := by
  change C.vcomp (evalMapInv P (.cons f1 (.cons f2 .nil)))
      (C.vcomp (P.mapHom2 (lift12 B m)) (evalMapHom P (.cons g .nil))) = _
  dsimp only [lift12, evalMapInv, evalMapHom, BicatPath1.eval₁]
  rw [P.map_vcomp]
  have hAssoc :
      C.vcomp (C.hcomp (C.id₂ (P.mapHom f1)) (P.mapCompInv f2 (B.id₁ w0)))
        (C.vcomp (P.mapCompInv f1 (B.comp₁ f2 (B.id₁ w0)))
          (C.vcomp (P.mapHom2 (B.assocHom f1 f2 (B.id₁ w0))) (P.mapCompHom (B.comp₁ f1 f2) (B.id₁ w0)))) =
      C.vcomp (C.assocHom (P.mapHom f1) (P.mapHom f2) (P.mapHom (B.id₁ w0)))
        (C.hcomp (P.mapCompInv f1 f2) (C.id₂ (P.mapHom (B.id₁ w0)))) := by
    have ha := P.map_assoc f1 f2 (B.id₁ w0)
    have hL : C.vcomp (C.hcomp (C.id₂ (P.mapHom f1)) (P.mapCompInv f2 (B.id₁ w0)))
        (C.vcomp (P.mapCompInv f1 (B.comp₁ f2 (B.id₁ w0)))
          (C.vcomp (P.mapHom2 (B.assocHom f1 f2 (B.id₁ w0)))
            (C.vcomp (P.mapCompHom (B.comp₁ f1 f2) (B.id₁ w0))
              (C.hcomp (P.mapCompHom f1 f2) (C.id₂ (P.mapHom (B.id₁ w0))))))) =
        C.assocHom (P.mapHom f1) (P.mapHom f2) (P.mapHom (B.id₁ w0)) := by
      rw [ha]
      rw [← C.vcomp_assoc (P.mapCompInv f1 _), P.mapComp_inv_hom, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom f1)) (P.mapCompInv f2 _)),
          C.interchange, C.id_vcomp, P.mapComp_inv_hom, C.hcomp_id, C.id_vcomp]
    calc _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ (P.mapHom f1)) (P.mapCompInv f2 (B.id₁ w0)))
              (C.vcomp (P.mapCompInv f1 (B.comp₁ f2 (B.id₁ w0)))
                (C.vcomp (P.mapHom2 (B.assocHom f1 f2 (B.id₁ w0)))
                  (C.vcomp (P.mapCompHom (B.comp₁ f1 f2) (B.id₁ w0))
                    (C.hcomp (P.mapCompHom f1 f2) (C.id₂ (P.mapHom (B.id₁ w0))))))))
              (C.hcomp (P.mapCompInv f1 f2) (C.id₂ (P.mapHom (B.id₁ w0)))) := by
          simp only [C.vcomp_assoc]
          rw [C.interchange, P.mapComp_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id]
      _ = _ := by rw [hL]
  calc
    _ = C.vcomp (C.hcomp (C.id₂ (P.mapHom f1)) (C.hcomp (C.id₂ (P.mapHom f2)) (P.mapIdInv w0)))
          (C.vcomp (C.vcomp (C.hcomp (C.id₂ (P.mapHom f1)) (P.mapCompInv f2 (B.id₁ w0)))
            (C.vcomp (P.mapCompInv f1 (B.comp₁ f2 (B.id₁ w0)))
              (C.vcomp (P.mapHom2 (B.assocHom f1 f2 (B.id₁ w0))) (P.mapCompHom (B.comp₁ f1 f2) (B.id₁ w0)))))
            (C.vcomp (C.hcomp (P.mapHom2 m) (C.id₂ (P.mapHom (B.id₁ w0))))
              (C.hcomp (C.id₂ (P.mapHom g)) (P.mapIdHom w0)))) := by
      have hnat := P.mapComp_natural m (B.id₂ (B.id₁ w0))
      rw [P.map_id₂] at hnat
      have hsplit : C.hcomp (C.id₂ (P.mapHom f1)) (C.vcomp (C.hcomp (C.id₂ (P.mapHom f2)) (P.mapIdInv w0))
            (P.mapCompInv f2 (B.id₁ w0))) =
          C.vcomp (C.hcomp (C.id₂ (P.mapHom f1)) (C.hcomp (C.id₂ (P.mapHom f2)) (P.mapIdInv w0)))
            (C.hcomp (C.id₂ (P.mapHom f1)) (P.mapCompInv f2 (B.id₁ w0))) := by
        rw [C.interchange, C.id_vcomp]
      rw [hsplit]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (P.mapHom2 (B.hcomp m (B.id₂ (B.id₁ w0)))), hnat]
      simp only [C.vcomp_assoc]
    _ = C.vcomp (C.hcomp (C.id₂ (P.mapHom f1)) (C.hcomp (C.id₂ (P.mapHom f2)) (P.mapIdInv w0)))
        (C.vcomp (C.assocHom (P.mapHom f1) (P.mapHom f2) (P.mapHom (B.id₁ w0)))
          (C.hcomp (C.vcomp (P.mapCompInv f1 f2) (P.mapHom2 m)) (P.mapIdHom w0))) := by
      rw [hAssoc]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.hcomp (P.mapCompInv f1 f2) _), C.interchange, C.id_vcomp,
          C.interchange, C.vcomp_id, C.id_vcomp]
    _ = _ := by
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom f1)) _),
          C.assoc_natural (C.id₂ (P.mapHom f1)) (C.id₂ (P.mapHom f2)) (P.mapIdInv w0),
          C.vcomp_assoc, C.interchange, C.hcomp_id, C.id_vcomp, P.mapId_inv_hom]

/-- Lift a bicategory 2-cell `b1 ∘ (b2 ∘ b3) ⇒ a1 ∘ a2` to a 2-cell in `strictifyBicat C`. -/
def lift32 (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ b1 (C.comp₁ b2 b3)) (C.comp₁ a1 a2)) :
    (strictifyBicat C).Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons a2 .nil)) :=
  C.vcomp (r2Inv C a1 a2) (C.vcomp m (r3Hom C b1 b2 b3))

theorem lift23_lift32 (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ b1 (C.comp₁ b2 b3)) (C.comp₁ a1 a2))
    (mInv : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3)))
    (h : C.vcomp mInv m = C.id₂ (C.comp₁ b1 (C.comp₁ b2 b3))) :
    (strictifyBicat C).vcomp (lift23 C mInv) (lift32 C m) =
      (strictifyBicat C).id₂ (.cons b1 (.cons b2 (.cons b3 .nil))) := by
  change C.vcomp (lift23 C mInv) (lift32 C m) = C.id₂ _
  dsimp only [lift23, lift32]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r2Hom C a1 a2), r2_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc mInv, h, C.id_vcomp, r3_inv_hom]

theorem lift32_lift23 (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ b1 (C.comp₁ b2 b3)) (C.comp₁ a1 a2))
    (mInv : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3)))
    (h : C.vcomp m mInv = C.id₂ (C.comp₁ a1 a2)) :
    (strictifyBicat C).vcomp (lift32 C m) (lift23 C mInv) =
      (strictifyBicat C).id₂ (.cons a1 (.cons a2 .nil)) := by
  change C.vcomp (lift32 C m) (lift23 C mInv) = C.id₂ _
  dsimp only [lift23, lift32]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r3Hom C b1 b2 b3), r3_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc m, h, C.id_vcomp, r2_inv_hom]

private theorem bicat_triangle_inv (C : Bicategory) {w0 w1 w2 : C.Obj}
    (a : C.Hom w1 w2) (p : C.Hom w0 w1) :
    C.vcomp (C.assocInv a (C.id₁ w1) p) (C.hcomp (C.id₂ a) (C.leftUnitorInv p)) =
      C.hcomp (C.rightUnitorInv a) (C.id₂ p) := by
  let g := C.vcomp (C.assocInv a (C.id₁ w1) p) (C.hcomp (C.id₂ a) (C.leftUnitorInv p))
  have h1 : C.vcomp (C.hcomp (C.rightUnitorHom a) (C.id₂ p)) g = C.id₂ (C.comp₁ a p) := by
    dsimp only [g]
    rw [← C.triangle a p, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom a _ _), C.assoc_hom_inv,
        C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
  have h2 : C.vcomp (C.hcomp (C.rightUnitorInv a) (C.id₂ p)) (C.hcomp (C.rightUnitorHom a) (C.id₂ p)) =
      C.id₂ (C.comp₁ (C.comp₁ a (C.id₁ w1)) p) := by
    rw [C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id]
  calc g = C.vcomp (C.id₂ (C.comp₁ (C.comp₁ a (C.id₁ w1)) p)) g := (C.id_vcomp g).symm
    _ = C.vcomp (C.vcomp (C.hcomp (C.rightUnitorInv a) (C.id₂ p))
          (C.hcomp (C.rightUnitorHom a) (C.id₂ p))) g := by rw [h2]
    _ = C.vcomp (C.hcomp (C.rightUnitorInv a) (C.id₂ p))
          (C.vcomp (C.hcomp (C.rightUnitorHom a) (C.id₂ p)) g) := C.vcomp_assoc _ _ _
    _ = C.hcomp (C.rightUnitorInv a) (C.id₂ p) := by rw [h1, C.vcomp_id]

/-- Conjugating `S.hcomp (S.id₂ [a]) (lift32 C m)` by `r3Hom`/`r4Inv` gives `id₂ a ⋆ m`. -/
theorem r4_conj_hcomp_id_lift32 (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (a : C.Hom w4 w5)
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {x : C.Hom w1 w4} {y : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ b1 (C.comp₁ b2 b3)) (C.comp₁ x y)) :
    C.vcomp (r3Hom C a x y)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil)) (lift32 C m))
        (r4Inv C a b1 b2 b3)) =
      C.hcomp (C.id₂ a) m := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r3Hom, r4Inv, lift32]
  rw [C.triangle, bicat_triangle_inv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  congr 1
  change C.vcomp (r2Hom C x y) (C.vcomp (C.vcomp (r2Inv C x y) (C.vcomp m (r3Hom C b1 b2 b3))) (r3Inv C b1 b2 b3)) = m
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r2Hom C x y), r2_hom_inv, C.id_vcomp, r3_hom_inv, C.vcomp_id]

/-- Conjugating `S.hcomp (S.id₂ [a]) (S.hcomp (lift21 C m) (S.id₂ [d]))` by `r3Hom`/`r4Inv`. -/
theorem r4_conj_hcomp_id_hcomp_lift21_id (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    (a : C.Hom w3 w4)
    {u : C.Hom w2 w3} {v : C.Hom w1 w2} {c : C.Hom w1 w3}
    (m : C.Hom2 (C.comp₁ u v) c) (d : C.Hom w0 w1) :
    C.vcomp (r3Hom C a c d)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil))
          ((strictifyBicat C).hcomp (lift21 C m) ((strictifyBicat C).id₂ (.cons d .nil))))
        (r4Inv C a u v d)) =
      C.hcomp (C.id₂ a) (C.vcomp (C.hcomp m (C.id₂ d)) (C.assocInv u v d)) := by
  change C.vcomp (r3Hom C a c d)
      (C.vcomp (C.vcomp (C.vcomp (C.hcomp (C.id₂ a) (C.leftUnitorHom _)) (C.assocHom a (C.id₁ w3) _))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ a (C.id₁ w3)))
          ((strictifyBicat C).hcomp (lift21 C m) ((strictifyBicat C).id₂ (.cons d .nil))))
          (C.vcomp (C.assocInv a (C.id₁ w3) _) (C.hcomp (C.id₂ a) (C.leftUnitorInv _)))))
        (r4Inv C a u v d)) = _
  rw [C.triangle, bicat_triangle_inv]
  dsimp only [r3Hom, r4Inv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  congr 1
  exact r2_conj_hcomp_lift21_id C m d

set_option maxHeartbeats 400000 in
/-- Composition-cube coherence (`gpsNatCompPred`) for `lUnitRaw T a`. -/
theorem lUnitRaw_natComp (T : GPSTricategory) (a : T.Obj)
    (z'' z' z : T.Obj) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    CubeCoh (gpsNatCompSpec T z'' z' z k' k)
      (gpsNatCompPhi_y1 T z'' z' z k' k (T.id₁ a))
      (cubeCompPhiId (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun c => gpsCompRCompStrict T z'' z' z c k' k) a)
      (lUnitRaw T a) := by
  refine CubeCoh_of_eqToHom₂ _ _ _ _ fun (x : T.Hom₁ z a) h1 h2 h3 h4 h5 h6 => ?_
  let S := strictifyBicat (T.hom z'' a)
  let B := T.hom z'' a
  let u1 := T.leftUnitor₂ (T.comp₁ x (T.comp₁ k k'))
  let u2 := T.comp₂ (T.id₂ (T.id₁ a)) (T.assoc₂ x k k')
  let u3 := T.assoc₂ (T.id₁ a) (T.comp₁ x k) k'
  let u4 := T.comp₂ (T.assoc₂ (T.id₁ a) x k) (T.id₂ k')
  let v1 := T.assoc₂ x k k'
  let v2 := T.comp₂ (T.comp₂ (T.leftUnitor₂ x) (T.id₂ k)) (T.id₂ k')
  let w1 := T.leftUnitor₂ (T.comp₁ (T.comp₁ x k) k')
  let a1 := T.assoc₂ (T.id₁ a) x (T.comp₁ k k')
  let a2 := T.assoc₂ (T.comp₁ (T.id₁ a) x) k k'
  let lTgt := T.comp₂ (T.leftUnitor₂ x) (T.id₂ (T.comp₁ k k'))
  let t1 := T.comp₂ (T.leftUnitor₂ (T.comp₁ x k)) (T.id₂ k')
  let m3 : B.Hom2 (B.comp₁ t1 u4) v2 :=
    B.vcomp (T.comp₃ (T.lamHom x k) (T.id₃ (T.id₂ k')))
      (T.comp2R_merge (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k) k')
  let m3Inv : B.Hom2 v2 (B.comp₁ t1 u4) :=
    B.vcomp (T.comp2R_split (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k) k')
      (T.comp₃ (T.lamInv x k) (T.id₃ (T.id₂ k')))
  have hm3_inv_hom : B.vcomp m3Inv m3 = B.id₂ (B.comp₁ t1 u4) := by
    dsimp only [m3, m3Inv]
    rw [B.vcomp_assoc]
    have hComp : B.vcomp (T.comp₃ (T.lamInv x k) (T.id₃ (T.id₂ k')))
        (T.comp₃ (T.lamHom x k) (T.id₃ (T.id₂ k'))) =
        B.id₂ (T.comp₂ (T.vcomp₂ (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k)) (T.id₂ k')) := by
      calc B.vcomp ((gpsCompR T z'' z' a k').mapHom2 (T.lamInv x k))
              ((gpsCompR T z'' z' a k').mapHom2 (T.lamHom x k))
          = (gpsCompR T z'' z' a k').mapHom2 ((T.hom z' a).vcomp (T.lamInv x k) (T.lamHom x k)) :=
            ((gpsCompR T z'' z' a k').map_vcomp (T.lamInv x k) (T.lamHom x k)).symm
        _ = (gpsCompR T z'' z' a k').mapHom2 ((T.hom z' a).id₂ _) :=
            congrArg (gpsCompR T z'' z' a k').mapHom2 (T.lam_inv_hom x k)
        _ = B.id₂ _ :=
            (gpsCompR T z'' z' a k').map_id₂ _
    erw [← B.vcomp_assoc (T.comp₃ (T.lamInv x k) (T.id₃ (T.id₂ k'))), hComp, B.id_vcomp]
    exact (gpsCompR T z'' z' a k').mapComp_inv_hom (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k)
  let p1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons u1 (.cons a1 (.cons a2 .nil))) :=
    S.hcomp (S.id₂ (.cons u1 .nil)) (lift32 B (T.pentHom (T.id₁ a) x k k'))
  let p2S : S.Hom2 (.cons u1 (.cons a1 (.cons a2 .nil))) (.cons lTgt (.cons a2 .nil)) :=
    S.hcomp (lift21 B (T.lamHom x (T.comp₁ k k'))) (S.id₂ (.cons a2 .nil))
  let p3S : S.Hom2 (.cons lTgt (.cons a2 .nil)) (.cons v1 (.cons v2 .nil)) :=
    lift2 B ((gpsCompRComp T z'' z' z a k' k).natInv (T.leftUnitor₂ x))
  let r1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) :=
    S.hcomp (lift2 B (T.leftUnitorNat (T.assoc₂ x k k'))) (S.id₂ (.cons u3 (.cons u4 .nil)))
  let r2S : S.Hom2 (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) (.cons v1 (.cons t1 (.cons u4 .nil))) :=
    S.hcomp (S.id₂ (.cons v1 .nil)) (S.hcomp (lift21 B (T.lamHom (T.comp₁ x k) k')) (S.id₂ (.cons u4 .nil)))
  let r3S : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons v1 (.cons v2 .nil)) :=
    S.hcomp (S.id₂ (.cons v1 .nil)) (lift21 B m3)
  have hLHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
      T.ta2LHS x k k' := by
    have hp3 := r2_conj_lift2 B ((gpsCompRComp T z'' z' z a k' k).natInv (T.leftUnitor₂ x))
    have hp2 := r2_conj_hcomp_lift21_id B (T.lamHom x (T.comp₁ k k')) a2
    have hp1 := r4_conj_hcomp_id_lift32 B u1 (T.pentHom (T.id₁ a) x k k')
    change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) = _
    calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4))
        = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp p3S (r2Inv B lTgt a2)))
            (B.vcomp (B.vcomp (r2Hom B lTgt a2) (B.vcomp p2S (r3Inv B u1 a1 a2)))
              (B.vcomp (r3Hom B u1 a1 a2) (B.vcomp p1S (r4Inv B u1 u2 u3 u4)))) := by
          simp only [B.vcomp_assoc]
          rw [← B.vcomp_assoc (r2Inv B lTgt a2), r2_inv_hom, B.id_vcomp,
              ← B.vcomp_assoc (r3Inv B u1 a1 a2), r3_inv_hom, B.id_vcomp]
      _ = T.ta2LHS x k k' := by erw [hp3, hp2, hp1]; rfl
  have hRHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) =
      T.ta2RHS x k k' := by
    have hr3 := r2_conj_hcomp_id_lift21 B v1 m3
    have hr2 := r4_conj_hcomp_id_hcomp_lift21_id B v1 (T.lamHom (T.comp₁ x k) k') u4
    have hr1 := r4_conj_hcomp_lift2_id2 B u3 u4 (T.leftUnitorNat (T.assoc₂ x k k'))
    change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) = _
    calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4))
        = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp r3S (r3Inv B v1 t1 u4)))
            (B.vcomp (B.vcomp (r3Hom B v1 t1 u4) (B.vcomp r2S (r4Inv B v1 w1 u3 u4)))
              (B.vcomp (r4Hom B v1 w1 u3 u4) (B.vcomp r1S (r4Inv B u1 u2 u3 u4)))) := by
          simp only [B.vcomp_assoc]
          rw [← B.vcomp_assoc (r3Inv B v1 t1 u4), r3_inv_hom, B.id_vcomp,
              ← B.vcomp_assoc (r4Inv B v1 w1 u3 u4), r4_inv_hom, B.id_vcomp]
      _ = T.ta2RHS x k k' := by erw [hr3, hr2, hr1]; rfl
  have hS_eq : S.vcomp p3S (S.vcomp p2S p1S) = S.vcomp r3S (S.vcomp r2S r1S) := by
    have h0 : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
        B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) :=
      hLHS_conj.trans ((T.ta2_leftNorm x k k').trans hRHS_conj.symm)
    have h1 := congrArg (fun t => B.vcomp (r2Inv B v1 v2) (B.vcomp t (r4Hom B u1 u2 u3 u4))) h0
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
        r4_inv_hom, B.vcomp_id, B.vcomp_id] at h1
    exact h1
  let natStep : S.Hom2 (.cons v1 (.cons v2 .nil)) (.cons lTgt (.cons a2 .nil)) :=
    lift2 B ((gpsCompRComp T z'' z' z a k' k).natHom (T.leftUnitor₂ x))
  let rStep : S.Hom2 (.cons lTgt (.cons a2 .nil)) (.cons u1 (.cons a1 (.cons a2 .nil))) :=
    S.hcomp (lift12 B (T.lamInv x (T.comp₁ k k'))) (S.id₂ (.cons a2 .nil))
  let phiStep : S.Hom2 (.cons u1 (.cons a1 (.cons a2 .nil))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
    S.hcomp (S.id₂ (.cons u1 .nil)) (lift23 B (T.pentInv (T.id₁ a) x k k'))
  let r3InvS : S.Hom2 (.cons v1 (.cons v2 .nil)) (.cons v1 (.cons t1 (.cons u4 .nil))) :=
    S.hcomp (S.id₂ (.cons v1 .nil)) (lift12 B m3Inv)
  let r2InvS : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) :=
    S.hcomp (S.id₂ (.cons v1 .nil)) (S.hcomp (lift12 B (T.lamInv (T.comp₁ x k) k')) (S.id₂ (.cons u4 .nil)))
  have hp3_inv : S.vcomp p3S natStep = S.id₂ (.cons v1 (.cons v2 .nil)) := by
    dsimp only [p3S, natStep]
    change B.vcomp (lift2 B _) (lift2 B _) = B.id₂ _
    dsimp only [lift2]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp]
    erw [← B.vcomp_assoc (B.hcomp ((gpsCompRComp T z'' z' z a k' k).natInv (T.leftUnitor₂ x)) _),
         B.interchange, (gpsCompRComp T z'' z' z a k' k).nat_inv_hom, B.id_vcomp, B.hcomp_id,
         B.id_vcomp, B.assoc_hom_inv]
  have hp2_inv : S.vcomp p2S rStep = S.id₂ (.cons lTgt (.cons a2 .nil)) := by
    dsimp only [p2S, rStep]
    rw [S.interchange, lift21_lift12 B (T.lamHom x (T.comp₁ k k')) (T.lamInv x (T.comp₁ k k'))
      (T.lam_hom_inv x (T.comp₁ k k')), S.id_vcomp, S.hcomp_id]
  have hp1_inv : S.vcomp p1S phiStep = S.id₂ (.cons u1 (.cons a1 (.cons a2 .nil))) := by
    dsimp only [p1S, phiStep]
    rw [S.interchange, S.id_vcomp,
        lift32_lift23 B (T.pentHom (T.id₁ a) x k k') (T.pentInv (T.id₁ a) x k k')
          (T.pent_hom_inv (T.id₁ a) x k k'), S.hcomp_id]
  have hr3_inv : S.vcomp r3InvS r3S = S.id₂ (.cons v1 (.cons t1 (.cons u4 .nil))) := by
    dsimp only [r3InvS, r3S]
    rw [S.interchange, S.id_vcomp, lift12_lift21 B m3 m3Inv hm3_inv_hom, S.hcomp_id]
  have hr2_inv : S.vcomp r2InvS r2S = S.id₂ (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) := by
    dsimp only [r2InvS, r2S]
    rw [S.interchange, S.id_vcomp, S.interchange, S.id_vcomp,
        lift12_lift21 B (T.lamHom (T.comp₁ x k) k') (T.lamInv (T.comp₁ x k) k')
          (T.lam_inv_hom (T.comp₁ x k) k'), S.hcomp_id, S.hcomp_id]
  have hFinal := congrArg (fun t => S.vcomp (S.vcomp r2InvS r3InvS)
      (S.vcomp t (S.vcomp phiStep (S.vcomp rStep natStep)))) hS_eq
  have hLeft :
      S.vcomp (S.vcomp r2InvS r3InvS)
        (S.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (S.vcomp phiStep (S.vcomp rStep natStep))) =
      S.vcomp r2InvS r3InvS := by
    simp only [S.vcomp_assoc]
    rw [← S.vcomp_assoc p1S phiStep, hp1_inv, S.id_vcomp,
        ← S.vcomp_assoc p2S rStep, hp2_inv, S.id_vcomp,
        hp3_inv, S.vcomp_id]
  have hRight :
      S.vcomp (S.vcomp r2InvS r3InvS)
        (S.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (S.vcomp phiStep (S.vcomp rStep natStep))) =
      S.vcomp r1S (S.vcomp phiStep (S.vcomp rStep natStep)) := by
    simp only [S.vcomp_assoc]
    rw [← S.vcomp_assoc r3InvS r3S, hr3_inv, S.id_vcomp,
        ← S.vcomp_assoc r2InvS r2S, hr2_inv, S.id_vcomp]
  rw [hLeft, hRight] at hFinal
  have hM1Inner :
      (((gpsNatCompSpec T z'' z' z k' k).m₁ (lUnitRaw T a)).app x) =
      (S.vcomp (S.hcomp (lift12 B (T.lamInv (T.comp₁ x k) k')) (S.id₂ (.cons u4 .nil)))
        (lift12 B m3Inv) : S.Hom2 (.cons v2 .nil) (.cons w1 (.cons u3 (.cons u4 .nil)))) := by
    change S.vcomp (S.id₂ (.cons w1 (.cons u3 (.cons u4 .nil))))
      (S.vcomp (S.hcomp (S.vcomp (S.id₂ (.cons w1 (.cons u3 .nil)))
            (S.vcomp (lift12 B (T.lamInv (T.comp₁ x k) k')) (S.id₂ (.cons t1 .nil))))
          (S.id₂ (.cons u4 .nil)))
        (S.vcomp (S.id₂ (.cons t1 (.cons u4 .nil)))
          (S.vcomp (S.hcomp (S.id₂ (S.id₁ _))
              (S.vcomp (S.id₂ (.cons t1 (.cons u4 .nil)))
                (S.vcomp ((strictifyMap (gpsCompR T z'' z' a k')).mapHom2 (lift12 (T.hom z' a) (T.lamInv x k)))
                  (S.id₂ (.cons v2 .nil)))))
            (S.id₂ (.cons v2 .nil))))) = _
    rw [S.id_vcomp, S.id_vcomp, S.vcomp_id, S.id_vcomp, S.id_vcomp, S.vcomp_id]
    congr 1
    have hSM : (strictifyMap (gpsCompR T z'' z' a k')).mapHom2 (lift12 (T.hom z' a) (T.lamInv x k)) =
        lift12 B m3Inv := strictifyMap_lift12 (gpsCompR T z'' z' a k') (T.lamInv x k)
    erw [hSM, S.vcomp_id, s2_hcomp_id_left_eq S, s2_eqToHom₂_eq_id_close S,
         s2_eqToHom₂_eq_id_close S, S.id_vcomp, S.vcomp_id]
  have hPhiId :
      (cubeCompPhiId (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun c => gpsCompRCompStrict T z'' z' z c k' k) a).app x =
      S.id₂ (.cons v1 .nil) := rfl
  have hLHS_strip :
      S.vcomp (S.hcomp (S.id₂ (.cons v1 .nil)) (((gpsNatCompSpec T z'' z' z k' k).m₁ (lUnitRaw T a)).app x))
        (S.vcomp (S.eqToHom₂ h1)
          (S.vcomp (S.hcomp ((cubeCompPhiId (Δ := gpsDiagData T) k' k (T.comp₁ k k')
              (fun c => gpsCompRCompStrict T z'' z' z c k' k) a).app x)
              (S.id₂ (.cons v2 .nil)))
            (S.eqToHom₂ h2))) =
      S.vcomp r2InvS r3InvS := by
    rw [hM1Inner, hPhiId]
    have hh1 : S.eqToHom₂ h1 = S.id₂ (.cons v1 (.cons v2 .nil)) := s2_eqToHom₂_eq_id_close S h1
    have hh2 : S.eqToHom₂ h2 = S.id₂ (.cons v1 (.cons v2 .nil)) := s2_eqToHom₂_eq_id_close S h2
    calc
      _ = S.vcomp (S.hcomp (S.id₂ (.cons v1 .nil))
            (S.vcomp (S.hcomp (lift12 B (T.lamInv (T.comp₁ x k) k')) (S.id₂ (.cons u4 .nil)))
              (lift12 B m3Inv)))
            (S.vcomp (S.id₂ (.cons v1 (.cons v2 .nil)))
              (S.vcomp (S.hcomp (S.id₂ (.cons v1 .nil)) (S.id₂ (.cons v2 .nil)))
                (S.id₂ (.cons v1 (.cons v2 .nil))))) := by
        exact (congrArg (fun t => S.vcomp _ (S.vcomp t _)) hh1).trans
          (congrArg (fun t => S.vcomp _ (S.vcomp _ (S.vcomp _ t))) hh2)
      _ = S.vcomp r2InvS r3InvS := by
        rw [S.hcomp_id, S.id_vcomp, S.vcomp_id, S.vcomp_id]
        dsimp only [r2InvS, r3InvS]
        rw [S.interchange, S.id_vcomp]
  dsimp only [gpsNatCompSpec, cubeCompSpec, Diag1Cell.id, lUnitRaw, lUnitNat, lUnitNatInv,
    Strict2Mod.invOfPointwise]
  erw [gpsNatCompPhi_y1_app T z'' z' z a a k' k (T.id₁ a) x,
       lUnitApp_natHom_single T a z'' (T.assoc₂ x k k'),
       gpsCompRCompStrict_natHom_single T z'' z' z a k' k (T.leftUnitor₂ x)]
  exact hLHS_strip.trans (hFinal.trans (s2_cube_rhs_strip B r1S phiStep rStep natStep h3 h4 h5 h6).symm)

end StLeftUnit

/-! ### Section B.1b: General Strictified Adjoint Equivalences & Abstract Mate Construction -/

section StrictAdjLift

/-- Canonical 0-edge-to-2-edge lift in `strictifyBicat C`. -/
def lift02 (C : Bicategory) {w0 w1 : C.Obj}
    {u : C.Hom w1 w0} {v : C.Hom w0 w1}
    (m : C.Hom2 (C.id₁ w0) (C.comp₁ u v)) :
    (strictifyBicat C).Hom2 .nil (.cons u (.cons v .nil)) :=
  C.vcomp (r2Inv C u v) m

/-- Canonical 2-edge-to-0-edge lift in `strictifyBicat C`. -/
def lift20 (C : Bicategory) {w0 w1 : C.Obj}
    {u : C.Hom w1 w0} {v : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ u v) (C.id₁ w0)) :
    (strictifyBicat C).Hom2 (.cons u (.cons v .nil)) .nil :=
  C.vcomp m (r2Hom C u v)

theorem lift20_lift02 (C : Bicategory) {w0 w1 : C.Obj}
    {u : C.Hom w1 w0} {v : C.Hom w0 w1}
    (m : C.Hom2 (C.id₁ w0) (C.comp₁ u v))
    (mInv : C.Hom2 (C.comp₁ u v) (C.id₁ w0))
    (h : C.vcomp mInv m = C.id₂ (C.id₁ w0)) :
    (strictifyBicat C).vcomp (lift20 C mInv) (lift02 C m) = (strictifyBicat C).id₂ .nil := by
  change C.vcomp (C.vcomp mInv (r2Hom C u v)) (C.vcomp (r2Inv C u v) m) = C.id₂ (C.id₁ w0)
  rw [C.vcomp_assoc, ← C.vcomp_assoc (r2Hom C u v), r2_hom_inv, C.id_vcomp, h]

theorem lift02_lift20 (C : Bicategory) {w0 w1 : C.Obj}
    {u : C.Hom w1 w0} {v : C.Hom w0 w1}
    (m : C.Hom2 (C.id₁ w0) (C.comp₁ u v))
    (mInv : C.Hom2 (C.comp₁ u v) (C.id₁ w0))
    (h : C.vcomp m mInv = C.id₂ (C.comp₁ u v)) :
    (strictifyBicat C).vcomp (lift02 C m) (lift20 C mInv) =
      (strictifyBicat C).id₂ (.cons u (.cons v .nil)) := by
  change C.vcomp (C.vcomp (r2Inv C u v) m) (C.vcomp mInv (r2Hom C u v)) =
      C.id₂ (C.comp₁ u (C.comp₁ v (C.id₁ w0)))
  rw [C.vcomp_assoc, ← C.vcomp_assoc m, h, C.id_vcomp, r2_inv_hom]

theorem r3_conj_hcomp_id_lift02 (C : Bicategory) {w0 w1 w2 : C.Obj}
    (f : C.Hom w1 w2) {u : C.Hom w0 w1} {v : C.Hom w1 w0}
    (m : C.Hom2 (C.id₁ w1) (C.comp₁ u v)) :
    C.vcomp (r3Hom C f u v)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons f .nil)) (lift02 C m))
        (C.rightUnitorInv f)) =
      C.vcomp (C.hcomp (C.id₂ f) m) (C.rightUnitorInv f) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r3Hom, lift02]
  rw [C.triangle, bicat_triangle_inv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom f) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom f) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id]
  have hL : C.vcomp (C.hcomp (C.id₂ f) (C.hcomp (C.id₂ u) (C.rightUnitorHom v)))
      (C.hcomp (C.id₂ f) (C.vcomp (r2Inv C u v) m)) = C.hcomp (C.id₂ f) m := by
    rw [C.interchange, C.id_vcomp]
    congr 1
    change C.vcomp (r2Hom C u v) (C.vcomp (r2Inv C u v) m) = m
    rw [← C.vcomp_assoc, r2_hom_inv, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ f) _), hL]

theorem r3_conj_hcomp_lift02_id (C : Bicategory) {w0 w1 w2 : C.Obj}
    {u : C.Hom w1 w2} {v : C.Hom w2 w1}
    (m : C.Hom2 (C.id₁ w2) (C.comp₁ u v)) (p : C.Hom w0 w2) :
    C.vcomp (r3Hom C u v p)
      (C.vcomp ((strictifyBicat C).hcomp (lift02 C m) ((strictifyBicat C).id₂ (.cons p .nil)))
        (C.rightUnitorInv p)) =
      C.vcomp (C.assocHom u v p) (C.vcomp (C.hcomp m (C.id₂ p)) (C.leftUnitorInv p)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r3Hom, lift02, r2Inv, BicatPath1.eval₁, BicatPath1.append]
  simp only [C.vcomp_assoc]
  rw [C.triangle]
  have h1 : C.vcomp (C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorHom p)))
      (C.vcomp (C.hcomp (C.id₂ u) (C.hcomp (C.rightUnitorHom v) (C.id₂ (C.comp₁ p (C.id₁ w0)))))
        (C.vcomp (C.assocHom u (C.comp₁ v (C.id₁ w2)) (C.comp₁ p (C.id₁ w0)))
          (C.hcomp (C.hcomp (C.id₂ u) (C.rightUnitorInv v)) (C.id₂ (C.comp₁ p (C.id₁ w0)))))) =
      C.vcomp (C.assocHom u v p) (C.hcomp (C.id₂ (C.comp₁ u v)) (C.rightUnitorHom p)) := by
    rw [← C.assoc_natural (C.id₂ u) (C.rightUnitorInv v) (C.id₂ (C.comp₁ p (C.id₁ w0))),
        ← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.hcomp (C.rightUnitorHom v) _)),
        C.interchange, C.id_vcomp, C.interchange, C.rightUnitor_hom_inv, C.id_vcomp,
        C.hcomp_id, C.hcomp_id, C.id_vcomp,
        C.assoc_natural (C.id₂ u) (C.id₂ v) (C.rightUnitorHom p), C.hcomp_id]
  have hsplit : C.hcomp (C.vcomp (C.hcomp (C.id₂ u) (C.rightUnitorInv v)) m) (C.id₂ (C.comp₁ p (C.id₁ w0))) =
      C.vcomp (C.hcomp (C.hcomp (C.id₂ u) (C.rightUnitorInv v)) (C.id₂ (C.comp₁ p (C.id₁ w0))))
        (C.hcomp m (C.id₂ (C.comp₁ p (C.id₁ w0)))) := by
    rw [C.interchange, C.id_vcomp]
  rw [hsplit]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.assocHom u _ _),
      ← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.hcomp (C.rightUnitorHom v) _)),
      ← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) _)), h1]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ u v)) _), C.interchange, C.id_vcomp, C.vcomp_id,
      ← C.leftUnitorInv_natural (C.rightUnitorInv p),
      ← C.vcomp_assoc (C.hcomp m _), C.interchange, C.vcomp_id, C.rightUnitor_hom_inv]

theorem r3_conj_hcomp_lift20_id (C : Bicategory) {w0 w1 w2 : C.Obj}
    {u : C.Hom w1 w2} {v : C.Hom w2 w1}
    (m : C.Hom2 (C.comp₁ u v) (C.id₁ w2)) (p : C.Hom w0 w2) :
    C.vcomp (C.rightUnitorHom p)
      (C.vcomp ((strictifyBicat C).hcomp (lift20 C m) ((strictifyBicat C).id₂ (.cons p .nil)))
        (r3Inv C u v p)) =
      C.vcomp (C.leftUnitorHom p) (C.vcomp (C.hcomp m (C.id₂ p)) (C.assocInv u v p)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r3Inv, lift20, r2Hom, BicatPath1.eval₁]
  rw [bicat_triangle_inv]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.rightUnitorHom p), C.leftUnitor_natural (C.rightUnitorHom p),
      C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ w2)) _),
      C.interchange, C.id_vcomp, C.vcomp_id]
  have h1 : C.vcomp (C.hcomp (C.hcomp (C.id₂ u) (C.rightUnitorHom v)) (C.rightUnitorHom p))
      (C.vcomp (C.assocInv u (C.comp₁ v (C.id₁ w2)) (C.comp₁ p (C.id₁ w0)))
        (C.vcomp (C.hcomp (C.id₂ u) (C.hcomp (C.rightUnitorInv v) (C.id₂ (C.comp₁ p (C.id₁ w0)))))
          (C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorInv p))))) =
      C.assocInv u v p := by
    have hsplit : C.hcomp (C.hcomp (C.id₂ u) (C.rightUnitorHom v)) (C.rightUnitorHom p) =
        C.vcomp (C.hcomp (C.id₂ (C.comp₁ u v)) (C.rightUnitorHom p))
          (C.hcomp (C.hcomp (C.id₂ u) (C.rightUnitorHom v)) (C.id₂ (C.comp₁ p (C.id₁ w0)))) := by
      rw [C.interchange, C.id_vcomp, C.vcomp_id]
    have hmid : C.vcomp (C.hcomp (C.rightUnitorHom v) (C.id₂ (C.comp₁ p (C.id₁ w0))))
        (C.hcomp (C.rightUnitorInv v) (C.id₂ (C.comp₁ p (C.id₁ w0)))) =
        C.id₂ (C.comp₁ v (C.comp₁ p (C.id₁ w0))) := by
      rw [C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id]
    rw [hsplit]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ u) (C.rightUnitorHom v)) _),
        C.assocInv_natural (C.id₂ u) (C.rightUnitorHom v) (C.id₂ (C.comp₁ p (C.id₁ w0))),
        C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.hcomp (C.rightUnitorHom v) _)),
        C.interchange, C.id_vcomp, hmid, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ u v)) _),
        ← C.hcomp_id u v,
        C.assocInv_natural (C.id₂ u) (C.id₂ v) (C.rightUnitorHom p),
        C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
        C.rightUnitor_hom_inv, C.hcomp_id, C.hcomp_id, C.vcomp_id]
  have h2 : C.hcomp (C.vcomp m (C.hcomp (C.id₂ u) (C.rightUnitorHom v))) (C.rightUnitorHom p) =
      C.vcomp (C.hcomp m (C.id₂ p))
        (C.hcomp (C.hcomp (C.id₂ u) (C.rightUnitorHom v)) (C.rightUnitorHom p)) := by
    rw [C.interchange, C.id_vcomp]
  rw [h2, C.vcomp_assoc, h1]

theorem r3_conj_hcomp_id_lift20 (C : Bicategory) {w0 w1 w2 : C.Obj}
    (f : C.Hom w1 w2) {u : C.Hom w0 w1} {v : C.Hom w1 w0}
    (m : C.Hom2 (C.comp₁ u v) (C.id₁ w1)) :
    C.vcomp (C.rightUnitorHom f)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons f .nil)) (lift20 C m))
        (r3Inv C f u v)) =
      C.vcomp (C.rightUnitorHom f) (C.hcomp (C.id₂ f) m) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r3Inv, lift20]
  rw [C.triangle, bicat_triangle_inv]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom f) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom f) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp]
  congr 1
  change C.vcomp (C.vcomp m (r2Hom C u v)) (r2Inv C u v) = m
  rw [C.vcomp_assoc, r2_hom_inv, C.vcomp_id]



/-- Left adjoint triangle identity lifted from `C` to `strictifyBicat C`. -/
theorem s2_triL_of_bicat (C : Bicategory) {x y : C.Obj}
    (f : C.Hom x y) (g : C.Hom y x)
    (u : C.Hom2 (C.id₁ x) (C.comp₁ g f))
    (c : C.Hom2 (C.comp₁ f g) (C.id₁ y))
    (hTri : C.vcomp (C.leftUnitorHom f)
      (C.vcomp (C.hcomp c (C.id₂ f))
        (C.vcomp (C.assocInv f g f)
          (C.vcomp (C.hcomp (C.id₂ f) u) (C.rightUnitorInv f)))) = C.id₂ f) :
    (strictifyBicat C).vcomp
      ((strictifyBicat C).hcomp (lift20 C c) ((strictifyBicat C).id₂ (.cons f .nil)) :
        (strictifyBicat C).Hom2 (.cons f (.cons g (.cons f .nil))) (.cons f .nil))
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons f .nil)) (lift02 C u) :
        (strictifyBicat C).Hom2 (.cons f .nil) (.cons f (.cons g (.cons f .nil)))) =
    (strictifyBicat C).id₂ (.cons f .nil) := by
  let S := strictifyBicat C
  let a1 : S.Hom2 (.cons f (.cons g (.cons f .nil))) (.cons f .nil) :=
    S.hcomp (lift20 C c) (S.id₂ (.cons f .nil))
  let a2 : S.Hom2 (.cons f .nil) (.cons f (.cons g (.cons f .nil))) :=
    S.hcomp (S.id₂ (.cons f .nil)) (lift02 C u)
  have hConj : C.vcomp (C.rightUnitorHom f) (C.vcomp (S.vcomp a1 a2) (C.rightUnitorInv f)) = C.id₂ f := by
    change C.vcomp (C.rightUnitorHom f) (C.vcomp (C.vcomp a1 a2) (C.rightUnitorInv f)) = C.id₂ f
    calc _ = C.vcomp
          (C.vcomp (C.rightUnitorHom f) (C.vcomp (S.hcomp (lift20 C c) (S.id₂ (.cons f .nil))) (r3Inv C f g f)))
          (C.vcomp (r3Hom C f g f) (C.vcomp (S.hcomp (S.id₂ (.cons f .nil)) (lift02 C u)) (C.rightUnitorInv f))) := by
          simp only [C.vcomp_assoc]
          rw [← C.vcomp_assoc (r3Inv C f g f), r3_inv_hom, C.id_vcomp]
      _ = C.vcomp (C.vcomp (C.leftUnitorHom f) (C.vcomp (C.hcomp c (C.id₂ f)) (C.assocInv f g f)))
            (C.vcomp (C.hcomp (C.id₂ f) u) (C.rightUnitorInv f)) := by
          rw [r3_conj_hcomp_lift20_id C c f, r3_conj_hcomp_id_lift02 C f u]
      _ = C.id₂ f := by
          simp only [C.vcomp_assoc]
          exact hTri
  have hUn := congrArg (fun t => C.vcomp (C.rightUnitorInv f) (C.vcomp t (C.rightUnitorHom f))) hConj
  simp only [C.vcomp_assoc] at hUn
  rw [← C.vcomp_assoc (C.rightUnitorInv f) (C.rightUnitorHom f), C.rightUnitor_inv_hom, C.id_vcomp,
      C.vcomp_id, C.id_vcomp, C.rightUnitor_inv_hom] at hUn
  exact hUn

/-- Naturality of `lift02` lifted from a modification `id ⇒ η • θ` in `C`. -/
theorem s2_lift02_nat_of_bicat (C : Bicategory) {x1 x2 z1 z2 : C.Obj}
    (p : C.Hom x1 x2) (q : C.Hom z1 z2)
    (u1 : C.Hom z1 x1) (v1 : C.Hom x1 z1) (u2 : C.Hom z2 x2) (v2 : C.Hom x2 z2)
    (m1 : C.Hom2 (C.id₁ x1) (C.comp₁ u1 v1)) (m2 : C.Hom2 (C.id₁ x2) (C.comp₁ u2 v2))
    (n1 : C.Hom2 (C.comp₁ u2 q) (C.comp₁ p u1))
    (n2 : C.Hom2 (C.comp₁ v2 p) (C.comp₁ q v1))
    (hNat :
      C.vcomp (C.hcomp (C.id₂ p) m1) (C.vcomp (C.rightUnitorInv p) (C.leftUnitorHom p)) =
        C.vcomp
          (C.vcomp (C.assocHom p u1 v1)
            (C.vcomp (C.hcomp n1 (C.id₂ v1))
              (C.vcomp (C.assocInv u2 q v1)
                (C.vcomp (C.hcomp (C.id₂ u2) n2) (C.assocHom u2 v2 p)))))
          (C.hcomp m2 (C.id₂ p))) :
    ((strictifyBicat C).vcomp
      ((strictifyBicat C).vcomp
        ((strictifyBicat C).hcomp (lift2 C n1) ((strictifyBicat C).id₂ (.cons v1 .nil)) :
          (strictifyBicat C).Hom2 (.cons u2 (.cons q (.cons v1 .nil))) (.cons p (.cons u1 (.cons v1 .nil))))
        ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons u2 .nil)) (lift2 C n2) :
          (strictifyBicat C).Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons u2 (.cons q (.cons v1 .nil)))))
      ((strictifyBicat C).hcomp (lift02 C m2) ((strictifyBicat C).id₂ (.cons p .nil)) :
        (strictifyBicat C).Hom2 (.cons p .nil) (.cons u2 (.cons v2 (.cons p .nil)))) :
      (strictifyBicat C).Hom2 (.cons p .nil) (.cons p (.cons u1 (.cons v1 .nil)))) =
    ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons p .nil)) (lift02 C m1) :
      (strictifyBicat C).Hom2 (.cons p .nil) (.cons p (.cons u1 (.cons v1 .nil)))) := by
  let S := strictifyBicat C
  let s1 : S.Hom2 (.cons u2 (.cons q (.cons v1 .nil))) (.cons p (.cons u1 (.cons v1 .nil))) :=
    S.hcomp (lift2 C n1) (S.id₂ (.cons v1 .nil))
  let s2 : S.Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons u2 (.cons q (.cons v1 .nil))) :=
    S.hcomp (S.id₂ (.cons u2 .nil)) (lift2 C n2)
  let s3 : S.Hom2 (.cons p .nil) (.cons u2 (.cons v2 (.cons p .nil))) :=
    S.hcomp (lift02 C m2) (S.id₂ (.cons p .nil))
  let L : S.Hom2 (.cons p .nil) (.cons p (.cons u1 (.cons v1 .nil))) := S.vcomp (S.vcomp s1 s2) s3
  let R : S.Hom2 (.cons p .nil) (.cons p (.cons u1 (.cons v1 .nil))) :=
    S.hcomp (S.id₂ (.cons p .nil)) (lift02 C m1)
  have hConj : C.vcomp (r3Hom C p u1 v1) (C.vcomp L (C.rightUnitorInv p)) =
      C.vcomp (r3Hom C p u1 v1) (C.vcomp R (C.rightUnitorInv p)) := by
    rw [r3_conj_hcomp_id_lift02 C p m1]
    have hL : C.vcomp (r3Hom C p u1 v1) (C.vcomp L (C.rightUnitorInv p)) =
        C.vcomp
          (C.vcomp (C.assocHom p u1 v1)
            (C.vcomp (C.hcomp n1 (C.id₂ v1))
              (C.vcomp (C.assocInv u2 q v1)
                (C.vcomp (C.hcomp (C.id₂ u2) n2) (C.assocHom u2 v2 p)))))
          (C.vcomp (C.hcomp m2 (C.id₂ p)) (C.leftUnitorInv p)) := by
      change C.vcomp (r3Hom C p u1 v1)
        (C.vcomp (C.vcomp (C.vcomp s1 s2) s3) (C.rightUnitorInv p)) = _
      calc _ = C.vcomp
            (C.vcomp (r3Hom C p u1 v1) (C.vcomp s1 (r3Inv C u2 q v1)))
            (C.vcomp
              (C.vcomp (r3Hom C u2 q v1) (C.vcomp s2 (r3Inv C u2 v2 p)))
              (C.vcomp (r3Hom C u2 v2 p) (C.vcomp s3 (C.rightUnitorInv p)))) := by
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r3Inv C u2 q v1), r3_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C u2 v2 p), r3_inv_hom, C.id_vcomp]
        _ = _ := by
            dsimp only [s1, s2, s3]
            rw [r3_conj_hcomp_lift2_id C v1 n1, r3_conj_hcomp_id_lift2 C u2 n2,
                r3_conj_hcomp_lift02_id C m2 p]
            simp only [C.vcomp_assoc]
    rw [hL]
    have hNat' := congrArg (fun t => C.vcomp t (C.leftUnitorInv p)) hNat
    simp only [C.vcomp_assoc] at hNat'
    rw [C.leftUnitor_hom_inv, C.vcomp_id] at hNat'
    simp only [C.vcomp_assoc]
    exact hNat'.symm
  have hUn := congrArg (fun t => C.vcomp (r3Inv C p u1 v1) (C.vcomp t (C.rightUnitorHom p))) hConj
  simp only [C.vcomp_assoc] at hUn
  rw [← C.vcomp_assoc (r3Inv C p u1 v1) (r3Hom C p u1 v1), r3_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (r3Inv C p u1 v1) (r3Hom C p u1 v1), r3_inv_hom, C.id_vcomp,
      C.rightUnitor_inv_hom, C.vcomp_id, C.vcomp_id] at hUn
  exact hUn

/-- Naturality of `lift20` lifted from a modification `θ • η ⇒ id` in `C`. -/
theorem s2_lift20_nat_of_bicat (C : Bicategory) {x1 x2 z1 z2 : C.Obj}
    (p : C.Hom x1 x2) (q : C.Hom z1 z2)
    (u1 : C.Hom z1 x1) (v1 : C.Hom x1 z1) (u2 : C.Hom z2 x2) (v2 : C.Hom x2 z2)
    (m1 : C.Hom2 (C.comp₁ u1 v1) (C.id₁ x1)) (m2 : C.Hom2 (C.comp₁ u2 v2) (C.id₁ x2))
    (n1 : C.Hom2 (C.comp₁ u2 q) (C.comp₁ p u1))
    (n2 : C.Hom2 (C.comp₁ v2 p) (C.comp₁ q v1))
    (hNat :
      C.vcomp (C.hcomp (C.id₂ p) m1)
        (C.vcomp (C.assocHom p u1 v1)
          (C.vcomp (C.hcomp n1 (C.id₂ v1))
            (C.vcomp (C.assocInv u2 q v1)
              (C.vcomp (C.hcomp (C.id₂ u2) n2) (C.assocHom u2 v2 p))))) =
        C.vcomp (C.vcomp (C.rightUnitorInv p) (C.leftUnitorHom p)) (C.hcomp m2 (C.id₂ p))) :
    ((strictifyBicat C).hcomp (lift20 C m2) ((strictifyBicat C).id₂ (.cons p .nil)) :
      (strictifyBicat C).Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons p .nil)) =
    ((strictifyBicat C).vcomp
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons p .nil)) (lift20 C m1) :
        (strictifyBicat C).Hom2 (.cons p (.cons u1 (.cons v1 .nil))) (.cons p .nil))
      ((strictifyBicat C).vcomp
        ((strictifyBicat C).hcomp (lift2 C n1) ((strictifyBicat C).id₂ (.cons v1 .nil)) :
          (strictifyBicat C).Hom2 (.cons u2 (.cons q (.cons v1 .nil))) (.cons p (.cons u1 (.cons v1 .nil))))
        ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons u2 .nil)) (lift2 C n2) :
          (strictifyBicat C).Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons u2 (.cons q (.cons v1 .nil))))) :
      (strictifyBicat C).Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons p .nil)) := by
  let S := strictifyBicat C
  let t1 : S.Hom2 (.cons p (.cons u1 (.cons v1 .nil))) (.cons p .nil) :=
    S.hcomp (S.id₂ (.cons p .nil)) (lift20 C m1)
  let t2 : S.Hom2 (.cons u2 (.cons q (.cons v1 .nil))) (.cons p (.cons u1 (.cons v1 .nil))) :=
    S.hcomp (lift2 C n1) (S.id₂ (.cons v1 .nil))
  let t3 : S.Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons u2 (.cons q (.cons v1 .nil))) :=
    S.hcomp (S.id₂ (.cons u2 .nil)) (lift2 C n2)
  let L : S.Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons p .nil) :=
    S.hcomp (lift20 C m2) (S.id₂ (.cons p .nil))
  let R : S.Hom2 (.cons u2 (.cons v2 (.cons p .nil))) (.cons p .nil) := S.vcomp t1 (S.vcomp t2 t3)
  have hConj : C.vcomp (C.rightUnitorHom p) (C.vcomp L (r3Inv C u2 v2 p)) =
      C.vcomp (C.rightUnitorHom p) (C.vcomp R (r3Inv C u2 v2 p)) := by
    rw [r3_conj_hcomp_lift20_id C m2 p]
    have hR : C.vcomp (C.rightUnitorHom p) (C.vcomp R (r3Inv C u2 v2 p)) =
        C.vcomp (C.rightUnitorHom p)
          (C.vcomp (C.hcomp (C.id₂ p) m1)
            (C.vcomp (C.assocHom p u1 v1)
              (C.vcomp (C.hcomp n1 (C.id₂ v1))
                (C.vcomp (C.assocInv u2 q v1)
                  (C.hcomp (C.id₂ u2) n2))))) := by
      change C.vcomp (C.rightUnitorHom p)
        (C.vcomp (C.vcomp t1 (C.vcomp t2 t3)) (r3Inv C u2 v2 p)) = _
      calc _ = C.vcomp
            (C.vcomp (C.rightUnitorHom p) (C.vcomp t1 (r3Inv C p u1 v1)))
            (C.vcomp
              (C.vcomp (r3Hom C p u1 v1) (C.vcomp t2 (r3Inv C u2 q v1)))
              (C.vcomp (r3Hom C u2 q v1) (C.vcomp t3 (r3Inv C u2 v2 p)))) := by
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r3Inv C p u1 v1), r3_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C u2 q v1), r3_inv_hom, C.id_vcomp]
        _ = _ := by
            dsimp only [t1, t2, t3]
            rw [r3_conj_hcomp_id_lift20 C p m1, r3_conj_hcomp_lift2_id C v1 n1,
                r3_conj_hcomp_id_lift2 C u2 n2]
            simp only [C.vcomp_assoc]
    rw [hR]
    have hNat' := congrArg (fun t => C.vcomp (C.rightUnitorHom p) (C.vcomp t (C.assocInv u2 v2 p))) hNat
    simp only [C.vcomp_assoc] at hNat'
    rw [C.assoc_hom_inv, C.vcomp_id,
        ← C.vcomp_assoc (C.rightUnitorHom p) (C.rightUnitorInv p), C.rightUnitor_hom_inv, C.id_vcomp] at hNat'
    exact hNat'.symm
  have hUn := congrArg (fun t => C.vcomp (C.rightUnitorInv p) (C.vcomp t (r3Hom C u2 v2 p))) hConj
  simp only [C.vcomp_assoc] at hUn
  rw [← C.vcomp_assoc (C.rightUnitorInv p) (C.rightUnitorHom p), C.rightUnitor_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.rightUnitorInv p) (C.rightUnitorHom p), C.rightUnitor_inv_hom, C.id_vcomp,
      r3_inv_hom, C.vcomp_id, C.vcomp_id] at hUn
  exact hUn

/-- Bundled strict 2-categorical adjoint equivalence data in `PsNat2Cat A B`. -/
structure S2PsNatAdj {A B : Strict2Cat} {F G : Strict2Functor A B}
    (to : Strict2PsNat F G) (inv : Strict2PsNat G F) where
  unitHom : Strict2Mod (Strict2PsNat.id F) (inv.vcomp to)
  unitInv : Strict2Mod (inv.vcomp to) (Strict2PsNat.id F)
  unit_inv_hom : Strict2Mod.vcomp unitInv unitHom = Strict2Mod.id (Strict2PsNat.id F)
  unit_hom_inv : Strict2Mod.vcomp unitHom unitInv = Strict2Mod.id (inv.vcomp to)
  counitHom : Strict2Mod (to.vcomp inv) (Strict2PsNat.id G)
  counitInv : Strict2Mod (Strict2PsNat.id G) (to.vcomp inv)
  counit_inv_hom : Strict2Mod.vcomp counitInv counitHom = Strict2Mod.id (to.vcomp inv)
  counit_hom_inv : Strict2Mod.vcomp counitHom counitInv = Strict2Mod.id (Strict2PsNat.id G)
  triL : ∀ x : A.Obj,
    B.vcomp (B.eqToHom₂ (B.id_comp₁ (to.app x)))
      (B.vcomp (B.hcomp (counitHom.app x) (B.id₂ (to.app x)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (to.app x) (inv.app x) (to.app x)).symm)
          (B.vcomp (B.hcomp (B.id₂ (to.app x)) (unitHom.app x))
            (B.eqToHom₂ (B.comp₁_id (to.app x)).symm)))) = B.id₂ (to.app x)

/-- Lift a `PseudonaturalAdjointEquiv P Q` directly to `S2PsNatAdj (strictifyPsNat e.toFun) (strictifyPsNat e.invFun)`. -/
def strictifyPsNat_adjEquiv {A B : Bicategory} {P Q : Pseudofunctor A B}
    (e : PseudonaturalAdjointEquiv P Q) :
    S2PsNatAdj (strictifyPsNat e.toFun) (strictifyPsNat e.invFun) := by
  let S := strictifyBicat B
  let to := strictifyPsNat e.toFun
  let inv := strictifyPsNat e.invFun
  let uHom : Strict2Mod (Strict2PsNat.id (strictifyMap P)) (inv.vcomp to) :=
    Strict2Mod.mkBicatPath
      (fun x => lift02 B (e.unit.hom.app x))
      (fun {x y} α => by
        have h1 := s2_psnat_vcomp_natHom inv to (.cons α .nil)
        have hId : (Strict2PsNat.id (strictifyMap P)).natHom (.cons α .nil) =
            S.eqToHom₂ ((S.id_comp₁ _).trans (S.comp₁_id _).symm) := rfl
        rw [h1, hId, strictifyPsNat_natHom_single e.toFun α, strictifyPsNat_natHom_single e.invFun α]
        let s1 : S.Hom2 (.cons (e.invFun.app y) (.cons (Q.mapHom α) (.cons (e.toFun.app x) .nil))) (.cons (P.mapHom α) (.cons (e.invFun.app x) (.cons (e.toFun.app x) .nil))) :=
          S.hcomp (lift2 B (e.invFun.natHom α)) (S.id₂ (.cons (e.toFun.app x) .nil))
        let s2 : S.Hom2 (.cons (e.invFun.app y) (.cons (e.toFun.app y) (.cons (P.mapHom α) .nil))) (.cons (e.invFun.app y) (.cons (Q.mapHom α) (.cons (e.toFun.app x) .nil))) :=
          S.hcomp (S.id₂ (.cons (e.invFun.app y) .nil)) (lift2 B (e.toFun.natHom α))
        let s3 : S.Hom2 (.cons (P.mapHom α) .nil) (.cons (e.invFun.app y) (.cons (e.toFun.app y) (.cons (P.mapHom α) .nil))) :=
          S.hcomp (lift02 B (e.unit.hom.app y)) (S.id₂ (.cons (P.mapHom α) .nil))
        let sR : S.Hom2 (.cons (P.mapHom α) .nil) (.cons (P.mapHom α) (.cons (e.invFun.app x) (.cons (e.toFun.app x) .nil))) :=
          S.hcomp (S.id₂ (.cons (P.mapHom α) .nil)) (lift02 B (e.unit.hom.app x))
        change S.vcomp (S.vcomp (S.id₂ _) (S.vcomp s1 (S.vcomp (S.id₂ _) (S.vcomp s2 (S.id₂ _))))) s3 =
          S.vcomp sR (S.id₂ _)
        rw [S.id_vcomp, S.id_vcomp, S.vcomp_id, S.vcomp_id]
        exact s2_lift02_nat_of_bicat B (P.mapHom α) (Q.mapHom α)
          (e.invFun.app x) (e.toFun.app x) (e.invFun.app y) (e.toFun.app y)
          (e.unit.hom.app x) (e.unit.hom.app y)
          (e.invFun.natHom α) (e.toFun.natHom α) (e.unit.hom.naturality α))
  let uInv : Strict2Mod (inv.vcomp to) (Strict2PsNat.id (strictifyMap P)) :=
    Strict2Mod.invOfPointwise uHom
      (fun x => lift20 B (e.unit.inv.app x))
      (fun x => lift20_lift02 B (e.unit.hom.app x) (e.unit.inv.app x) (e.unit.inv_hom x))
      (fun x => lift02_lift20 B (e.unit.hom.app x) (e.unit.inv.app x) (e.unit.hom_inv x))
  let cHom : Strict2Mod (to.vcomp inv) (Strict2PsNat.id (strictifyMap Q)) :=
    Strict2Mod.mkBicatPath
      (fun x => lift20 B (e.counit.hom.app x))
      (fun {x y} α => by
        have h1 := s2_psnat_vcomp_natHom to inv (.cons α .nil)
        have hId : (Strict2PsNat.id (strictifyMap Q)).natHom (.cons α .nil) =
            S.eqToHom₂ ((S.id_comp₁ _).trans (S.comp₁_id _).symm) := rfl
        rw [h1, hId, strictifyPsNat_natHom_single e.toFun α, strictifyPsNat_natHom_single e.invFun α]
        let tL : S.Hom2 (.cons (e.toFun.app y) (.cons (e.invFun.app y) (.cons (Q.mapHom α) .nil))) (.cons (Q.mapHom α) .nil) :=
          S.hcomp (lift20 B (e.counit.hom.app y)) (S.id₂ (.cons (Q.mapHom α) .nil))
        let t1 : S.Hom2 (.cons (Q.mapHom α) (.cons (e.toFun.app x) (.cons (e.invFun.app x) .nil))) (.cons (Q.mapHom α) .nil) :=
          S.hcomp (S.id₂ (.cons (Q.mapHom α) .nil)) (lift20 B (e.counit.hom.app x))
        let t2 : S.Hom2 (.cons (e.toFun.app y) (.cons (P.mapHom α) (.cons (e.invFun.app x) .nil))) (.cons (Q.mapHom α) (.cons (e.toFun.app x) (.cons (e.invFun.app x) .nil))) :=
          S.hcomp (lift2 B (e.toFun.natHom α)) (S.id₂ (.cons (e.invFun.app x) .nil))
        let t3 : S.Hom2 (.cons (e.toFun.app y) (.cons (e.invFun.app y) (.cons (Q.mapHom α) .nil))) (.cons (e.toFun.app y) (.cons (P.mapHom α) (.cons (e.invFun.app x) .nil))) :=
          S.hcomp (S.id₂ (.cons (e.toFun.app y) .nil)) (lift2 B (e.invFun.natHom α))
        change S.vcomp (S.id₂ _) tL = S.vcomp t1 (S.vcomp (S.id₂ _) (S.vcomp t2 (S.vcomp (S.id₂ _) (S.vcomp t3 (S.id₂ _)))))
        rw [S.id_vcomp, S.id_vcomp, S.id_vcomp, S.vcomp_id]
        exact s2_lift20_nat_of_bicat B (Q.mapHom α) (P.mapHom α)
          (e.toFun.app x) (e.invFun.app x) (e.toFun.app y) (e.invFun.app y)
          (e.counit.hom.app x) (e.counit.hom.app y)
          (e.toFun.natHom α) (e.invFun.natHom α) (e.counit.hom.naturality α))
  let cInv : Strict2Mod (Strict2PsNat.id (strictifyMap Q)) (to.vcomp inv) :=
    Strict2Mod.invOfPointwise cHom
      (fun x => lift02 B (e.counit.inv.app x))
      (fun x => lift02_lift20 B (e.counit.inv.app x) (e.counit.hom.app x) (e.counit.inv_hom x))
      (fun x => lift20_lift02 B (e.counit.inv.app x) (e.counit.hom.app x) (e.counit.hom_inv x))
  exact {
    unitHom := uHom
    unitInv := uInv
    unit_inv_hom := Strict2Mod.ext fun x =>
      lift20_lift02 B (e.unit.hom.app x) (e.unit.inv.app x) (e.unit.inv_hom x)
    unit_hom_inv := Strict2Mod.ext fun x =>
      lift02_lift20 B (e.unit.hom.app x) (e.unit.inv.app x) (e.unit.hom_inv x)
    counitHom := cHom
    counitInv := cInv
    counit_inv_hom := Strict2Mod.ext fun x =>
      lift02_lift20 B (e.counit.inv.app x) (e.counit.hom.app x) (e.counit.inv_hom x)
    counit_hom_inv := Strict2Mod.ext fun x =>
      lift20_lift02 B (e.counit.inv.app x) (e.counit.hom.app x) (e.counit.hom_inv x)
    triL := fun x => by
      let a1 : S.Hom2 (.cons (e.toFun.app x) (.cons (e.invFun.app x) (.cons (e.toFun.app x) .nil))) (.cons (e.toFun.app x) .nil) :=
        S.hcomp (lift20 B (e.counit.hom.app x)) (S.id₂ (.cons (e.toFun.app x) .nil))
      let a2 : S.Hom2 (.cons (e.toFun.app x) .nil) (.cons (e.toFun.app x) (.cons (e.invFun.app x) (.cons (e.toFun.app x) .nil))) :=
        S.hcomp (S.id₂ (.cons (e.toFun.app x) .nil)) (lift02 B (e.unit.hom.app x))
      change S.vcomp (S.id₂ _) (S.vcomp a1 (S.vcomp (S.id₂ _) (S.vcomp a2 (S.id₂ _)))) = S.id₂ (.cons (e.toFun.app x) .nil)
      rw [S.id_vcomp, S.id_vcomp, S.vcomp_id]
      exact s2_triL_of_bicat B (e.toFun.app x) (e.invFun.app x)
        (e.unit.hom.app x) (e.counit.hom.app x) (e.triangle_left x)
  }

end StrictAdjLift

/-! ### Section B.1d: Abstract Adjoint-Equivalence Lifting to `Diag2Cell` and `st T` -/

section DiagAdjLift

/-- Convert `S2PsNatAdj` to `BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat A B))`. -/
def S2PsNatAdj.toBicatAdjEquiv {A B : Strict2Cat} {F G : Strict2Functor A B}
    {to : Strict2PsNat F G} {inv : Strict2PsNat G F} (e : S2PsNatAdj to inv) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat A B)) to :=
  BicatAdjEquiv.mkOfTriL (C := Bicategory.ofStrict2Cat (PsNat2Cat A B))
    inv e.unitHom e.unitInv e.unit_inv_hom e.unit_hom_inv
    e.counitHom e.counitInv e.counit_inv_hom e.counit_hom_inv
    (Strict2Mod.ext fun x => by
      dsimp only [Bicategory.ofStrict2Cat, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id]
      repeat erw [PsNat2Cat_eqToHom₂_app]
      exact e.triL x)

/-- `strictifyMapIdTo B` is an adjoint equivalence in `PsNat2Cat` with inverse `strictifyMapIdFrom B`. -/
def strictifyMapId_adjEquiv (B : Bicategory) :
    BicatAdjEquiv
      (Bicategory.ofStrict2Cat (PsNat2Cat (strictifyBicat B) (strictifyBicat B)))
      (strictifyMapIdTo B) := by
  let S := strictifyBicat B
  let F := strictifyMap (Pseudofunctor.id B)
  let G := Strict2Functor.id S
  let to := strictifyMapIdTo B
  let inv := strictifyMapIdFrom B
  let uHom : Strict2Mod (Strict2PsNat.id F) (inv.vcomp to) :=
    Strict2Mod.mkBicatPath (fun x => S.id₂ .nil) (fun {x y} α => by
      have h1 := s2_psnat_vcomp_natHom inv to (.cons α .nil)
      rw [h1]
      have hTo : to.natHom (.cons α .nil) = S.eqToHom₂ ((BicatPath1.map_id (.cons α .nil)).trans (BicatPath1.append_nil _).symm) := rfl
      have hInv : inv.natHom (.cons α .nil) = S.eqToHom₂ ((BicatPath1.map_id (.cons α .nil)).trans (BicatPath1.append_nil _).symm).symm := rfl
      have hId : (Strict2PsNat.id F).natHom (.cons α .nil) = S.eqToHom₂ ((S.id_comp₁ _).trans (S.comp₁_id _).symm) := rfl
      rw [hTo, hInv, hId]
      repeat erw [(strictifyBicat B).hcomp_id]
      repeat erw [(strictifyBicat B).vcomp_id]
      repeat erw [(strictifyBicat B).id_vcomp]
      repeat erw [s2_eqToHom₂_vcomp_assoc (strictifyBicat B)]
      repeat erw [s2_eqToHom₂_vcomp_left (strictifyBicat B)]
      rfl)
  let uInv : Strict2Mod (inv.vcomp to) (Strict2PsNat.id F) :=
    Strict2Mod.invOfPointwise uHom (fun x => S.id₂ .nil) (fun x => S.id_vcomp _) (fun x => S.id_vcomp _)
  let cHom : Strict2Mod (to.vcomp inv) (Strict2PsNat.id G) :=
    Strict2Mod.mkBicatPath (fun x => S.id₂ .nil) (fun {x y} α => by
      have h1 := s2_psnat_vcomp_natHom to inv (.cons α .nil)
      rw [h1]
      have hTo : to.natHom (.cons α .nil) = S.eqToHom₂ ((BicatPath1.map_id (.cons α .nil)).trans (BicatPath1.append_nil _).symm) := rfl
      have hInv : inv.natHom (.cons α .nil) = S.eqToHom₂ ((BicatPath1.map_id (.cons α .nil)).trans (BicatPath1.append_nil _).symm).symm := rfl
      have hId : (Strict2PsNat.id G).natHom (.cons α .nil) = S.eqToHom₂ ((S.id_comp₁ _).trans (S.comp₁_id _).symm) := rfl
      rw [hTo, hInv, hId]
      repeat erw [(strictifyBicat B).hcomp_id]
      repeat erw [(strictifyBicat B).vcomp_id]
      repeat erw [(strictifyBicat B).id_vcomp]
      repeat erw [s2_eqToHom₂_vcomp_assoc (strictifyBicat B)]
      repeat erw [s2_eqToHom₂_vcomp_left (strictifyBicat B)]
      rfl)
  let cInv : Strict2Mod (Strict2PsNat.id G) (to.vcomp inv) :=
    Strict2Mod.invOfPointwise cHom (fun x => S.id₂ .nil) (fun x => S.id_vcomp _) (fun x => S.id_vcomp _)
  exact (S2PsNatAdj.toBicatAdjEquiv {
    unitHom := uHom
    unitInv := uInv
    unit_inv_hom := Strict2Mod.ext fun x => S.id_vcomp _
    unit_hom_inv := Strict2Mod.ext fun x => S.id_vcomp _
    counitHom := cHom
    counitInv := cInv
    counit_inv_hom := Strict2Mod.ext fun x => S.id_vcomp _
    counit_hom_inv := Strict2Mod.ext fun x => S.id_vcomp _
    triL := fun x => by
      have hu : uHom.app x = (strictifyBicat B).id₂ .nil := rfl
      have hc : cHom.app x = (strictifyBicat B).id₂ .nil := rfl
      rw [hu, hc]
      repeat erw [(strictifyBicat B).hcomp_id]
      repeat erw [(strictifyBicat B).vcomp_id]
      repeat erw [(strictifyBicat B).id_vcomp]
      repeat erw [s2_eqToHom₂_vcomp_assoc (strictifyBicat B)]
      repeat erw [s2_eqToHom₂_vcomp_left (strictifyBicat B)]
      exact s2_eqToHom₂_eq_id_close (strictifyBicat B) _
  })

/-- Build an inverse `Diag3Cell η θ` from pointwise inverses of a `Diag3Cell θ η`. -/
def Diag3Cell.invOfPointwise {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ η : Diag2Cell F G} (Γ : Diag3Cell θ η)
    (invApp : ∀ z : Δ.I, Strict2Mod (η.app z) (θ.app z))
    (hInvHom : ∀ z : Δ.I, (invApp z).vcomp (Γ.app z) = Strict2Mod.id (θ.app z))
    (hHomInv : ∀ z : Δ.I, (Γ.app z).vcomp (invApp z) = Strict2Mod.id (η.app z)) :
    Diag3Cell η θ where
  app := invApp
  pert {z' z} k := by
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    have hL : C.vcomp (C.hcomp ((invApp z').whiskerR (Δ.D a k)) (Strict2Mod.id (F.nat k)))
        (C.hcomp ((Γ.app z').whiskerR (Δ.D a k)) (Strict2Mod.id (F.nat k))) =
        C.id₂ (((θ.app z').whiskerR (Δ.D a k)).vcomp (F.nat k)) := by
      rw [C.interchange]
      exact Strict2Mod.ext fun x => by
        dsimp only [C, PsNat2Cat, Strict2Mod.hcomp, Strict2Mod.vcomp, Strict2Mod.whiskerR, Strict2Mod.id]
        have h1 : (Δ.K b z').vcomp ((invApp z').app ((Δ.D a k).mapObj x))
            ((Γ.app z').app ((Δ.D a k).mapObj x)) = (Δ.K b z').id₂ _ :=
          congrArg (fun m => m.app ((Δ.D a k).mapObj x)) (hInvHom z')
        erw [h1, (Δ.K b z').id_vcomp, (Δ.K b z').hcomp_id]; rfl
    have hR : C.vcomp (C.hcomp (Strict2Mod.id (G.nat k)) ((Γ.app z).whiskerL (Δ.D b k)))
        (C.hcomp (Strict2Mod.id (G.nat k)) ((invApp z).whiskerL (Δ.D b k))) =
        C.id₂ ((G.nat k).vcomp ((η.app z).whiskerL (Δ.D b k))) := by
      rw [C.interchange]
      exact Strict2Mod.ext fun x => by
        dsimp only [C, PsNat2Cat, Strict2Mod.hcomp, Strict2Mod.vcomp, Strict2Mod.whiskerL, Strict2Mod.id]
        have h1 : (Δ.K b z).vcomp ((Γ.app z).app x) ((invApp z).app x) = (Δ.K b z).id₂ _ :=
          congrArg (fun m => m.app x) (hHomInv z)
        erw [← (Δ.D b k).map_vcomp, h1, (Δ.D b k).map_id₂, (Δ.K b z').id_vcomp, (Δ.K b z').hcomp_id]; rfl
    have h0 := congrArg (fun t => C.vcomp (C.hcomp ((invApp z').whiskerR (Δ.D a k)) (Strict2Mod.id (F.nat k)))
      (C.vcomp t (C.hcomp (Strict2Mod.id (G.nat k)) ((invApp z).whiskerL (Δ.D b k))))) (Γ.pert k)
    repeat erw [C.vcomp_assoc] at h0
    erw [← C.vcomp_assoc (C.hcomp ((invApp z').whiskerR (Δ.D a k)) _), hL, C.id_vcomp] at h0
    erw [hR, C.vcomp_id] at h0
    exact h0.symm

/-- Right whiskering by a 1-cell `f : a → b` in a `GrayCategory` as a `Strict2Functor`. -/
def GrayCategory.whiskerRFunctor (G : GrayCategory) {a b c : G.Obj} (f : (G.hom a b).Obj) :
    Strict2Functor (G.hom b c) (G.hom a c) where
  mapObj g := G.comp₁ g f
  mapHom α := G.whiskerR₂ α f
  mapHom2 Φ := G.whiskerR₃ Φ f
  map_id₁ g := G.whiskerR₂_id g f
  map_comp₁ α₂ α₁ := G.whiskerR₂_comp α₂ α₁ f
  map_id₂ α := G.whiskerR₃_id α f
  map_vcomp Φ₂ Φ₁ := G.whiskerR₃_vcomp Φ₂ Φ₁ f
  map_hcomp Ψ Φ := by
    have h := congrArg (fun w => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp _ _ f).symm) w)
      (G.whiskerR₃_hcomp Ψ Φ f)
    rw [← (G.hom a c).vcomp_assoc, s2_eqToHom₂_symm_left (G.hom a c), (G.hom a c).id_vcomp] at h
    exact h

/-- Left whiskering by a 1-cell `g : b → c` in a `GrayCategory` as a `Strict2Functor`. -/
def GrayCategory.whiskerLFunctor (G : GrayCategory) {a b c : G.Obj} (g : (G.hom b c).Obj) :
    Strict2Functor (G.hom a b) (G.hom a c) where
  mapObj f := G.comp₁ g f
  mapHom α := G.whiskerL₂ g α
  mapHom2 Φ := G.whiskerL₃ g Φ
  map_id₁ f := G.whiskerL₂_id g f
  map_comp₁ α₂ α₁ := G.whiskerL₂_comp g α₂ α₁
  map_id₂ α := G.whiskerL₃_id g α
  map_vcomp Φ₂ Φ₁ := G.whiskerL₃_vcomp g Φ₂ Φ₁
  map_hcomp Ψ Φ := by
    have h := congrArg (fun w => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g _ _).symm) w)
      (G.whiskerL₃_hcomp g Ψ Φ)
    rw [← (G.hom a c).vcomp_assoc, s2_eqToHom₂_symm_left (G.hom a c), (G.hom a c).id_vcomp] at h
    exact h

private theorem diagGray_eqToHom₂_app {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ₁ θ₂ : Diag2Cell F G} (h : θ₁ = θ₂) (z : Δ.I) :
    (((diagramGray Δ).hom a b).eqToHom₂ h).app z =
      (PsNat2Cat (Δ.K a z) (Δ.K b z)).eqToHom₂ (congrArg (fun t => t.app z) h) := by
  cases h; rfl

private theorem st_eqToHom₂_val (T : GPSTricategory) {a b : T.Obj} {p q : Path₁ T a b}
    {θ₁ θ₂ : ((st T).hom a b).Hom p q} (h : θ₁ = θ₂) :
    ((st T).hom a b).eqToHom₂ h =
      ((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ (congrArg Subtype.val h) := by
  cases h; rfl

/-- Transport a `BicatAdjEquiv` in a `Strict2Cat` along source/target equalities. -/
def BicatAdjEquiv.s2Transport {S : Strict2Cat} {x x' y y' : S.Obj}
    (h₁ : x' = x) (h₂ : y' = y) {f : S.Hom x y}
    (e : BicatAdjEquiv (Bicategory.ofStrict2Cat S) f) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat S) (s2TransportHom S h₁ h₂ f) := by
  cases h₁; cases h₂; exact e

private def diag2Cell_mkAdj_nat {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (θ : Diag2Cell F G)
    (e : ∀ z : Δ.I, BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat (Δ.K a z) (Δ.K b z))) (θ.app z))
    {z' z : Δ.I} (k : Δ.E z' z) :
    Strict2Mod ((F.nat k).vcomp (((e z).inv).whiskerL (Δ.D b k)))
      ((((e z').inv).whiskerR (Δ.D a k)).vcomp (G.nat k)) :=
  let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
  let t' := (θ.app z').whiskerR (Δ.D a k)
  let i' := ((e z').inv).whiskerR (Δ.D a k)
  let t := (θ.app z).whiskerL (Δ.D b k)
  let i := ((e z).inv).whiskerL (Δ.D b k)
  let f := F.nat k
  let g := G.nat k
  let u' : C.Hom2 (Strict2PsNat.id _) (i'.vcomp t') :=
    C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (e z').inv (θ.app z') (Δ.D a k)))
      (C.vcomp ((e z').unitHom.whiskerR (Δ.D a k))
        (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)).symm))
  let c : C.Hom2 (t.vcomp i) (Strict2PsNat.id _) :=
    C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)))
      (C.vcomp ((e z).counitHom.whiskerL (Δ.D b k))
        (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (e z).inv).symm))
  let p1 : f.vcomp i = (Strict2PsNat.id _).vcomp (f.vcomp i) := (C.id_comp₁ _).symm
  let p2 : (i'.vcomp t').vcomp (f.vcomp i) = i'.vcomp ((t'.vcomp f).vcomp i) :=
    (C.assoc₁ i' t' (f.vcomp i)).trans (congrArg (C.comp₁ i') (C.assoc₁ t' f i).symm)
  let p3 : i'.vcomp ((g.vcomp t).vcomp i) = (i'.vcomp g).vcomp (t.vcomp i) :=
    (congrArg (C.comp₁ i') (C.assoc₁ g t i)).trans (C.assoc₁ i' g (t.vcomp i)).symm
  let p4 : (i'.vcomp g).vcomp (Strict2PsNat.id _) = i'.vcomp g := C.comp₁_id _
  C.vcomp (C.eqToHom₂ p4)
    (C.vcomp (C.hcomp (C.id₂ (i'.vcomp g)) c)
      (C.vcomp (C.eqToHom₂ p3)
        (C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (θ.natInv k) (C.id₂ i)))
          (C.vcomp (C.eqToHom₂ p2)
            (C.vcomp (C.hcomp u' (C.id₂ (f.vcomp i)))
              (C.eqToHom₂ p1))))))

private def diag2Cell_mkAdj_natInv {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (θ : Diag2Cell F G)
    (e : ∀ z : Δ.I, BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat (Δ.K a z) (Δ.K b z))) (θ.app z))
    {z' z : Δ.I} (k : Δ.E z' z) :
    Strict2Mod ((((e z').inv).whiskerR (Δ.D a k)).vcomp (G.nat k))
      ((F.nat k).vcomp (((e z).inv).whiskerL (Δ.D b k))) :=
  let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
  let t' := (θ.app z').whiskerR (Δ.D a k)
  let i' := ((e z').inv).whiskerR (Δ.D a k)
  let t := (θ.app z).whiskerL (Δ.D b k)
  let i := ((e z).inv).whiskerL (Δ.D b k)
  let f := F.nat k
  let g := G.nat k
  let u'Inv : C.Hom2 (i'.vcomp t') (Strict2PsNat.id _) :=
    C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)))
      (C.vcomp ((e z').unitInv.whiskerR (Δ.D a k))
        (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (e z').inv (θ.app z') (Δ.D a k)).symm))
  let cInv : C.Hom2 (Strict2PsNat.id _) (t.vcomp i) :=
    C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (e z).inv))
      (C.vcomp ((e z).counitInv.whiskerL (Δ.D b k))
        (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)).symm))
  let p1 : f.vcomp i = (Strict2PsNat.id _).vcomp (f.vcomp i) := (C.id_comp₁ _).symm
  let p2 : (i'.vcomp t').vcomp (f.vcomp i) = i'.vcomp ((t'.vcomp f).vcomp i) :=
    (C.assoc₁ i' t' (f.vcomp i)).trans (congrArg (C.comp₁ i') (C.assoc₁ t' f i).symm)
  let p3 : i'.vcomp ((g.vcomp t).vcomp i) = (i'.vcomp g).vcomp (t.vcomp i) :=
    (congrArg (C.comp₁ i') (C.assoc₁ g t i)).trans (C.assoc₁ i' g (t.vcomp i)).symm
  let p4 : (i'.vcomp g).vcomp (Strict2PsNat.id _) = i'.vcomp g := C.comp₁_id _
  C.vcomp (C.eqToHom₂ p1.symm)
    (C.vcomp (C.hcomp u'Inv (C.id₂ (f.vcomp i)))
      (C.vcomp (C.eqToHom₂ p2.symm)
        (C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (θ.nat k) (C.id₂ i)))
          (C.vcomp (C.eqToHom₂ p3.symm)
            (C.vcomp (C.hcomp (C.id₂ (i'.vcomp g)) cInv)
              (C.eqToHom₂ p4.symm))))))

private def diag2Cell_mkAdj_inv {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (θ : Diag2Cell F G)
    (e : ∀ z : Δ.I, BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat (Δ.K a z) (Δ.K b z))) (θ.app z)) :
    Diag2Cell G F where
  app z := (e z).inv
  nat {z' z} k := diag2Cell_mkAdj_nat θ e k
  natInv {z' z} k := diag2Cell_mkAdj_natInv θ e k
  nat_inv_hom {z' z} k := by
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    have hu' : C.vcomp
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)))
          (C.vcomp ((e z').unitInv.whiskerR (Δ.D a k))
            (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (e z').inv (θ.app z') (Δ.D a k)).symm)))
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (e z').inv (θ.app z') (Δ.D a k)))
          (C.vcomp ((e z').unitHom.whiskerR (Δ.D a k))
            (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)).symm))) = C.id₂ _ := by
      exact Strict2Mod.ext fun x => by
        dsimp only [C, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.whiskerR, Strict2Mod.id]
        repeat erw [PsNat2Cat_eqToHom₂_app]
        have h1 : (Δ.K b z').vcomp ((e z').unitInv.app ((Δ.D a k).mapObj x))
            ((e z').unitHom.app ((Δ.D a k).mapObj x)) = (Δ.K b z').id₂ _ :=
          congrArg (fun m => m.app ((Δ.D a k).mapObj x)) (e z').unit_inv_hom
        repeat erw [(Δ.K b z').vcomp_assoc]
        repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K b z')]
        repeat erw [s2_eqToHom₂_eq_id_close (Δ.K b z')]
        repeat erw [(Δ.K b z').id_vcomp]
        repeat erw [(Δ.K b z').vcomp_id]
        exact h1
    have hc : C.vcomp
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (e z).inv))
          (C.vcomp ((e z).counitInv.whiskerL (Δ.D b k))
            (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)).symm)))
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)))
          (C.vcomp ((e z).counitHom.whiskerL (Δ.D b k))
            (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (e z).inv).symm))) = C.id₂ _ := by
      exact Strict2Mod.ext fun x => by
        dsimp only [C, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.whiskerL, Strict2Mod.id]
        repeat erw [PsNat2Cat_eqToHom₂_app]
        have h1 : (Δ.K b z).vcomp ((e z).counitInv.app x) ((e z).counitHom.app x) = (Δ.K b z).id₂ _ :=
          congrArg (fun m => m.app x) (e z).counit_inv_hom
        repeat erw [(Δ.K b z').vcomp_assoc]
        repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K b z')]
        repeat erw [s2_eqToHom₂_eq_id_close (Δ.K b z')]
        repeat erw [(Δ.K b z').id_vcomp]
        repeat erw [(Δ.K b z').vcomp_id]
        erw [← (Δ.K b z').vcomp_assoc ((Δ.D b k).mapHom2 _), ← (Δ.D b k).map_vcomp, h1, (Δ.D b k).map_id₂, (Δ.K b z').id_vcomp, s2_eqToHom₂_vcomp_left (Δ.K b z')]
        exact s2_eqToHom₂_eq_id_close (Δ.K b z') _
    change C.vcomp (diag2Cell_mkAdj_natInv θ e k) (diag2Cell_mkAdj_nat θ e k) = C.id₂ _
    dsimp only [diag2Cell_mkAdj_natInv, diag2Cell_mkAdj_nat]
    repeat erw [C.vcomp_assoc]
    erw [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
    erw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ _ (G.nat k))) _), C.interchange, C.id_vcomp, hc, C.hcomp_id, C.id_vcomp]
    erw [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
    have hθ : C.vcomp (θ.nat k) (θ.natInv k) = C.id₂ _ := θ.nat_hom_inv k
    erw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (C.hcomp (θ.nat k) _)), C.interchange, C.id_vcomp,
         C.interchange, hθ, C.id_vcomp, C.hcomp_id, C.hcomp_id, C.id_vcomp]
    erw [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
    erw [← C.vcomp_assoc (C.hcomp _ (C.id₂ _)), C.interchange, C.id_vcomp, hu', C.hcomp_id, C.id_vcomp]
    erw [s2_eqToHom₂_vcomp_left C]; exact s2_eqToHom₂_eq_id_close C _
  nat_hom_inv {z' z} k := by
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    have hu' : C.vcomp
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (e z').inv (θ.app z') (Δ.D a k)))
          (C.vcomp ((e z').unitHom.whiskerR (Δ.D a k))
            (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)).symm)))
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)))
          (C.vcomp ((e z').unitInv.whiskerR (Δ.D a k))
            (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (e z').inv (θ.app z') (Δ.D a k)).symm))) = C.id₂ _ := by
      exact Strict2Mod.ext fun x => by
        dsimp only [C, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.whiskerR, Strict2Mod.id]
        repeat erw [PsNat2Cat_eqToHom₂_app]
        have h1 : (Δ.K b z').vcomp ((e z').unitHom.app ((Δ.D a k).mapObj x))
            ((e z').unitInv.app ((Δ.D a k).mapObj x)) = (Δ.K b z').id₂ _ :=
          congrArg (fun m => m.app ((Δ.D a k).mapObj x)) (e z').unit_hom_inv
        repeat erw [(Δ.K b z').vcomp_assoc]
        repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K b z')]
        repeat erw [s2_eqToHom₂_eq_id_close (Δ.K b z')]
        repeat erw [(Δ.K b z').id_vcomp]
        repeat erw [(Δ.K b z').vcomp_id]
        exact h1
    have hc : C.vcomp
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)))
          (C.vcomp ((e z).counitHom.whiskerL (Δ.D b k))
            (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (e z).inv).symm)))
        (C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (e z).inv))
          (C.vcomp ((e z).counitInv.whiskerL (Δ.D b k))
            (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)).symm))) = C.id₂ _ := by
      exact Strict2Mod.ext fun x => by
        dsimp only [C, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.whiskerL, Strict2Mod.id]
        repeat erw [PsNat2Cat_eqToHom₂_app]
        have h1 : (Δ.K b z).vcomp ((e z).counitHom.app x) ((e z).counitInv.app x) = (Δ.K b z).id₂ _ :=
          congrArg (fun m => m.app x) (e z).counit_hom_inv
        repeat erw [(Δ.K b z').vcomp_assoc]
        repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K b z')]
        repeat erw [s2_eqToHom₂_eq_id_close (Δ.K b z')]
        repeat erw [(Δ.K b z').id_vcomp]
        repeat erw [(Δ.K b z').vcomp_id]
        erw [← (Δ.K b z').vcomp_assoc ((Δ.D b k).mapHom2 _), ← (Δ.D b k).map_vcomp, h1, (Δ.D b k).map_id₂, (Δ.K b z').id_vcomp, s2_eqToHom₂_vcomp_left (Δ.K b z')]
        exact s2_eqToHom₂_eq_id_close (Δ.K b z') _
    change C.vcomp (diag2Cell_mkAdj_nat θ e k) (diag2Cell_mkAdj_natInv θ e k) = C.id₂ _
    dsimp only [diag2Cell_mkAdj_natInv, diag2Cell_mkAdj_nat]
    repeat erw [C.vcomp_assoc]
    erw [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
    erw [← C.vcomp_assoc (C.hcomp _ (C.id₂ _)), C.interchange, C.id_vcomp, hu', C.hcomp_id, C.id_vcomp]
    erw [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
    have hθ : C.vcomp (θ.natInv k) (θ.nat k) = C.id₂ _ := θ.nat_inv_hom k
    erw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (C.hcomp (θ.natInv k) _)), C.interchange, C.id_vcomp,
         C.interchange, hθ, C.id_vcomp, C.hcomp_id, C.hcomp_id, C.id_vcomp]
    erw [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
    erw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ _ (G.nat k))) _), C.interchange, C.id_vcomp, hc, C.hcomp_id, C.id_vcomp]
    erw [s2_eqToHom₂_vcomp_left C]; exact s2_eqToHom₂_eq_id_close C _

set_option maxHeartbeats 800000 in
private theorem s2_hcomp_id_transport_right (C : Strict2Cat)
    {a b c : C.Obj} {g₁ g₂ : C.Hom b c} (β : C.Hom2 g₁ g₂)
    {f₁ f₂ : C.Hom a b} (h : f₁ = f₂) :
    C.hcomp β (C.id₂ f₁) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ g₂) h.symm))
        (C.vcomp (C.hcomp β (C.id₂ f₂))
          (C.eqToHom₂ (congrArg (C.comp₁ g₁) h))) := by
  cases h; simp only [s2_eqToHom₂_eq_id_close C, C.id_vcomp, C.vcomp_id]

private theorem s2_hcomp_id_transport_left (C : Strict2Cat)
    {a b c : C.Obj} {g₁ g₂ : C.Hom b c} (h : g₁ = g₂)
    {f₁ f₂ : C.Hom a b} (α : C.Hom2 f₁ f₂) :
    C.hcomp (C.id₂ g₁) α =
      C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x f₂) h.symm))
        (C.vcomp (C.hcomp (C.id₂ g₂) α)
          (C.eqToHom₂ (congrArg (fun x => C.comp₁ x f₁) h))) := by
  cases h; simp only [s2_eqToHom₂_eq_id_close C, C.id_vcomp, C.vcomp_id]

set_option maxHeartbeats 400000 in
private def diag2Cell_mkAdj_unitHom {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (θ : Diag2Cell F G)
    (e : ∀ z : Δ.I, BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat (Δ.K a z) (Δ.K b z))) (θ.app z)) :
    Diag3Cell (Diag2Cell.id F) ((diag2Cell_mkAdj_inv θ e).vcomp θ) where
  app z := (e z).unitHom
  pert {z' z} k := by
    let invApp : ∀ w : Δ.I, Strict2PsNat (G.app w) (F.app w) := fun w => (e w).inv
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    let t' := (θ.app z').whiskerR (Δ.D a k)
    let i' := (invApp z').whiskerR (Δ.D a k)
    let t := (θ.app z).whiskerL (Δ.D b k)
    let i := (invApp z).whiskerL (Δ.D b k)
    let f := F.nat k
    let g := G.nat k
    let u' : C.Hom2 (C.id₁ _) (C.comp₁ i' t') :=
      C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (invApp z') (θ.app z') (Δ.D a k)))
        (C.vcomp ((e z').unitHom.whiskerR (Δ.D a k))
          (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)).symm))
    let u : C.Hom2 (C.id₁ _) (C.comp₁ i t) :=
      C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (invApp z) (θ.app z)))
        (C.vcomp ((e z).unitHom.whiskerL (Δ.D b k))
          (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (F.app z)).symm))
    let c : C.Hom2 (C.comp₁ t i) (C.id₁ _) :=
      C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)))
        (C.vcomp ((e z).counitHom.whiskerL (Δ.D b k))
          (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (invApp z)).symm))
    have hTri : C.vcomp (C.eqToHom₂ (C.id_comp₁ t))
        (C.vcomp (C.hcomp c (C.id₂ t))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ t i t).symm)
            (C.vcomp (C.hcomp (C.id₂ t) u) (C.eqToHom₂ (C.comp₁_id t).symm)))) = C.id₂ t := by
      exact Strict2Mod.ext fun x => by
        let K := Δ.K b z'
        dsimp only [C, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.whiskerL,
          Strict2Mod.id, Strict2PsNat.whiskerL, c, u, t, i]
        repeat erw [PsNat2Cat_eqToHom₂_app]
        have h0 := congrArg (fun m => (Δ.D b k).mapHom2 (m.app x)) (e z).triL
        dsimp only [Bicategory.ofStrict2Cat, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
          Strict2Mod.id] at h0
        repeat erw [PsNat2Cat_eqToHom₂_app] at h0
        repeat erw [(Δ.D b k).map_vcomp] at h0
        repeat erw [(Δ.D b k).map_hcomp] at h0
        repeat erw [(Δ.D b k).map_id₂] at h0
        repeat erw [(Δ.D b k).map_eqToHom₂] at h0
        repeat erw [s2_hcomp_vcomp_id K] at h0
        repeat erw [s2_hcomp_id_vcomp K] at h0
        repeat erw [K.vcomp_assoc] at h0
        repeat erw [s2_hcomp_eqToHom₂_id K] at h0
        repeat erw [s2_hcomp_id_eqToHom₂ K] at h0
        repeat erw [s2_eqToHom₂_vcomp_assoc K] at h0
        repeat erw [s2_eqToHom₂_vcomp_left K] at h0
        repeat erw [s2_hcomp_vcomp_id K]
        repeat erw [s2_hcomp_id_vcomp K]
        repeat erw [K.vcomp_assoc]
        repeat erw [s2_hcomp_eqToHom₂_id K]
        repeat erw [s2_hcomp_id_eqToHom₂ K]
        repeat erw [s2_eqToHom₂_vcomp_assoc K]
        repeat erw [s2_eqToHom₂_vcomp_left K]
        exact h0
    have hAssocR : ∀ {x0 x1 x2 x3 : C.Obj} {h₁ h₂ : C.Hom x2 x3} {g₁ g₂ : C.Hom x1 x2} {f₁ f₂ : C.Hom x0 x1}
        (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂),
        C.hcomp (C.hcomp γ β) α =
          C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂).symm)
            (C.vcomp (C.hcomp γ (C.hcomp β α)) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁))) := by
      intro _ _ _ _ _ _ _ _ _ _ γ β α
      have h := congrArg (fun w => C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) w) (C.hcomp_assoc γ β α)
      rw [← C.vcomp_assoc, s2_eqToHom₂_symm_left C, C.id_vcomp] at h
      exact h
    have hAssocL : ∀ {x0 x1 x2 x3 : C.Obj} {h₁ h₂ : C.Hom x2 x3} {g₁ g₂ : C.Hom x1 x2} {f₁ f₂ : C.Hom x0 x1}
        (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂),
        C.hcomp γ (C.hcomp β α) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂))
            (C.vcomp (C.hcomp (C.hcomp γ β) α) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁).symm)) := by
      intro _ _ _ _ _ _ _ _ _ _ γ β α
      have h := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ _ _ _).symm)) (C.hcomp_assoc γ β α).symm
      rw [C.vcomp_assoc, s2_eqToHom₂_symm_right C, C.vcomp_id, C.vcomp_assoc] at h
      exact h
    have hCore : C.vcomp (C.eqToHom₂ (C.assoc₁ i' t' f).symm)
        (C.vcomp (C.hcomp (C.id₂ i') (θ.nat k))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ i' g t))
            (C.vcomp (C.hcomp (diag2Cell_mkAdj_nat θ e k) (C.id₂ t))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ f i t).symm)
                (C.vcomp (C.hcomp (C.id₂ f) u) (C.eqToHom₂ (C.comp₁_id f).symm)))))) =
        C.vcomp (C.hcomp u' (C.id₂ f)) (C.eqToHom₂ (C.id_comp₁ f).symm) := by
      dsimp only [diag2Cell_mkAdj_nat]
      repeat rw [s2_hcomp_vcomp_id C]
      simp only [C.vcomp_assoc, s2_hcomp_eqToHom₂_id C]
      rw [hAssocR u' (C.id₂ (C.comp₁ f i)) (C.id₂ t), C.hcomp_id,
          hAssocR (C.id₂ i') (C.hcomp (θ.natInv k) (C.id₂ i)) (C.id₂ t),
          hAssocR (θ.natInv k) (C.id₂ i) (C.id₂ t), C.hcomp_id,
          hAssocR (C.id₂ (C.comp₁ i' g)) c (C.id₂ t),
          ← C.hcomp_id i' g, hAssocR (C.id₂ i') (C.id₂ g) (C.hcomp c (C.id₂ t))]
      have hHIdV : ∀ {x : C.Obj} {f₁ f₂ f₃ : C.Hom x ((G.app z').comp (Δ.D a k))}
          (α : C.Hom2 f₂ f₃) (β : C.Hom2 f₁ f₂),
          C.hcomp (C.id₂ i') (C.vcomp α β) =
            C.vcomp (C.hcomp (C.id₂ i') α) (C.hcomp (C.id₂ i') β) := fun _ _ => by
        rw [s2_hcomp_id_vcomp C]
      rw [hHIdV, hHIdV]
      have hHIdEq : ∀ {x : C.Obj} {f₁ f₂ : C.Hom x ((G.app z').comp (Δ.D a k))} (h : f₁ = f₂),
          C.hcomp (C.id₂ i') (C.eqToHom₂ h) = C.eqToHom₂ (congrArg (C.comp₁ i') h) := fun h => by
        cases h; simp only [s2_eqToHom₂_eq_id_close C, C.hcomp_id]
      have hHEqId : ∀ {x : C.Obj} {g₁ g₂ : C.Hom ((Δ.D b k).comp (G.app z)) x} (h : g₁ = g₂),
          C.hcomp ((PsNat2Cat (Δ.K a z) (Δ.K b z')).eqToHom₂ h) (C.id₂ t) =
            C.eqToHom₂ (congrArg (fun w => C.comp₁ w t) h) := fun {x g₁ g₂} h => by
        cases h; exact C.hcomp_id g₁ t
      simp only [hHIdEq, hHEqId]
      rw [s2_hcomp_id_transport_right C u' (C.assoc₁ f i t)]
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C]
      have hSlide1 : C.vcomp (C.hcomp u' (C.id₂ (C.comp₁ f (C.comp₁ i t))))
          (C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ f (C.comp₁ i t))).symm)
            (C.hcomp (C.id₂ f) u)) =
          C.vcomp (C.hcomp (C.id₂ (C.comp₁ i' t')) (C.hcomp (C.id₂ f) u))
            (C.vcomp (C.hcomp u' (C.id₂ (C.comp₁ f (C.id₁ _))))
              (C.eqToHom₂ (C.id_comp₁ (C.comp₁ f (C.id₁ _))).symm)) := by
        rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ i' t')) _), C.interchange, C.id_vcomp, C.vcomp_id]
        have hIdL : C.hcomp (C.id₂ f) u =
            C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ f (C.comp₁ i t))))
              (C.vcomp (C.hcomp (C.id₂ (C.id₁ _)) (C.hcomp (C.id₂ f) u))
                (C.eqToHom₂ (C.id_comp₁ (C.comp₁ f (C.id₁ _))).symm)) := by
          have h := C.id_hcomp (C.hcomp (C.id₂ f) u)
          have h' := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.id_comp₁ (C.comp₁ f (C.id₁ _))).symm)) h.symm
          simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, s2_eqToHom₂_eq_id_close C, C.vcomp_id] at h'
          exact h'
        conv => lhs; rw [hIdL]
        simp only [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
        rw [← C.vcomp_assoc (C.hcomp u' _), C.interchange, C.vcomp_id, C.id_vcomp]
      have hSlide2 : C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (θ.natInv k) (C.id₂ (C.comp₁ i t))))
          (C.vcomp (C.eqToHom₂ ((C.assoc₁ i' t' (C.comp₁ f (C.comp₁ i t))).trans (congrArg (C.comp₁ i') (C.assoc₁ t' f (C.comp₁ i t)).symm)))
            (C.hcomp (C.id₂ (C.comp₁ i' t')) (C.hcomp (C.id₂ f) u))) =
          C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (C.id₂ (C.comp₁ g t)) u))
            (C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (θ.natInv k) (C.id₂ (C.id₁ _))))
              (C.eqToHom₂ ((C.assoc₁ i' t' (C.comp₁ f (C.id₁ _))).trans (congrArg (C.comp₁ i') (C.assoc₁ t' f (C.id₁ _)).symm)))) := by
        rw [← C.hcomp_id i' t', hAssocR (C.id₂ i') (C.id₂ t') (C.hcomp (C.id₂ f) u),
            hAssocL (C.id₂ t') (C.id₂ f) u, C.hcomp_id t' f]
        rw [s2_hcomp_id_vcomp C, s2_hcomp_id_vcomp C]
        simp only [C.vcomp_assoc, s2_hcomp_id_eqToHom₂ C, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_vcomp_left C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
        rw [← C.vcomp_assoc (C.hcomp (C.id₂ i') _), C.interchange, C.id_vcomp, C.interchange,
            C.vcomp_id, C.id_vcomp,
            ← C.vcomp_assoc (C.hcomp (C.id₂ i') _), C.interchange, C.id_vcomp, C.interchange,
            C.id_vcomp, C.vcomp_id]
      erw [← C.vcomp_assoc (C.eqToHom₂ (C.id_comp₁ (C.comp₁ f (C.comp₁ i t))).symm) (C.hcomp (C.id₂ f) u),
           ← C.vcomp_assoc (C.hcomp u' (C.id₂ (C.comp₁ f (C.comp₁ i t)))), hSlide1]
      simp only [C.vcomp_assoc]
      erw [← C.vcomp_assoc (C.eqToHom₂ ((C.assoc₁ i' t' (C.comp₁ f (C.comp₁ i t))).trans (congrArg (C.comp₁ i') (C.assoc₁ t' f (C.comp₁ i t)).symm))) (C.hcomp (C.id₂ (C.comp₁ i' t')) (C.hcomp (C.id₂ f) u)),
           ← C.vcomp_assoc (C.hcomp (C.id₂ i') (C.hcomp (θ.natInv k) (C.id₂ (C.comp₁ i t)))), hSlide2]
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C]
      rw [← C.hcomp_id g t, hAssocR (C.id₂ g) (C.id₂ t) u, hHIdV, hHIdV, hHIdEq, hHIdEq]
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C]
      have hTriWrap : C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) (C.id_comp₁ t))))
          (C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (C.id₂ g) (C.hcomp c (C.id₂ t))))
            (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) (C.assoc₁ t i t).symm)))
              (C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (C.id₂ g) (C.hcomp (C.id₂ t) u)))
                (C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) (C.comp₁_id t).symm)))))) =
          C.id₂ (C.comp₁ i' (C.comp₁ g t)) := by
        have h := congrArg (fun w => C.hcomp (C.id₂ i') (C.hcomp (C.id₂ g) w)) hTri
        simp only [s2_hcomp_id_vcomp C, s2_hcomp_id_eqToHom₂ C, C.hcomp_id] at h
        exact h
      have hMid : C.vcomp (C.hcomp (C.id₂ i') (C.hcomp (C.id₂ g) (C.hcomp c (C.id₂ t))))
          (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) (C.assoc₁ t i t).symm)))
            (C.hcomp (C.id₂ i') (C.hcomp (C.id₂ g) (C.hcomp (C.id₂ t) u)))) =
          C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) ((C.comp₁_id t).trans (C.id_comp₁ t).symm))) := by
        have h1 := congrArg (fun w => C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) (C.id_comp₁ t))).symm)
          (C.vcomp w (C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) (C.comp₁_id t)))))) hTriWrap
        simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_vcomp_left C,
          s2_eqToHom₂_eq_id_close C, C.id_vcomp, C.vcomp_id] at h1
        exact h1
      erw [← C.vcomp_assoc (C.eqToHom₂ (congrArg (C.comp₁ i') (congrArg (C.comp₁ g) (C.assoc₁ t i t).symm))) (C.hcomp (C.id₂ i') (C.hcomp (C.id₂ g) (C.hcomp (C.id₂ t) u))),
           ← C.vcomp_assoc (C.hcomp (C.id₂ i') (C.hcomp (C.id₂ g) (C.hcomp c (C.id₂ t)))),
           hMid]
      simp only [s2_eqToHom₂_vcomp_assoc C]
      have hIdR1 : C.hcomp (θ.natInv k) (C.id₂ (C.id₁ ((Δ.D b k).comp (F.app z)))) =
          C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ g t)).symm)
            (C.vcomp (θ.natInv k) (C.eqToHom₂ (C.comp₁_id (C.comp₁ t' f)))) := by
        have h := C.hcomp_id_right (θ.natInv k)
        have h' := congrArg (fun w => C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ g t)).symm) w) h
        simp only [s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp] at h'
        exact h'
      rw [hIdR1, hHIdV, hHIdV, hHIdEq, hHIdEq]
      rw [s2_hcomp_id_transport_right C u' (C.comp₁_id f)]
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
      have hNatHom : C.vcomp (θ.nat k) (θ.natInv k) = C.id₂ (C.comp₁ t' f) := θ.nat_hom_inv k
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ i') (θ.nat k)), C.interchange, C.id_vcomp,
          hNatHom, C.hcomp_id, C.id_vcomp]
      dsimp only [u']
      simp only [s2_hcomp_vcomp_id C, s2_hcomp_eqToHom₂_id C, C.vcomp_assoc,
        s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_vcomp_left C]
    change C.vcomp (C.hcomp ((e z').unitHom.whiskerR (Δ.D a k)) (Strict2Mod.id f)) ((Diag2Cell.id F).nat k) =
      C.vcomp (((diag2Cell_mkAdj_inv θ e).vcomp θ).nat k) (C.hcomp (Strict2Mod.id f) ((e z).unitHom.whiskerL (Δ.D b k)))
    dsimp only [Diag2Cell.id, Diag2Cell.vcomp]
    have hu'Eq : ((e z').unitHom.whiskerR (Δ.D a k)) =
        C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (invApp z') (θ.app z') (Δ.D a k)).symm)
          (C.vcomp u' (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)))) := by
      dsimp only [u']; simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ _), s2_eqToHom₂_symm_left C, C.id_vcomp,
          s2_eqToHom₂_symm_right C, C.vcomp_id]
    have huEq : ((e z).unitHom.whiskerL (Δ.D b k)) =
        C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (invApp z) (θ.app z)).symm)
          (C.vcomp u (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (F.app z)))) := by
      dsimp only [u]; simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ _), s2_eqToHom₂_symm_left C, C.id_vcomp,
          s2_eqToHom₂_symm_right C, C.vcomp_id]
    rw [hu'Eq, huEq]
    erw [s2_hcomp_vcomp_id C, s2_hcomp_vcomp_id C, s2_hcomp_id_vcomp C, s2_hcomp_id_vcomp C]
    repeat erw [C.vcomp_assoc]
    repeat erw [s2_hcomp_eqToHom₂_id C]
    repeat erw [s2_hcomp_id_eqToHom₂ C]
    repeat erw [s2_eqToHom₂_vcomp_assoc C]
    repeat erw [s2_eqToHom₂_vcomp_left C]
    have hCore' := congrArg (fun w => C.vcomp (C.eqToHom₂ (congrArg (fun t => C.comp₁ t f) (Strict2PsNat.whiskerR_vcomp (invApp z') (θ.app z') (Δ.D a k)).symm))
      (C.vcomp w (C.eqToHom₂ ((congrArg (C.comp₁ f) (Strict2PsNat.whiskerL_id (Δ.D b k) (F.app z))).trans (C.comp₁_id f))))) hCore
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_vcomp_left C] at hCore'
    exact hCore'.symm

set_option maxHeartbeats 800000 in
private def diag2Cell_mkAdj_counitHom {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (θ : Diag2Cell F G)
    (e : ∀ z : Δ.I, BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat (Δ.K a z) (Δ.K b z))) (θ.app z)) :
    Diag3Cell (θ.vcomp (diag2Cell_mkAdj_inv θ e)) (Diag2Cell.id G) where
  app z := (e z).counitHom
  pert {z' z} k := by
    let invApp : ∀ w : Δ.I, Strict2PsNat (G.app w) (F.app w) := fun w => (e w).inv
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    let t' := (θ.app z').whiskerR (Δ.D a k)
    let i' := (invApp z').whiskerR (Δ.D a k)
    let t := (θ.app z).whiskerL (Δ.D b k)
    let i := (invApp z).whiskerL (Δ.D b k)
    let f := F.nat k
    let g := G.nat k
    let u' : C.Hom2 (C.id₁ _) (C.comp₁ i' t') :=
      C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (invApp z') (θ.app z') (Δ.D a k)))
        (C.vcomp ((e z').unitHom.whiskerR (Δ.D a k))
          (C.eqToHom₂ (Strict2PsNat.whiskerR_id (F.app z') (Δ.D a k)).symm))
    let c' : C.Hom2 (C.comp₁ t' i') (C.id₁ _) :=
      C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_id (G.app z') (Δ.D a k)))
        (C.vcomp ((e z').counitHom.whiskerR (Δ.D a k))
          (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (θ.app z') (invApp z') (Δ.D a k)).symm))
    let c : C.Hom2 (C.comp₁ t i) (C.id₁ _) :=
      C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)))
        (C.vcomp ((e z).counitHom.whiskerL (Δ.D b k))
          (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (invApp z)).symm))
    have hTri' : C.vcomp (C.eqToHom₂ (C.id_comp₁ t'))
        (C.vcomp (C.hcomp c' (C.id₂ t'))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ t' i' t').symm)
            (C.vcomp (C.hcomp (C.id₂ t') u') (C.eqToHom₂ (C.comp₁_id t').symm)))) = C.id₂ t' := by
      exact Strict2Mod.ext fun x => by
        let K := Δ.K b z'
        dsimp only [C, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.whiskerR,
          Strict2Mod.id, Strict2PsNat.whiskerR, c', u', t', i']
        repeat erw [PsNat2Cat_eqToHom₂_app]
        have h0 := congrArg (fun m => m.app ((Δ.D a k).mapObj x)) (e z').triL
        dsimp only [Bicategory.ofStrict2Cat, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
          Strict2Mod.id] at h0
        repeat erw [PsNat2Cat_eqToHom₂_app] at h0
        repeat erw [s2_hcomp_vcomp_id K] at h0
        repeat erw [s2_hcomp_id_vcomp K] at h0
        repeat erw [K.vcomp_assoc] at h0
        repeat erw [s2_hcomp_eqToHom₂_id K] at h0
        repeat erw [s2_hcomp_id_eqToHom₂ K] at h0
        repeat erw [s2_eqToHom₂_vcomp_assoc K] at h0
        repeat erw [s2_eqToHom₂_vcomp_left K] at h0
        repeat erw [s2_hcomp_vcomp_id K]
        repeat erw [s2_hcomp_id_vcomp K]
        repeat erw [K.vcomp_assoc]
        repeat erw [s2_hcomp_eqToHom₂_id K]
        repeat erw [s2_hcomp_id_eqToHom₂ K]
        repeat erw [s2_eqToHom₂_vcomp_assoc K]
        repeat erw [s2_eqToHom₂_vcomp_left K]
        exact h0
    have hAssocR : ∀ {x0 x1 x2 x3 : C.Obj} {h₁ h₂ : C.Hom x2 x3} {g₁ g₂ : C.Hom x1 x2} {f₁ f₂ : C.Hom x0 x1}
        (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂),
        C.hcomp (C.hcomp γ β) α =
          C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂).symm)
            (C.vcomp (C.hcomp γ (C.hcomp β α)) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁))) := by
      intro _ _ _ _ _ _ _ _ _ _ γ β α
      have h := congrArg (fun w => C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) w) (C.hcomp_assoc γ β α)
      rw [← C.vcomp_assoc, s2_eqToHom₂_symm_left C, C.id_vcomp] at h
      exact h
    have hAssocL : ∀ {x0 x1 x2 x3 : C.Obj} {h₁ h₂ : C.Hom x2 x3} {g₁ g₂ : C.Hom x1 x2} {f₁ f₂ : C.Hom x0 x1}
        (γ : C.Hom2 h₁ h₂) (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂),
        C.hcomp γ (C.hcomp β α) =
          C.vcomp (C.eqToHom₂ (C.assoc₁ h₂ g₂ f₂))
            (C.vcomp (C.hcomp (C.hcomp γ β) α) (C.eqToHom₂ (C.assoc₁ h₁ g₁ f₁).symm)) := by
      intro _ _ _ _ _ _ _ _ _ _ γ β α
      have h := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.assoc₁ _ _ _).symm)) (C.hcomp_assoc γ β α).symm
      rw [C.vcomp_assoc, s2_eqToHom₂_symm_right C, C.vcomp_id, C.vcomp_assoc] at h
      exact h
    have hCore : C.vcomp (C.hcomp c' (C.id₂ g))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ t' i' g).symm)
          (C.vcomp (C.hcomp (C.id₂ t') (diag2Cell_mkAdj_nat θ e k))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ t' f i))
              (C.vcomp (C.hcomp (θ.nat k) (C.id₂ i)) (C.eqToHom₂ (C.assoc₁ g t i).symm))))) =
        C.vcomp (C.eqToHom₂ ((C.comp₁_id g).trans (C.id_comp₁ g).symm)) (C.hcomp (C.id₂ g) c) := by
      dsimp only [diag2Cell_mkAdj_nat]
      repeat rw [s2_hcomp_id_vcomp C]
      simp only [C.vcomp_assoc, s2_hcomp_id_eqToHom₂ C]
      rw [hAssocL (C.id₂ t') (C.id₂ (C.comp₁ i' g)) c, C.hcomp_id t' (C.comp₁ i' g),
          hAssocL (C.id₂ t') (C.id₂ i') (C.hcomp (θ.natInv k) (C.id₂ i)), C.hcomp_id t' i',
          hAssocL (C.id₂ t') u' (C.id₂ (C.comp₁ f i))]
      rw [s2_hcomp_id_transport_left C (C.assoc₁ t' i' g).symm c]
      repeat erw [s2_hcomp_eqToHom₂_id C]
      repeat erw [s2_hcomp_id_eqToHom₂ C]
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C]
      have hSlide1 : C.vcomp (C.hcomp c' (C.id₂ g))
          (C.vcomp (C.eqToHom₂ (C.comp₁_id (C.comp₁ (C.comp₁ t' i') g)))
            (C.hcomp (C.id₂ (C.comp₁ (C.comp₁ t' i') g)) c)) =
          C.vcomp (C.eqToHom₂ ((C.comp₁_id g).trans (C.id_comp₁ g).symm))
            (C.vcomp (C.hcomp (C.id₂ g) c)
              (C.vcomp (C.eqToHom₂ ((C.assoc₁ (C.id₁ _) g (C.comp₁ t i)).trans (C.id_comp₁ (C.comp₁ g (C.comp₁ t i)))))
                (C.hcomp (C.hcomp c' (C.id₂ g)) (C.id₂ (C.comp₁ t i))))) := by
        rw [hAssocR c' (C.id₂ g) (C.id₂ (C.comp₁ t i))]
        have hIdL : C.hcomp (C.id₂ g) c =
            C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ g (C.id₁ _))))
              (C.vcomp (C.hcomp (C.id₂ (C.id₁ _)) (C.hcomp (C.id₂ g) c))
                (C.eqToHom₂ (C.id_comp₁ (C.comp₁ g (C.comp₁ t i))).symm)) := by
          have h := C.id_hcomp (C.hcomp (C.id₂ g) c)
          have h' := congrArg (fun w => C.vcomp w (C.eqToHom₂ (C.id_comp₁ (C.comp₁ g (C.comp₁ t i))).symm)) h.symm
          simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_left C, s2_eqToHom₂_eq_id_close C, C.vcomp_id] at h'
          exact h'
        conv => rhs; rw [hIdL]
        simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
        rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ _)) _), C.interchange, C.id_vcomp, C.hcomp_id, C.vcomp_id,
            ← C.hcomp_id (C.comp₁ t' i') g, hAssocR (C.id₂ (C.comp₁ t' i')) (C.id₂ g) c]
        simp only [s2_eqToHom₂_vcomp_assoc C]
        rw [← C.vcomp_assoc (C.hcomp c' (C.id₂ g)), s2_hcomp_id_transport_right C c' (C.comp₁_id g).symm]
        simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
        rw [← C.vcomp_assoc (C.hcomp c' _), C.interchange, C.vcomp_id, C.id_vcomp]
      erw [← C.vcomp_assoc (C.eqToHom₂ (C.comp₁_id (C.comp₁ (C.comp₁ t' i') g))) (C.hcomp (C.id₂ (C.comp₁ (C.comp₁ t' i') g)) c),
           ← C.vcomp_assoc (C.hcomp c' (C.id₂ g)), hSlide1]
      simp only [C.vcomp_assoc]
      have hSlide2 : C.vcomp (C.hcomp (C.hcomp c' (C.id₂ g)) (C.id₂ (C.comp₁ t i)))
          (C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ (C.comp₁ t' i')) (C.assoc₁ g t i)).trans (C.assoc₁ (C.comp₁ t' i') g (C.comp₁ t i)).symm))
            (C.hcomp (C.id₂ (C.comp₁ t' i')) (C.hcomp (θ.natInv k) (C.id₂ i)))) =
          C.vcomp (C.eqToHom₂ ((congrArg (C.comp₁ (C.id₁ _)) (C.assoc₁ g t i)).trans (C.assoc₁ (C.id₁ _) g (C.comp₁ t i)).symm))
            (C.vcomp (C.hcomp (C.id₂ (C.id₁ _)) (C.hcomp (θ.natInv k) (C.id₂ i)))
              (C.hcomp c' (C.id₂ (C.comp₁ (C.comp₁ t' f) i)))) := by
        rw [hAssocR c' (C.id₂ g) (C.id₂ (C.comp₁ t i)), C.hcomp_id g (C.comp₁ t i)]
        simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C]
        rw [s2_hcomp_id_transport_right C c' (C.assoc₁ g t i).symm]
        simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
        rw [C.interchange, C.vcomp_id, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
      erw [← C.vcomp_assoc (C.eqToHom₂ ((congrArg (C.comp₁ (C.comp₁ t' i')) (C.assoc₁ g t i)).trans (C.assoc₁ (C.comp₁ t' i') g (C.comp₁ t i)).symm)) (C.hcomp (C.id₂ (C.comp₁ t' i')) (C.hcomp (θ.natInv k) (C.id₂ i))),
           ← C.vcomp_assoc (C.hcomp (C.hcomp c' (C.id₂ g)) (C.id₂ (C.comp₁ t i))), hSlide2]
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C]
      rw [s2_hcomp_id_transport_right C c' (C.assoc₁ t' f i),
          ← C.hcomp_id t' (C.comp₁ f i), hAssocL c' (C.id₂ t') (C.id₂ (C.comp₁ f i))]
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C]
      have hTri'Wrap : C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.comp₁ f i)) (C.id_comp₁ t')))
          (C.vcomp (C.hcomp (C.hcomp c' (C.id₂ t')) (C.id₂ (C.comp₁ f i)))
            (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.comp₁ f i)) (C.assoc₁ t' i' t').symm))
              (C.vcomp (C.hcomp (C.hcomp (C.id₂ t') u') (C.id₂ (C.comp₁ f i)))
                (C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.comp₁ f i)) (C.comp₁_id t').symm))))) =
          C.id₂ (C.comp₁ t' (C.comp₁ f i)) := by
        have h := congrArg (fun w => C.hcomp w (C.id₂ (C.comp₁ f i))) hTri'
        simp only [s2_hcomp_vcomp_id C, s2_hcomp_eqToHom₂_id C, C.hcomp_id] at h
        exact h
      have hMid : C.vcomp (C.hcomp (C.hcomp c' (C.id₂ t')) (C.id₂ (C.comp₁ f i)))
          (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.comp₁ f i)) (C.assoc₁ t' i' t').symm))
            (C.hcomp (C.hcomp (C.id₂ t') u') (C.id₂ (C.comp₁ f i)))) =
          C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.comp₁ f i)) ((C.comp₁_id t').trans (C.id_comp₁ t').symm)) := by
        have h1 := congrArg (fun w => C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (C.comp₁ f i)) (C.id_comp₁ t')).symm)
          (C.vcomp w (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (C.comp₁ f i)) (C.comp₁_id t'))))) hTri'Wrap
        simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_vcomp_left C,
          s2_eqToHom₂_eq_id_close C, C.id_vcomp, C.vcomp_id] at h1
        exact h1
      erw [← C.vcomp_assoc (C.eqToHom₂ (congrArg (fun w => C.comp₁ w (C.comp₁ f i)) (C.assoc₁ t' i' t').symm)) (C.hcomp (C.hcomp (C.id₂ t') u') (C.id₂ (C.comp₁ f i))),
           ← C.vcomp_assoc (C.hcomp (C.hcomp c' (C.id₂ t')) (C.id₂ (C.comp₁ f i))), hMid]
      simp only [s2_eqToHom₂_vcomp_assoc C]
      have hIdL' : C.hcomp (C.id₂ (C.id₁ ((G.app z').comp (Δ.D a k)))) (C.hcomp (θ.natInv k) (C.id₂ i)) =
          C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ g t) i)).symm)
            (C.vcomp (C.hcomp (θ.natInv k) (C.id₂ i))
              (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ t' f) i)))) := by
        have h := C.id_hcomp (C.hcomp (θ.natInv k) (C.id₂ i))
        have h' := congrArg (fun w => C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ (C.comp₁ g t) i)).symm) w) h
        simp only [s2_eqToHom₂_vcomp_assoc C,
          s2_eqToHom₂_eq_id_close C, C.id_vcomp] at h'
        exact h'
      rw [hIdL']
      simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_eq_id_close C, C.id_vcomp]
      have hNatInv : C.vcomp (θ.natInv k) (θ.nat k) = C.id₂ (C.comp₁ g t) := θ.nat_inv_hom k
      rw [← C.vcomp_assoc (C.hcomp (θ.natInv k) (C.id₂ i)), C.interchange, hNatInv,
          C.id_vcomp, C.hcomp_id, C.id_vcomp]
      dsimp only [c]
      simp only [s2_hcomp_id_vcomp C, s2_hcomp_id_eqToHom₂ C, C.vcomp_assoc,
        s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_vcomp_left C]
    change C.vcomp (C.hcomp ((e z').counitHom.whiskerR (Δ.D a k)) (Strict2Mod.id g)) ((θ.vcomp (diag2Cell_mkAdj_inv θ e)).nat k) =
      C.vcomp ((Diag2Cell.id G).nat k) (C.hcomp (Strict2Mod.id g) ((e z).counitHom.whiskerL (Δ.D b k)))
    dsimp only [Diag2Cell.id, Diag2Cell.vcomp]
    have hc'Eq : ((e z').counitHom.whiskerR (Δ.D a k)) =
        C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerR_id (G.app z') (Δ.D a k)).symm)
          (C.vcomp c' (C.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (θ.app z') (invApp z') (Δ.D a k)))) := by
      dsimp only [c']; simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ _), s2_eqToHom₂_symm_left C, C.id_vcomp,
          s2_eqToHom₂_symm_right C, C.vcomp_id]
    have hcEq : ((e z).counitHom.whiskerL (Δ.D b k)) =
        C.vcomp (C.eqToHom₂ (Strict2PsNat.whiskerL_id (Δ.D b k) (G.app z)).symm)
          (C.vcomp c (C.eqToHom₂ (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (invApp z)))) := by
      dsimp only [c]; simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ _), s2_eqToHom₂_symm_left C, C.id_vcomp,
          s2_eqToHom₂_symm_right C, C.vcomp_id]
    rw [hc'Eq, hcEq]
    erw [s2_hcomp_vcomp_id C, s2_hcomp_vcomp_id C, s2_hcomp_id_vcomp C, s2_hcomp_id_vcomp C]
    repeat erw [C.vcomp_assoc]
    repeat erw [s2_hcomp_eqToHom₂_id C]
    repeat erw [s2_hcomp_id_eqToHom₂ C]
    repeat erw [s2_eqToHom₂_vcomp_assoc C]
    repeat erw [s2_eqToHom₂_vcomp_left C]
    have hCore' := congrArg (fun w => C.vcomp (C.eqToHom₂ (congrArg (fun t => C.comp₁ t g) (Strict2PsNat.whiskerR_id (G.app z') (Δ.D a k)).symm))
      (C.vcomp w (C.eqToHom₂ (congrArg (C.comp₁ g) (Strict2PsNat.whiskerL_vcomp (Δ.D b k) (θ.app z) (invApp z)))))) hCore
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp_assoc C, s2_eqToHom₂_vcomp_left C] at hCore'
    exact hCore'

/-- Mate construction: lift pointwise adjoint equivalences in `PsNat2Cat` on `θ.app z`
to a full `BicatAdjEquiv` on `θ : Diag2Cell F G` in `(diagramGray Δ).hom a b`. -/
def Diag2Cell.mkAdjOfPointwise {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    (θ : Diag2Cell F G)
    (e : ∀ z : Δ.I, BicatAdjEquiv (Bicategory.ofStrict2Cat (PsNat2Cat (Δ.K a z) (Δ.K b z))) (θ.app z)) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat ((diagramGray Δ).hom a b)) θ :=
  let η := diag2Cell_mkAdj_inv θ e
  let unitHom := diag2Cell_mkAdj_unitHom θ e
  let unitInv := Diag3Cell.invOfPointwise unitHom (fun z => (e z).unitInv)
    (fun z => (e z).unit_inv_hom) (fun z => (e z).unit_hom_inv)
  let counitHom := diag2Cell_mkAdj_counitHom θ e
  let counitInv := Diag3Cell.invOfPointwise counitHom (fun z => (e z).counitInv)
    (fun z => (e z).counit_inv_hom) (fun z => (e z).counit_hom_inv)
  BicatAdjEquiv.mkOfTriL (C := Bicategory.ofStrict2Cat ((diagramGray Δ).hom a b))
    η unitHom unitInv
    (Diag3Cell.ext fun z => (e z).unit_inv_hom)
    (Diag3Cell.ext fun z => (e z).unit_hom_inv)
    counitHom counitInv
    (Diag3Cell.ext fun z => (e z).counit_inv_hom)
    (Diag3Cell.ext fun z => (e z).counit_hom_inv)
    (Diag3Cell.ext fun z => by
      have h0 := (e z).triL
      dsimp only [Bicategory.ofStrict2Cat] at h0 ⊢
      have hV : ∀ {p q : ((diagramGray Δ).hom a b).Obj}
          {α β γ : ((diagramGray Δ).hom a b).Hom p q}
          (m₁ : ((diagramGray Δ).hom a b).Hom2 β γ)
          (m₂ : ((diagramGray Δ).hom a b).Hom2 α β),
          (((diagramGray Δ).hom a b).vcomp m₁ m₂).app z =
            Strict2Mod.vcomp (m₁.app z) (m₂.app z) := fun _ _ => rfl
      have hH : ∀ {p q r : ((diagramGray Δ).hom a b).Obj}
          {β₁ β₂ : ((diagramGray Δ).hom a b).Hom q r}
          {α₁ α₂ : ((diagramGray Δ).hom a b).Hom p q}
          (m₁ : ((diagramGray Δ).hom a b).Hom2 β₁ β₂)
          (m₂ : ((diagramGray Δ).hom a b).Hom2 α₁ α₂),
          (((diagramGray Δ).hom a b).hcomp m₁ m₂).app z =
            Strict2Mod.hcomp (m₁.app z) (m₂.app z) := fun _ _ => rfl
      have hI : ∀ {p q : ((diagramGray Δ).hom a b).Obj}
          (α : ((diagramGray Δ).hom a b).Hom p q),
          (((diagramGray Δ).hom a b).id₂ α).app z = Strict2Mod.id (α.app z) := fun _ => rfl
      erw [hV, hV, hV, hV, hH, hH, hI,
           diagGray_eqToHom₂_app, diagGray_eqToHom₂_app, diagGray_eqToHom₂_app]
      exact h0)

/-- Lift a `BicatAdjEquiv` in `(diagramGray (gpsDiagData T)).hom a b` to `(st T).hom a b`
automatically via `gpsNat2CellPred_of_adj_inv` and `gpsNatCompPred_of_adj_inv`. -/
def stAdjEquivOfRaw (T : GPSTricategory) {a b : T.Obj} {p q : Path₁ T a b}
    (to : ((st T).hom a b).Hom p q)
    (e : BicatAdjEquiv (Bicategory.ofStrict2Cat ((diagramGray (gpsDiagData T)).hom a b)) to.val) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat ((st T).hom a b)) to := by
  have h2 : (gpsNat2CellPred T).P e.inv :=
    gpsNat2CellPred_of_adj_inv T to.val e.inv to.property.1
      e.counitInv e.counitHom
      (fun z => congrArg (fun m => m.app z) e.counit_inv_hom)
      (fun z => e.unitHom.app z) (fun z => e.unitInv.app z)
      (fun z => congrArg (fun m => m.app z) e.unit_inv_hom)
      (fun k => ⟨to.val.natInv k, to.val.nat_hom_inv k⟩)
  have hC : (gpsNatCompPred T).P e.inv :=
    gpsNatCompPred_of_adj_inv T to.val e.inv to.property.2
      e.counitInv e.counitHom
      (fun z => congrArg (fun m => m.app z) e.counit_inv_hom)
      (fun z => e.unitHom.app z) (fun z => e.unitInv.app z)
      (fun z => congrArg (fun m => m.app z) e.unit_inv_hom)
      (fun k => ⟨to.val.natInv k, to.val.nat_hom_inv k⟩)
  exact {
    inv := ⟨e.inv, h2, hC⟩
    unitHom := e.unitHom
    unitInv := e.unitInv
    unit_inv_hom := e.unit_inv_hom
    unit_hom_inv := e.unit_hom_inv
    counitHom := e.counitHom
    counitInv := e.counitInv
    counit_inv_hom := e.counit_inv_hom
    counit_hom_inv := e.counit_hom_inv
    triL := by
      dsimp only [Bicategory.ofStrict2Cat]
      repeat erw [st_eqToHom₂_val]
      exact e.triL
    triR := by
      dsimp only [Bicategory.ofStrict2Cat]
      repeat erw [st_eqToHom₂_val]
      exact e.triR
  }

end DiagAdjLift

/-! ### Section B.1e: Closing `stLeftUnit` -/

section StLeftUnit

/-- Left unitor adjoint equivalence `gpsCompL T z a a (T.id₁ a) ≃ Pseudofunctor.id (T.hom z a)`. -/
def gpsLeftUnitorAdj (T : GPSTricategory) (z a : T.Obj) :
    PseudonaturalAdjointEquiv (gpsCompL T z a a (T.id₁ a)) (Pseudofunctor.id (T.hom z a)) where
  toFun := gpsLeftUnitorPsNat T z a
  invFun := gpsLeftUnitorPsNatInv T z a
  unit := {
    hom := {
      app := fun x => (T.leftUnitor z a).unit.hom.app x
      naturality := fun {x y} α => by
        let B := T.hom z a
        have hOrig := (T.leftUnitor z a).unit.hom.naturality α
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id,
          gpsLeftUnitorPsNat, gpsLeftUnitorPsNatInv, GPSTricategoryData.leftUnitorNat] at hOrig ⊢
        have h1 := congrArg (fun m => B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x))))
          (B.vcomp m (B.hcomp (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj y))) (gpsLeftUnitIsoHom T α)))) hOrig
        have hLHS : B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x))))
            (B.vcomp (B.vcomp (B.assocHom ((gpsLeftUnitSrc T z a).mapHom α) ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x))
              (B.vcomp (B.hcomp ((T.leftUnitor z a).invFun.natHom α) (B.id₂ ((T.leftUnitor z a).toFun.app x)))
                (B.vcomp (B.assocInv ((T.leftUnitor z a).invFun.app y) α ((T.leftUnitor z a).toFun.app x))
                  (B.vcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).invFun.app y)) ((T.leftUnitor z a).toFun.natHom α))
                    (B.vcomp (B.assocHom ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y) ((gpsLeftUnitSrc T z a).mapHom α))
                      (B.hcomp ((T.leftUnitor z a).unit.hom.app y) (B.id₂ ((gpsLeftUnitSrc T z a).mapHom α))))))))
              (B.hcomp (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj y))) (gpsLeftUnitIsoHom T α))) =
            B.vcomp (B.assocHom ((gpsCompL T z a a (T.id₁ a)).mapHom α) ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x))
              (B.vcomp (B.hcomp (B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))) ((T.leftUnitor z a).invFun.natHom α)) (B.id₂ ((T.leftUnitor z a).toFun.app x)))
                (B.vcomp (B.assocInv ((T.leftUnitor z a).invFun.app y) α ((T.leftUnitor z a).toFun.app x))
                  (B.vcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).invFun.app y)) (B.vcomp ((T.leftUnitor z a).toFun.natHom α) (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α))))
                    (B.vcomp (B.assocHom ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y) ((gpsCompL T z a a (T.id₁ a)).mapHom α))
                      (B.hcomp ((T.leftUnitor z a).unit.hom.app y) (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α))))))) := by
          simp only [B.vcomp_assoc]
          rw [← B.vcomp_assoc (B.hcomp (gpsLeftUnitIsoInv T α) _),
              ← B.hcomp_id ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x),
              B.assoc_natural (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x)) (B.id₂ ((T.leftUnitor z a).toFun.app x)),
              B.vcomp_assoc]
          congr 1
          rw [← B.vcomp_assoc (B.hcomp (B.hcomp (gpsLeftUnitIsoInv T α) _) _),
              B.interchange, B.id_vcomp]
          congr 1; congr 1
          erw [B.interchange, B.vcomp_id, B.id_vcomp]
          have hA : B.vcomp (B.assocHom ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y) ((gpsLeftUnitSrc T z a).mapHom α))
              (B.hcomp (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y))) (gpsLeftUnitIsoHom T α)) =
              B.vcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).invFun.app y)) (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α)))
                (B.assocHom ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y) ((gpsCompL T z a a (T.id₁ a)).mapHom α)) := by
            erw [← B.hcomp_id ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y),
                ← B.assoc_natural (B.id₂ ((T.leftUnitor z a).invFun.app y)) (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α)]
          have hSplit : B.hcomp ((T.leftUnitor z a).unit.hom.app y) (gpsLeftUnitIsoHom T α) =
              B.vcomp (B.hcomp (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y))) (gpsLeftUnitIsoHom T α))
                (B.hcomp ((T.leftUnitor z a).unit.hom.app y) (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α))) := by
            erw [B.interchange, B.id_vcomp, B.vcomp_id]; rfl
          erw [hSplit, ← B.vcomp_assoc (B.assocHom _ _ _), hA, B.vcomp_assoc,
              ← B.vcomp_assoc (B.hcomp (B.id₂ ((T.leftUnitor z a).invFun.app y)) _),
              B.interchange, B.id_vcomp]
          rfl
        have hRHS : B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x))))
            (B.vcomp (B.vcomp (B.hcomp (B.id₂ ((gpsLeftUnitSrc T z a).mapHom α)) ((T.leftUnitor z a).unit.hom.app x))
              (B.vcomp (B.rightUnitorInv ((gpsLeftUnitSrc T z a).mapHom α)) (B.leftUnitorHom ((gpsLeftUnitSrc T z a).mapHom α))))
              (B.hcomp (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj y))) (gpsLeftUnitIsoHom T α))) =
            B.vcomp (B.hcomp (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α)) ((T.leftUnitor z a).unit.hom.app x))
              (B.vcomp (B.rightUnitorInv ((gpsCompL T z a a (T.id₁ a)).mapHom α)) (B.leftUnitorHom ((gpsCompL T z a a (T.id₁ a)).mapHom α))) := by
          repeat erw [B.vcomp_assoc]
          erw [← B.vcomp_assoc (B.hcomp (gpsLeftUnitIsoInv T α) _),
              B.interchange, B.vcomp_id, B.id_vcomp]
          have hSplit : B.hcomp (gpsLeftUnitIsoInv T α) ((T.leftUnitor z a).unit.hom.app x) =
              B.vcomp (B.hcomp (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α)) ((T.leftUnitor z a).unit.hom.app x))
                (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj x)))) := by
            erw [B.interchange, B.id_vcomp, B.vcomp_id]; rfl
          erw [hSplit, B.vcomp_assoc]
          congr 1
          erw [← B.vcomp_assoc (B.hcomp (gpsLeftUnitIsoInv T α) _),
              B.rightUnitorInv_natural (gpsLeftUnitIsoInv T α), B.vcomp_assoc,
              ← B.leftUnitor_natural (gpsLeftUnitIsoHom T α),
              ← B.vcomp_assoc (gpsLeftUnitIsoInv T α), gpsLeftUnitIso_inv_hom T α, B.id_vcomp]
          rfl
        erw [← hRHS]
        erw [h1]
        repeat erw [(T.hom z a).vcomp_assoc] at hLHS ⊢
        conv => rhs; repeat erw [(T.hom z a).vcomp_assoc]
        exact hLHS
    }
    inv := {
      app := fun x => (T.leftUnitor z a).unit.inv.app x
      naturality := fun {x y} α => by
        let B := T.hom z a
        have hOrig := (T.leftUnitor z a).unit.inv.naturality α
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id,
          gpsLeftUnitorPsNat, gpsLeftUnitorPsNatInv, GPSTricategoryData.leftUnitorNat] at hOrig ⊢
        have h1 := congrArg (fun m => B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj x))))
          (B.vcomp m (B.hcomp (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y))) (gpsLeftUnitIsoHom T α)))) hOrig
        have hLHS : B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj x))))
            (B.vcomp (B.vcomp (B.rightUnitorInv ((gpsLeftUnitSrc T z a).mapHom α))
              (B.vcomp (B.leftUnitorHom ((gpsLeftUnitSrc T z a).mapHom α))
                (B.hcomp ((T.leftUnitor z a).unit.inv.app y) (B.id₂ ((gpsLeftUnitSrc T z a).mapHom α)))))
              (B.hcomp (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y))) (gpsLeftUnitIsoHom T α))) =
            B.vcomp (B.rightUnitorInv ((gpsCompL T z a a (T.id₁ a)).mapHom α))
              (B.vcomp (B.leftUnitorHom ((gpsCompL T z a a (T.id₁ a)).mapHom α))
                (B.hcomp ((T.leftUnitor z a).unit.inv.app y) (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α)))) := by
          repeat erw [B.vcomp_assoc]
          erw [← B.vcomp_assoc (B.hcomp (gpsLeftUnitIsoInv T α) _),
              B.rightUnitorInv_natural (gpsLeftUnitIsoInv T α), B.vcomp_assoc]
          congr 1
          erw [B.interchange, B.vcomp_id, B.id_vcomp]
          have hSplit : B.hcomp ((T.leftUnitor z a).unit.inv.app y) (gpsLeftUnitIsoHom T α) =
              B.vcomp (B.hcomp (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj y))) (gpsLeftUnitIsoHom T α))
                (B.hcomp ((T.leftUnitor z a).unit.inv.app y) (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α))) := by
            erw [B.interchange, B.id_vcomp, B.vcomp_id]; rfl
          erw [hSplit, ← B.vcomp_assoc (B.leftUnitorHom _), ← B.leftUnitor_natural (gpsLeftUnitIsoHom T α),
              B.vcomp_assoc, ← B.vcomp_assoc (gpsLeftUnitIsoInv T α) (gpsLeftUnitIsoHom T α), gpsLeftUnitIso_inv_hom T α, B.id_vcomp]
          rfl
        have hRHS : B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.id₁ ((gpsCompL T z a a (T.id₁ a)).mapObj x))))
            (B.vcomp (B.vcomp (B.hcomp (B.id₂ ((gpsLeftUnitSrc T z a).mapHom α)) ((T.leftUnitor z a).unit.inv.app x))
              (B.vcomp (B.assocHom ((gpsLeftUnitSrc T z a).mapHom α) ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x))
                (B.vcomp (B.hcomp ((T.leftUnitor z a).invFun.natHom α) (B.id₂ ((T.leftUnitor z a).toFun.app x)))
                  (B.vcomp (B.assocInv ((T.leftUnitor z a).invFun.app y) α ((T.leftUnitor z a).toFun.app x))
                    (B.vcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).invFun.app y)) ((T.leftUnitor z a).toFun.natHom α))
                      (B.assocHom ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y) ((gpsLeftUnitSrc T z a).mapHom α)))))))
              (B.hcomp (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y))) (gpsLeftUnitIsoHom T α))) =
            B.vcomp (B.hcomp (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α)) ((T.leftUnitor z a).unit.inv.app x))
              (B.vcomp (B.assocHom ((gpsCompL T z a a (T.id₁ a)).mapHom α) ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x))
                (B.vcomp (B.hcomp (B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))) ((T.leftUnitor z a).invFun.natHom α)) (B.id₂ ((T.leftUnitor z a).toFun.app x)))
                  (B.vcomp (B.assocInv ((T.leftUnitor z a).invFun.app y) α ((T.leftUnitor z a).toFun.app x))
                    (B.vcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).invFun.app y)) (B.vcomp ((T.leftUnitor z a).toFun.natHom α) (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α))))
                      (B.assocHom ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y) ((gpsCompL T z a a (T.id₁ a)).mapHom α)))))) := by
          repeat erw [B.vcomp_assoc]
          erw [← B.vcomp_assoc (B.hcomp (gpsLeftUnitIsoInv T α) _),
              B.interchange, B.vcomp_id, B.id_vcomp]
          have hSplit : B.hcomp (gpsLeftUnitIsoInv T α) ((T.leftUnitor z a).unit.inv.app x) =
              B.vcomp (B.hcomp (B.id₂ ((gpsCompL T z a a (T.id₁ a)).mapHom α)) ((T.leftUnitor z a).unit.inv.app x))
                (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ (B.comp₁ ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x)))) := by
            erw [B.interchange, B.id_vcomp, B.vcomp_id]; rfl
          erw [hSplit, B.vcomp_assoc]
          congr 1
          erw [← B.vcomp_assoc (B.hcomp (gpsLeftUnitIsoInv T α) _),
              ← B.hcomp_id ((T.leftUnitor z a).invFun.app x) ((T.leftUnitor z a).toFun.app x),
              B.assoc_natural (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x)) (B.id₂ ((T.leftUnitor z a).toFun.app x)),
              B.vcomp_assoc]
          congr 1
          erw [← B.vcomp_assoc (B.hcomp (B.hcomp (gpsLeftUnitIsoInv T α) _) _),
              B.interchange, B.id_vcomp]
          congr 1; congr 1
          erw [← B.hcomp_id ((T.leftUnitor z a).invFun.app y) ((T.leftUnitor z a).toFun.app y),
              ← B.assoc_natural (B.id₂ ((T.leftUnitor z a).invFun.app y)) (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α),
              ← B.vcomp_assoc (B.hcomp (B.id₂ ((T.leftUnitor z a).invFun.app y)) _),
              B.interchange, B.id_vcomp]
          rfl
        dsimp only [B, gpsLeftUnitSrc] at h1 hLHS hRHS ⊢
        simp only [(T.hom z a).vcomp_assoc] at h1 hLHS hRHS ⊢
        exact hRHS.symm.trans (h1.trans hLHS)
    }
    inv_hom := (T.leftUnitor z a).unit.inv_hom
    hom_inv := (T.leftUnitor z a).unit.hom_inv
  }
  counit := {
    hom := {
      app := fun x => (T.leftUnitor z a).counit.hom.app x
      naturality := fun {x y} α => by
        let B := T.hom z a
        have hOrig := (T.leftUnitor z a).counit.hom.naturality α
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id,
          gpsLeftUnitorPsNat, gpsLeftUnitorPsNatInv, GPSTricategoryData.leftUnitorNat] at hOrig ⊢
        have hCancel : B.vcomp (B.hcomp (B.vcomp ((T.leftUnitor z a).toFun.natHom α) (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α))) (B.id₂ ((T.leftUnitor z a).invFun.app x)))
            (B.vcomp (B.assocInv ((T.leftUnitor z a).toFun.app y) ((gpsCompL T z a a (T.id₁ a)).mapHom α) ((T.leftUnitor z a).invFun.app x))
              (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))) ((T.leftUnitor z a).invFun.natHom α)))) =
            B.vcomp (B.hcomp ((T.leftUnitor z a).toFun.natHom α) (B.id₂ ((T.leftUnitor z a).invFun.app x)))
              (B.vcomp (B.assocInv ((T.leftUnitor z a).toFun.app y) ((gpsLeftUnitSrc T z a).mapHom α) ((T.leftUnitor z a).invFun.app x))
                (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) ((T.leftUnitor z a).invFun.natHom α))) := by
          have hSplit1 : B.hcomp (B.vcomp ((T.leftUnitor z a).toFun.natHom α) (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α))) (B.id₂ ((T.leftUnitor z a).invFun.app x)) =
              B.vcomp (B.hcomp ((T.leftUnitor z a).toFun.natHom α) (B.id₂ ((T.leftUnitor z a).invFun.app x)))
                (B.hcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α)) (B.id₂ ((T.leftUnitor z a).invFun.app x))) := by
            erw [B.interchange, B.id_vcomp]
          have hSplit2 : B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))) ((T.leftUnitor z a).invFun.natHom α)) =
              B.vcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))))
                (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) ((T.leftUnitor z a).invFun.natHom α)) := by
            erw [B.interchange, B.id_vcomp]
          erw [hSplit1, hSplit2]
          repeat erw [B.vcomp_assoc]
          congr 1
          erw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α)) _),
              B.assocInv_natural (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α) (B.id₂ ((T.leftUnitor z a).invFun.app x)),
              B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) _),
              B.interchange, B.id_vcomp]
          congr 1
          erw [B.interchange, B.id_vcomp, B.interchange, gpsLeftUnitIso_hom_inv T α, B.id_vcomp, B.hcomp_id, B.id_vcomp]; rfl
        have hNatEq := congrArg (fun w => B.vcomp (B.assocHom α ((T.leftUnitor z a).toFun.app x) ((T.leftUnitor z a).invFun.app x))
          (B.vcomp w (B.assocHom ((T.leftUnitor z a).toFun.app y) ((T.leftUnitor z a).invFun.app y) α))) hCancel
        repeat erw [B.vcomp_assoc] at hNatEq
        erw [hNatEq]
        exact hOrig
    }
    inv := {
      app := fun x => (T.leftUnitor z a).counit.inv.app x
      naturality := fun {x y} α => by
        let B := T.hom z a
        have hOrig := (T.leftUnitor z a).counit.inv.naturality α
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id,
          gpsLeftUnitorPsNat, gpsLeftUnitorPsNatInv, GPSTricategoryData.leftUnitorNat] at hOrig ⊢
        have hCancel : B.vcomp (B.hcomp (B.vcomp ((T.leftUnitor z a).toFun.natHom α) (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α))) (B.id₂ ((T.leftUnitor z a).invFun.app x)))
            (B.vcomp (B.assocInv ((T.leftUnitor z a).toFun.app y) ((gpsCompL T z a a (T.id₁ a)).mapHom α) ((T.leftUnitor z a).invFun.app x))
              (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))) ((T.leftUnitor z a).invFun.natHom α)))) =
            B.vcomp (B.hcomp ((T.leftUnitor z a).toFun.natHom α) (B.id₂ ((T.leftUnitor z a).invFun.app x)))
              (B.vcomp (B.assocInv ((T.leftUnitor z a).toFun.app y) ((gpsLeftUnitSrc T z a).mapHom α) ((T.leftUnitor z a).invFun.app x))
                (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) ((T.leftUnitor z a).invFun.natHom α))) := by
          have hSplit1 : B.hcomp (B.vcomp ((T.leftUnitor z a).toFun.natHom α) (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α))) (B.id₂ ((T.leftUnitor z a).invFun.app x)) =
              B.vcomp (B.hcomp ((T.leftUnitor z a).toFun.natHom α) (B.id₂ ((T.leftUnitor z a).invFun.app x)))
                (B.hcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α)) (B.id₂ ((T.leftUnitor z a).invFun.app x))) := by
            erw [B.interchange, B.id_vcomp]
          have hSplit2 : B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (B.vcomp (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))) ((T.leftUnitor z a).invFun.natHom α)) =
              B.vcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (B.hcomp (gpsLeftUnitIsoInv T α) (B.id₂ ((T.leftUnitor z a).invFun.app x))))
                (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) ((T.leftUnitor z a).invFun.natHom α)) := by
            erw [B.interchange, B.id_vcomp]
          erw [hSplit1, hSplit2]
          repeat erw [B.vcomp_assoc]
          congr 1
          erw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α)) _),
              B.assocInv_natural (B.id₂ ((T.leftUnitor z a).toFun.app y)) (gpsLeftUnitIsoHom T α) (B.id₂ ((T.leftUnitor z a).invFun.app x)),
              B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ ((T.leftUnitor z a).toFun.app y)) _),
              B.interchange, B.id_vcomp]
          congr 1
          erw [B.interchange, B.id_vcomp, B.interchange, gpsLeftUnitIso_hom_inv T α, B.id_vcomp, B.hcomp_id, B.id_vcomp]; rfl
        have hNatEq := congrArg (fun w => B.vcomp (B.assocHom α ((T.leftUnitor z a).toFun.app x) ((T.leftUnitor z a).invFun.app x))
          (B.vcomp w (B.assocHom ((T.leftUnitor z a).toFun.app y) ((T.leftUnitor z a).invFun.app y) α))) hCancel
        repeat erw [B.vcomp_assoc] at hNatEq
        erw [hNatEq]
        exact hOrig
    }
    inv_hom := (T.leftUnitor z a).counit.inv_hom
    hom_inv := (T.leftUnitor z a).counit.hom_inv
  }
  triangle_left := (T.leftUnitor z a).triangle_left
  triangle_right := (T.leftUnitor z a).triangle_right

/-- Adjoint equivalence structure on `lUnitRaw T a` in `(diagramGray (gpsDiagData T)).hom a a`. -/
def lUnitRaw_adjEquiv (T : GPSTricategory) (a : T.Obj) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat ((diagramGray (gpsDiagData T)).hom a a)) (lUnitRaw T a) :=
  Diag2Cell.mkAdjOfPointwise (lUnitRaw T a) fun z =>
    BicatAdjEquiv.s2Comp (S := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z a)))
      (strictifyMapId_adjEquiv (T.hom z a))
      (strictifyPsNat_adjEquiv (gpsLeftUnitorAdj T z a)).toBicatAdjEquiv

/-- 2-cell `stLeftUnitTo T a : (stToFun T a a).mapObj (T.id₁ a) ⇒ (st T).id₁ a` in `(st T).hom a a`. -/
def stLeftUnitTo (T : GPSTricategory) (a : T.Obj) :
    ((st T).hom a a).Hom ((stToFun T a a).mapObj (T.id₁ a)) ((st T).id₁ a) :=
  let raw : Diag2Cell (eval1G T (.cons (T.id₁ a) .nil)) (eval1G T .nil) :=
    s2TransportHom ((diagramGray (gpsDiagData T)).hom a a)
      rfl (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a))
  ⟨raw,
   fun z' z k k' Φ =>
     CubeCoh_transport (gpsNat2CellSpec T z' z Φ)
       rfl (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
       _ _ _ _
       rfl
       (cubeEdgePhiComp_idL (Δ := gpsDiagData T) k k'
         (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
         (Diag1Cell.id (gpsDiagData T) a)
         (gpsNat2CellPhiPath T z' z Φ .nil))
       (Diag2Cell.whiskerR (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a))
       (cubeEdgeCoh_whiskerR (Δ := gpsDiagData T) k k'
         (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
         (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a)
         (gpsNat2CellPhi_y1 T z' z Φ (T.id₁ a))
         (gpsNat2CellPhiPath T z' z Φ .nil)
         (gpsNat2CellPhiPath T z' z Φ .nil)
         (lUnitRaw_nat2Cell T a z' z Φ)),
   fun z'' z' z k' k =>
     CubeCoh_transport (gpsNatCompSpec T z'' z' z k' k)
       rfl (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
       _ _ _ _
       rfl
       (cubeCompPhiComp_idL (Δ := gpsDiagData T) k' k (T.comp₁ k k')
         (fun d => gpsCompRCompStrict T z'' z' z d k' k)
         (Diag1Cell.id (gpsDiagData T) a)
         (gpsNatCompPhiPath T z'' z' z k' k .nil))
       (Diag2Cell.whiskerR (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a))
       (cubeCompCoh_whiskerR (Δ := gpsDiagData T) k' k (T.comp₁ k k')
         (fun d => gpsCompRCompStrict T z'' z' z d k' k)
         (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a)
         (gpsNatCompPhi_y1 T z'' z' z k' k (T.id₁ a))
         (gpsNatCompPhiPath T z'' z' z k' k .nil)
         (gpsNatCompPhiPath T z'' z' z k' k .nil)
         (lUnitRaw_natComp T a z'' z' z k' k))⟩

/-- Full adjoint equivalence `stLeftUnit T a : (stToFun T a a).mapObj (T.id₁ a) ≃ (st T).id₁ a` in `(st T).hom a a`. -/
def stLeftUnit (T : GPSTricategory) (a : T.Obj) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat ((st T).hom a a)) (stLeftUnitTo T a) :=
  stAdjEquivOfRaw T (stLeftUnitTo T a)
    (BicatAdjEquiv.s2Transport rfl (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
      (BicatAdjEquiv.s2MapStrict2
        (GrayCategory.whiskerRFunctor (diagramGray (gpsDiagData T)) (Diag1Cell.id (gpsDiagData T) a))
        (lUnitRaw_adjEquiv T a)))

end StLeftUnit

end TriDHTT
