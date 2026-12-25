import TriDHTT.Coherence.GPSStrictify

set_option autoImplicit false

namespace TriDHTT

/-! # Stage 3C: Construction of `st (T : GPSTricategory) : GrayCategory`

This module builds on the frozen `GPSStrictify.lean` infrastructure (`gpsRawGray`, `CubeSpec`,
`CubePhi`, `CubeCoh`, `cube_conj_core`, `cube_whiskerL_core`, `cube_whiskerR_core`) to define:
1. `gpsNat2CellPred T : GraySub2Pred (gpsRawGray T)` (naturality of 2-cells in 2-cells `β : k₁ ⇒ k₂`),
2. `gpsNatCompPred T : GraySub2Pred (gpsRawGray T)` (compatibility of 2-cells with 1-cell composition `k₁ ∘ k₂`),
3. `st (T : GPSTricategory) : GrayCategory`.
-/

section CubeInterHelpers

private theorem s2Mod_whiskerL_id {A B C : Strict2Cat}
    (H : Strict2Functor B C) {F₁ F₂ : Strict2Functor A B} (α : Strict2PsNat F₁ F₂) :
    (Strict2Mod.id α).whiskerL H = Strict2Mod.id (α.whiskerL H) := by
  refine Strict2Mod.ext fun x => ?_
  exact H.map_id₂ (α.app x)

/-- Abstract cancellation lemma in any `Strict2Cat` for `cube_inter_G_lemma`. -/
private theorem cube_inter_G_core (P : Strict2Cat)
    {u1 u2 u1' u2' w1 w2 w1' w2' : P.Obj}
    {gn1_1 : P.Hom u1 u1'} {gn1_2 : P.Hom u2 u2'}
    {gn2_1 : P.Hom w1 w1'} {gn2_2 : P.Hom w2 w2'}
    {sbm1 : P.Hom u1' w1'} {sbm2 : P.Hom u2' w2'}
    {sb1 : P.Hom u1 w1} {sb2 : P.Hom u2 w2}
    {t1z : P.Hom u1 u2} {t1b : P.Hom u1' u2'}
    {t2z : P.Hom w1 w2} {t2b : P.Hom w1' w2'}
    (iG1 : P.Hom2 (P.comp₁ gn1_2 t1z) (P.comp₁ t1b gn1_1))
    (iG2 : P.Hom2 (P.comp₁ gn2_2 t2z) (P.comp₁ t2b gn2_1))
    (iBm : P.Hom2 (P.comp₁ sbm2 t1b) (P.comp₁ t2b sbm1))
    (iB : P.Hom2 (P.comp₁ sb2 t1z) (P.comp₁ t2z sb1))
    (φG1 : P.Hom2 (P.comp₁ gn2_1 sb1) (P.comp₁ sbm1 gn1_1))
    (φG2 : P.Hom2 (P.comp₁ gn2_2 sb2) (P.comp₁ sbm2 gn1_2))
    (h : P.vcomp
          (P.vcomp (P.eqToHom₂ (P.assoc₁ t2b sbm1 gn1_1))
            (P.vcomp (P.hcomp iBm (P.id₂ gn1_1))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 t1b gn1_1).symm)
                (P.vcomp (P.hcomp (P.id₂ sbm2) iG1)
                  (P.eqToHom₂ (P.assoc₁ sbm2 gn1_2 t1z))))))
          (P.hcomp φG2 (P.id₂ t1z)) =
        P.vcomp (P.hcomp (P.id₂ t2b) φG1)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ t2b gn2_1 sb1))
            (P.vcomp (P.hcomp iG2 (P.id₂ sb1))
              (P.vcomp (P.eqToHom₂ (P.assoc₁ gn2_2 t2z sb1).symm)
                (P.vcomp (P.hcomp (P.id₂ gn2_2) iB)
                  (P.eqToHom₂ (P.assoc₁ gn2_2 sb2 t1z))))))) :
    P.vcomp (P.hcomp iBm (P.id₂ gn1_1))
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 t1b gn1_1).symm)
        (P.vcomp (P.hcomp (P.id₂ sbm2) iG1)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 gn1_2 t1z))
            (P.vcomp (P.hcomp φG2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ gn2_2 sb2 t1z).symm))))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ t2b sbm1 gn1_1).symm)
      (P.vcomp (P.hcomp (P.id₂ t2b) φG1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ t2b gn2_1 sb1))
          (P.vcomp (P.hcomp iG2 (P.id₂ sb1))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ gn2_2 t2z sb1).symm)
              (P.hcomp (P.id₂ gn2_2) iB))))) := by
  have hcomp := congrArg (fun m =>
    P.vcomp (P.eqToHom₂ (P.assoc₁ t2b sbm1 gn1_1).symm)
      (P.vcomp m (P.eqToHom₂ (P.assoc₁ gn2_2 sb2 t1z).symm))) h
  simp only [P.vcomp_assoc] at hcomp
  repeat rw [s2_eqToHom₂_vcomp_assoc P] at hcomp
  repeat rw [s2_eqToHom₂_vcomp_left P] at hcomp
  repeat rw [s2_eqToHom₂_symm_left P] at hcomp
  repeat rw [s2_eqToHom₂_symm_right P] at hcomp
  simp only [Strict2CatCore.eqToHom₂_refl, P.id_vcomp, P.vcomp_id] at hcomp
  exact hcomp

/-- Interchanger naturality helper matching the `hG` hypothesis of `cube_whiskerL_core`. -/
theorem cube_inter_G_lemma {A B B' C C' : Strict2Cat}
    {D₁b D₂b : Strict2Functor B B'} {D₁c D₂c : Strict2Functor C C'}
    (σb : Strict2PsNat D₁b D₂b) (σc : Strict2PsNat D₁c D₂c)
    {Gz : Strict2Functor B C} {Gz' : Strict2Functor B' C'} {F₁ F₂ : Strict2Functor A B}
    {gn1 : Strict2PsNat (D₁c.comp Gz) (Gz'.comp D₁b)}
    {gn2 : Strict2PsNat (D₂c.comp Gz) (Gz'.comp D₂b)}
    (φG : Strict2Mod (gn2.vcomp (σc.whiskerR Gz)) ((σb.whiskerL Gz').vcomp gn1))
    (α : Strict2PsNat F₁ F₂) :
    let P := PsNat2Cat A C'
    let sbm1 : Strict2PsNat ((Gz'.comp D₁b).comp F₁) ((Gz'.comp D₂b).comp F₁) := (σb.whiskerL Gz').whiskerR F₁
    let sbm2 : Strict2PsNat ((Gz'.comp D₁b).comp F₂) ((Gz'.comp D₂b).comp F₂) := (σb.whiskerL Gz').whiskerR F₂
    let sb1 : Strict2PsNat ((D₁c.comp Gz).comp F₁) ((D₂c.comp Gz).comp F₁) := (σc.whiskerR Gz).whiskerR F₁
    let sb2 : Strict2PsNat ((D₁c.comp Gz).comp F₂) ((D₂c.comp Gz).comp F₂) := (σc.whiskerR Gz).whiskerR F₂
    let gn1_1 := gn1.whiskerR F₁; let gn1_2 := gn1.whiskerR F₂
    let gn2_1 := gn2.whiskerR F₁; let gn2_2 := gn2.whiskerR F₂
    let t1z := α.whiskerL (D₁c.comp Gz); let t2z := α.whiskerL (D₂c.comp Gz)
    let t1b := α.whiskerL (Gz'.comp D₁b); let t2b := α.whiskerL (Gz'.comp D₂b)
    let iG1 : P.Hom2 (P.comp₁ gn1_2 t1z) (P.comp₁ t1b gn1_1) := Strict2Mod.inter gn1 α
    let iG2 : P.Hom2 (P.comp₁ gn2_2 t2z) (P.comp₁ t2b gn2_1) := Strict2Mod.inter gn2 α
    let iBm : P.Hom2 (P.comp₁ sbm2 t1b) (P.comp₁ t2b sbm1) := Strict2Mod.inter (σb.whiskerL Gz') α
    let iB : P.Hom2 (P.comp₁ sb2 t1z) (P.comp₁ t2z sb1) := Strict2Mod.inter (σc.whiskerR Gz) α
    let φG1 : P.Hom2 (P.comp₁ gn2_1 sb1) (P.comp₁ sbm1 gn1_1) := φG.whiskerR F₁
    let φG2 : P.Hom2 (P.comp₁ gn2_2 sb2) (P.comp₁ sbm2 gn1_2) := φG.whiskerR F₂
    P.vcomp (P.hcomp iBm (P.id₂ gn1_1))
      (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 t1b gn1_1).symm)
        (P.vcomp (P.hcomp (P.id₂ sbm2) iG1)
          (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 gn1_2 t1z))
            (P.vcomp (P.hcomp φG2 (P.id₂ t1z)) (P.eqToHom₂ (P.assoc₁ gn2_2 sb2 t1z).symm))))) =
    P.vcomp (P.eqToHom₂ (P.assoc₁ t2b sbm1 gn1_1).symm)
      (P.vcomp (P.hcomp (P.id₂ t2b) φG1)
        (P.vcomp (P.eqToHom₂ (P.assoc₁ t2b gn2_1 sb1))
          (P.vcomp (P.hcomp iG2 (P.id₂ sb1))
            (P.vcomp (P.eqToHom₂ (P.assoc₁ gn2_2 t2z sb1).symm)
              (P.hcomp (P.id₂ gn2_2) iB))))) := by
  intro P sbm1 sbm2 sb1 sb2 gn1_1 gn1_2 gn2_1 gn2_2 t1z t2z t1b t2b iG1 iG2 iBm iB φG1 φG2
  have hnat := s2Mod_inter_natural φG (Strict2Mod.id α)
  rw [s2Mod_whiskerL_id, s2Mod_whiskerL_id] at hnat
  have hL : Strict2Mod.inter ((σb.whiskerL Gz').vcomp gn1) α =
      P.vcomp (P.eqToHom₂ (P.assoc₁ t2b sbm1 gn1_1))
        (P.vcomp (P.hcomp iBm (P.id₂ gn1_1))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ sbm2 t1b gn1_1).symm)
            (P.vcomp (P.hcomp (P.id₂ sbm2) iG1)
              (P.eqToHom₂ (P.assoc₁ sbm2 gn1_2 t1z))))) := s2Mod_inter_vcomp_left (σb.whiskerL Gz') gn1 α
  have hR : Strict2Mod.inter (gn2.vcomp (σc.whiskerR Gz)) α =
      P.vcomp (P.eqToHom₂ (P.assoc₁ t2b gn2_1 sb1))
        (P.vcomp (P.hcomp iG2 (P.id₂ sb1))
          (P.vcomp (P.eqToHom₂ (P.assoc₁ gn2_2 t2z sb1).symm)
            (P.vcomp (P.hcomp (P.id₂ gn2_2) iB)
              (P.eqToHom₂ (P.assoc₁ gn2_2 sb2 t1z))))) := s2Mod_inter_vcomp_left gn2 (σc.whiskerR Gz) α
  change P.vcomp (Strict2Mod.inter ((σb.whiskerL Gz').vcomp gn1) α) (P.hcomp φG2 (P.id₂ t1z)) =
    P.vcomp (P.hcomp (P.id₂ t2b) φG1) (Strict2Mod.inter (gn2.vcomp (σc.whiskerR Gz)) α) at hnat
  rw [hL, hR] at hnat
  exact cube_inter_G_core P iG1 iG2 iBm iB φG1 φG2 hnat

/-- Pointwise core for `cube_inter_F_lemma` over arbitrary arrows in `B` and `β : Strict2PsNat G₁ G₂`. -/
private theorem cube_inter_F_pointwise {B C : Strict2Cat}
    {G₁ G₂ : Strict2Functor B C} (β : Strict2PsNat G₁ G₂)
    {x₀ x₁ x₂ x₃ : B.Obj}
    (f1 : B.Hom x₀ x₁) (sa : B.Hom x₁ x₃)
    (sb : B.Hom x₀ x₂) (f2 : B.Hom x₂ x₃)
    (φ : B.Hom2 (B.comp₁ f2 sb) (B.comp₁ sa f1)) :
    C.vcomp (C.hcomp (C.id₂ (G₂.mapHom sa)) (β.natInv f1))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ (G₂.mapHom sa) (G₂.mapHom f1) (β.app x₀)))
        (C.vcomp (C.hcomp (C.vcomp (C.eqToHom₂ (G₂.map_comp₁ sa f1))
                    (C.vcomp (G₂.mapHom2 φ) (C.eqToHom₂ (G₂.map_comp₁ f2 sb).symm)))
                  (C.id₂ (β.app x₀)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G₂.mapHom f2) (G₂.mapHom sb) (β.app x₀)).symm)
            (C.hcomp (C.id₂ (G₂.mapHom f2)) (β.natHom sb))))) =
    C.vcomp (C.eqToHom₂ (C.assoc₁ (G₂.mapHom sa) (β.app x₁) (G₁.mapHom f1)))
      (C.vcomp (C.hcomp (β.natHom sa) (C.id₂ (G₁.mapHom f1)))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (β.app x₃) (G₁.mapHom sa) (G₁.mapHom f1)).symm)
          (C.vcomp (C.hcomp (C.id₂ (β.app x₃))
                    (C.vcomp (C.eqToHom₂ (G₁.map_comp₁ sa f1))
                      (C.vcomp (G₁.mapHom2 φ) (C.eqToHom₂ (G₁.map_comp₁ f2 sb).symm))))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ (β.app x₃) (G₁.mapHom f2) (G₁.mapHom sb)))
              (C.vcomp (C.hcomp (β.natInv f2) (C.id₂ (G₁.mapHom sb)))
                (C.eqToHom₂ (C.assoc₁ (G₂.mapHom f2) (β.app x₂) (G₁.mapHom sb)).symm)))))) := by
  have hnat := β.nat_naturality φ
  have hcompL := β.nat_comp sa f1
  have hcompR := β.nat_comp f2 sb
  have hi1 := β.nat_inv_hom f1
  have hi2 := β.nat_hom_inv f2
  simp only [s2_hcomp_vcomp_id C, s2_hcomp_id_vcomp C,
    s2_hcomp_eqToHom₂_id C, s2_hcomp_id_eqToHom₂ C, C.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc C]
  repeat rw [s2_eqToHom₂_vcomp_left C]
  have hIns :
      C.hcomp (C.id₂ (G₂.mapHom f2)) (β.natHom sb) =
      C.vcomp (C.hcomp (C.id₂ (G₂.mapHom f2)) (β.natHom sb))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (G₂.mapHom f2) (β.app x₂) (G₁.mapHom sb)))
          (C.vcomp (C.hcomp (β.natHom f2) (C.id₂ (G₁.mapHom sb)))
            (C.vcomp (C.hcomp (β.natInv f2) (C.id₂ (G₁.mapHom sb)))
              (C.eqToHom₂ (C.assoc₁ (G₂.mapHom f2) (β.app x₂) (G₁.mapHom sb)).symm)))) := by
    rw [← C.vcomp_assoc (C.hcomp (β.natHom f2) _), ← s2_hcomp_vcomp_id C, hi2, C.hcomp_id, C.id_vcomp,
        s2_eqToHom₂_symm_right C, C.vcomp_id]
  rw [hIns]
  have hre1 : ∀ {f0 : C.Hom _ _} (tail : C.Hom2 f0 (C.comp₁ (C.comp₁ (β.app x₃) (G₁.mapHom f2)) (G₁.mapHom sb))),
      C.vcomp (C.hcomp (C.id₂ (G₂.mapHom f2)) (β.natHom sb))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (G₂.mapHom f2) (β.app x₂) (G₁.mapHom sb)))
          (C.vcomp (C.hcomp (β.natHom f2) (C.id₂ (G₁.mapHom sb))) tail)) =
      C.vcomp
        (C.vcomp (C.hcomp (C.id₂ (G₂.mapHom f2)) (β.natHom sb))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G₂.mapHom f2) (β.app x₂) (G₁.mapHom sb)))
            (C.hcomp (β.natHom f2) (C.id₂ (G₁.mapHom sb))))) tail := by
    intro _ tail; simp only [C.vcomp_assoc]
  rw [hre1, hcompR.symm]
  simp only [C.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc C]
  repeat rw [s2_eqToHom₂_vcomp_left C]
  simp only [Strict2CatCore.eqToHom₂_refl, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (G₂.mapHom2 φ) _), hnat.symm]
  have hL_rew :
      C.vcomp (C.eqToHom₂ ((congrArg (fun u => C.comp₁ u (β.app x₀)) (G₂.map_comp₁ sa f1)).trans
          (C.assoc₁ (G₂.mapHom sa) (G₂.mapHom f1) (β.app x₀))))
        (β.natHom (B.comp₁ sa f1)) =
      C.vcomp (C.hcomp (C.id₂ (G₂.mapHom sa)) (β.natHom f1))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (G₂.mapHom sa) (β.app x₁) (G₁.mapHom f1)))
          (C.vcomp (C.hcomp (β.natHom sa) (C.id₂ (G₁.mapHom f1)))
            (C.eqToHom₂ ((congrArg (fun u => C.comp₁ (β.app x₃) u) (G₁.map_comp₁ sa f1)).trans
              (C.assoc₁ (β.app x₃) (G₁.mapHom sa) (G₁.mapHom f1)).symm)))) := by
    have h := congrArg (fun m => C.vcomp m
      (C.eqToHom₂ ((congrArg (fun u => C.comp₁ (β.app x₃) u) (G₁.map_comp₁ sa f1)).trans
        (C.assoc₁ (β.app x₃) (G₁.mapHom sa) (G₁.mapHom f1)).symm))) hcompL
    simp only [C.vcomp_assoc] at h
    repeat rw [s2_eqToHom₂_vcomp_assoc C] at h
    repeat rw [s2_eqToHom₂_vcomp_left C] at h
    simp only [Strict2CatCore.eqToHom₂_refl, C.vcomp_id] at h
    exact h
  rw [C.vcomp_assoc, ← C.vcomp_assoc (C.eqToHom₂ _) (β.natHom (B.comp₁ sa f1)), hL_rew]
  simp only [C.vcomp_assoc]
  repeat rw [s2_eqToHom₂_vcomp_assoc C]
  repeat rw [s2_eqToHom₂_vcomp_left C]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (β.natInv f1)) (C.hcomp (C.id₂ _) (β.natHom f1)),
      ← s2_hcomp_id_vcomp C, hi1, C.hcomp_id, C.id_vcomp]

/-- Interchanger naturality helper matching the `hF` hypothesis of `cube_whiskerR_core`. -/
theorem cube_inter_F_lemma {A A' B B' C : Strict2Cat}
    {D₁a D₂a : Strict2Functor A A'} {D₁b D₂b : Strict2Functor B B'}
    (σa : Strict2PsNat D₁a D₂a) (σb : Strict2PsNat D₁b D₂b)
    {Fz : Strict2Functor A B} {Fz' : Strict2Functor A' B'} {G₁ G₂ : Strict2Functor B' C}
    {fn1 : Strict2PsNat (D₁b.comp Fz) (Fz'.comp D₁a)}
    {fn2 : Strict2PsNat (D₂b.comp Fz) (Fz'.comp D₂a)}
    (φF : Strict2Mod (fn2.vcomp (σb.whiskerR Fz)) ((σa.whiskerL Fz').vcomp fn1))
    (β : Strict2PsNat G₁ G₂) :
    let P := PsNat2Cat A C
    let sa1 : Strict2PsNat (G₁.comp (Fz'.comp D₁a)) (G₁.comp (Fz'.comp D₂a)) := (σa.whiskerL Fz').whiskerL G₁
    let sa2 : Strict2PsNat (G₂.comp (Fz'.comp D₁a)) (G₂.comp (Fz'.comp D₂a)) := (σa.whiskerL Fz').whiskerL G₂
    let sbm1 : Strict2PsNat (G₁.comp (D₁b.comp Fz)) (G₁.comp (D₂b.comp Fz)) := (σb.whiskerR Fz).whiskerL G₁
    let sbm2 : Strict2PsNat (G₂.comp (D₁b.comp Fz)) (G₂.comp (D₂b.comp Fz)) := (σb.whiskerR Fz).whiskerL G₂
    let fn1_1 := fn1.whiskerL G₁; let fn1_2 := fn1.whiskerL G₂
    let fn2_1 := fn2.whiskerL G₁; let fn2_2 := fn2.whiskerL G₂
    let t1b := β.whiskerR (D₁b.comp Fz); let t2b := β.whiskerR (D₂b.comp Fz)
    let t1z' := β.whiskerR (Fz'.comp D₁a); let t2z' := β.whiskerR (Fz'.comp D₂a)
    let iF1 : P.Hom2 (P.comp₁ fn1_2 t1b) (P.comp₁ t1z' fn1_1) := Strict2Mod.interInv β fn1
    let iF2 : P.Hom2 (P.comp₁ fn2_2 t2b) (P.comp₁ t2z' fn2_1) := Strict2Mod.interInv β fn2
    let iA : P.Hom2 (P.comp₁ t2z' sa1) (P.comp₁ sa2 t1z') := Strict2Mod.inter β (σa.whiskerL Fz')
    let iAm : P.Hom2 (P.comp₁ t2b sbm1) (P.comp₁ sbm2 t1b) := Strict2Mod.inter β (σb.whiskerR Fz)
    let φF1 : P.Hom2 (P.comp₁ fn2_1 sbm1) (P.comp₁ sa1 fn1_1) :=
      P.vcomp (P.eqToHom₂ (Strict2PsNat.whiskerL_vcomp G₁ (σa.whiskerL Fz') fn1))
        (P.vcomp (φF.whiskerL G₁) (P.eqToHom₂ (Strict2PsNat.whiskerL_vcomp G₁ fn2 (σb.whiskerR Fz)).symm))
    let φF2 : P.Hom2 (P.comp₁ fn2_2 sbm2) (P.comp₁ sa2 fn1_2) :=
      P.vcomp (P.eqToHom₂ (Strict2PsNat.whiskerL_vcomp G₂ (σa.whiskerL Fz') fn1))
        (P.vcomp (φF.whiskerL G₂) (P.eqToHom₂ (Strict2PsNat.whiskerL_vcomp G₂ fn2 (σb.whiskerR Fz)).symm))
    P.vcomp (P.hcomp (P.id₂ sa2) iF1)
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
                (P.eqToHom₂ (P.assoc₁ fn2_2 t2b sbm1).symm)))))) := by
  intro P sa1 sa2 sbm1 sbm2 fn1_1 fn1_2 fn2_1 fn2_2 t1b t2b t1z' t2z' iF1 iF2 iA iAm φF1 φF2
  refine Strict2Mod.ext fun x => ?_
  have heq : ∀ {H₁ H₂ : Strict2Functor A C} {u v : Strict2PsNat H₁ H₂} (h : u = v),
      (P.eqToHom₂ h).app x = C.eqToHom₂ (congrArg (fun t => t.app x) h) := fun h => by
    cases h; rfl
  have hvc : ∀ {H₁ H₂ : Strict2Functor A C} {u v w : Strict2PsNat H₁ H₂}
      (Ψ : Strict2Mod v w) (Φ : Strict2Mod u v),
      (P.vcomp Ψ Φ).app x = C.vcomp (Ψ.app x) (Φ.app x) := fun _ _ => rfl
  have hhc : ∀ {H₁ H₂ H₃ : Strict2Functor A C} {u₁ u₂ : Strict2PsNat H₂ H₃} {v₁ v₂ : Strict2PsNat H₁ H₂}
      (Ψ : Strict2Mod u₁ u₂) (Φ : Strict2Mod v₁ v₂),
      (P.hcomp Ψ Φ).app x = C.hcomp (Ψ.app x) (Φ.app x) := fun _ _ => rfl
  have hid : ∀ {H₁ H₂ : Strict2Functor A C} (u : Strict2PsNat H₁ H₂),
      (P.id₂ u).app x = C.id₂ (u.app x) := fun _ => rfl
  dsimp only [sa1, sa2, sbm1, sbm2, fn1_1, fn1_2, fn2_1, fn2_2, t1b, t2b, t1z', t2z', iF1, iF2, iA, iAm, φF1, φF2]
  simp only [hvc, hhc, hid, heq]
  exact cube_inter_F_pointwise β (fn1.app x) (Fz'.mapHom (σa.app x)) (σb.app (Fz.mapObj x)) (fn2.app x) (φF.app x)

end CubeInterHelpers

/-! ## Strictification Modification Helpers -/

section StrictifyModHelpers

private theorem ps_map_leftUnitorInv {B C : Bicategory} (Q : Pseudofunctor B C)
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (C.hcomp (Q.mapIdInv b) (C.id₂ (Q.mapHom f)))
      (C.vcomp (Q.mapCompInv (B.id₁ b) f) (Q.mapHom2 (B.leftUnitorInv f))) =
    C.leftUnitorInv (Q.mapHom f) := by
  have h := congrArg (fun m => C.vcomp (C.hcomp (Q.mapIdInv b) (C.id₂ (Q.mapHom f)))
    (C.vcomp (Q.mapCompInv (B.id₁ b) f)
      (C.vcomp (Q.mapHom2 (B.leftUnitorInv f)) (C.vcomp m (C.leftUnitorInv (Q.mapHom f))))))
    (Q.map_leftUnitor f)
  simp only [C.vcomp_assoc] at h
  rw [C.leftUnitor_hom_inv, C.vcomp_id,
      ← C.vcomp_assoc (Q.mapHom2 (B.leftUnitorInv f)), ← Q.map_vcomp,
      B.leftUnitor_inv_hom, Q.map_id₂, C.id_vcomp,
      ← C.vcomp_assoc (Q.mapCompInv _ _), Q.mapComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (Q.mapIdInv b) _), C.interchange, Q.mapId_inv_hom,
      C.id_vcomp, C.hcomp_id, C.id_vcomp] at h
  exact h.symm

private theorem ps_map_assoc_hom_inv {B C : Bicategory} (Q : Pseudofunctor B C)
    {a b c d : B.Obj} (h : B.Hom c d) (g : B.Hom b c) (f : B.Hom a b) :
    C.vcomp (Q.mapCompHom h (B.comp₁ g f))
      (C.vcomp (C.hcomp (C.id₂ (Q.mapHom h)) (Q.mapCompHom g f))
        (C.vcomp (C.assocHom (Q.mapHom h) (Q.mapHom g) (Q.mapHom f))
          (C.vcomp (C.hcomp (Q.mapCompInv h g) (C.id₂ (Q.mapHom f)))
            (Q.mapCompInv (B.comp₁ h g) f)))) =
    Q.mapHom2 (B.assocHom h g f) := by
  have h1 := congrArg (fun m => C.vcomp m
    (C.vcomp (C.hcomp (Q.mapCompInv h g) (C.id₂ (Q.mapHom f)))
      (Q.mapCompInv (B.comp₁ h g) f))) (Q.map_assoc h g f)
  simp only [C.vcomp_assoc] at h1
  rw [← C.vcomp_assoc (C.hcomp (Q.mapCompHom h g) _), C.interchange, Q.mapComp_hom_inv,
      C.id_vcomp, C.hcomp_id, C.id_vcomp,
      Q.mapComp_hom_inv, C.vcomp_id] at h1
  exact h1.symm

private theorem ps_map_assocInv {B C : Bicategory} (Q : Pseudofunctor B C)
    {a b c d : B.Obj} (h : B.Hom c d) (g : B.Hom b c) (f : B.Hom a b) :
    C.vcomp (Q.mapCompHom (B.comp₁ h g) f)
      (C.vcomp (C.hcomp (Q.mapCompHom h g) (C.id₂ (Q.mapHom f)))
        (C.vcomp (C.assocInv (Q.mapHom h) (Q.mapHom g) (Q.mapHom f))
          (C.vcomp (C.hcomp (C.id₂ (Q.mapHom h)) (Q.mapCompInv g f))
            (Q.mapCompInv h (B.comp₁ g f))))) =
    Q.mapHom2 (B.assocInv h g f) := by
  have h1 := ps_map_assoc_hom_inv Q h g f
  have h2 := congrArg (fun m => C.vcomp (Q.mapCompHom (B.comp₁ h g) f)
    (C.vcomp (C.hcomp (Q.mapCompHom h g) (C.id₂ (Q.mapHom f)))
      (C.vcomp (C.assocInv (Q.mapHom h) (Q.mapHom g) (Q.mapHom f))
        (C.vcomp (C.hcomp (C.id₂ (Q.mapHom h)) (Q.mapCompInv g f))
          (C.vcomp (Q.mapCompInv h (B.comp₁ g f)) (C.vcomp m (Q.mapHom2 (B.assocInv h g f)))))))) h1
  simp only [C.vcomp_assoc] at h2
  rw [← Q.map_vcomp, B.assoc_hom_inv, Q.map_id₂, C.vcomp_id] at h2
  rw [← C.vcomp_assoc (Q.mapCompInv h (B.comp₁ g f)), Q.mapComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (Q.mapHom h)) (Q.mapCompInv g f)), C.interchange,
      C.id_vcomp, Q.mapComp_inv_hom, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.assocInv _ _ _), C.assoc_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (Q.mapCompHom h g) _), C.interchange, Q.mapComp_hom_inv,
      C.id_vcomp, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (Q.mapCompHom (B.comp₁ h g) f), Q.mapComp_hom_inv, C.id_vcomp] at h2
  exact h2.symm

/-- Left-whiskering of a pseudonatural transformation `α : P₁ ⇒ P₂` by a pseudofunctor `Q : B → C`. -/
def psNatWhiskerL {A B C : Bicategory}
    (Q : Pseudofunctor B C) {P₁ P₂ : Pseudofunctor A B}
    (α : PseudonaturalTrans P₁ P₂) :
    PseudonaturalTrans (Q.comp P₁) (Q.comp P₂) where
  app x := Q.mapHom (α.app x)
  natHom {x y} f :=
    C.vcomp (Q.mapCompInv (P₂.mapHom f) (α.app x))
      (C.vcomp (Q.mapHom2 (α.natHom f)) (Q.mapCompHom (α.app y) (P₁.mapHom f)))
  natInv {x y} f :=
    C.vcomp (Q.mapCompInv (α.app y) (P₁.mapHom f))
      (C.vcomp (Q.mapHom2 (α.natInv f)) (Q.mapCompHom (P₂.mapHom f) (α.app x)))
  nat_inv_hom {x y} f := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapCompHom (P₂.mapHom f) (α.app x)), Q.mapComp_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (Q.mapHom2 (α.natInv f)), ← Q.map_vcomp, α.nat_inv_hom, Q.map_id₂, C.id_vcomp,
        Q.mapComp_inv_hom]
  nat_hom_inv {x y} f := by
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapCompHom (α.app y) (P₁.mapHom f)), Q.mapComp_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (Q.mapHom2 (α.natHom f)), ← Q.map_vcomp, α.nat_hom_inv, Q.map_id₂, C.id_vcomp,
        Q.mapComp_inv_hom]
  nat_naturality {x y f g} Φ := by
    dsimp only [Pseudofunctor.comp]
    simp only [C.vcomp_assoc]
    rw [← Q.map_id₂ (α.app y), ← Q.mapComp_natural (B.id₂ (α.app y)) (P₁.mapHom2 Φ)]
    rw [← C.vcomp_assoc (Q.mapHom2 (α.natHom g)), ← Q.map_vcomp, ← α.nat_naturality Φ, Q.map_vcomp]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapCompInv (P₂.mapHom g) (α.app x)),
        ← Q.mapCompInv_natural (P₂.mapHom2 Φ) (B.id₂ (α.app x)), Q.map_id₂]
    simp only [C.vcomp_assoc]
  nat_id x := by
    dsimp only [Pseudofunctor.comp]
    have hα := congrArg Q.mapHom2 (α.nat_id x)
    simp only [Q.map_vcomp] at hα
    have h1 := congrArg (fun m => C.vcomp (Q.mapCompInv (P₂.mapHom (A.id₁ x)) (α.app x))
      (C.vcomp m (C.vcomp (Q.mapCompHom (α.app x) (B.id₁ (P₁.mapObj x)))
        (C.hcomp (C.id₂ (Q.mapHom (α.app x))) (Q.mapIdHom (P₁.mapObj x)))))) hα
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (P₂.mapHom (A.id₁ x)) (α.app x)) (Q.mapHom2 (B.hcomp (P₂.mapIdHom x) _)),
        ← Q.mapCompInv_natural (P₂.mapIdHom x) (B.id₂ (α.app x)), Q.map_id₂] at h1
    simp only [C.vcomp_assoc] at h1
    rw [Q.map_rightUnitor (α.app x)] at h1
    have hL := ps_map_leftUnitorInv Q (α.app x)
    have h2 : C.vcomp (C.hcomp (Q.mapIdHom (P₂.mapObj x)) (C.id₂ (Q.mapHom (α.app x)))) (C.leftUnitorInv (Q.mapHom (α.app x))) =
        C.vcomp (Q.mapCompInv (B.id₁ (P₂.mapObj x)) (α.app x)) (Q.mapHom2 (B.leftUnitorInv (α.app x))) := by
      rw [← hL, ← C.vcomp_assoc, C.interchange, Q.mapId_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (Q.mapCompInv (B.id₁ (P₂.mapObj x)) (α.app x)), ← h2] at h1
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (C.hcomp (Q.mapHom2 (P₂.mapIdHom x)) _), C.interchange, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (B.id₂ (α.app x)) (P₁.mapIdHom x))),
        Q.mapComp_natural (B.id₂ (α.app x)) (P₁.mapIdHom x), Q.map_id₂] at h1
    simp only [C.vcomp_assoc] at h1
    rw [C.interchange, C.id_vcomp] at h1
    simpa only [C.vcomp_assoc] using h1
  nat_comp {x y z} g f := by
    dsimp only [Pseudofunctor.comp]
    have hα := congrArg Q.mapHom2 (α.nat_comp g f)
    simp only [Q.map_vcomp] at hα
    rw [← ps_map_assocInv Q (P₂.mapHom g) (P₂.mapHom f) (α.app x),
        ← ps_map_assoc_hom_inv Q (P₂.mapHom g) (α.app y) (P₁.mapHom f),
        ← ps_map_assocInv Q (α.app z) (P₁.mapHom g) (P₁.mapHom f)] at hα
    simp only [C.vcomp_assoc] at hα
    have h1 := congrArg (fun m => C.vcomp (Q.mapCompInv (P₂.mapHom (A.comp₁ g f)) (α.app x))
      (C.vcomp m (C.vcomp (Q.mapCompHom (α.app z) (B.comp₁ (P₁.mapHom g) (P₁.mapHom f)))
        (C.hcomp (C.id₂ (Q.mapHom (α.app z))) (Q.mapCompHom (P₁.mapHom g) (P₁.mapHom f)))))) hα
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (P₂.mapHom (A.comp₁ g f)) (α.app x)) (Q.mapHom2 (B.hcomp (P₂.mapCompHom g f) _)),
        ← Q.mapCompInv_natural (P₂.mapCompHom g f) (B.id₂ (α.app x)), Q.map_id₂] at h1
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (B.comp₁ (P₂.mapHom g) (P₂.mapHom f)) (α.app x)),
        Q.mapComp_inv_hom, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (C.hcomp (Q.mapHom2 (P₂.mapCompHom g f)) _), C.interchange, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (P₂.mapHom g) (B.comp₁ (P₂.mapHom f) (α.app x))),
        ← Q.mapCompInv_natural (B.id₂ (P₂.mapHom g)) (α.natHom f), Q.map_id₂] at h1
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (P₂.mapHom g) (B.comp₁ (α.app y) (P₁.mapHom f))),
        Q.mapComp_inv_hom, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (Q.mapHom (P₂.mapHom g))) (Q.mapCompInv (P₂.mapHom f) (α.app x))),
        C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.id₂ (Q.mapHom (P₂.mapHom g))) _), C.interchange, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (B.comp₁ (P₂.mapHom g) (α.app y)) (P₁.mapHom f)),
        ← Q.mapCompInv_natural (α.natHom g) (B.id₂ (P₁.mapHom f)), Q.map_id₂] at h1
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (B.comp₁ (α.app z) (P₁.mapHom g)) (P₁.mapHom f)),
        Q.mapComp_inv_hom, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (C.hcomp (Q.mapCompInv (P₂.mapHom g) (α.app y)) _),
        C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp _ (C.id₂ (Q.mapHom (P₁.mapHom f)))), C.interchange, C.id_vcomp] at h1
    rw [← C.vcomp_assoc (Q.mapCompInv (α.app z) (B.comp₁ (P₁.mapHom g) (P₁.mapHom f))),
        Q.mapComp_inv_hom, C.id_vcomp,
        C.interchange, C.id_vcomp, Q.mapComp_inv_hom, C.hcomp_id, C.vcomp_id] at h1
    rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (B.id₂ (α.app z)) (P₁.mapCompHom g f))),
        Q.mapComp_natural (B.id₂ (α.app z)) (P₁.mapCompHom g f), Q.map_id₂] at h1
    simp only [C.vcomp_assoc] at h1
    rw [C.interchange, C.id_vcomp] at h1
    simpa only [C.vcomp_assoc] using h1

private theorem strictifyBicat_hcomp_id_left (C : Bicategory) {x y : C.Obj}
    {p₁ p₂ : BicatPath1 C x y} (α : (strictifyBicat C).Hom2 p₁ p₂) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.nil : BicatPath1 C y y)) α = α := by
  change C.vcomp (C.leftUnitorHom p₂.eval₁)
    (C.vcomp (C.hcomp (C.id₂ (C.id₁ y)) α) (C.leftUnitorInv p₁.eval₁)) = α
  rw [← C.vcomp_assoc, ← C.leftUnitor_natural α, C.vcomp_assoc, C.leftUnitor_hom_inv, C.vcomp_id]

private theorem strictifyBicat_hcomp_id_right_nil (C : Bicategory) {x y : C.Obj}
    {q₁ q₂ : BicatPath1 C x y} (β : (strictifyBicat C).Hom2 q₁ q₂) :
    (strictifyBicat C).hcomp β ((strictifyBicat C).id₂ (.nil : BicatPath1 C x x)) =
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q₂).symm))
      (C.vcomp β (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q₁)))) := by
  have hsymm : ∀ {u v : C.Obj} {f g : C.Hom u v} (hf : f = g),
      C.vcomp (eqToHom2B C hf.symm) (eqToHom2B C hf) = C.id₂ f := by
    intro u v f g hf; cases hf; exact C.id_vcomp _
  have h : ∀ (q : BicatPath1 C x y),
      BicatPath1.evalCompHom C q (.nil : BicatPath1 C x x) =
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm))
        (C.rightUnitorHom q.eval₁) := by
    intro q
    have hr := evalComp_rightUnit C q
    have h1 := congrArg (fun m => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm)) m) hr
    rw [← C.vcomp_assoc, hsymm, C.id_vcomp] at h1
    exact h1
  have hinv : ∀ (q : BicatPath1 C x y),
      BicatPath1.evalCompInv C q (.nil : BicatPath1 C x x) =
      C.vcomp (C.rightUnitorInv q.eval₁)
        (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q))) := by
    intro q
    have h1 := BicatPath1.evalComp_inv_hom C q (.nil : BicatPath1 C x x)
    rw [h q] at h1
    have h2 := congrArg (fun m => C.vcomp m (C.vcomp (C.rightUnitorInv q.eval₁)
      (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q))))) h1
    simp only [C.vcomp_assoc] at h2
    rw [C.id_vcomp] at h2
    have h3 : C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm))
        (C.vcomp (C.rightUnitorHom q.eval₁)
          (C.vcomp (C.rightUnitorInv q.eval₁) (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q))))) =
        C.id₂ (q.append .nil).eval₁ := by
      rw [← C.vcomp_assoc (C.rightUnitorHom _), C.rightUnitor_hom_inv, C.id_vcomp]
      exact hsymm _
    rw [h3, C.vcomp_id] at h2
    exact h2
  change C.vcomp (BicatPath1.evalCompHom C q₂ .nil)
    (C.vcomp (C.hcomp β (C.id₂ (C.id₁ x))) (BicatPath1.evalCompInv C q₁ .nil)) = _
  rw [h q₂, hinv q₁]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.rightUnitorHom q₂.eval₁), ← C.rightUnitor_natural β,
      C.vcomp_assoc, ← C.vcomp_assoc (C.rightUnitorHom q₁.eval₁), C.rightUnitor_hom_inv, C.id_vcomp]

private theorem eqToHom2B_vcomp_left (C : Bicategory) {x y : C.Obj} {f g h : C.Hom x y}
    (h1 : g = h) (h2 : f = g) :
    C.vcomp (eqToHom2B C h1) (eqToHom2B C h2) = eqToHom2B C (h2.trans h1) := by
  cases h1; cases h2; exact C.id_vcomp _

private theorem eqToHom2B_vcomp_assoc (C : Bicategory) {x y : C.Obj} {f g h k : C.Hom x y}
    (h1 : h = k) (h2 : g = h) (α : C.Hom2 f g) :
    C.vcomp (eqToHom2B C h1) (C.vcomp (eqToHom2B C h2) α) = C.vcomp (eqToHom2B C (h2.trans h1)) α := by
  cases h1; cases h2; exact (C.id_vcomp _).symm ▸ rfl

/-- `strictifyMapCompTo` and `strictifyMapCompFrom` cancel (`to • from ⇛ id`). -/
def strictifyMapComp_to_from {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    Strict2Mod
      ((strictifyMapCompTo Q P).vcomp (strictifyMapCompFrom Q P))
      (Strict2PsNat.id (strictifyMap (Q.comp P))) where
  app x := C.id₂ (C.id₁ (Q.mapObj (P.mapObj x)))
  naturality {x y} p := by
    let h1 : (strictifyBicat C).Hom2 ((p.map P).map Q) ((p.map (Q.comp P)).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm)) (compEvalHom Q P p)
    let h2 : (strictifyBicat C).Hom2 (p.map (Q.comp P)) (((p.map P).map Q).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm)) (compEvalInv Q P p)
    change (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (p.map (Q.comp P))).symm)
        ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ .nil) ((strictifyBicat C).id₂ (p.map (Q.comp P)))) =
      (strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (p.map (Q.comp P))) ((strictifyBicat C).id₂ .nil))
        ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ (p.map (Q.comp P)) .nil .nil))
          ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp h1 ((strictifyBicat C).id₂ .nil))
            ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil ((p.map P).map Q) .nil).symm)
              ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ .nil) h2)
                ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil .nil (p.map (Q.comp P))))))))
    rw [(strictifyBicat C).hcomp_id, (strictifyBicat C).hcomp_id,
        (strictifyBicat C).vcomp_id, (strictifyBicat C).id_vcomp]
    rw [strictifyBicat_hcomp_id_right_nil C, strictifyBicat_hcomp_id_left C]
    simp only [strictifyBicat_eqToHom₂']
    change eqToHom2B C _ = C.vcomp (eqToHom2B C _)
      (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (compEvalHom Q P p)) (eqToHom2B C _)))
        (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (compEvalInv Q P p)) (eqToHom2B C _))))
    simp only [C.vcomp_assoc]
    repeat rw [eqToHom2B_vcomp_assoc C]
    repeat rw [eqToHom2B_vcomp_left C]
    simp only [eqToHom2B_refl, C.id_vcomp, C.vcomp_id]
    rw [compEval_hom_inv Q P p, C.vcomp_id]

/-- `strictifyMapCompFrom` and `strictifyMapCompTo` cancel (`from • to ⇛ id`). -/
def strictifyMapComp_from_to {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    Strict2Mod
      ((strictifyMapCompFrom Q P).vcomp (strictifyMapCompTo Q P))
      (Strict2PsNat.id ((strictifyMap Q).comp (strictifyMap P))) where
  app x := C.id₂ (C.id₁ (Q.mapObj (P.mapObj x)))
  naturality {x y} p := by
    let h1 : (strictifyBicat C).Hom2 (p.map (Q.comp P)) (((p.map P).map Q).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P).map Q)).symm)) (compEvalInv Q P p)
    let h2 : (strictifyBicat C).Hom2 ((p.map P).map Q) ((p.map (Q.comp P)).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q.comp P))).symm)) (compEvalHom Q P p)
    change (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil ((p.map P).map Q)).symm)
        ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ .nil) ((strictifyBicat C).id₂ ((p.map P).map Q))) =
      (strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ ((p.map P).map Q)) ((strictifyBicat C).id₂ .nil))
        ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ ((p.map P).map Q) .nil .nil))
          ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp h1 ((strictifyBicat C).id₂ .nil))
            ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil (p.map (Q.comp P)) .nil).symm)
              ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ .nil) h2)
                ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil .nil ((p.map P).map Q)))))))
    rw [(strictifyBicat C).hcomp_id, (strictifyBicat C).hcomp_id,
        (strictifyBicat C).vcomp_id, (strictifyBicat C).id_vcomp]
    rw [strictifyBicat_hcomp_id_right_nil C, strictifyBicat_hcomp_id_left C]
    simp only [strictifyBicat_eqToHom₂']
    change eqToHom2B C _ = C.vcomp (eqToHom2B C _)
      (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (compEvalInv Q P p)) (eqToHom2B C _)))
        (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (compEvalHom Q P p)) (eqToHom2B C _))))
    simp only [C.vcomp_assoc]
    repeat rw [eqToHom2B_vcomp_assoc C]
    repeat rw [eqToHom2B_vcomp_left C]
    simp only [eqToHom2B_refl, C.id_vcomp, C.vcomp_id]
    rw [compEval_inv_hom Q P p, C.vcomp_id]

/-- `strictifyPsNat` commutes with right-whiskering and `strictifyMapCompTo`. -/
def strictifyPsNat_whiskerR_compTo {A B C : Bicategory}
    {Q₁ Q₂ : Pseudofunctor B C} (η : PseudonaturalTrans Q₁ Q₂) (P : Pseudofunctor A B) :
    Strict2Mod
      ((strictifyPsNat (η.whiskerR P)).vcomp (strictifyMapCompTo Q₁ P))
      ((strictifyMapCompTo Q₂ P).vcomp ((strictifyPsNat η).whiskerR (strictifyMap P))) where
  app x := (strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (.cons (η.app (P.mapObj x)) .nil))
  naturality {x y} p := by
    let sX : BicatPath1 C (Q₁.mapObj (P.mapObj x)) (Q₂.mapObj (P.mapObj x)) := .cons (η.app (P.mapObj x)) .nil
    let sY : BicatPath1 C (Q₁.mapObj (P.mapObj y)) (Q₂.mapObj (P.mapObj y)) := .cons (η.app (P.mapObj y)) .nil
    let c₂ : (strictifyBicat C).Hom2 ((p.map P).map Q₂) ((p.map (Q₂.comp P)).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q₂.comp P))).symm)) (compEvalHom Q₂ P p)
    let c₁ : (strictifyBicat C).Hom2 ((p.map P).map Q₁) ((p.map (Q₁.comp P)).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (Q₁.comp P))).symm)) (compEvalHom Q₁ P p)
    let n₁ : (strictifyBicat C).Hom2 (sY.append ((p.map P).map Q₁)) (((p.map P).map Q₂).append sX) :=
      (strictifyPsNat η).natHom (p.map P)
    let n₂ : (strictifyBicat C).Hom2 (sY.append (p.map (Q₁.comp P))) ((p.map (Q₂.comp P)).append sX) :=
      (strictifyPsNat (η.whiskerR P)).natHom p
    change (strictifyBicat C).vcomp
        ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ (p.map (Q₂.comp P)) .nil sX))
          ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp c₂ ((strictifyBicat C).id₂ sX))
            ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil ((p.map P).map Q₂) sX).symm)
              ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ .nil) n₁)
                ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil sY ((p.map P).map Q₁)))))))
        ((strictifyBicat C).hcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil sY)) ((strictifyBicat C).id₂ ((p.map P).map Q₁))) =
      (strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (p.map (Q₂.comp P))) ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil sX)))
        ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ (p.map (Q₂.comp P)) sX .nil))
          ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp n₂ ((strictifyBicat C).id₂ .nil))
            ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ sY (p.map (Q₁.comp P)) .nil).symm)
              ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ sY) c₁)
                ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ sY .nil ((p.map P).map Q₁)))))))
    have hc₂ : c₂ = (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (p.map (Q₂.comp P))).symm) (compEvalHom Q₂ P p) := by
      show C.vcomp (eqToHom2B C _) _ = C.vcomp ((strictifyBicat C).eqToHom₂ _) _
      rw [strictifyBicat_eqToHom₂']
    have hc₁ : c₁ = (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (p.map (Q₁.comp P))).symm) (compEvalHom Q₁ P p) := by
      show C.vcomp (eqToHom2B C _) _ = C.vcomp ((strictifyBicat C).eqToHom₂ _) _
      rw [strictifyBicat_eqToHom₂']
    rw [hc₂, hc₁]
    rw [s2_hcomp_eqToHom₂_id (strictifyBicat C), s2_hcomp_id_eqToHom₂ (strictifyBicat C)]
    rw [s2_hcomp_vcomp_id (strictifyBicat C), s2_hcomp_eqToHom₂_id (strictifyBicat C)]
    rw [s2_hcomp_id_vcomp (strictifyBicat C), s2_hcomp_id_eqToHom₂ (strictifyBicat C)]
    rw [strictifyBicat_hcomp_id_left C, strictifyBicat_hcomp_id_right_nil C]
    simp only [strictifyBicat_eqToHom₂']
    change C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (BicatPath1.evalCompHom C (p.map (Q₂.comp P)) sX) (C.vcomp (C.hcomp (compEvalHom Q₂ P p) (C.id₂ sX.eval₁)) (BicatPath1.evalCompInv C ((p.map P).map Q₂) sX)))) (C.vcomp (eqToHom2B C _) (C.vcomp n₁ (eqToHom2B C _))))) (eqToHom2B C _) =
      C.vcomp (eqToHom2B C _) (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp n₂ (eqToHom2B C _))) (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (BicatPath1.evalCompHom C sY (p.map (Q₁.comp P))) (C.vcomp (C.hcomp (C.id₂ sY.eval₁) (compEvalHom Q₁ P p)) (BicatPath1.evalCompInv C sY ((p.map P).map Q₁))))) (eqToHom2B C _))))) 
    simp only [C.vcomp_assoc]
    repeat rw [eqToHom2B_vcomp_assoc C]
    repeat rw [eqToHom2B_vcomp_left C]
    simp only [eqToHom2B_refl, C.id_vcomp, C.vcomp_id]
    change C.vcomp (BicatPath1.evalCompHom C (p.map (Q₂.comp P)) sX)
        (C.vcomp (C.hcomp (compEvalHom Q₂ P p) (C.id₂ sX.eval₁))
          (C.vcomp (BicatPath1.evalCompInv C ((p.map P).map Q₂) sX)
            (C.vcomp (BicatPath1.evalCompHom C ((p.map P).map Q₂) sX)
              (C.vcomp (C.hcomp (evalMapInv Q₂ (p.map P)) (C.rightUnitorInv (η.app (P.mapObj x))))
                (C.vcomp (η.natHom (p.map P).eval₁)
                  (C.vcomp (C.hcomp (C.rightUnitorHom (η.app (P.mapObj y))) (evalMapHom Q₁ (p.map P)))
                    (BicatPath1.evalCompInv C sY ((p.map P).map Q₁)))))))) =
      C.vcomp
        (C.vcomp (BicatPath1.evalCompHom C (p.map (Q₂.comp P)) sX)
          (C.vcomp (C.hcomp (evalMapInv (Q₂.comp P) p) (C.rightUnitorInv (η.app (P.mapObj x))))
            (C.vcomp (η.natHom (P.mapHom p.eval₁))
              (C.vcomp (C.hcomp (C.rightUnitorHom (η.app (P.mapObj y))) (evalMapHom (Q₁.comp P) p))
                (BicatPath1.evalCompInv C sY (p.map (Q₁.comp P)))))))
        (C.vcomp (BicatPath1.evalCompHom C sY (p.map (Q₁.comp P)))
          (C.vcomp (C.hcomp (C.id₂ sY.eval₁) (compEvalHom Q₁ P p))
            (BicatPath1.evalCompInv C sY ((p.map P).map Q₁))))
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C ((p.map P).map Q₂) sX), BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C sY (p.map (Q₁.comp P))), BicatPath1.evalComp_inv_hom, C.id_vcomp]
    congr 1
    rw [← C.vcomp_assoc (C.hcomp (compEvalHom Q₂ P p) (C.id₂ sX.eval₁)), C.interchange, C.id_vcomp]
    unfold compEvalHom
    simp only [C.vcomp_assoc]
    rw [evalMap_hom_inv Q₂ (p.map P), C.vcomp_id]
    have hL : C.hcomp (C.vcomp (evalMapInv (Q₂.comp P) p) (Q₂.mapHom2 (evalMapHom P p))) (C.rightUnitorInv (η.app (P.mapObj x))) =
        C.vcomp (C.hcomp (evalMapInv (Q₂.comp P) p) (C.rightUnitorInv (η.app (P.mapObj x))))
          (C.hcomp (Q₂.mapHom2 (evalMapHom P p)) (C.id₂ (η.app (P.mapObj x)))) := by
      rw [C.interchange, C.vcomp_id]
    rw [hL, C.vcomp_assoc]
    congr 1
    rw [← C.vcomp_assoc (C.hcomp (Q₂.mapHom2 (evalMapHom P p)) _), η.nat_naturality (evalMapHom P p), C.vcomp_assoc]
    congr 1
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (η.app (P.mapObj y))) _), C.interchange, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (η.app (P.mapObj y))) _), C.interchange, C.vcomp_id]
    rw [← C.vcomp_assoc (evalMapHom (Q₁.comp P) p), evalMap_hom_inv (Q₁.comp P) p, C.id_vcomp]

private theorem evalMapHom_single_rightUnitor {B C : Bicategory} (Q : Pseudofunctor B C)
    {u v : B.Obj} (f : B.Hom u v) :
    C.vcomp (Q.mapHom2 (B.rightUnitorHom f)) (evalMapHom Q (.cons f .nil)) =
    C.rightUnitorHom (Q.mapHom f) :=
  Q.map_rightUnitor f

private theorem evalMapInv_single_rightUnitor {B C : Bicategory} (Q : Pseudofunctor B C)
    {u v : B.Obj} (f : B.Hom u v) :
    C.vcomp (evalMapInv Q (.cons f .nil)) (Q.mapHom2 (B.rightUnitorInv f)) =
    C.rightUnitorInv (Q.mapHom f) := by
  have h1 := evalMapHom_single_rightUnitor Q f
  have h2 := congrArg (fun m => C.vcomp (evalMapInv Q (.cons f .nil))
    (C.vcomp (Q.mapHom2 (B.rightUnitorInv f)) (C.vcomp m (C.rightUnitorInv (Q.mapHom f))))) h1
  simp only [C.vcomp_assoc] at h2
  rw [C.rightUnitor_hom_inv, C.vcomp_id] at h2
  rw [← C.vcomp_assoc (Q.mapHom2 (B.rightUnitorInv f)), ← Q.map_vcomp,
      B.rightUnitor_inv_hom, Q.map_id₂, C.id_vcomp,
      ← C.vcomp_assoc (evalMapInv Q (.cons f .nil)), evalMap_inv_hom Q (.cons f .nil), C.id_vcomp] at h2
  exact h2.symm

/-- `strictifyPsNat` commutes with left-whiskering and `strictifyMapCompFrom`. -/
def strictifyPsNat_whiskerL_compFrom {A B C : Bicategory}
    (Q : Pseudofunctor B C) {P₁ P₂ : Pseudofunctor A B} (α : PseudonaturalTrans P₁ P₂) :
    Strict2Mod
      ((strictifyMapCompFrom Q P₂).vcomp (strictifyPsNat (psNatWhiskerL Q α)))
      (((strictifyPsNat α).whiskerL (strictifyMap Q)).vcomp (strictifyMapCompFrom Q P₁)) where
  app x := (strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (.cons (Q.mapHom (α.app x)) .nil)).symm
  naturality {x y} p := by
    let sX : BicatPath1 C (Q.mapObj (P₁.mapObj x)) (Q.mapObj (P₂.mapObj x)) := .cons (Q.mapHom (α.app x)) .nil
    let sY : BicatPath1 C (Q.mapObj (P₁.mapObj y)) (Q.mapObj (P₂.mapObj y)) := .cons (Q.mapHom (α.app y)) .nil
    let c₁ : (strictifyBicat C).Hom2 (p.map (Q.comp P₁)) (((p.map P₁).map Q).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P₁).map Q)).symm)) (compEvalInv Q P₁ p)
    let c₂ : (strictifyBicat C).Hom2 (p.map (Q.comp P₂)) (((p.map P₂).map Q).append .nil) :=
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil ((p.map P₂).map Q)).symm)) (compEvalInv Q P₂ p)
    let m₁ : (strictifyBicat C).Hom2 (((BicatPath1.cons (α.app y) .nil).append (p.map P₁)).map Q) (((p.map P₂).append (.cons (α.app x) .nil)).map Q) :=
      (strictifyMap Q).mapHom2 ((strictifyPsNat α).natHom p)
    let n₂ : (strictifyBicat C).Hom2 (sY.append (p.map (Q.comp P₁))) ((p.map (Q.comp P₂)).append sX) :=
      (strictifyPsNat (psNatWhiskerL Q α)).natHom p
    change (strictifyBicat C).vcomp
        ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ ((p.map P₂).map Q) sX .nil))
          ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.map_append Q (p.map P₂) (.cons (α.app x) .nil))) ((strictifyBicat C).vcomp m₁ ((strictifyBicat C).eqToHom₂ (BicatPath1.map_append Q (.cons (α.app y) .nil) (p.map P₁)).symm))) ((strictifyBicat C).id₂ .nil))
            ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ sY ((p.map P₁).map Q) .nil).symm)
              ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ sY) c₁)
                ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ sY .nil (p.map (Q.comp P₁))))))))
        ((strictifyBicat C).hcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil sY).symm) ((strictifyBicat C).id₂ (p.map (Q.comp P₁)))) =
      (strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ ((p.map P₂).map Q)) ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil sX).symm))
        ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ ((p.map P₂).map Q) .nil sX))
          ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp c₂ ((strictifyBicat C).id₂ sX))
            ((strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil (p.map (Q.comp P₂)) sX).symm)
              ((strictifyBicat C).vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ .nil) n₂)
                ((strictifyBicat C).eqToHom₂ ((strictifyBicat C).assoc₁ .nil sY (p.map (Q.comp P₁))))))))
    have hc₁ : c₁ = (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil ((p.map P₁).map Q)).symm) (compEvalInv Q P₁ p) := by
      show C.vcomp (eqToHom2B C _) _ = C.vcomp ((strictifyBicat C).eqToHom₂ _) _
      rw [strictifyBicat_eqToHom₂']
    have hc₂ : c₂ = (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil ((p.map P₂).map Q)).symm) (compEvalInv Q P₂ p) := by
      show C.vcomp (eqToHom2B C _) _ = C.vcomp ((strictifyBicat C).eqToHom₂ _) _
      rw [strictifyBicat_eqToHom₂']
    rw [hc₁, hc₂]
    rw [s2_hcomp_eqToHom₂_id (strictifyBicat C), s2_hcomp_id_eqToHom₂ (strictifyBicat C)]
    repeat rw [s2_hcomp_vcomp_id (strictifyBicat C)]
    repeat rw [s2_hcomp_eqToHom₂_id (strictifyBicat C)]
    repeat rw [s2_hcomp_id_vcomp (strictifyBicat C)]
    repeat rw [s2_hcomp_id_eqToHom₂ (strictifyBicat C)]
    rw [strictifyBicat_hcomp_id_left C, strictifyBicat_hcomp_id_right_nil C]
    simp only [strictifyBicat_eqToHom₂']
    change C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp m₁ (eqToHom2B C _))) (eqToHom2B C _))) (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (BicatPath1.evalCompHom C sY ((p.map P₁).map Q)) (C.vcomp (C.hcomp (C.id₂ sY.eval₁) (compEvalInv Q P₁ p)) (BicatPath1.evalCompInv C sY (p.map (Q.comp P₁)))))) (eqToHom2B C _))))) (eqToHom2B C _) =
      C.vcomp (eqToHom2B C _) (C.vcomp (eqToHom2B C _) (C.vcomp (C.vcomp (eqToHom2B C _) (C.vcomp (BicatPath1.evalCompHom C ((p.map P₂).map Q) sX) (C.vcomp (C.hcomp (compEvalInv Q P₂ p) (C.id₂ sX.eval₁)) (BicatPath1.evalCompInv C (p.map (Q.comp P₂)) sX)))) (C.vcomp (eqToHom2B C _) (C.vcomp n₂ (eqToHom2B C _))))) 
    simp only [C.vcomp_assoc]
    repeat rw [eqToHom2B_vcomp_assoc C]
    repeat rw [eqToHom2B_vcomp_left C]
    simp only [eqToHom2B_refl, C.id_vcomp, C.vcomp_id]
    have hInvApp : ∀ {u v w : B.Obj} (q : BicatPath1 B v w) (r : BicatPath1 B u v),
        C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append Q q r))) (evalMapInv Q (q.append r)) =
        C.vcomp (BicatPath1.evalCompHom C (q.map Q) (r.map Q))
          (C.vcomp (C.hcomp (evalMapInv Q q) (evalMapInv Q r))
            (C.vcomp (Q.mapCompInv q.eval₁ r.eval₁) (Q.mapHom2 (BicatPath1.evalCompInv B q r)))) := by
      intro u v w q r
      have h1 := evalMapHom_append Q q r
      have h3 := congrArg (fun m => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append Q q r))) (C.vcomp (evalMapInv Q (q.append r)) m)) h1
      rw [← C.vcomp_assoc (evalMapInv Q (q.append r)) (evalMapHom Q (q.append r)), evalMap_inv_hom Q (q.append r), C.id_vcomp] at h3
      rw [eqToHom2B_vcomp_assoc C, eqToHom2B_refl, C.id_vcomp] at h3
      have h4 := congrArg (fun m => C.vcomp m
        (C.vcomp (C.hcomp (evalMapInv Q q) (evalMapInv Q r))
          (C.vcomp (Q.mapCompInv q.eval₁ r.eval₁) (Q.mapHom2 (BicatPath1.evalCompInv B q r))))) h3
      simp only [C.vcomp_assoc] at h4
      rw [← C.vcomp_assoc (C.hcomp (evalMapHom Q q) (evalMapHom Q r)), C.interchange,
          evalMap_hom_inv Q q, evalMap_hom_inv Q r, C.hcomp_id, C.id_vcomp,
          ← C.vcomp_assoc (Q.mapCompHom _ _), Q.mapComp_hom_inv, C.id_vcomp,
          ← Q.map_vcomp,
          BicatPath1.evalComp_hom_inv, Q.map_id₂, C.vcomp_id] at h4
      exact h4
    have hAppY := evalMapHom_append Q (BicatPath1.cons (α.app y) .nil) (p.map P₁)
    change C.vcomp (Q.mapHom2 (BicatPath1.evalCompHom B (BicatPath1.cons (α.app y) .nil) (p.map P₁)))
        (C.vcomp (Q.mapCompHom (BicatPath1.cons (α.app y) .nil).eval₁ (p.map P₁).eval₁)
          (C.hcomp (evalMapHom Q (BicatPath1.cons (α.app y) .nil)) (evalMapHom Q (p.map P₁)))) =
      C.vcomp (evalMapHom Q ((BicatPath1.cons (α.app y) .nil).append (p.map P₁)))
        (C.vcomp (C.id₂ _) (BicatPath1.evalCompHom C sY ((p.map P₁).map Q))) at hAppY
    rw [C.id_vcomp] at hAppY
    change C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.map_append Q (p.map P₂) (.cons (α.app x) .nil))))
        (C.vcomp
          (C.vcomp (evalMapInv Q ((p.map P₂).append (.cons (α.app x) .nil)))
            (C.vcomp (Q.mapHom2 (B.vcomp (BicatPath1.evalCompHom B (p.map P₂) (.cons (α.app x) .nil))
              (B.vcomp (B.hcomp (evalMapInv P₂ p) (B.rightUnitorInv (α.app x)))
                (B.vcomp (α.natHom p.eval₁)
                  (B.vcomp (B.hcomp (B.rightUnitorHom (α.app y)) (evalMapHom P₁ p))
                    (BicatPath1.evalCompInv B (BicatPath1.cons (α.app y) .nil) (p.map P₁)))))))
              (evalMapHom Q ((BicatPath1.cons (α.app y) .nil).append (p.map P₁)))))
          (C.vcomp (BicatPath1.evalCompHom C sY ((p.map P₁).map Q))
            (C.vcomp (C.hcomp (C.id₂ sY.eval₁) (compEvalInv Q P₁ p))
              (BicatPath1.evalCompInv C sY (p.map (Q.comp P₁)))))) =
      C.vcomp (BicatPath1.evalCompHom C ((p.map P₂).map Q) sX)
        (C.vcomp (C.hcomp (compEvalInv Q P₂ p) (C.id₂ sX.eval₁))
          (C.vcomp (BicatPath1.evalCompInv C (p.map (Q.comp P₂)) sX)
            (C.vcomp (BicatPath1.evalCompHom C (p.map (Q.comp P₂)) sX)
              (C.vcomp (C.hcomp (evalMapInv (Q.comp P₂) p) (C.rightUnitorInv (Q.mapHom (α.app x))))
                (C.vcomp (C.vcomp (Q.mapCompInv (P₂.mapHom p.eval₁) (α.app x))
                  (C.vcomp (Q.mapHom2 (α.natHom p.eval₁)) (Q.mapCompHom (α.app y) (P₁.mapHom p.eval₁))))
                  (C.vcomp (C.hcomp (C.rightUnitorHom (Q.mapHom (α.app y))) (evalMapHom (Q.comp P₁) p))
                    (BicatPath1.evalCompInv C sY (p.map (Q.comp P₁)))))))))
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (eqToHom2B C _), hInvApp (p.map P₂) (.cons (α.app x) .nil)]
    rw [← C.vcomp_assoc (evalMapHom Q ((BicatPath1.cons (α.app y) .nil).append (p.map P₁))), ← hAppY]
    simp only [Q.map_vcomp, C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapHom2 (BicatPath1.evalCompInv B (p.map P₂) _)), ← Q.map_vcomp,
        BicatPath1.evalComp_inv_hom, Q.map_id₂, C.id_vcomp]
    rw [← C.vcomp_assoc (Q.mapHom2 (BicatPath1.evalCompInv B (BicatPath1.cons (α.app y) .nil) _)), ← Q.map_vcomp,
        BicatPath1.evalComp_inv_hom, Q.map_id₂, C.id_vcomp]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (p.map (Q.comp P₂)) sX), BicatPath1.evalComp_inv_hom, C.id_vcomp]
    congr 1
    rw [← C.vcomp_assoc (Q.mapCompInv _ _), ← Q.mapCompInv_natural (evalMapInv P₂ p) (B.rightUnitorInv (α.app x))]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (evalMapInv Q (p.map P₂)) _), C.interchange, evalMapInv_single_rightUnitor Q (α.app x)]
    rw [← C.vcomp_assoc (C.hcomp (compEvalInv Q P₂ p) (C.id₂ sX.eval₁)), C.interchange, C.id_vcomp]
    unfold compEvalInv
    simp only [C.vcomp_assoc]
    rw [evalMap_hom_inv (Q.comp P₂) p, C.vcomp_id]
    congr 1; congr 1; congr 1
    rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (B.rightUnitorHom (α.app y)) (evalMapHom P₁ p))),
        Q.mapComp_natural (B.rightUnitorHom (α.app y)) (evalMapHom P₁ p)]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (Q.mapHom2 (B.rightUnitorHom (α.app y))) _), C.interchange,
        evalMapHom_single_rightUnitor Q (α.app y)]
    rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (Q.mapHom (α.app y))) _), C.interchange, C.vcomp_id]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (evalMapHom Q (p.map P₁)), evalMap_hom_inv Q (p.map P₁), C.id_vcomp,
        ← C.vcomp_assoc (Q.mapHom2 (evalMapHom P₁ p)), ← Q.map_vcomp, evalMap_hom_inv P₁ p,
        Q.map_id₂, C.id_vcomp]

/-- Pointwise inverse of a `Strict2Mod` whose components are invertible 2-cells in `B`. -/
def Strict2Mod.inv {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} (m : Strict2Mod θ η)
    (appInv : ∀ x : A.Obj, B.Hom2 (η.app x) (θ.app x))
    (inv_hom : ∀ x : A.Obj, B.vcomp (appInv x) (m.app x) = B.id₂ (θ.app x))
    (hom_inv : ∀ x : A.Obj, B.vcomp (m.app x) (appInv x) = B.id₂ (η.app x)) :
    Strict2Mod η θ where
  app := appInv
  naturality {x y} f := by
    have hL : B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (appInv x))
        (B.vcomp (η.natHom f) (B.hcomp (m.app y) (B.id₂ (F.mapHom f)))) =
      B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (appInv x))
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (m.app x)) (θ.natHom f)) :=
      congrArg (B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (appInv x))) (m.naturality f)
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom f)) (appInv x)) (B.hcomp (B.id₂ (G.mapHom f)) (m.app x)),
        B.interchange, B.id_vcomp, inv_hom x, B.hcomp_id, B.id_vcomp] at hL
    have hR := congrArg (fun t => B.vcomp t (B.hcomp (appInv y) (B.id₂ (F.mapHom f)))) hL
    rw [B.vcomp_assoc, B.vcomp_assoc, B.interchange, hom_inv y, B.id_vcomp, B.hcomp_id, B.vcomp_id] at hR
    exact hR.symm

/-- Inverse of `strictifyPsNat_whiskerR_compTo`. -/
def strictifyPsNat_whiskerR_compTo_inv {A B C : Bicategory}
    {Q₁ Q₂ : Pseudofunctor B C} (η : PseudonaturalTrans Q₁ Q₂) (P : Pseudofunctor A B) :
    Strict2Mod
      ((strictifyMapCompTo Q₂ P).vcomp ((strictifyPsNat η).whiskerR (strictifyMap P)))
      ((strictifyPsNat (η.whiskerR P)).vcomp (strictifyMapCompTo Q₁ P)) :=
  Strict2Mod.inv (strictifyPsNat_whiskerR_compTo η P)
    (fun x => (strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (.cons (η.app (P.mapObj x)) .nil)).symm)
    (fun x => s2_eqToHom₂_symm_left (strictifyBicat C) (BicatPath1.append_nil (.cons (η.app (P.mapObj x)) .nil)))
    (fun x => s2_eqToHom₂_symm_right (strictifyBicat C) (BicatPath1.append_nil (.cons (η.app (P.mapObj x)) .nil)))

/-- Helper: `evalCompHom` for `r ++ q ++ p` solved for `eqToHom2B (append_assoc r q p)`. -/
private theorem evalComp_eqToHom_assoc (C : Bicategory) {a b c d : C.Obj}
    (r : BicatPath1 C c d) (q : BicatPath1 C b c) (p : BicatPath1 C a b) :
    eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc r q p)) =
      C.vcomp (BicatPath1.evalCompHom C r (q.append p))
        (C.vcomp (C.hcomp (C.id₂ r.eval₁) (BicatPath1.evalCompHom C q p))
          (C.vcomp (C.assocHom r.eval₁ q.eval₁ p.eval₁)
            (C.vcomp (C.hcomp (BicatPath1.evalCompInv C r q) (C.id₂ p.eval₁))
              (BicatPath1.evalCompInv C (r.append q) p)))) := by
  have h := evalComp_assoc C r q p
  have h1 := congrArg (fun z => C.vcomp z (C.vcomp (C.hcomp (BicatPath1.evalCompInv C r q) (C.id₂ p.eval₁))
      (BicatPath1.evalCompInv C (r.append q) p))) h
  simp only [C.vcomp_assoc] at h1
  rw [← C.vcomp_assoc (C.hcomp (BicatPath1.evalCompHom C r q) _), C.interchange,
      BicatPath1.evalComp_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
      BicatPath1.evalComp_hom_inv, C.vcomp_id] at h1
  exact h1

/-- Helper: `evalCompHom` for `r ++ q ++ p` solved for `eqToHom2B (append_assoc r q p).symm`. -/
private theorem evalComp_eqToHom_assoc_symm (C : Bicategory) {a b c d : C.Obj}
    (r : BicatPath1 C c d) (q : BicatPath1 C b c) (p : BicatPath1 C a b) :
    eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc r q p).symm) =
      C.vcomp (BicatPath1.evalCompHom C (r.append q) p)
        (C.vcomp (C.hcomp (BicatPath1.evalCompHom C r q) (C.id₂ p.eval₁))
          (C.vcomp (C.assocInv r.eval₁ q.eval₁ p.eval₁)
            (C.vcomp (C.hcomp (C.id₂ r.eval₁) (BicatPath1.evalCompInv C q p))
              (BicatPath1.evalCompInv C r (q.append p))))) := by
  have h := evalComp_assoc C r q p
  have hL := congrArg (fun z => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc r q p).symm)) z) h
  rw [← C.vcomp_assoc, eqToHom2B_vcomp_left, eqToHom2B_refl, C.id_vcomp] at hL
  have hR := congrArg (fun z => C.vcomp z (C.vcomp (C.assocInv r.eval₁ q.eval₁ p.eval₁)
      (C.vcomp (C.hcomp (C.id₂ r.eval₁) (BicatPath1.evalCompInv C q p))
        (BicatPath1.evalCompInv C r (q.append p))))) hL
  simp only [C.vcomp_assoc] at hR
  rw [← C.vcomp_assoc (C.assocHom r.eval₁ q.eval₁ p.eval₁), C.assoc_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.id₂ r.eval₁) (BicatPath1.evalCompHom C q p)), C.interchange,
      C.id_vcomp, BicatPath1.evalComp_hom_inv, C.hcomp_id, C.id_vcomp,
      BicatPath1.evalComp_hom_inv, C.vcomp_id] at hR
  exact hR.symm

/-- Naturality core for `strictifyPsNat_vcomp_to` with native `B.Obj` / `BicatPath1 B` binders. -/
private theorem strictifyPsNat_vcomp_to_nat {B C : Bicategory} {P₁ P₂ P₃ : Pseudofunctor B C}
    (η : PseudonaturalTrans P₂ P₃) (θ : PseudonaturalTrans P₁ P₂)
    {x y : B.Obj} (p : BicatPath1 B x y) :
    let sX1 : BicatPath1 C (P₁.mapObj x) (P₂.mapObj x) := .cons (θ.app x) .nil
    let sY1 : BicatPath1 C (P₁.mapObj y) (P₂.mapObj y) := .cons (θ.app y) .nil
    let sX2 : BicatPath1 C (P₂.mapObj x) (P₃.mapObj x) := .cons (η.app x) .nil
    let sY2 : BicatPath1 C (P₂.mapObj y) (P₃.mapObj y) := .cons (η.app y) .nil
    let sX12 : BicatPath1 C (P₁.mapObj x) (P₃.mapObj x) := .cons (C.comp₁ (η.app x) (θ.app x)) .nil
    let sY12 : BicatPath1 C (P₁.mapObj y) (P₃.mapObj y) := .cons (C.comp₁ (η.app y) (θ.app y)) .nil
    C.vcomp
      (C.vcomp (BicatPath1.evalCompHom C (p.map P₃) sX12)
        (C.vcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x))))
          (C.vcomp ((η.vcomp θ).natHom p.eval₁)
            (C.vcomp (C.hcomp (C.rightUnitorHom (C.comp₁ (η.app y) (θ.app y))) (evalMapHom P₁ p))
              (BicatPath1.evalCompInv C sY12 (p.map P₁))))))
      (C.vcomp (BicatPath1.evalCompHom C sY12 (p.map P₁))
        (C.vcomp (C.hcomp (C.assocInv (η.app y) (θ.app y) (C.id₁ (P₁.mapObj y))) (C.id₂ (p.map P₁).eval₁))
          (BicatPath1.evalCompInv C (sY2.append sY1) (p.map P₁)))) =
    C.vcomp
      (C.vcomp (BicatPath1.evalCompHom C (p.map P₃) sX12)
        (C.vcomp (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))))
          (BicatPath1.evalCompInv C (p.map P₃) (sX2.append sX1))))
      (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (p.map P₃) sX2 sX1)))
        (C.vcomp (C.vcomp (BicatPath1.evalCompHom C ((p.map P₃).append sX2) sX1)
            (C.vcomp (C.hcomp
                (C.vcomp (BicatPath1.evalCompHom C (p.map P₃) sX2)
                  (C.vcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (η.app x)))
                    (C.vcomp (η.natHom p.eval₁)
                      (C.vcomp (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom P₂ p))
                        (BicatPath1.evalCompInv C sY2 (p.map P₂))))))
                (C.id₂ sX1.eval₁))
              (BicatPath1.evalCompInv C (sY2.append (p.map P₂)) sX1)))
          (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc sY2 (p.map P₂) sX1).symm))
            (C.vcomp (C.vcomp (BicatPath1.evalCompHom C sY2 ((p.map P₂).append sX1))
                (C.vcomp (C.hcomp (C.id₂ sY2.eval₁)
                    (C.vcomp (BicatPath1.evalCompHom C (p.map P₂) sX1)
                      (C.vcomp (C.hcomp (evalMapInv P₂ p) (C.rightUnitorInv (θ.app x)))
                        (C.vcomp (θ.natHom p.eval₁)
                          (C.vcomp (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P₁ p))
                            (BicatPath1.evalCompInv C sY1 (p.map P₁)))))))
                  (BicatPath1.evalCompInv C sY2 (sY1.append (p.map P₁)))))
              (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc sY2 sY1 (p.map P₁)))))))) := by
    intro sX1 sY1 sX2 sY2 sX12 sY12
    rw [evalComp_eqToHom_assoc C (p.map P₃) sX2 sX1,
        evalComp_eqToHom_assoc_symm C sY2 (p.map P₂) sX1,
        evalComp_eqToHom_assoc C sY2 sY1 (p.map P₁)]
    have hDistR : ∀ {u v w : C.Hom (P₂.mapObj x) (P₃.mapObj y)} (a : C.Hom2 v w) (b : C.Hom2 u v),
        C.hcomp (C.vcomp a b) (C.id₂ sX1.eval₁) =
          C.vcomp (C.hcomp a (C.id₂ sX1.eval₁)) (C.hcomp b (C.id₂ sX1.eval₁)) := by
      intro u v w a b; rw [C.interchange, C.id_vcomp]
    have hDistL : ∀ {u v w : C.Hom (P₁.mapObj x) (P₂.mapObj y)} (a : C.Hom2 v w) (b : C.Hom2 u v),
        C.hcomp (C.id₂ sY2.eval₁) (C.vcomp a b) =
          C.vcomp (C.hcomp (C.id₂ sY2.eval₁) a) (C.hcomp (C.id₂ sY2.eval₁) b) := by
      intro u v w a b; rw [C.interchange, C.id_vcomp]
    dsimp only [PseudonaturalTrans.vcomp]
    simp only [hDistR, hDistL, C.vcomp_assoc]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C sY12 (p.map P₁)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (p.map P₃) (sX2.append sX1)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C ((p.map P₃).append sX2) sX1),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (BicatPath1.evalCompInv C (p.map P₃) sX2) (C.id₂ sX1.eval₁)),
        C.interchange, BicatPath1.evalComp_inv_hom, C.id_vcomp, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C (sY2.append (p.map P₂)) sX1),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (BicatPath1.evalCompInv C sY2 (p.map P₂)) (C.id₂ sX1.eval₁)),
        C.interchange, BicatPath1.evalComp_inv_hom, C.id_vcomp, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C sY2 ((p.map P₂).append sX1)),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ sY2.eval₁) (BicatPath1.evalCompInv C (p.map P₂) sX1)),
        C.interchange, C.id_vcomp, BicatPath1.evalComp_inv_hom, C.hcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (BicatPath1.evalCompInv C sY2 (sY1.append (p.map P₁))),
        BicatPath1.evalComp_inv_hom, C.id_vcomp]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ sY2.eval₁) (BicatPath1.evalCompInv C sY1 (p.map P₁))),
        C.interchange, C.id_vcomp, BicatPath1.evalComp_inv_hom, C.hcomp_id, C.id_vcomp]
    congr 1
    have hEX : BicatPath1.evalCompHom C sX2 sX1 =
        C.hcomp (C.rightUnitorHom (η.app x)) (C.id₂ sX1.eval₁) := by
      dsimp only [sX2, BicatPath1.evalCompHom, BicatPath1.eval₁]
      exact C.triangle (η.app x) sX1.eval₁
    have hEY : BicatPath1.evalCompInv C sY2 sY1 =
        C.hcomp (C.rightUnitorInv (η.app y)) (C.id₂ sY1.eval₁) := by
      have h1 : BicatPath1.evalCompHom C sY2 sY1 =
          C.hcomp (C.rightUnitorHom (η.app y)) (C.id₂ sY1.eval₁) := by
        dsimp only [sY2, BicatPath1.evalCompHom, BicatPath1.eval₁]
        exact C.triangle (η.app y) sY1.eval₁
      have h2 := BicatPath1.evalComp_inv_hom C sY2 sY1
      rw [h1] at h2
      have h3 := congrArg (fun z => C.vcomp z (C.hcomp (C.rightUnitorInv (η.app y)) (C.id₂ sY1.eval₁))) h2
      rw [C.vcomp_assoc, C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id,
          C.vcomp_id, C.id_vcomp] at h3
      exact h3
    rw [hEX, hEY]
    -- Block 1 (top)
    have hTop : C.vcomp (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))))
        (C.vcomp (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.hcomp (C.rightUnitorHom (η.app x)) (C.id₂ sX1.eval₁)))
          (C.vcomp (C.assocHom (p.map P₃).eval₁ sX2.eval₁ sX1.eval₁)
            (C.hcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (η.app x))) (C.id₂ sX1.eval₁)))) =
        C.vcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x))))
          (C.vcomp (C.assocHom (P₃.mapHom p.eval₁) (η.app x) (θ.app x))
            (C.hcomp (C.id₂ (C.comp₁ (P₃.mapHom p.eval₁) (η.app x))) (C.rightUnitorHom (θ.app x)))) := by
      rw [← C.assoc_natural (evalMapInv P₃ p) (C.rightUnitorInv (η.app x)) (C.id₂ sX1.eval₁),
          ← C.vcomp_assoc (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.hcomp (C.rightUnitorHom (η.app x)) (C.id₂ sX1.eval₁))),
          C.interchange, C.id_vcomp, C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id,
          ← C.vcomp_assoc (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x)))),
          C.interchange, C.id_vcomp, C.vcomp_id]
      have hrc : C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x)) =
          C.vcomp (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x)))
            (C.hcomp (C.id₂ (η.app x)) (C.rightUnitorHom (θ.app x))) := by
        have h1 := C.rightUnitor_comp (η.app x) (θ.app x)
        have h2 := congrArg (fun z => C.vcomp (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x)))
            (C.vcomp z (C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))))) h1
        rw [C.vcomp_assoc, C.assoc_hom_inv, C.vcomp_id, ← C.vcomp_assoc, C.rightUnitor_inv_hom, C.id_vcomp] at h2
        exact h2.symm
      rw [hrc]
      have hsp : C.hcomp (evalMapInv P₃ p)
          (C.vcomp (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x)))
            (C.hcomp (C.id₂ (η.app x)) (C.rightUnitorHom (θ.app x)))) =
          C.vcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x))))
            (C.hcomp (C.id₂ (P₃.mapHom p.eval₁)) (C.hcomp (C.id₂ (η.app x)) (C.rightUnitorHom (θ.app x)))) := by
        rw [C.interchange, C.vcomp_id]
      rw [hsp, C.vcomp_assoc]
      congr 1
      have hnat := C.assoc_natural (C.id₂ (P₃.mapHom p.eval₁)) (C.id₂ (η.app x)) (C.rightUnitorHom (θ.app x))
      rw [C.hcomp_id] at hnat
      exact hnat
    -- Block 3 (center)
    have hCenter : C.vcomp (C.hcomp (C.id₂ (C.comp₁ (η.app y) (P₂.mapHom p.eval₁))) (C.rightUnitorHom (θ.app x)))
        (C.vcomp (C.hcomp (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom P₂ p)) (C.id₂ sX1.eval₁))
          (C.vcomp (C.assocInv sY2.eval₁ (p.map P₂).eval₁ sX1.eval₁)
            (C.hcomp (C.id₂ sY2.eval₁) (C.hcomp (evalMapInv P₂ p) (C.rightUnitorInv (θ.app x)))))) =
        C.vcomp (C.assocInv (η.app y) (P₂.mapHom p.eval₁) (θ.app x))
          (C.hcomp (C.rightUnitorHom (η.app y)) (C.id₂ (C.comp₁ (P₂.mapHom p.eval₁) (θ.app x)))) := by
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (C.rightUnitorHom (θ.app x))),
          C.interchange, C.id_vcomp, C.vcomp_id,
          ← C.vcomp_assoc (C.hcomp (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom P₂ p)) (C.rightUnitorHom (θ.app x))),
          C.assocInv_natural (C.rightUnitorHom (η.app y)) (evalMapHom P₂ p) (C.rightUnitorHom (θ.app x)),
          C.vcomp_assoc,
          C.interchange, C.vcomp_id, C.interchange, evalMap_hom_inv P₂ p, C.rightUnitor_hom_inv, C.hcomp_id]
    -- Block 5 (bottom)
    have hBot : C.vcomp (C.hcomp (C.rightUnitorHom (η.app y)) (C.id₂ (C.comp₁ (θ.app y) (P₁.mapHom p.eval₁))))
        (C.vcomp (C.hcomp (C.id₂ sY2.eval₁) (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P₁ p)))
          (C.vcomp (C.assocHom sY2.eval₁ sY1.eval₁ (p.map P₁).eval₁)
            (C.hcomp (C.hcomp (C.rightUnitorInv (η.app y)) (C.id₂ sY1.eval₁)) (C.id₂ (p.map P₁).eval₁)))) =
        C.vcomp (C.assocHom (η.app y) (θ.app y) (P₁.mapHom p.eval₁))
          (C.vcomp (C.hcomp (C.rightUnitorHom (C.comp₁ (η.app y) (θ.app y))) (evalMapHom P₁ p))
            (C.hcomp (C.assocInv (η.app y) (θ.app y) (C.id₁ (P₁.mapObj y))) (C.id₂ (p.map P₁).eval₁))) := by
      rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (η.app y)) _),
          C.interchange, C.vcomp_id, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (η.app y)) (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P₁ p))),
          C.assoc_natural (C.rightUnitorHom (η.app y)) (C.rightUnitorHom (θ.app y)) (evalMapHom P₁ p),
          C.vcomp_assoc, C.interchange, C.interchange, C.rightUnitor_hom_inv, C.vcomp_id, C.vcomp_id,
          ← C.rightUnitor_comp (η.app y) (θ.app y)]
      congr 1
      rw [C.interchange, C.vcomp_id, C.vcomp_assoc, C.assoc_hom_inv, C.vcomp_id]
    -- Assemble all 5 blocks on RHS!
    -- Pull `evalCompHom C (sY2.append sY1) (p.map P₁)` off the right of both sides
    have hStep1 : C.vcomp (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))))
        (C.vcomp (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.hcomp (C.rightUnitorHom (η.app x)) (C.id₂ sX1.eval₁)))
          (C.vcomp (C.assocHom (p.map P₃).eval₁ sX2.eval₁ sX1.eval₁)
            (C.vcomp (C.hcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (η.app x))) (C.id₂ sX1.eval₁))
              (C.vcomp (C.hcomp (η.natHom p.eval₁) (C.id₂ sX1.eval₁))
                (C.vcomp (C.hcomp (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom P₂ p)) (C.id₂ sX1.eval₁))
                  (C.vcomp (C.assocInv sY2.eval₁ (p.map P₂).eval₁ sX1.eval₁)
                    (C.vcomp (C.hcomp (C.id₂ sY2.eval₁) (C.hcomp (evalMapInv P₂ p) (C.rightUnitorInv (θ.app x))))
                      (C.vcomp (C.hcomp (C.id₂ sY2.eval₁) (θ.natHom p.eval₁))
                        (C.vcomp (C.hcomp (C.id₂ sY2.eval₁) (C.hcomp (C.rightUnitorHom (θ.app y)) (evalMapHom P₁ p)))
                          (C.vcomp (C.assocHom sY2.eval₁ sY1.eval₁ (p.map P₁).eval₁)
                            (C.hcomp (C.hcomp (C.rightUnitorInv (η.app y)) (C.id₂ sY1.eval₁)) (C.id₂ (p.map P₁).eval₁)))))))))))) =
        C.vcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x))))
          (C.vcomp ((η.vcomp θ).natHom p.eval₁)
            (C.vcomp (C.hcomp (C.rightUnitorHom (C.comp₁ (η.app y) (θ.app y))) (evalMapHom P₁ p))
              (C.hcomp (C.assocInv (η.app y) (θ.app y) (C.id₁ (P₁.mapObj y))) (C.id₂ (p.map P₁).eval₁)))) := by
      -- Apply hTop
      rw [← C.vcomp_assoc (C.hcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (η.app x))) (C.id₂ sX1.eval₁)),
          ← C.vcomp_assoc (C.assocHom (p.map P₃).eval₁ sX2.eval₁ sX1.eval₁),
          ← C.vcomp_assoc (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.hcomp (C.rightUnitorHom (η.app x)) (C.id₂ sX1.eval₁))),
          ← C.vcomp_assoc (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))))]
      -- Use a clean associative rewrite via hTop, hCenter, hBot
      have hTop' : ∀ {u : C.Hom (P₁.mapObj x) (P₃.mapObj y)}
          (R : C.Hom2 u (C.comp₁ (C.comp₁ (P₃.mapHom p.eval₁) (η.app x)) sX1.eval₁)),
          C.vcomp (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))))
            (C.vcomp (C.hcomp (C.id₂ (p.map P₃).eval₁) (C.hcomp (C.rightUnitorHom (η.app x)) (C.id₂ sX1.eval₁)))
              (C.vcomp (C.assocHom (p.map P₃).eval₁ sX2.eval₁ sX1.eval₁)
                (C.vcomp (C.hcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (η.app x))) (C.id₂ sX1.eval₁)) R))) =
          C.vcomp (C.hcomp (evalMapInv P₃ p) (C.rightUnitorInv (C.comp₁ (η.app x) (θ.app x))))
            (C.vcomp (C.assocHom (P₃.mapHom p.eval₁) (η.app x) (θ.app x))
              (C.vcomp (C.hcomp (C.id₂ (C.comp₁ (P₃.mapHom p.eval₁) (η.app x))) (C.rightUnitorHom (θ.app x))) R)) := by
        intro u R
        have h := congrArg (fun z => C.vcomp z R) hTop
        simp only [C.vcomp_assoc] at h
        exact h
      simp only [C.vcomp_assoc]
      rw [hTop']
      -- Commute `η.natHom p.eval₁` past `C.rightUnitorHom (θ.app x)`
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ _) (C.rightUnitorHom (θ.app x))), C.interchange, C.id_vcomp, C.vcomp_id]
      have hSw1 : C.hcomp (η.natHom p.eval₁) (C.rightUnitorHom (θ.app x)) =
          C.vcomp (C.hcomp (η.natHom p.eval₁) (C.id₂ (θ.app x)))
            (C.hcomp (C.id₂ (C.comp₁ (η.app y) (P₂.mapHom p.eval₁))) (C.rightUnitorHom (θ.app x))) := by
        rw [C.interchange, C.vcomp_id, C.id_vcomp]
      rw [hSw1]
      simp only [C.vcomp_assoc]
      -- Apply hCenter
      have hCenter' : ∀ {u : C.Hom (P₁.mapObj x) (P₃.mapObj y)}
          (R : C.Hom2 u (C.comp₁ sY2.eval₁ (C.comp₁ (P₂.mapHom p.eval₁) (θ.app x)))),
          C.vcomp (C.hcomp (C.id₂ (C.comp₁ (η.app y) (P₂.mapHom p.eval₁))) (C.rightUnitorHom (θ.app x)))
            (C.vcomp (C.hcomp (C.hcomp (C.rightUnitorHom (η.app y)) (evalMapHom P₂ p)) (C.id₂ sX1.eval₁))
              (C.vcomp (C.assocInv sY2.eval₁ (p.map P₂).eval₁ sX1.eval₁)
                (C.vcomp (C.hcomp (C.id₂ sY2.eval₁) (C.hcomp (evalMapInv P₂ p) (C.rightUnitorInv (θ.app x)))) R))) =
          C.vcomp (C.assocInv (η.app y) (P₂.mapHom p.eval₁) (θ.app x))
            (C.vcomp (C.hcomp (C.rightUnitorHom (η.app y)) (C.id₂ (C.comp₁ (P₂.mapHom p.eval₁) (θ.app x)))) R) := by
        intro u R
        have h := congrArg (fun z => C.vcomp z R) hCenter
        simp only [C.vcomp_assoc] at h
        exact h
      rw [hCenter']
      -- Commute `θ.natHom p.eval₁` past `C.rightUnitorHom (η.app y)`
      rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (η.app y)) _), C.interchange, C.vcomp_id, C.id_vcomp]
      have hSw2 : C.hcomp (C.rightUnitorHom (η.app y)) (θ.natHom p.eval₁) =
          C.vcomp (C.hcomp (C.id₂ (η.app y)) (θ.natHom p.eval₁))
            (C.hcomp (C.rightUnitorHom (η.app y)) (C.id₂ (C.comp₁ (θ.app y) (P₁.mapHom p.eval₁)))) := by
        rw [C.interchange, C.id_vcomp, C.vcomp_id]
      rw [hSw2]
      simp only [C.vcomp_assoc]
      -- Apply hBot
      rw [hBot]
      dsimp only [PseudonaturalTrans.vcomp]
      simp only [C.vcomp_assoc]
    dsimp only [PseudonaturalTrans.vcomp] at hStep1
    have hStep2 := congrArg (fun z => C.vcomp z (BicatPath1.evalCompInv C (sY2.append sY1) (p.map P₁))) hStep1
    simp only [C.vcomp_assoc] at hStep2
    exact hStep2.symm

/-- Coherence modification `(strictifyPsNat η).vcomp (strictifyPsNat θ) ⇛ strictifyPsNat (η.vcomp θ)`. -/
def strictifyPsNat_vcomp_to {B C : Bicategory} {P₁ P₂ P₃ : Pseudofunctor B C}
    (η : PseudonaturalTrans P₂ P₃) (θ : PseudonaturalTrans P₁ P₂) :
    Strict2Mod ((strictifyPsNat η).vcomp (strictifyPsNat θ)) (strictifyPsNat (η.vcomp θ)) where
  app x := C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))
  naturality {x y} p := by
    have h := strictifyPsNat_vcomp_to_nat η θ p
    have hV : (((strictifyPsNat η).vcomp (strictifyPsNat θ)).natHom p) =
        C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (p.map P₃) (.cons (η.app x) .nil) (.cons (θ.app x) .nil))))
          (C.vcomp (C.vcomp (BicatPath1.evalCompHom C ((p.map P₃).append (.cons (η.app x) .nil)) (.cons (θ.app x) .nil))
              (C.vcomp (C.hcomp ((strictifyPsNat η).natHom p) (C.id₂ (BicatPath1.cons (θ.app x) .nil).eval₁))
                (BicatPath1.evalCompInv C ((BicatPath1.cons (η.app y) .nil).append (p.map P₂)) (.cons (θ.app x) .nil))))
            (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (.cons (η.app y) .nil) (p.map P₂) (.cons (θ.app x) .nil)).symm))
              (C.vcomp (C.vcomp (BicatPath1.evalCompHom C (.cons (η.app y) .nil) ((p.map P₂).append (.cons (θ.app x) .nil)))
                  (C.vcomp (C.hcomp (C.id₂ (BicatPath1.cons (η.app y) .nil).eval₁) ((strictifyPsNat θ).natHom p))
                    (BicatPath1.evalCompInv C (.cons (η.app y) .nil) ((BicatPath1.cons (θ.app y) .nil).append (p.map P₁)))))
                (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_assoc (.cons (η.app y) .nil) (.cons (θ.app y) .nil) (p.map P₁))))))) := by
      dsimp only [Strict2PsNat.vcomp]
      rw [strictifyBicat_eqToHom₂' C, strictifyBicat_eqToHom₂' C, strictifyBicat_eqToHom₂' C]
      rfl
    change _ = C.vcomp _ (((strictifyPsNat η).vcomp (strictifyPsNat θ)).natHom p)
    rw [hV]
    exact h

/-- Inverse coherence modification `strictifyPsNat (η.vcomp θ) ⇛ (strictifyPsNat η).vcomp (strictifyPsNat θ)`. -/
def strictifyPsNat_vcomp_from {B C : Bicategory} {P₁ P₂ P₃ : Pseudofunctor B C}
    (η : PseudonaturalTrans P₂ P₃) (θ : PseudonaturalTrans P₁ P₂) :
    Strict2Mod (strictifyPsNat (η.vcomp θ)) ((strictifyPsNat η).vcomp (strictifyPsNat θ)) :=
  Strict2Mod.inv (strictifyPsNat_vcomp_to η θ)
    (fun x => C.assocHom (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x)))
    (fun x => C.assoc_hom_inv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x)))
    (fun x => C.assoc_inv_hom (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x)))

/-- Pseudonatural transformation `fixRight A B k ⇒ fixRight A B k'` induced by `Φ : B.Hom k k'`. -/
def fixRight₂ (A B : Bicategory) {k k' : B.Obj} (Φ : B.Hom k k') :
    PseudonaturalTrans (Pseudofunctor.fixRight A B k) (Pseudofunctor.fixRight A B k') where
  app x := (A.id₁ x, Φ)
  natHom β :=
    (A.vcomp (A.rightUnitorInv β) (A.leftUnitorHom β),
     B.vcomp (B.leftUnitorInv Φ) (B.rightUnitorHom Φ))
  natInv β :=
    (A.vcomp (A.leftUnitorInv β) (A.rightUnitorHom β),
     B.vcomp (B.rightUnitorInv Φ) (B.leftUnitorHom Φ))
  nat_inv_hom β := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [A.vcomp_assoc, ← A.vcomp_assoc (A.rightUnitorHom β), A.rightUnitor_hom_inv, A.id_vcomp, A.leftUnitor_inv_hom])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [B.vcomp_assoc, ← B.vcomp_assoc (B.leftUnitorHom Φ), B.leftUnitor_hom_inv, B.id_vcomp, B.rightUnitor_inv_hom])
  nat_hom_inv β := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [A.vcomp_assoc, ← A.vcomp_assoc (A.leftUnitorHom β), A.leftUnitor_hom_inv, A.id_vcomp, A.rightUnitor_inv_hom])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [B.vcomp_assoc, ← B.vcomp_assoc (B.rightUnitorHom Φ), B.rightUnitor_hom_inv, B.id_vcomp, B.leftUnitor_inv_hom])
  nat_naturality α := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [← A.vcomp_assoc, A.rightUnitorInv_natural α, A.vcomp_assoc, A.leftUnitor_natural α, ← A.vcomp_assoc])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id])
  nat_id x := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [A.hcomp_id, A.id_vcomp, A.vcomp_id, A.leftUnitor_id_eq_rightUnitor_id, A.leftUnitorInv_id_eq_rightUnitorInv_id])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id])
  nat_comp γ β := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        rw [A.hcomp_id, A.hcomp_id, A.id_vcomp, A.vcomp_id]
        have hR : A.rightUnitorInv (A.comp₁ γ β) =
            A.vcomp (A.assocInv γ β (A.id₁ _)) (A.hcomp (A.id₂ γ) (A.rightUnitorInv β)) := by
          have h1 := A.rightUnitor_comp γ β
          have h2 := congrArg (fun z => A.vcomp (A.assocInv γ β (A.id₁ _))
              (A.vcomp (A.hcomp (A.id₂ γ) (A.rightUnitorInv β)) z)) h1
          rw [← A.vcomp_assoc (A.hcomp (A.id₂ γ) (A.rightUnitorInv β)), A.interchange, A.id_vcomp,
              A.rightUnitor_inv_hom, A.hcomp_id, A.id_vcomp, A.assoc_inv_hom] at h2
          have h3 := congrArg (fun z => A.vcomp z (A.rightUnitorInv (A.comp₁ γ β))) h2
          rw [A.id_vcomp, A.vcomp_assoc, A.vcomp_assoc, A.rightUnitor_hom_inv, A.vcomp_id] at h3
          exact h3
        have hL : A.leftUnitorHom (A.comp₁ γ β) =
            A.vcomp (A.hcomp (A.leftUnitorHom γ) (A.id₂ β)) (A.assocInv (A.id₁ _) γ β) :=
          A.leftUnitor_comp γ β
        rw [hR, hL]
        have hsp1 : A.hcomp (A.id₂ γ) (A.vcomp (A.rightUnitorInv β) (A.leftUnitorHom β)) =
            A.vcomp (A.hcomp (A.id₂ γ) (A.rightUnitorInv β)) (A.hcomp (A.id₂ γ) (A.leftUnitorHom β)) := by
          rw [A.interchange, A.id_vcomp]
        have hsp2 : A.hcomp (A.vcomp (A.rightUnitorInv γ) (A.leftUnitorHom γ)) (A.id₂ β) =
            A.vcomp (A.hcomp (A.rightUnitorInv γ) (A.id₂ β)) (A.hcomp (A.leftUnitorHom γ) (A.id₂ β)) := by
          rw [A.interchange, A.id_vcomp]
        rw [hsp1, hsp2]
        simp only [A.vcomp_assoc]
        congr 1; congr 1
        rw [← A.vcomp_assoc (A.hcomp (A.id₂ γ) (A.leftUnitorHom β)), A.triangle γ β,
            ← A.vcomp_assoc (A.hcomp (A.rightUnitorHom γ) (A.id₂ β)), A.interchange,
            A.rightUnitor_hom_inv, A.id_vcomp, A.hcomp_id, A.id_vcomp])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixRight]
        have hsp1 : B.hcomp (B.id₂ (B.id₁ k')) (B.vcomp (B.leftUnitorInv Φ) (B.rightUnitorHom Φ)) =
            B.vcomp (B.hcomp (B.id₂ (B.id₁ k')) (B.leftUnitorInv Φ)) (B.hcomp (B.id₂ (B.id₁ k')) (B.rightUnitorHom Φ)) := by
          rw [B.interchange, B.id_vcomp]
        have hsp2 : B.hcomp (B.vcomp (B.leftUnitorInv Φ) (B.rightUnitorHom Φ)) (B.id₂ (B.id₁ k)) =
            B.vcomp (B.hcomp (B.leftUnitorInv Φ) (B.id₂ (B.id₁ k))) (B.hcomp (B.rightUnitorHom Φ) (B.id₂ (B.id₁ k))) := by
          rw [B.interchange, B.id_vcomp]
        have hL1 : B.vcomp (B.hcomp (B.leftUnitorHom (B.id₁ k')) (B.id₂ Φ)) (B.assocInv (B.id₁ k') (B.id₁ k') Φ) =
            B.leftUnitorHom (B.comp₁ (B.id₁ k') Φ) :=
          (B.leftUnitor_comp (B.id₁ k') Φ).symm
        have hR1 : B.vcomp (B.hcomp (B.rightUnitorHom Φ) (B.id₂ (B.id₁ k))) (B.assocInv Φ (B.id₁ k) (B.id₁ k)) =
            B.hcomp (B.id₂ Φ) (B.leftUnitorHom (B.id₁ k)) := by
          have h1 := B.triangle Φ (B.id₁ k)
          have h2 := congrArg (fun z => B.vcomp z (B.assocInv Φ (B.id₁ k) (B.id₁ k))) h1
          rw [B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id] at h2
          exact h2.symm
        rw [hsp1, hsp2]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.hcomp (B.leftUnitorHom (B.id₁ k')) (B.id₂ Φ)), hL1]
        rw [← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ (B.id₁ k') Φ)), ← B.leftUnitor_natural (B.leftUnitorInv Φ),
            B.vcomp_assoc, ← B.vcomp_assoc (B.leftUnitorHom Φ), ← B.leftUnitor_natural (B.rightUnitorHom Φ),
            B.vcomp_assoc, ← B.vcomp_assoc (B.leftUnitorHom (B.comp₁ Φ (B.id₁ k))),
            B.leftUnitor_comp Φ (B.id₁ k)]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.assocInv (B.id₁ k') Φ (B.id₁ k)), B.assoc_inv_hom, B.id_vcomp,
            ← B.vcomp_assoc (B.hcomp (B.leftUnitorHom Φ) (B.id₂ (B.id₁ k))), B.interchange,
            B.leftUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp, hR1])

/-- Right-composition pseudonatural transformation `- ⊗ Φ : gpsCompR k ⇒ gpsCompR k'`. -/
def gpsCompR₂ (T : GPSTricategory) (z' z c : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') :
    PseudonaturalTrans (gpsCompR T z' z c k) (gpsCompR T z' z c k') :=
  psNatWhiskerL (T.comp z' z c) (fixRight₂ (T.hom z c) (T.hom z' z) Φ)

end StrictifyModHelpers

/-! ## 2. Generic Edge-Cube Coherence (`CubeEdgeSpec`) -/

section CubeEdgeCoherence

private theorem s2_eqToHom₂_eq_id (B : Strict2Cat) {a b : B.Obj} {f : B.Hom a b}
    (h : f = f) : B.eqToHom₂ h = B.id₂ f := rfl

private theorem s2_whiskerL_id_functor {A B : Strict2Cat}
    {F₁ F₂ : Strict2Functor A B} (α : Strict2PsNat F₁ F₂) :
    α.whiskerL (Strict2Functor.id B) = α := by
  refine Strict2PsNat.ext (fun _ => rfl) (fun _ => ?_)
  dsimp only [Strict2PsNat.whiskerL, Strict2Functor.id]
  repeat erw [B.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc B]
  repeat erw [s2_eqToHom₂_vcomp_left B]
  erw [s2_eqToHom₂_eq_id B, s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id]

private theorem s2_whiskerL_comp_functor {A B C D : Strict2Cat}
    (H : Strict2Functor C D) (G : Strict2Functor B C)
    {F₁ F₂ : Strict2Functor A B} (α : Strict2PsNat F₁ F₂) :
    α.whiskerL (H.comp G) = (α.whiskerL G).whiskerL H := by
  refine Strict2PsNat.ext (fun _ => rfl) (fun _ => ?_)
  dsimp only [Strict2PsNat.whiskerL, Strict2Functor.comp]
  simp only [H.map_vcomp, H.map_eqToHom₂, D.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc D]
  repeat erw [s2_eqToHom₂_vcomp_left D]

private theorem psNat_vcomp_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {α β γ : Strict2PsNat F G} (n : Strict2Mod β γ) (m : Strict2Mod α β) (x : A.Obj) :
    ((PsNat2Cat A B).vcomp n m).app x = B.vcomp (n.app x) (m.app x) := rfl

private theorem psNat_hcomp_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {β₁ β₂ : Strict2PsNat G H} {α₁ α₂ : Strict2PsNat F G}
    (n : Strict2Mod β₁ β₂) (m : Strict2Mod α₁ α₂) (x : A.Obj) :
    ((PsNat2Cat A B).hcomp n m).app x = B.hcomp (n.app x) (m.app x) := rfl

private theorem psNat_id₂_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) (x : A.Obj) :
    ((PsNat2Cat A B).id₂ α).app x = B.id₂ (α.app x) := rfl

private theorem s2mod_vcomp_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {α β γ : Strict2PsNat F G} (n : Strict2Mod β γ) (m : Strict2Mod α β) (x : A.Obj) :
    (Strict2Mod.vcomp n m).app x = B.vcomp (n.app x) (m.app x) := rfl

private theorem s2mod_hcomp_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {β₁ β₂ : Strict2PsNat G H} {α₁ α₂ : Strict2PsNat F G}
    (n : Strict2Mod β₁ β₂) (m : Strict2Mod α₁ α₂) (x : A.Obj) :
    (Strict2Mod.hcomp n m).app x = B.hcomp (n.app x) (m.app x) := rfl

private theorem s2mod_id_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) (x : A.Obj) :
    (Strict2Mod.id α).app x = B.id₂ (α.app x) := rfl

private theorem s2mod_whiskerL_app {A B C : Strict2Cat} (H : Strict2Functor B C)
    {F G : Strict2Functor A B} {α β : Strict2PsNat F G} (m : Strict2Mod α β) (x : A.Obj) :
    (m.whiskerL H).app x = H.mapHom2 (m.app x) := rfl

private theorem s2mod_whiskerR_app {A B C : Strict2Cat} {G₁ G₂ : Strict2Functor B C}
    {α β : Strict2PsNat G₁ G₂} (m : Strict2Mod α β) (F : Strict2Functor A B) (x : A.Obj) :
    (m.whiskerR F).app x = m.app (F.mapObj x) := rfl

private theorem s2mod_inter_app {A B C : Strict2Cat} {G₁ G₂ : Strict2Functor B C}
    {F₁ F₂ : Strict2Functor A B} (β : Strict2PsNat G₁ G₂) (α : Strict2PsNat F₁ F₂) (x : A.Obj) :
    (Strict2Mod.inter β α).app x = β.natHom (α.app x) := rfl

private theorem s2mod_interInv_app {A B C : Strict2Cat} {G₁ G₂ : Strict2Functor B C}
    {F₁ F₂ : Strict2Functor A B} (β : Strict2PsNat G₁ G₂) (α : Strict2PsNat F₁ F₂) (x : A.Obj) :
    (Strict2Mod.interInv β α).app x = β.natInv (α.app x) := rfl

private theorem s2_hcomp_id_right_eq (B : Strict2Cat) {a b : B.Obj} {f g : B.Hom a b}
    (α : B.Hom2 f g) :
    B.hcomp α (B.id₂ (B.id₁ a)) =
      B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm)
        (B.vcomp α (B.eqToHom₂ (B.comp₁_id f))) := by
  have h := B.hcomp_id_right α
  have h1 := congrArg (fun t => B.vcomp (B.eqToHom₂ (B.comp₁_id g).symm) t) h
  rw [← B.vcomp_assoc, s2_eqToHom₂_vcomp_left B, s2_eqToHom₂_eq_id B, B.id_vcomp] at h1
  exact h1

private theorem s2_vcomp_eqToHom₂_right_cancel (B : Strict2Cat) {a b : B.Obj} {f g : B.Hom a b}
    (α : B.Hom2 f g) (h : f = f) : B.vcomp α (B.eqToHom₂ h) = α := by
  rw [s2_eqToHom₂_eq_id B, B.vcomp_id]

private theorem psNat_eqToHom₂_app' {A B : Strict2Cat} {F G : (PsNat2Cat A B).Obj}
    {α β : (PsNat2Cat A B).Hom F G} (h : α = β) (x : A.Obj) :
    ((PsNat2Cat A B).eqToHom₂ h).app x = B.eqToHom₂ (congrArg (fun (t : Strict2PsNat F G) => t.app x) h) := by
  cases h; rfl

private theorem s2fun_comp_obj {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B)
    (x : A.Obj) : (G.comp F).mapObj x = G.mapObj (F.mapObj x) := rfl

private theorem s2fun_comp_hom {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B)
    {x y : A.Obj} (f : A.Hom x y) : (G.comp F).mapHom f = G.mapHom (F.mapHom f) := rfl

private theorem s2fun_comp_hom2 {A B C : Strict2Cat} (G : Strict2Functor B C) (F : Strict2Functor A B)
    {x y : A.Obj} {f g : A.Hom x y} (α : A.Hom2 f g) :
    (G.comp F).mapHom2 α = G.mapHom2 (F.mapHom2 α) := rfl

private theorem s2fun_id_obj {A : Strict2Cat} (x : A.Obj) :
    (Strict2Functor.id A).mapObj x = x := rfl

private theorem s2fun_id_hom {A : Strict2Cat} {x y : A.Obj} (f : A.Hom x y) :
    (Strict2Functor.id A).mapHom f = f := rfl

private theorem s2fun_id_hom2 {A : Strict2Cat} {x y : A.Obj} {f g : A.Hom x y} (α : A.Hom2 f g) :
    (Strict2Functor.id A).mapHom2 α = α := rfl

private theorem s2psnat_vcomp_app {A B : Strict2Cat} {F G H : Strict2Functor A B}
    (β : Strict2PsNat G H) (α : Strict2PsNat F G) (x : A.Obj) :
    (β.vcomp α).app x = B.comp₁ (β.app x) (α.app x) := rfl

private theorem s2psnat_id_app {A B : Strict2Cat} (F : Strict2Functor A B) (x : A.Obj) :
    (Strict2PsNat.id F).app x = B.id₁ (F.mapObj x) := rfl

private theorem s2psnat_whiskerL_app {A B C : Strict2Cat} (H : Strict2Functor B C)
    {F G : Strict2Functor A B} (α : Strict2PsNat F G) (x : A.Obj) :
    (α.whiskerL H).app x = H.mapHom (α.app x) := rfl

private theorem s2psnat_whiskerR_app {A B C : Strict2Cat} {G₁ G₂ : Strict2Functor B C}
    (α : Strict2PsNat G₁ G₂) (F : Strict2Functor A B) (x : A.Obj) :
    (α.whiskerR F).app x = α.app (F.mapObj x) := rfl

private theorem diag1_id_app {Δ : DiagData} (a : Δ.Obj) (i : Δ.I) :
    (Diag1Cell.id Δ a).app i = Strict2Functor.id (Δ.K a i) := rfl

private theorem diag1_id_nat {Δ : DiagData} (a : Δ.Obj) {i j : Δ.I} (e : Δ.E i j) :
    (Diag1Cell.id Δ a).nat e = Strict2PsNat.id (Δ.D a e) := rfl

private theorem diag1_comp_app {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) (i : Δ.I) :
    (G.comp F).app i = (G.app i).comp (F.app i) := rfl

private theorem diag1_comp_nat {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) {i j : Δ.I} (e : Δ.E i j) :
    (G.comp F).nat e = ((F.nat e).whiskerL (G.app i)).vcomp ((G.nat e).whiskerR (F.app j)) := rfl

private def s2ModEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} (p : θ = η) : Strict2Mod θ η where
  app x := B.eqToHom₂ (congrArg (fun t => t.app x) p)
  naturality {x y} f := by cases p; exact (Strict2Mod.id θ).naturality f

local macro "s2_psnat_app" : tactic => `(tactic| (
  dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.inter, Strict2Mod.interInv, s2ModEq]
  repeat rw [PsNat2Cat_eqToHom₂_app]
  simp only [s2psnat_vcomp_app, s2psnat_id_app, s2psnat_whiskerL_app, s2psnat_whiskerR_app,
    s2fun_comp_obj, s2fun_comp_hom, s2fun_comp_hom2,
    s2fun_id_obj, s2fun_id_hom, s2fun_id_hom2]
))

local macro "s2_psnat_app_at" h:ident : tactic => `(tactic| (
  dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.inter, Strict2Mod.interInv, s2ModEq] at $h:ident
  repeat rw [PsNat2Cat_eqToHom₂_app] at $h:ident
  simp only [s2psnat_vcomp_app, s2psnat_id_app, s2psnat_whiskerL_app, s2psnat_whiskerR_app,
    s2fun_comp_obj, s2fun_comp_hom, s2fun_comp_hom2,
    s2fun_id_obj, s2fun_id_hom, s2fun_id_hom2] at $h:ident
))

local macro "s2_eq_norm" B:term : tactic => `(tactic| (
  simp only [s2_hcomp_id_vcomp $B, s2_hcomp_id_eqToHom₂ $B,
    s2_hcomp_vcomp_id $B, s2_hcomp_eqToHom₂_id $B,
    ($B).vcomp_assoc, s2_eqToHom₂_vcomp_assoc $B, s2_eqToHom₂_vcomp_left $B,
    s2_eqToHom₂_eq_id $B, ($B).id_vcomp, ($B).vcomp_id]
))

local macro "s2_eq_norm_at" B:term "," h:ident : tactic => `(tactic| (
  simp only [s2_hcomp_id_vcomp $B, s2_hcomp_id_eqToHom₂ $B,
    s2_hcomp_vcomp_id $B, s2_hcomp_eqToHom₂_id $B,
    ($B).vcomp_assoc, s2_eqToHom₂_vcomp_assoc $B, s2_eqToHom₂_vcomp_left $B,
    s2_eqToHom₂_eq_id $B, ($B).id_vcomp, ($B).vcomp_id] at $h:ident ⊢
))

/-- A `CubeSpec Δ z z'` induced by two direct edges `e₁ e₂ : Δ.E z' z` and a family
of pseudonatural transformations `σ c : Δ.D c e₁ ⇒ Δ.D c e₂`. -/
def cubeEdgeSpec {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂)) :
    CubeSpec Δ z z' where
  D₁ c := Δ.D c e₁
  D₂ c := Δ.D c e₂
  σ := σ
  nat₁ F := F.nat e₁
  nat₂ F := F.nat e₂
  m₁ θ := θ.nat e₁
  m₂ θ := θ.nat e₂

/-- Identity prism `CubePhi` on `Diag1Cell.id Δ a`. -/
def cubeEdgePhiId {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂)) (a : Δ.Obj) :
    CubePhi (cubeEdgeSpec e₁ e₂ σ) (Diag1Cell.id Δ a) :=
  let h : Strict2PsNat.vcomp (Strict2PsNat.id (Δ.D a e₂)) ((σ a).whiskerR (Strict2Functor.id (Δ.K a z))) =
          Strict2PsNat.vcomp ((σ a).whiskerL (Strict2Functor.id (Δ.K a z'))) (Strict2PsNat.id (Δ.D a e₁)) :=
    (Strict2PsNat.id_vcomp _).trans
      ((Strict2PsNat.vcomp_id _).symm.trans
        (congrArg (fun (t : Strict2PsNat (Δ.D a e₁) (Δ.D a e₂)) => t.vcomp (Strict2PsNat.id (Δ.D a e₁)))
          (s2_whiskerL_id_functor (σ a)).symm))
  s2ModEq h

/-- Composite prism `CubePhi` on `G.comp F` built from prisms on `G` and `F`. -/
def cubeEdgePhiComp {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b c : Δ.Obj} {G : Diag1Cell Δ b c} {F : Diag1Cell Δ a b}
    (φG : CubePhi (cubeEdgeSpec e₁ e₂ σ) G)
    (φF : CubePhi (cubeEdgeSpec e₁ e₂ σ) F) :
    CubePhi (cubeEdgeSpec e₁ e₂ σ) (G.comp F) :=
  let P := PsNat2Cat (Δ.K a z) (Δ.K c z')
  let sa : P.Hom ((G.app z').comp ((F.app z').comp (Δ.D a e₁))) ((G.app z').comp ((F.app z').comp (Δ.D a e₂))) :=
    (σ a).whiskerL ((G.app z').comp (F.app z'))
  let sbm : P.Hom ((G.app z').comp ((Δ.D b e₁).comp (F.app z))) ((G.app z').comp ((Δ.D b e₂).comp (F.app z))) :=
    ((σ b).whiskerR (F.app z)).whiskerL (G.app z')
  let sb : P.Hom ((Δ.D c e₁).comp ((G.app z).comp (F.app z))) ((Δ.D c e₂).comp ((G.app z).comp (F.app z))) :=
    (σ c).whiskerR ((G.app z).comp (F.app z))
  let fn1 : P.Hom ((G.app z').comp ((Δ.D b e₁).comp (F.app z))) ((G.app z').comp ((F.app z').comp (Δ.D a e₁))) :=
    (F.nat e₁).whiskerL (G.app z')
  let fn2 : P.Hom ((G.app z').comp ((Δ.D b e₂).comp (F.app z))) ((G.app z').comp ((F.app z').comp (Δ.D a e₂))) :=
    (F.nat e₂).whiskerL (G.app z')
  let gn1 : P.Hom ((Δ.D c e₁).comp ((G.app z).comp (F.app z))) ((G.app z').comp ((Δ.D b e₁).comp (F.app z))) :=
    (G.nat e₁).whiskerR (F.app z)
  let gn2 : P.Hom ((Δ.D c e₂).comp ((G.app z).comp (F.app z))) ((G.app z').comp ((Δ.D b e₂).comp (F.app z))) :=
    (G.nat e₂).whiskerR (F.app z)
  let pF_src : P.comp₁ fn2 sbm = ((F.nat e₂).vcomp ((σ b).whiskerR (F.app z))).whiskerL (G.app z') :=
    (Strict2PsNat.whiskerL_vcomp (G.app z') (F.nat e₂) ((σ b).whiskerR (F.app z))).symm
  let pF_tgt : (((σ a).whiskerL (F.app z')).vcomp (F.nat e₁)).whiskerL (G.app z') = P.comp₁ sa fn1 :=
    (Strict2PsNat.whiskerL_vcomp (G.app z') ((σ a).whiskerL (F.app z')) (F.nat e₁)).trans
      (congrArg (fun t => Strict2PsNat.vcomp t fn1) (s2_whiskerL_comp_functor (G.app z') (F.app z') (σ a)).symm)
  let φF' : P.Hom2 (P.comp₁ fn2 sbm) (P.comp₁ sa fn1) :=
    P.vcomp (s2ModEq pF_tgt) (P.vcomp (φF.whiskerL (G.app z')) (s2ModEq pF_src))
  let pG_src : P.comp₁ gn2 sb = ((G.nat e₂).vcomp ((σ c).whiskerR (G.app z))).whiskerR (F.app z) :=
    (Strict2PsNat.whiskerR_vcomp (G.nat e₂) ((σ c).whiskerR (G.app z)) (F.app z)).symm
  let pG_tgt : (((σ b).whiskerL (G.app z')).vcomp (G.nat e₁)).whiskerR (F.app z) = P.comp₁ sbm gn1 :=
    Strict2PsNat.whiskerR_vcomp ((σ b).whiskerL (G.app z')) (G.nat e₁) (F.app z)
  let φG' : P.Hom2 (P.comp₁ gn2 sb) (P.comp₁ sbm gn1) :=
    P.vcomp (s2ModEq pG_tgt) (P.vcomp (φG.whiskerR (F.app z)) (s2ModEq pG_src))
  P.vcomp (s2ModEq (P.assoc₁ sa fn1 gn1))
    (P.vcomp (P.hcomp φF' (P.id₂ gn1))
      (P.vcomp (s2ModEq (P.assoc₁ fn2 sbm gn1).symm)
        (P.vcomp (P.hcomp (P.id₂ fn2) φG')
          (s2ModEq (P.assoc₁ fn2 gn2 sb)))))

private theorem s2_hcomp_assoc_r (B : Strict2Cat) {a b c d : B.Obj}
    {h₁ h₂ : B.Hom c d} {g₁ g₂ : B.Hom b c} {f₁ f₂ : B.Hom a b}
    (γ : B.Hom2 h₁ h₂) (β : B.Hom2 g₁ g₂) (α : B.Hom2 f₁ f₂) :
    B.hcomp (B.hcomp γ β) α =
      B.vcomp (B.eqToHom₂ (B.assoc₁ h₂ g₂ f₂).symm)
        (B.vcomp (B.hcomp γ (B.hcomp β α)) (B.eqToHom₂ (B.assoc₁ h₁ g₁ f₁))) := by
  have h := B.hcomp_assoc γ β α
  have h1 := congrArg (fun t => B.vcomp (B.eqToHom₂ (B.assoc₁ h₂ g₂ f₂).symm) t) h
  rw [← B.vcomp_assoc, s2_eqToHom₂_vcomp_left B, s2_eqToHom₂_eq_id B, B.id_vcomp] at h1
  exact h1

private theorem s2_cube_idL_core (B : Strict2Cat) {a c d : B.Obj}
    {f g : B.Hom a d} (α : B.Hom2 f g)
    {k : B.Hom c d} {m₁ m₂ m₄ m₅ : B.Hom a d}
    {u₁ u₂ u₃ u₄ : B.Hom a c}
    (pL1 : g = m₁) (pL2 : m₂ = f)
    (q1 : B.comp₁ m₄ (B.id₁ a) = m₁) (q2 : g = m₄) (q3 : m₅ = f)
    (q4 : B.comp₁ k u₂ = B.comp₁ m₅ (B.id₁ a))
    (q6 : u₁ = u₂) (q7 : u₃ = u₁) (q8 : u₄ = u₃)
    (q10 : m₂ = B.comp₁ k u₄) :
    B.vcomp (B.eqToHom₂ pL1) (B.vcomp α (B.eqToHom₂ pL2)) =
      B.vcomp (B.eqToHom₂ q1)
        (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ q2) (B.vcomp α (B.eqToHom₂ q3))) (B.id₂ (B.id₁ a)))
          (B.vcomp (B.eqToHom₂ q4)
            (B.vcomp (B.hcomp (B.id₂ k) (B.vcomp (B.eqToHom₂ q6) (B.vcomp (B.eqToHom₂ q7) (B.eqToHom₂ q8))))
              (B.eqToHom₂ q10)))) := by
  cases pL1; cases pL2; cases q2; cases q3; cases q6; cases q7; cases q8
  simp only [s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id, B.hcomp_id,
    s2_hcomp_id_right_eq B α, B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B]

/-- Push `H.mapHom2` through a 2-factor overlapping pasting with `eqToHom₂` wrappers. -/
private theorem s2_map_paste2 {A B : Strict2Cat} (H : Strict2Functor A B)
    {a b b' c : A.Obj}
    {f₁ f₂ : A.Hom b c} {g₂' : A.Hom a b}
    {f₁' : A.Hom b' c} {g₁ g₂ : A.Hom a b'}
    (α : A.Hom2 f₁ f₂) (β : A.Hom2 g₁ g₂)
    {s₁ s₂ : A.Hom a c} {u1 u2 : A.Hom b c} {v1 v2 : A.Hom a b'}
    (p1 : A.comp₁ u2 g₂' = s₂) (p2 : f₂ = u2) (p3 : u1 = f₁)
    (p4 : A.comp₁ f₁' v2 = A.comp₁ u1 g₂') (p5 : g₂ = v2) (p6 : v1 = g₁)
    (p7 : s₁ = A.comp₁ f₁' v1)
    {r₁ r₂ : B.Hom (H.mapObj a) (H.mapObj c)}
    (q1 : H.mapHom s₂ = r₂) (q2 : r₁ = H.mapHom s₁) :
    B.vcomp (B.eqToHom₂ q1)
      (B.vcomp (H.mapHom2
        (A.vcomp (A.eqToHom₂ p1)
          (A.vcomp (A.hcomp (A.vcomp (A.eqToHom₂ p2) (A.vcomp α (A.eqToHom₂ p3))) (A.id₂ g₂'))
            (A.vcomp (A.eqToHom₂ p4)
              (A.vcomp (A.hcomp (A.id₂ f₁') (A.vcomp (A.eqToHom₂ p5) (A.vcomp β (A.eqToHom₂ p6))))
                (A.eqToHom₂ p7))))))
        (B.eqToHom₂ q2)) =
    B.vcomp (B.eqToHom₂ ((H.map_comp₁ f₂ g₂').symm.trans ((congrArg H.mapHom (by cases p2; exact p1)).trans q1)))
      (B.vcomp (B.hcomp (H.mapHom2 α) (B.id₂ (H.mapHom g₂')))
        (B.vcomp (B.eqToHom₂ ((H.map_comp₁ f₁' g₂).symm.trans ((congrArg H.mapHom (by cases p3; cases p5; exact p4)).trans (H.map_comp₁ f₁ g₂'))))
          (B.vcomp (B.hcomp (B.id₂ (H.mapHom f₁')) (H.mapHom2 β))
            (B.eqToHom₂ (q2.trans ((congrArg H.mapHom (by cases p6; exact p7)).trans (H.map_comp₁ f₁' g₁))))))) := by
  cases p2; cases p3; cases p5; cases p6; cases p1; cases p7; cases q1; cases q2
  simp only [s2_eqToHom₂_eq_id A, A.id_vcomp, A.vcomp_id,
    H.map_vcomp, H.map_hcomp, H.map_id₂, H.map_eqToHom₂,
    s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B]

/-- Generic 3-factor overlapping pasting associativity in a `Strict2Cat` with arbitrary `eqToHom₂` wrappers. -/
private theorem s2_cube_assoc_core (B : Strict2Cat) {a b1 b2 c1 c2 d : B.Obj}
    {f₁ f₂ : B.Hom c1 d} {gn1 : B.Hom b1 c1}
    {fn2 : B.Hom c2 d} {g₁ g₂ : B.Hom b1 c2} {hn1 : B.Hom a b1}
    {gn2 : B.Hom b2 c2} {h₁ h₂ : B.Hom a b2}
    (α : B.Hom2 f₁ f₂) (β : B.Hom2 g₁ g₂) (γ : B.Hom2 h₁ h₂)
    {fg₁ : B.Hom b2 d} {gh₂ : B.Hom a c1} {s₁ s₂ : B.Hom a d}
    {u1 u2 : B.Hom b1 d} {y1 y2 : B.Hom a b2}
    {m₁ m₂ : B.Hom a d}
    (pL1 : m₂ = s₂) (pL2 : s₁ = m₁)
    (p1 : B.comp₁ u2 hn1 = m₂)
    (p2 : B.comp₁ f₂ gn1 = u2)
    (pM : B.comp₁ fn2 g₂ = B.comp₁ f₁ gn1)
    (p3 : u1 = B.comp₁ fn2 g₁)
    (p9 : B.comp₁ fg₁ y2 = B.comp₁ u1 hn1) (p10 : h₂ = y2) (p11 : y1 = h₁)
    (p12 : m₁ = B.comp₁ fg₁ y1)
    (hfg1 : fg₁ = B.comp₁ fn2 gn2)
    {z1 z2 : B.Hom c1 d} {r1 r2 r1' r2' : B.Hom a c2} {q1' q2' : B.Hom b1 c2} {t1 t2 : B.Hom a b2}
    (q1 : B.comp₁ z2 gh₂ = s₂)
    (q2 : f₂ = z2) (q3 : z1 = f₁)
    (q4 : B.comp₁ fn2 r2' = B.comp₁ z1 gh₂)
    (q5a : r2 = r2') (q5 : B.comp₁ q2' hn1 = r2) (q6 : g₂ = q2') (q7 : q1' = g₁)
    (q8 : B.comp₁ gn2 t2 = B.comp₁ q1' hn1) (q9 : h₂ = t2) (q10 : t1 = h₁)
    (q11 : r1 = B.comp₁ gn2 t1) (q11a : r1' = r1)
    (q12 : s₁ = B.comp₁ fn2 r1')
    (hgh2 : gh₂ = B.comp₁ gn1 hn1) :
    B.vcomp (B.eqToHom₂ pL1)
      (B.vcomp
        (B.vcomp (B.eqToHom₂ p1)
          (B.vcomp (B.hcomp
            (B.vcomp (B.eqToHom₂ p2)
              (B.vcomp (B.hcomp α (B.id₂ gn1))
                (B.vcomp (B.eqToHom₂ pM)
                  (B.vcomp (B.hcomp (B.id₂ fn2) β)
                    (B.eqToHom₂ p3)))))
            (B.id₂ hn1))
            (B.vcomp (B.eqToHom₂ p9)
              (B.vcomp (B.hcomp (B.id₂ fg₁) (B.vcomp (B.eqToHom₂ p10) (B.vcomp γ (B.eqToHom₂ p11))))
                (B.eqToHom₂ p12)))))
        (B.eqToHom₂ pL2)) =
    B.vcomp (B.eqToHom₂ q1)
      (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ q2) (B.vcomp α (B.eqToHom₂ q3))) (B.id₂ gh₂))
        (B.vcomp (B.eqToHom₂ q4)
          (B.vcomp (B.hcomp (B.id₂ fn2)
            (B.vcomp (B.eqToHom₂ q5a)
              (B.vcomp
                (B.vcomp (B.eqToHom₂ q5)
                  (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ q6) (B.vcomp β (B.eqToHom₂ q7))) (B.id₂ hn1))
                    (B.vcomp (B.eqToHom₂ q8)
                      (B.vcomp (B.hcomp (B.id₂ gn2) (B.vcomp (B.eqToHom₂ q9) (B.vcomp γ (B.eqToHom₂ q10))))
                        (B.eqToHom₂ q11)))))
                (B.eqToHom₂ q11a))))
            (B.eqToHom₂ q12)))) := by
  cases pL1; cases pL2; cases p2; cases p3; cases p10; cases p11; cases hfg1
  cases q2; cases q3; cases q6; cases q7; cases q9; cases q10; cases hgh2
  cases q5a; cases q5; cases q11a; cases q11
  simp only [s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id,
    s2_hcomp_vcomp_id B, s2_hcomp_id_vcomp B, s2_hcomp_eqToHom₂_id B, s2_hcomp_id_eqToHom₂ B, B.vcomp_assoc]
  have h1 := s2_hcomp_assoc_r B (B.id₂ fn2) (B.id₂ gn2) γ
  have h2 := s2_hcomp_assoc_r B (B.id₂ fn2) β (B.id₂ hn1)
  have h3 := s2_hcomp_assoc_r B α (B.id₂ gn1) (B.id₂ hn1)
  rw [B.hcomp_id] at h1 h3
  rw [h1, h2, h3]
  simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B]

private theorem s2_map_cubeCoh_core {A B : Strict2Cat} (G : Strict2Functor A B)
    {a0 a1 b0 b1 c0 c1 d0 d1 : A.Obj}
    {sa1 : A.Hom b0 d0} {sa2 : A.Hom b1 d1}
    {sbm1 : A.Hom a0 c0} {sbm2 : A.Hom a1 c1}
    {fn1_1 : A.Hom a0 b0} {fn1_2 : A.Hom a1 b1}
    {fn2_1 : A.Hom c0 d0} {fn2_2 : A.Hom c1 d1}
    {t1b : A.Hom a0 a1} {t1z' : A.Hom b0 b1}
    {t2b : A.Hom c0 c1} {t2z' : A.Hom d0 d1}
    (φF1 : A.Hom2 (A.comp₁ fn2_1 sbm1) (A.comp₁ sa1 fn1_1))
    (φF2 : A.Hom2 (A.comp₁ fn2_2 sbm2) (A.comp₁ sa2 fn1_2))
    (m1F : A.Hom2 (A.comp₁ fn1_2 t1b) (A.comp₁ t1z' fn1_1))
    (m2F : A.Hom2 (A.comp₁ fn2_2 t2b) (A.comp₁ t2z' fn2_1))
    (iA : A.Hom2 (A.comp₁ t2z' sa1) (A.comp₁ sa2 t1z'))
    (iBm : A.Hom2 (A.comp₁ sbm2 t1b) (A.comp₁ t2b sbm1))
    {p1 p2 p3 p4 p5 p6 : _}
    (h : A.vcomp (A.hcomp (A.id₂ sa2) m1F)
          (A.vcomp (A.eqToHom₂ p1) (A.vcomp (A.hcomp φF2 (A.id₂ t1b)) (A.eqToHom₂ p2))) =
        A.vcomp (A.eqToHom₂ p3)
          (A.vcomp (A.hcomp iA (A.id₂ fn1_1))
            (A.vcomp (A.eqToHom₂ p4)
              (A.vcomp (A.hcomp (A.id₂ t2z') φF1)
                (A.vcomp (A.eqToHom₂ p5)
                  (A.vcomp (A.hcomp m2F (A.id₂ sbm1))
                    (A.vcomp (A.eqToHom₂ p6) (A.hcomp (A.id₂ fn2_2) iBm)))))))) :
    let φF1' : B.Hom2 (B.comp₁ (G.mapHom fn2_1) (G.mapHom sbm1)) (B.comp₁ (G.mapHom sa1) (G.mapHom fn1_1)) :=
      B.vcomp (B.eqToHom₂ (G.map_comp₁ _ _)) (B.vcomp (G.mapHom2 φF1) (B.eqToHom₂ (G.map_comp₁ _ _).symm))
    let φF2' : B.Hom2 (B.comp₁ (G.mapHom fn2_2) (G.mapHom sbm2)) (B.comp₁ (G.mapHom sa2) (G.mapHom fn1_2)) :=
      B.vcomp (B.eqToHom₂ (G.map_comp₁ _ _)) (B.vcomp (G.mapHom2 φF2) (B.eqToHom₂ (G.map_comp₁ _ _).symm))
    let m1F' : B.Hom2 (B.comp₁ (G.mapHom fn1_2) (G.mapHom t1b)) (B.comp₁ (G.mapHom t1z') (G.mapHom fn1_1)) :=
      B.vcomp (B.eqToHom₂ (G.map_comp₁ _ _)) (B.vcomp (G.mapHom2 m1F) (B.eqToHom₂ (G.map_comp₁ _ _).symm))
    let m2F' : B.Hom2 (B.comp₁ (G.mapHom fn2_2) (G.mapHom t2b)) (B.comp₁ (G.mapHom t2z') (G.mapHom fn2_1)) :=
      B.vcomp (B.eqToHom₂ (G.map_comp₁ _ _)) (B.vcomp (G.mapHom2 m2F) (B.eqToHom₂ (G.map_comp₁ _ _).symm))
    let iA' : B.Hom2 (B.comp₁ (G.mapHom t2z') (G.mapHom sa1)) (B.comp₁ (G.mapHom sa2) (G.mapHom t1z')) :=
      B.vcomp (B.eqToHom₂ (G.map_comp₁ _ _)) (B.vcomp (G.mapHom2 iA) (B.eqToHom₂ (G.map_comp₁ _ _).symm))
    let iBm' : B.Hom2 (B.comp₁ (G.mapHom sbm2) (G.mapHom t1b)) (B.comp₁ (G.mapHom t2b) (G.mapHom sbm1)) :=
      B.vcomp (B.eqToHom₂ (G.map_comp₁ _ _)) (B.vcomp (G.mapHom2 iBm) (B.eqToHom₂ (G.map_comp₁ _ _).symm))
    B.vcomp (B.hcomp (B.id₂ (G.mapHom sa2)) m1F')
      (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
        (B.vcomp (B.hcomp φF2' (B.id₂ (G.mapHom t1b))) (B.eqToHom₂ (B.assoc₁ _ _ _).symm))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
      (B.vcomp (B.hcomp iA' (B.id₂ (G.mapHom fn1_1)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom t2z')) φF1')
            (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
              (B.vcomp (B.hcomp m2F' (B.id₂ (G.mapHom sbm1)))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
                  (B.hcomp (B.id₂ (G.mapHom fn2_2)) iBm'))))))) := by
  intro φF1' φF2' m1F' m2F' iA' iBm'
  let pTop : G.mapHom (A.comp₁ sa2 (A.comp₁ t1z' fn1_1)) =
      B.comp₁ (G.mapHom sa2) (B.comp₁ (G.mapHom t1z') (G.mapHom fn1_1)) :=
    (G.map_comp₁ _ _).trans (congrArg (B.comp₁ _) (G.map_comp₁ _ _))
  let pBot : B.comp₁ (G.mapHom fn2_2) (B.comp₁ (G.mapHom sbm2) (G.mapHom t1b)) =
      G.mapHom (A.comp₁ fn2_2 (A.comp₁ sbm2 t1b)) :=
    ((G.map_comp₁ _ _).trans (congrArg (B.comp₁ _) (G.map_comp₁ _ _))).symm
  have hg := congrArg (fun t => B.vcomp (B.eqToHom₂ pTop)
    (B.vcomp (G.mapHom2 t) (B.eqToHom₂ pBot))) h
  simp only [G.map_vcomp, G.map_hcomp, G.map_id₂, G.map_eqToHom₂] at hg
  dsimp only [φF1', φF2', m1F', m2F', iA', iBm']
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B] at hg ⊢
  exact hg

private theorem s2_strip_interG_core (B : Strict2Cat)
    {a0 a1 b0 b1 c0 c1 d0 d1 : B.Obj}
    {sbm1 : B.Hom b0 d0} {sbm2 : B.Hom b1 d1}
    {sb1 : B.Hom a0 c0} {sb2 : B.Hom a1 c1}
    {gn1_1 : B.Hom a0 b0} {gn1_2 : B.Hom a1 b1}
    {gn2_1 : B.Hom c0 d0} {gn2_2 : B.Hom c1 d1}
    {t1z : B.Hom a0 a1} {t1b : B.Hom b0 b1}
    {t2z : B.Hom c0 c1} {t2b : B.Hom d0 d1}
    (φG1 : B.Hom2 (B.comp₁ gn2_1 sb1) (B.comp₁ sbm1 gn1_1))
    (φG2 : B.Hom2 (B.comp₁ gn2_2 sb2) (B.comp₁ sbm2 gn1_2))
    (iG1 : B.Hom2 (B.comp₁ gn1_2 t1z) (B.comp₁ t1b gn1_1))
    (iG2 : B.Hom2 (B.comp₁ gn2_2 t2z) (B.comp₁ t2b gn2_1))
    (iB : B.Hom2 (B.comp₁ sb2 t1z) (B.comp₁ t2z sb1))
    {u1 u2 : B.Hom b0 d1} (iBm_raw : B.Hom2 u1 u2)
    (hu1 : B.comp₁ sbm2 t1b = u1) (hu2 : u2 = B.comp₁ t2b sbm1)
    {p1 p2 p3 p4 p5 p6 : _}
    (h : B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ hu2) (B.vcomp iBm_raw (B.eqToHom₂ hu1))) (B.id₂ gn1_1))
          (B.vcomp (B.eqToHom₂ p1)
            (B.vcomp (B.hcomp (B.id₂ sbm2) iG1)
              (B.vcomp (B.eqToHom₂ p2) (B.vcomp (B.hcomp φG2 (B.id₂ t1z)) (B.eqToHom₂ p3))))) =
        B.vcomp (B.eqToHom₂ p4)
          (B.vcomp (B.hcomp (B.id₂ t2b) φG1)
            (B.vcomp (B.eqToHom₂ p5)
              (B.vcomp (B.hcomp iG2 (B.id₂ sb1))
                (B.vcomp (B.eqToHom₂ p6) (B.hcomp (B.id₂ gn2_2) iB)))))) :
    B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ hu2) (B.vcomp iBm_raw (B.eqToHom₂ hu1))) (B.id₂ gn1_1))
      (B.vcomp (B.eqToHom₂ (B.assoc₁ sbm2 t1b gn1_1).symm)
        (B.vcomp (B.hcomp (B.id₂ sbm2) iG1)
          (B.vcomp (B.eqToHom₂ (B.assoc₁ sbm2 gn1_2 t1z))
            (B.vcomp (B.hcomp φG2 (B.id₂ t1z)) (B.eqToHom₂ (B.assoc₁ gn2_2 sb2 t1z).symm))))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ t2b sbm1 gn1_1).symm)
      (B.vcomp (B.hcomp (B.id₂ t2b) φG1)
        (B.vcomp (B.eqToHom₂ (B.assoc₁ t2b gn2_1 sb1))
          (B.vcomp (B.hcomp iG2 (B.id₂ sb1))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ gn2_2 t2z sb1).symm)
              (B.hcomp (B.id₂ gn2_2) iB))))) := h

private theorem s2_strip_interF_core (B : Strict2Cat)
    {a0 a1 b0 b1 c0 c1 d0 d1 : B.Obj}
    {sa1 : B.Hom b0 d0} {sa2 : B.Hom b1 d1}
    {sbm1 : B.Hom a0 c0} {sbm2 : B.Hom a1 c1}
    {fn1_1 : B.Hom a0 b0} {fn1_2 : B.Hom a1 b1}
    {fn2_1 : B.Hom c0 d0} {fn2_2 : B.Hom c1 d1}
    {t1b : B.Hom a0 a1} {t1z' : B.Hom b0 b1}
    {t2b : B.Hom c0 c1} {t2z' : B.Hom d0 d1}
    (φF1 : B.Hom2 (B.comp₁ fn2_1 sbm1) (B.comp₁ sa1 fn1_1))
    (φF2 : B.Hom2 (B.comp₁ fn2_2 sbm2) (B.comp₁ sa2 fn1_2))
    (iF1 : B.Hom2 (B.comp₁ fn1_2 t1b) (B.comp₁ t1z' fn1_1))
    (iF2 : B.Hom2 (B.comp₁ fn2_2 t2b) (B.comp₁ t2z' fn2_1))
    (iA : B.Hom2 (B.comp₁ t2z' sa1) (B.comp₁ sa2 t1z'))
    (iAm : B.Hom2 (B.comp₁ t2b sbm1) (B.comp₁ sbm2 t1b))
    {p1 p2 p3 p4 p5 p6 : _}
    (h : B.vcomp (B.hcomp (B.id₂ sa2) iF1)
          (B.vcomp (B.eqToHom₂ p1)
            (B.vcomp (B.hcomp φF2 (B.id₂ t1b))
              (B.vcomp (B.eqToHom₂ p2) (B.hcomp (B.id₂ fn2_2) iAm)))) =
        B.vcomp (B.eqToHom₂ p3)
          (B.vcomp (B.hcomp iA (B.id₂ fn1_1))
            (B.vcomp (B.eqToHom₂ p4)
              (B.vcomp (B.hcomp (B.id₂ t2z') φF1)
                (B.vcomp (B.eqToHom₂ p5)
                  (B.vcomp (B.hcomp iF2 (B.id₂ sbm1)) (B.eqToHom₂ p6))))))) :
    B.vcomp (B.hcomp (B.id₂ sa2) iF1)
      (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 fn1_2 t1b))
        (B.vcomp (B.hcomp φF2 (B.id₂ t1b))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_2 sbm2 t1b).symm)
            (B.hcomp (B.id₂ fn2_2) iAm)))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 t1z' fn1_1))
      (B.vcomp (B.hcomp iA (B.id₂ fn1_1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' sa1 fn1_1).symm)
          (B.vcomp (B.hcomp (B.id₂ t2z') φF1)
            (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' fn2_1 sbm1))
              (B.vcomp (B.hcomp iF2 (B.id₂ sbm1))
                (B.eqToHom₂ (B.assoc₁ fn2_2 t2b sbm1).symm)))))) := h

private theorem s2_wrap_whisker_core (B : Strict2Cat)
    {a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 : B.Obj}
    {sa1 : B.Hom e0 f0} {sa2 : B.Hom e1 f1}
    {sbm1 : B.Hom c0 d0} {sbm2 : B.Hom c1 d1}
    {sb1 : B.Hom a0 b0} {sb2 : B.Hom a1 b1}
    {fn1_1 : B.Hom c0 e0} {fn1_2 : B.Hom c1 e1}
    {fn2_1 : B.Hom d0 f0} {fn2_2 : B.Hom d1 f1}
    {gn1_1 : B.Hom a0 c0} {gn1_2 : B.Hom a1 c1}
    {gn2_1 : B.Hom b0 d0} {gn2_2 : B.Hom b1 d1}
    {t1z : B.Hom a0 a1} {t1b : B.Hom c0 c1} {t1z' : B.Hom e0 e1}
    {t2z : B.Hom b0 b1} {t2b : B.Hom d0 d1} {t2z' : B.Hom f0 f1}
    (φF1 : B.Hom2 (B.comp₁ fn2_1 sbm1) (B.comp₁ sa1 fn1_1))
    (φF2 : B.Hom2 (B.comp₁ fn2_2 sbm2) (B.comp₁ sa2 fn1_2))
    (φG1 : B.Hom2 (B.comp₁ gn2_1 sb1) (B.comp₁ sbm1 gn1_1))
    (φG2 : B.Hom2 (B.comp₁ gn2_2 sb2) (B.comp₁ sbm2 gn1_2))
    (m1F : B.Hom2 (B.comp₁ fn1_2 t1b) (B.comp₁ t1z' fn1_1))
    (m2F : B.Hom2 (B.comp₁ fn2_2 t2b) (B.comp₁ t2z' fn2_1))
    (iG1 : B.Hom2 (B.comp₁ gn1_2 t1z) (B.comp₁ t1b gn1_1))
    (iG2 : B.Hom2 (B.comp₁ gn2_2 t2z) (B.comp₁ t2b gn2_1))
    (iA : B.Hom2 (B.comp₁ t2z' sa1) (B.comp₁ sa2 t1z'))
    (iB : B.Hom2 (B.comp₁ sb2 t1z) (B.comp₁ t2z sb1))
    -- Core equation from cube_whiskerL_core / cube_whiskerR_core
    (hcore :
      B.vcomp (B.hcomp (B.id₂ sa2)
        (B.vcomp (B.eqToHom₂ (B.assoc₁ t1z' fn1_1 gn1_1))
          (B.vcomp (B.hcomp m1F (B.id₂ gn1_1))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ fn1_2 t1b gn1_1).symm)
              (B.vcomp (B.hcomp (B.id₂ fn1_2) iG1)
                (B.eqToHom₂ (B.assoc₁ fn1_2 gn1_2 t1z)))))))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 (B.comp₁ fn1_2 gn1_2) t1z))
          (B.vcomp (B.hcomp
            (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 fn1_2 gn1_2))
              (B.vcomp (B.hcomp φF2 (B.id₂ gn1_2))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_2 sbm2 gn1_2).symm)
                  (B.vcomp (B.hcomp (B.id₂ fn2_2) φG2)
                    (B.eqToHom₂ (B.assoc₁ fn2_2 gn2_2 sb2))))))
            (B.id₂ t1z))
            (B.eqToHom₂ (B.assoc₁ (B.comp₁ fn2_2 gn2_2) sb2 t1z).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 t1z' (B.comp₁ fn1_1 gn1_1)))
        (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ fn1_1 gn1_1)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' sa1 (B.comp₁ fn1_1 gn1_1)).symm)
            (B.vcomp (B.hcomp (B.id₂ t2z')
              (B.vcomp (B.eqToHom₂ (B.assoc₁ sa1 fn1_1 gn1_1))
                (B.vcomp (B.hcomp φF1 (B.id₂ gn1_1))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_1 sbm1 gn1_1).symm)
                    (B.vcomp (B.hcomp (B.id₂ fn2_1) φG1)
                      (B.eqToHom₂ (B.assoc₁ fn2_1 gn2_1 sb1)))))))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' (B.comp₁ fn2_1 gn2_1) sb1))
                (B.vcomp (B.hcomp
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' fn2_1 gn2_1))
                    (B.vcomp (B.hcomp m2F (B.id₂ gn2_1))
                      (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_2 t2b gn2_1).symm)
                        (B.vcomp (B.hcomp (B.id₂ fn2_2) iG2)
                          (B.eqToHom₂ (B.assoc₁ fn2_2 gn2_2 t2z))))))
                  (B.id₂ sb1))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ fn2_2 gn2_2) t2z sb1).symm)
                    (B.hcomp (B.id₂ (B.comp₁ fn2_2 gn2_2)) iB))))))))
    -- Arbitrary eqToHom₂ wrappers around the 2-cells in the goal
    {w1 w2 : B.Hom c0 f0} {w3 w4 : B.Hom c1 f1}
    {v1 v2 : B.Hom a0 d0} {v3 v4 : B.Hom a1 d1}
    {x1 x2 : B.Hom c0 e1} {x3 x4 : B.Hom d0 f1}
    {y1 y2 : B.Hom e0 f1}
    {pF1a : B.comp₁ sa1 fn1_1 = w2} {pF1b : w1 = B.comp₁ fn2_1 sbm1}
    {pF2a : B.comp₁ sa2 fn1_2 = w4} {pF2b : w3 = B.comp₁ fn2_2 sbm2}
    {pG1a : B.comp₁ sbm1 gn1_1 = v2} {pG1b : v1 = B.comp₁ gn2_1 sb1}
    {pG2a : B.comp₁ sbm2 gn1_2 = v4} {pG2b : v3 = B.comp₁ gn2_2 sb2}
    {pm1a : B.comp₁ t1z' fn1_1 = x2} {pm1b : x1 = B.comp₁ fn1_2 t1b}
    {pm2a : B.comp₁ t2z' fn2_1 = x4} {pm2b : x3 = B.comp₁ fn2_2 t2b}
    {piAa : B.comp₁ sa2 t1z' = y2} {piAb : y1 = B.comp₁ t2z' sa1}
    {m1 m2 : B.Hom a0 e1} {m3 m4 : B.Hom a1 f1}
    {m5 m6 : B.Hom a0 f0} {m7 m8 : B.Hom b0 f1}
    {e1 : B.comp₁ x2 gn1_1 = m1} {e2 : B.comp₁ fn1_2 (B.comp₁ t1b gn1_1) = B.comp₁ x1 gn1_1}
    {e3 : m2 = B.comp₁ fn1_2 (B.comp₁ gn1_2 t1z)}
    {e4 : B.comp₁ m3 t1z = B.comp₁ sa2 m2}
    {e5 : B.comp₁ w4 gn1_2 = m3} {e6 : B.comp₁ fn2_2 v4 = B.comp₁ w3 gn1_2}
    {e7 : m4 = B.comp₁ fn2_2 v3}
    {e8 : B.comp₁ (B.comp₁ fn2_2 gn2_2) (B.comp₁ sb2 t1z) = B.comp₁ m4 t1z}
    {e9 : B.comp₁ y2 (B.comp₁ fn1_1 gn1_1) = B.comp₁ sa2 m1}
    {e10 : B.comp₁ t2z' m5 = B.comp₁ y1 (B.comp₁ fn1_1 gn1_1)}
    {e11 : B.comp₁ w2 gn1_1 = m5} {e12 : B.comp₁ fn2_1 v2 = B.comp₁ w1 gn1_1}
    {e13 : m6 = B.comp₁ fn2_1 v1}
    {e14 : B.comp₁ m7 sb1 = B.comp₁ t2z' m6}
    {e15 : B.comp₁ x4 gn2_1 = m7} {e16 : B.comp₁ fn2_2 (B.comp₁ t2b gn2_1) = B.comp₁ x3 gn2_1}
    {e17 : m8 = B.comp₁ fn2_2 (B.comp₁ gn2_2 t2z)}
    {e18 : B.comp₁ (B.comp₁ fn2_2 gn2_2) (B.comp₁ t2z sb1) = B.comp₁ m8 sb1}
    (hm1 : m1 = B.comp₁ t1z' (B.comp₁ fn1_1 gn1_1))
    (hm2 : m2 = B.comp₁ (B.comp₁ fn1_2 gn1_2) t1z)
    (hm3 : m3 = B.comp₁ sa2 (B.comp₁ fn1_2 gn1_2))
    (hm4 : m4 = B.comp₁ (B.comp₁ fn2_2 gn2_2) sb2)
    (hm5 : m5 = B.comp₁ sa1 (B.comp₁ fn1_1 gn1_1))
    (hm6 : m6 = B.comp₁ (B.comp₁ fn2_1 gn2_1) sb1)
    (hm7 : m7 = B.comp₁ t2z' (B.comp₁ fn2_1 gn2_1))
    (hm8 : m8 = B.comp₁ (B.comp₁ fn2_2 gn2_2) t2z) :
    B.vcomp (B.hcomp (B.id₂ sa2)
      (B.vcomp (B.eqToHom₂ e1)
        (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pm1a) (B.vcomp m1F (B.eqToHom₂ pm1b))) (B.id₂ gn1_1))
          (B.vcomp (B.eqToHom₂ e2)
            (B.vcomp (B.hcomp (B.id₂ fn1_2) iG1)
              (B.eqToHom₂ e3))))))
      (B.vcomp (B.eqToHom₂ e4)
        (B.vcomp (B.hcomp
          (B.vcomp (B.eqToHom₂ e5)
            (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pF2a) (B.vcomp φF2 (B.eqToHom₂ pF2b))) (B.id₂ gn1_2))
              (B.vcomp (B.eqToHom₂ e6)
                (B.vcomp (B.hcomp (B.id₂ fn2_2) (B.vcomp (B.eqToHom₂ pG2a) (B.vcomp φG2 (B.eqToHom₂ pG2b))))
                  (B.eqToHom₂ e7)))))
          (B.id₂ t1z))
          (B.eqToHom₂ e8))) =
    B.vcomp (B.eqToHom₂ e9)
      (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ piAa) (B.vcomp iA (B.eqToHom₂ piAb))) (B.id₂ (B.comp₁ fn1_1 gn1_1)))
        (B.vcomp (B.eqToHom₂ e10)
          (B.vcomp (B.hcomp (B.id₂ t2z')
            (B.vcomp (B.eqToHom₂ e11)
              (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pF1a) (B.vcomp φF1 (B.eqToHom₂ pF1b))) (B.id₂ gn1_1))
                (B.vcomp (B.eqToHom₂ e12)
                  (B.vcomp (B.hcomp (B.id₂ fn2_1) (B.vcomp (B.eqToHom₂ pG1a) (B.vcomp φG1 (B.eqToHom₂ pG1b))))
                    (B.eqToHom₂ e13))))))
            (B.vcomp (B.eqToHom₂ e14)
              (B.vcomp (B.hcomp
                (B.vcomp (B.eqToHom₂ e15)
                  (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pm2a) (B.vcomp m2F (B.eqToHom₂ pm2b))) (B.id₂ gn2_1))
                    (B.vcomp (B.eqToHom₂ e16)
                      (B.vcomp (B.hcomp (B.id₂ fn2_2) iG2)
                        (B.eqToHom₂ e17)))))
                (B.id₂ sb1))
                (B.vcomp (B.eqToHom₂ e18)
                  (B.hcomp (B.id₂ (B.comp₁ fn2_2 gn2_2)) iB))))))) := by
  cases pF1a; cases pF1b; cases pF2a; cases pF2b
  cases pG1a; cases pG1b; cases pG2a; cases pG2b
  cases pm1a; cases pm1b; cases pm2a; cases pm2b
  cases piAa; cases piAb
  cases hm1; cases hm2; cases hm3; cases hm4
  cases hm5; cases hm6; cases hm7; cases hm8
  simp only [s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id]
  exact hcore

/-- Variant of `s2_wrap_whisker_core` for `whiskerL` where `hcore` uses `G.map_comp₁`-wrapped
cells while the goal has bare `G.mapHom2` cells for `m1F, m2F, iA` and single-wrapped `φF1, φF2`. -/
private theorem s2_wrap_whiskerL_core (B : Strict2Cat)
    {a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 : B.Obj}
    {sa1 : B.Hom e0 f0} {sa2 : B.Hom e1 f1}
    {sb1 : B.Hom a0 b0} {sb2 : B.Hom a1 b1}
    {sbm1 : B.Hom c0 d0} {sbm2 : B.Hom c1 d1}
    {fn1_1 : B.Hom c0 e0} {fn1_2 : B.Hom c1 e1}
    {fn2_1 : B.Hom d0 f0} {fn2_2 : B.Hom d1 f1}
    {gn1_1 : B.Hom a0 c0} {gn1_2 : B.Hom a1 c1}
    {gn2_1 : B.Hom b0 d0} {gn2_2 : B.Hom b1 d1}
    {t1z : B.Hom a0 a1} {t1b : B.Hom c0 c1} {t1z' : B.Hom e0 e1}
    {t2z : B.Hom b0 b1} {t2b : B.Hom d0 d1} {t2z' : B.Hom f0 f1}
    {uF1a uF1b : B.Hom c0 f0} {uF2a uF2b : B.Hom c1 f1}
    {um1a um1b : B.Hom c0 e1} {um2a um2b : B.Hom d0 f1}
    (φF1 : B.Hom2 uF1a uF1b) (φF2 : B.Hom2 uF2a uF2b)
    (φG1 : B.Hom2 (B.comp₁ gn2_1 sb1) (B.comp₁ sbm1 gn1_1))
    (φG2 : B.Hom2 (B.comp₁ gn2_2 sb2) (B.comp₁ sbm2 gn1_2))
    (m1F : B.Hom2 um1a um1b) (m2F : B.Hom2 um2a um2b)
    (iG1 : B.Hom2 (B.comp₁ gn1_2 t1z) (B.comp₁ t1b gn1_1))
    (iG2 : B.Hom2 (B.comp₁ gn2_2 t2z) (B.comp₁ t2b gn2_1))
    (iA : B.Hom2 (B.comp₁ t2z' sa1) (B.comp₁ sa2 t1z'))
    (iB : B.Hom2 (B.comp₁ sb2 t1z) (B.comp₁ t2z sb1))
    {qF1a : uF1b = B.comp₁ sa1 fn1_1} {qF1b : B.comp₁ fn2_1 sbm1 = uF1a}
    {qF2a : uF2b = B.comp₁ sa2 fn1_2} {qF2b : B.comp₁ fn2_2 sbm2 = uF2a}
    {qm1a : um1b = B.comp₁ t1z' fn1_1} {qm1b : B.comp₁ fn1_2 t1b = um1a}
    {qm2a : um2b = B.comp₁ t2z' fn2_1} {qm2b : B.comp₁ fn2_2 t2b = um2a}
    (hcore :
      let φF1' := B.vcomp (B.eqToHom₂ qF1a) (B.vcomp φF1 (B.eqToHom₂ qF1b))
      let φF2' := B.vcomp (B.eqToHom₂ qF2a) (B.vcomp φF2 (B.eqToHom₂ qF2b))
      let m1F' := B.vcomp (B.eqToHom₂ qm1a) (B.vcomp m1F (B.eqToHom₂ qm1b))
      let m2F' := B.vcomp (B.eqToHom₂ qm2a) (B.vcomp m2F (B.eqToHom₂ qm2b))
      B.vcomp (B.hcomp (B.id₂ sa2)
        (B.vcomp (B.eqToHom₂ (B.assoc₁ t1z' fn1_1 gn1_1))
          (B.vcomp (B.hcomp m1F' (B.id₂ gn1_1))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ fn1_2 t1b gn1_1).symm)
              (B.vcomp (B.hcomp (B.id₂ fn1_2) iG1)
                (B.eqToHom₂ (B.assoc₁ fn1_2 gn1_2 t1z)))))))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 (B.comp₁ fn1_2 gn1_2) t1z))
          (B.vcomp (B.hcomp
            (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 fn1_2 gn1_2))
              (B.vcomp (B.hcomp φF2' (B.id₂ gn1_2))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_2 sbm2 gn1_2).symm)
                  (B.vcomp (B.hcomp (B.id₂ fn2_2) φG2)
                    (B.eqToHom₂ (B.assoc₁ fn2_2 gn2_2 sb2))))))
            (B.id₂ t1z))
            (B.eqToHom₂ (B.assoc₁ (B.comp₁ fn2_2 gn2_2) sb2 t1z).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 t1z' (B.comp₁ fn1_1 gn1_1)))
        (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ fn1_1 gn1_1)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' sa1 (B.comp₁ fn1_1 gn1_1)).symm)
            (B.vcomp (B.hcomp (B.id₂ t2z')
              (B.vcomp (B.eqToHom₂ (B.assoc₁ sa1 fn1_1 gn1_1))
                (B.vcomp (B.hcomp φF1' (B.id₂ gn1_1))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_1 sbm1 gn1_1).symm)
                    (B.vcomp (B.hcomp (B.id₂ fn2_1) φG1)
                      (B.eqToHom₂ (B.assoc₁ fn2_1 gn2_1 sb1)))))))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' (B.comp₁ fn2_1 gn2_1) sb1))
                (B.vcomp (B.hcomp
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' fn2_1 gn2_1))
                    (B.vcomp (B.hcomp m2F' (B.id₂ gn2_1))
                      (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_2 t2b gn2_1).symm)
                        (B.vcomp (B.hcomp (B.id₂ fn2_2) iG2)
                          (B.eqToHom₂ (B.assoc₁ fn2_2 gn2_2 t2z))))))
                  (B.id₂ sb1))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ fn2_2 gn2_2) t2z sb1).symm)
                    (B.hcomp (B.id₂ (B.comp₁ fn2_2 gn2_2)) iB))))))))
    {w1 w2 : B.Hom c0 f0} {w3 w4 : B.Hom c1 f1}
    {v1 v2 : B.Hom a0 d0} {v3 v4 : B.Hom a1 d1}
    {m1 m2 : B.Hom a0 e1} {m3 m4 : B.Hom a1 f1}
    {m5 m6 : B.Hom a0 f0} {m7 m8 : B.Hom b0 f1}
    {pF1a : uF1b = w2} {pF1b : w1 = uF1a}
    {pF2a : uF2b = w4} {pF2b : w3 = uF2a}
    {pG1a : B.comp₁ sbm1 gn1_1 = v2} {pG1b : v1 = B.comp₁ gn2_1 sb1}
    {pG2a : B.comp₁ sbm2 gn1_2 = v4} {pG2b : v3 = B.comp₁ gn2_2 sb2}
    {e1 : B.comp₁ um1b gn1_1 = m1} {e2 : B.comp₁ fn1_2 (B.comp₁ t1b gn1_1) = B.comp₁ um1a gn1_1}
    {e3 : m2 = B.comp₁ fn1_2 (B.comp₁ gn1_2 t1z)}
    {e4 : B.comp₁ m3 t1z = B.comp₁ sa2 m2}
    {e5 : B.comp₁ w4 gn1_2 = m3} {e6 : B.comp₁ fn2_2 v4 = B.comp₁ w3 gn1_2}
    {e7 : m4 = B.comp₁ fn2_2 v3}
    {e8 : B.comp₁ (B.comp₁ fn2_2 gn2_2) (B.comp₁ sb2 t1z) = B.comp₁ m4 t1z}
    {e9 : B.comp₁ (B.comp₁ sa2 t1z') (B.comp₁ fn1_1 gn1_1) = B.comp₁ sa2 m1}
    {e10 : B.comp₁ t2z' m5 = B.comp₁ (B.comp₁ t2z' sa1) (B.comp₁ fn1_1 gn1_1)}
    {e11 : B.comp₁ w2 gn1_1 = m5} {e12 : B.comp₁ fn2_1 v2 = B.comp₁ w1 gn1_1}
    {e13 : m6 = B.comp₁ fn2_1 v1}
    {e14 : B.comp₁ m7 sb1 = B.comp₁ t2z' m6}
    {e15 : B.comp₁ um2b gn2_1 = m7} {e16 : B.comp₁ fn2_2 (B.comp₁ t2b gn2_1) = B.comp₁ um2a gn2_1}
    {e17 : m8 = B.comp₁ fn2_2 (B.comp₁ gn2_2 t2z)}
    {e18 : B.comp₁ (B.comp₁ fn2_2 gn2_2) (B.comp₁ t2z sb1) = B.comp₁ m8 sb1}
    (hm1 : m1 = B.comp₁ t1z' (B.comp₁ fn1_1 gn1_1))
    (hm2 : m2 = B.comp₁ (B.comp₁ fn1_2 gn1_2) t1z)
    (hm3 : m3 = B.comp₁ sa2 (B.comp₁ fn1_2 gn1_2))
    (hm4 : m4 = B.comp₁ (B.comp₁ fn2_2 gn2_2) sb2)
    (hm5 : m5 = B.comp₁ sa1 (B.comp₁ fn1_1 gn1_1))
    (hm6 : m6 = B.comp₁ (B.comp₁ fn2_1 gn2_1) sb1)
    (hm7 : m7 = B.comp₁ t2z' (B.comp₁ fn2_1 gn2_1))
    (hm8 : m8 = B.comp₁ (B.comp₁ fn2_2 gn2_2) t2z) :
    B.vcomp (B.hcomp (B.id₂ sa2)
      (B.vcomp (B.eqToHom₂ e1)
        (B.vcomp (B.hcomp m1F (B.id₂ gn1_1))
          (B.vcomp (B.eqToHom₂ e2)
            (B.vcomp (B.hcomp (B.id₂ fn1_2) iG1)
              (B.eqToHom₂ e3))))))
      (B.vcomp (B.eqToHom₂ e4)
        (B.vcomp (B.hcomp
          (B.vcomp (B.eqToHom₂ e5)
            (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pF2a) (B.vcomp φF2 (B.eqToHom₂ pF2b))) (B.id₂ gn1_2))
              (B.vcomp (B.eqToHom₂ e6)
                (B.vcomp (B.hcomp (B.id₂ fn2_2) (B.vcomp (B.eqToHom₂ pG2a) (B.vcomp φG2 (B.eqToHom₂ pG2b))))
                  (B.eqToHom₂ e7)))))
          (B.id₂ t1z))
          (B.eqToHom₂ e8))) =
    B.vcomp (B.eqToHom₂ e9)
      (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ fn1_1 gn1_1)))
        (B.vcomp (B.eqToHom₂ e10)
          (B.vcomp (B.hcomp (B.id₂ t2z')
            (B.vcomp (B.eqToHom₂ e11)
              (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pF1a) (B.vcomp φF1 (B.eqToHom₂ pF1b))) (B.id₂ gn1_1))
                (B.vcomp (B.eqToHom₂ e12)
                  (B.vcomp (B.hcomp (B.id₂ fn2_1) (B.vcomp (B.eqToHom₂ pG1a) (B.vcomp φG1 (B.eqToHom₂ pG1b))))
                    (B.eqToHom₂ e13))))))
            (B.vcomp (B.eqToHom₂ e14)
              (B.vcomp (B.hcomp
                (B.vcomp (B.eqToHom₂ e15)
                  (B.vcomp (B.hcomp m2F (B.id₂ gn2_1))
                    (B.vcomp (B.eqToHom₂ e16)
                      (B.vcomp (B.hcomp (B.id₂ fn2_2) iG2)
                        (B.eqToHom₂ e17)))))
                (B.id₂ sb1))
                (B.vcomp (B.eqToHom₂ e18)
                  (B.hcomp (B.id₂ (B.comp₁ fn2_2 gn2_2)) iB))))))) := by
  cases qF1a; cases qF1b; cases qF2a; cases qF2b
  cases qm1a; cases qm1b; cases qm2a; cases qm2b
  cases pF1a; cases pF1b; cases pF2a; cases pF2b
  cases pG1a; cases pG1b; cases pG2a; cases pG2b
  cases hm1; cases hm2; cases hm3; cases hm4
  cases hm5; cases hm6; cases hm7; cases hm8
  simp only [s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id] at hcore ⊢
  exact hcore

/-- Variant of `s2_wrap_whiskerL_core` for `whiskerR` where only `φF1, φF2` are `map_comp₁`-wrapped in `hcore`. -/
private theorem s2_wrap_whiskerR_core (B : Strict2Cat)
    {a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 : B.Obj}
    {sa1 : B.Hom e0 f0} {sa2 : B.Hom e1 f1}
    {sb1 : B.Hom a0 b0} {sb2 : B.Hom a1 b1}
    {sbm1 : B.Hom c0 d0} {sbm2 : B.Hom c1 d1}
    {fn1_1 : B.Hom c0 e0} {fn1_2 : B.Hom c1 e1}
    {fn2_1 : B.Hom d0 f0} {fn2_2 : B.Hom d1 f1}
    {gn1_1 : B.Hom a0 c0} {gn1_2 : B.Hom a1 c1}
    {gn2_1 : B.Hom b0 d0} {gn2_2 : B.Hom b1 d1}
    {t1z : B.Hom a0 a1} {t1b : B.Hom c0 c1} {t1z' : B.Hom e0 e1}
    {t2z : B.Hom b0 b1} {t2b : B.Hom d0 d1} {t2z' : B.Hom f0 f1}
    {uF1a uF1b : B.Hom c0 f0} {uF2a uF2b : B.Hom c1 f1}
    (φF1 : B.Hom2 uF1a uF1b) (φF2 : B.Hom2 uF2a uF2b)
    (φG1 : B.Hom2 (B.comp₁ gn2_1 sb1) (B.comp₁ sbm1 gn1_1))
    (φG2 : B.Hom2 (B.comp₁ gn2_2 sb2) (B.comp₁ sbm2 gn1_2))
    (m1F : B.Hom2 (B.comp₁ fn1_2 t1b) (B.comp₁ t1z' fn1_1))
    (m2F : B.Hom2 (B.comp₁ fn2_2 t2b) (B.comp₁ t2z' fn2_1))
    (iG1 : B.Hom2 (B.comp₁ gn1_2 t1z) (B.comp₁ t1b gn1_1))
    (iG2 : B.Hom2 (B.comp₁ gn2_2 t2z) (B.comp₁ t2b gn2_1))
    (iA : B.Hom2 (B.comp₁ t2z' sa1) (B.comp₁ sa2 t1z'))
    (iB : B.Hom2 (B.comp₁ sb2 t1z) (B.comp₁ t2z sb1))
    {qF1a : uF1b = B.comp₁ sa1 fn1_1} {qF1b : B.comp₁ fn2_1 sbm1 = uF1a}
    {qF2a : uF2b = B.comp₁ sa2 fn1_2} {qF2b : B.comp₁ fn2_2 sbm2 = uF2a}
    (hcore :
      let φF1' := B.vcomp (B.eqToHom₂ qF1a) (B.vcomp φF1 (B.eqToHom₂ qF1b))
      let φF2' := B.vcomp (B.eqToHom₂ qF2a) (B.vcomp φF2 (B.eqToHom₂ qF2b))
      B.vcomp (B.hcomp (B.id₂ sa2)
        (B.vcomp (B.eqToHom₂ (B.assoc₁ t1z' fn1_1 gn1_1))
          (B.vcomp (B.hcomp m1F (B.id₂ gn1_1))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ fn1_2 t1b gn1_1).symm)
              (B.vcomp (B.hcomp (B.id₂ fn1_2) iG1)
                (B.eqToHom₂ (B.assoc₁ fn1_2 gn1_2 t1z)))))))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 (B.comp₁ fn1_2 gn1_2) t1z))
          (B.vcomp (B.hcomp
            (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 fn1_2 gn1_2))
              (B.vcomp (B.hcomp φF2' (B.id₂ gn1_2))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_2 sbm2 gn1_2).symm)
                  (B.vcomp (B.hcomp (B.id₂ fn2_2) φG2)
                    (B.eqToHom₂ (B.assoc₁ fn2_2 gn2_2 sb2))))))
            (B.id₂ t1z))
            (B.eqToHom₂ (B.assoc₁ (B.comp₁ fn2_2 gn2_2) sb2 t1z).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 t1z' (B.comp₁ fn1_1 gn1_1)))
        (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ fn1_1 gn1_1)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' sa1 (B.comp₁ fn1_1 gn1_1)).symm)
            (B.vcomp (B.hcomp (B.id₂ t2z')
              (B.vcomp (B.eqToHom₂ (B.assoc₁ sa1 fn1_1 gn1_1))
                (B.vcomp (B.hcomp φF1' (B.id₂ gn1_1))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_1 sbm1 gn1_1).symm)
                    (B.vcomp (B.hcomp (B.id₂ fn2_1) φG1)
                      (B.eqToHom₂ (B.assoc₁ fn2_1 gn2_1 sb1)))))))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' (B.comp₁ fn2_1 gn2_1) sb1))
                (B.vcomp (B.hcomp
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z' fn2_1 gn2_1))
                    (B.vcomp (B.hcomp m2F (B.id₂ gn2_1))
                      (B.vcomp (B.eqToHom₂ (B.assoc₁ fn2_2 t2b gn2_1).symm)
                        (B.vcomp (B.hcomp (B.id₂ fn2_2) iG2)
                          (B.eqToHom₂ (B.assoc₁ fn2_2 gn2_2 t2z))))))
                  (B.id₂ sb1))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ (B.comp₁ fn2_2 gn2_2) t2z sb1).symm)
                    (B.hcomp (B.id₂ (B.comp₁ fn2_2 gn2_2)) iB))))))))
    {w1 w2 : B.Hom c0 f0} {w3 w4 : B.Hom c1 f1}
    {v1 v2 : B.Hom a0 d0} {v3 v4 : B.Hom a1 d1}
    {m1 m2 : B.Hom a0 e1} {m3 m4 : B.Hom a1 f1}
    {m5 m6 : B.Hom a0 f0} {m7 m8 : B.Hom b0 f1}
    {pF1a : uF1b = w2} {pF1b : w1 = uF1a}
    {pF2a : uF2b = w4} {pF2b : w3 = uF2a}
    {pG1a : B.comp₁ sbm1 gn1_1 = v2} {pG1b : v1 = B.comp₁ gn2_1 sb1}
    {pG2a : B.comp₁ sbm2 gn1_2 = v4} {pG2b : v3 = B.comp₁ gn2_2 sb2}
    {e1 : B.comp₁ (B.comp₁ t1z' fn1_1) gn1_1 = m1} {e2 : B.comp₁ fn1_2 (B.comp₁ t1b gn1_1) = B.comp₁ (B.comp₁ fn1_2 t1b) gn1_1}
    {e3 : m2 = B.comp₁ fn1_2 (B.comp₁ gn1_2 t1z)}
    {e4 : B.comp₁ m3 t1z = B.comp₁ sa2 m2}
    {e5 : B.comp₁ w4 gn1_2 = m3} {e6 : B.comp₁ fn2_2 v4 = B.comp₁ w3 gn1_2}
    {e7 : m4 = B.comp₁ fn2_2 v3}
    {e8 : B.comp₁ (B.comp₁ fn2_2 gn2_2) (B.comp₁ sb2 t1z) = B.comp₁ m4 t1z}
    {e9 : B.comp₁ (B.comp₁ sa2 t1z') (B.comp₁ fn1_1 gn1_1) = B.comp₁ sa2 m1}
    {e10 : B.comp₁ t2z' m5 = B.comp₁ (B.comp₁ t2z' sa1) (B.comp₁ fn1_1 gn1_1)}
    {e11 : B.comp₁ w2 gn1_1 = m5} {e12 : B.comp₁ fn2_1 v2 = B.comp₁ w1 gn1_1}
    {e13 : m6 = B.comp₁ fn2_1 v1}
    {e14 : B.comp₁ m7 sb1 = B.comp₁ t2z' m6}
    {e15 : B.comp₁ (B.comp₁ t2z' fn2_1) gn2_1 = m7} {e16 : B.comp₁ fn2_2 (B.comp₁ t2b gn2_1) = B.comp₁ (B.comp₁ fn2_2 t2b) gn2_1}
    {e17 : m8 = B.comp₁ fn2_2 (B.comp₁ gn2_2 t2z)}
    {e18 : B.comp₁ (B.comp₁ fn2_2 gn2_2) (B.comp₁ t2z sb1) = B.comp₁ m8 sb1}
    (hm1 : m1 = B.comp₁ t1z' (B.comp₁ fn1_1 gn1_1))
    (hm2 : m2 = B.comp₁ (B.comp₁ fn1_2 gn1_2) t1z)
    (hm3 : m3 = B.comp₁ sa2 (B.comp₁ fn1_2 gn1_2))
    (hm4 : m4 = B.comp₁ (B.comp₁ fn2_2 gn2_2) sb2)
    (hm5 : m5 = B.comp₁ sa1 (B.comp₁ fn1_1 gn1_1))
    (hm6 : m6 = B.comp₁ (B.comp₁ fn2_1 gn2_1) sb1)
    (hm7 : m7 = B.comp₁ t2z' (B.comp₁ fn2_1 gn2_1))
    (hm8 : m8 = B.comp₁ (B.comp₁ fn2_2 gn2_2) t2z) :
    B.vcomp (B.hcomp (B.id₂ sa2)
      (B.vcomp (B.eqToHom₂ e1)
        (B.vcomp (B.hcomp m1F (B.id₂ gn1_1))
          (B.vcomp (B.eqToHom₂ e2)
            (B.vcomp (B.hcomp (B.id₂ fn1_2) iG1)
              (B.eqToHom₂ e3))))))
      (B.vcomp (B.eqToHom₂ e4)
        (B.vcomp (B.hcomp
          (B.vcomp (B.eqToHom₂ e5)
            (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pF2a) (B.vcomp φF2 (B.eqToHom₂ pF2b))) (B.id₂ gn1_2))
              (B.vcomp (B.eqToHom₂ e6)
                (B.vcomp (B.hcomp (B.id₂ fn2_2) (B.vcomp (B.eqToHom₂ pG2a) (B.vcomp φG2 (B.eqToHom₂ pG2b))))
                  (B.eqToHom₂ e7)))))
          (B.id₂ t1z))
          (B.eqToHom₂ e8))) =
    B.vcomp (B.eqToHom₂ e9)
      (B.vcomp (B.hcomp iA (B.id₂ (B.comp₁ fn1_1 gn1_1)))
        (B.vcomp (B.eqToHom₂ e10)
          (B.vcomp (B.hcomp (B.id₂ t2z')
            (B.vcomp (B.eqToHom₂ e11)
              (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pF1a) (B.vcomp φF1 (B.eqToHom₂ pF1b))) (B.id₂ gn1_1))
                (B.vcomp (B.eqToHom₂ e12)
                  (B.vcomp (B.hcomp (B.id₂ fn2_1) (B.vcomp (B.eqToHom₂ pG1a) (B.vcomp φG1 (B.eqToHom₂ pG1b))))
                    (B.eqToHom₂ e13))))))
            (B.vcomp (B.eqToHom₂ e14)
              (B.vcomp (B.hcomp
                (B.vcomp (B.eqToHom₂ e15)
                  (B.vcomp (B.hcomp m2F (B.id₂ gn2_1))
                    (B.vcomp (B.eqToHom₂ e16)
                      (B.vcomp (B.hcomp (B.id₂ fn2_2) iG2)
                        (B.eqToHom₂ e17)))))
                (B.id₂ sb1))
                (B.vcomp (B.eqToHom₂ e18)
                  (B.hcomp (B.id₂ (B.comp₁ fn2_2 gn2_2)) iB))))))) := by
  cases qF1a; cases qF1b; cases qF2a; cases qF2b
  cases pF1a; cases pF1b; cases pF2a; cases pF2b
  cases pG1a; cases pG1b; cases pG2a; cases pG2b
  cases hm1; cases hm2; cases hm3; cases hm4
  cases hm5; cases hm6; cases hm7; cases hm8
  simp only [s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id] at hcore ⊢
  exact hcore

private theorem diag2_whiskerL_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    {i j : Δ.I} (e : Δ.E i j) (x : (Δ.K a j).Obj) :
    let B := Δ.K c i
    ∃ (p1 : B.comp₁ ((G.app i).mapHom ((((θ.app i).whiskerR (Δ.D a e)).vcomp (F₁.nat e)).app x)) ((G.nat e).app ((F₁.app j).mapObj x)) =
          ((((Diag2Cell.whiskerL G θ).app i).whiskerR (Δ.D a e)).vcomp ((G.comp F₁).nat e)).app x)
      (p2 : B.comp₁ ((G.app i).mapHom ((F₂.nat e).app x)) (B.comp₁ ((G.app i).mapHom ((Δ.D b e).mapHom ((θ.app j).app x))) ((G.nat e).app ((F₁.app j).mapObj x))) =
          B.comp₁ ((G.app i).mapHom (((F₂.nat e).vcomp ((θ.app j).whiskerL (Δ.D b e))).app x)) ((G.nat e).app ((F₁.app j).mapObj x)))
      (p3 : (((G.comp F₂).nat e).vcomp (((Diag2Cell.whiskerL G θ).app j).whiskerL (Δ.D c e))).app x =
          B.comp₁ ((G.app i).mapHom ((F₂.nat e).app x)) (B.comp₁ ((G.nat e).app ((F₂.app j).mapObj x)) ((Δ.D c e).mapHom ((G.app j).mapHom ((θ.app j).app x))))),
      ((Diag2Cell.whiskerL G θ).nat e).app x =
        B.vcomp (B.eqToHom₂ p1)
          (B.vcomp (B.hcomp ((G.app i).mapHom2 ((θ.nat e).app x)) (B.id₂ ((G.nat e).app ((F₁.app j).mapObj x))))
            (B.vcomp (B.eqToHom₂ p2)
              (B.vcomp (B.hcomp (B.id₂ ((G.app i).mapHom ((F₂.nat e).app x))) ((G.nat e).natHom ((θ.app j).app x)))
                (B.eqToHom₂ p3)))) := by
  refine ⟨((congrArg (fun t => (Δ.K c i).comp₁ t _) ((G.app i).map_comp₁ _ _)).trans ((Δ.K c i).assoc₁ _ _ _)),
    (((Δ.K c i).assoc₁ _ _ _).symm.trans (congrArg (fun t => (Δ.K c i).comp₁ t _) ((G.app i).map_comp₁ _ _).symm)),
    ((Δ.K c i).assoc₁ _ _ _), ?_⟩
  dsimp only [Diag2Cell.whiskerL, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.inter]
  repeat erw [PsNat2Cat_eqToHom₂_app]
  rfl

private theorem diag2_whiskerR_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} (η : Diag2Cell G₁ G₂) (F : Diag1Cell Δ a b)
    {i j : Δ.I} (e : Δ.E i j) (x : (Δ.K a j).Obj) :
    let B := Δ.K c i
    ((Diag2Cell.whiskerR η F).nat e).app x =
      B.vcomp (B.eqToHom₂ (congrArg (fun t => t.app x) ((PsNat2Cat (Δ.K a j) (Δ.K c i)).assoc₁ ((η.app i).whiskerR (F.app i) |>.whiskerR (Δ.D a e)) ((F.nat e).whiskerL (G₁.app i)) ((G₁.nat e).whiskerR (F.app j)))))
        (B.vcomp (B.hcomp ((η.app i).natInv ((F.nat e).app x)) (B.id₂ ((G₁.nat e).app ((F.app j).mapObj x))))
          (B.vcomp (B.eqToHom₂ (congrArg (fun t => t.app x) ((PsNat2Cat (Δ.K a j) (Δ.K c i)).assoc₁ ((F.nat e).whiskerL (G₂.app i)) ((η.app i).whiskerR (Δ.D b e) |>.whiskerR (F.app j)) ((G₁.nat e).whiskerR (F.app j))).symm))
            (B.vcomp (B.hcomp (B.id₂ ((G₂.app i).mapHom ((F.nat e).app x))) ((η.nat e).app ((F.app j).mapObj x)))
              (B.eqToHom₂ (congrArg (fun t => t.app x) ((PsNat2Cat (Δ.K a j) (Δ.K c i)).assoc₁ ((F.nat e).whiskerL (G₂.app i)) ((G₂.nat e).whiskerR (F.app j)) ((η.app j).whiskerR (F.app j) |>.whiskerL (Δ.D c e)))))))) := by
  dsimp only [Diag2Cell.whiskerR, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.interInv]
  repeat erw [PsNat2Cat_eqToHom₂_app]
  rfl

private theorem cubeEdgePhi_cast {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b : Δ.Obj}
    {app : ∀ i : Δ.I, Strict2Functor (Δ.K a i) (Δ.K b i)}
    {nat₁ nat₂ : ∀ {i j : Δ.I} (e : Δ.E i j),
      Strict2PsNat ((Δ.D b e).comp (app j)) ((app i).comp (Δ.D a e))}
    (h : (⟨app, @nat₁⟩ : Diag1Cell Δ a b) = ⟨app, @nat₂⟩)
    (φ₁ : CubePhi (cubeEdgeSpec e₁ e₂ σ) ⟨app, @nat₁⟩)
    (φ₂ : CubePhi (cubeEdgeSpec e₁ e₂ σ) ⟨app, @nat₂⟩)
    (hpt : ∀ (x : (Δ.K a z).Obj),
      let S := cubeEdgeSpec e₁ e₂ σ
      let hn : @nat₁ = @nat₂ := eq_of_heq (Diag1Cell.mk.inj h).2
      (Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ (congrArg (fun (n : ∀ {i j : Δ.I} (e : Δ.E i j),
          Strict2PsNat ((Δ.D b e).comp (app j)) ((app i).comp (Δ.D a e))) =>
          (((S.σ a).whiskerL (app z')).vcomp (n e₁)).app x) hn))
        ((Δ.K b z').vcomp (φ₁.app x)
          ((Δ.K b z').eqToHom₂ (congrArg (fun (n : ∀ {i j : Δ.I} (e : Δ.E i j),
            Strict2PsNat ((Δ.D b e).comp (app j)) ((app i).comp (Δ.D a e))) =>
            ((n e₂).vcomp ((S.σ b).whiskerR (app z))).app x) hn.symm))) =
      φ₂.app x) :
    h ▸ φ₁ = φ₂ := by
  have hn : @nat₁ = @nat₂ := eq_of_heq (Diag1Cell.mk.inj h).2
  cases hn
  refine Strict2Mod.ext fun x => ?_
  have h0 := hpt x
  dsimp only at h0
  erw [s2_eqToHom₂_eq_id (Δ.K b z'), s2_eqToHom₂_eq_id (Δ.K b z'),
    (Δ.K b z').vcomp_id, (Δ.K b z').id_vcomp] at h0
  exact h0

theorem cubeEdgePhiComp_idL {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b : Δ.Obj} (F : Diag1Cell Δ a b)
    (φF : CubePhi (cubeEdgeSpec e₁ e₂ σ) F) :
    (Diag1Cell.id_comp F).symm ▸ φF =
      cubeEdgePhiComp e₁ e₂ σ (cubeEdgePhiId e₁ e₂ σ b) φF := by
  refine cubeEdgePhi_cast e₁ e₂ σ (Diag1Cell.id_comp F).symm φF _ fun x => ?_
  dsimp only [cubeEdgePhiComp, cubeEdgePhiId, CubePhi]
  s2_psnat_app
  simp only [diag1_id_app, diag1_id_nat, s2psnat_id_app, s2fun_id_obj, s2fun_id_hom]
  exact s2_cube_idL_core (Δ.K b z') (φF.app x) _ _ _ _ _ _ _ _ _ _

theorem cubeEdgePhiComp_assoc {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b c d : Δ.Obj} (H : Diag1Cell Δ c d) (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b)
    (φH : CubePhi (cubeEdgeSpec e₁ e₂ σ) H)
    (φG : CubePhi (cubeEdgeSpec e₁ e₂ σ) G)
    (φF : CubePhi (cubeEdgeSpec e₁ e₂ σ) F) :
    (Diag1Cell.comp_assoc H G F).symm ▸ cubeEdgePhiComp e₁ e₂ σ φH (cubeEdgePhiComp e₁ e₂ σ φG φF) =
      cubeEdgePhiComp e₁ e₂ σ (cubeEdgePhiComp e₁ e₂ σ φH φG) φF := by
  refine cubeEdgePhi_cast e₁ e₂ σ (Diag1Cell.comp_assoc H G F).symm _ _ fun x => ?_
  dsimp only [cubeEdgePhiComp, CubePhi]
  s2_psnat_app
  simp only [diag1_comp_app, diag1_comp_nat, s2fun_comp_obj, s2fun_comp_hom]
  erw [s2_map_paste2 (H.app z') ((G.app z').mapHom2 (φF.app x)) (φG.app ((F.app z).mapObj x))]
  exact s2_cube_assoc_core (Δ.K d z')
    ((H.app z').mapHom2 ((G.app z').mapHom2 (φF.app x)))
    ((H.app z').mapHom2 (φG.app ((F.app z).mapObj x)))
    (φH.app ((G.app z).mapObj ((F.app z).mapObj x)))
    _ _ _ _ _ _ _ _ _ _ ((H.app z').map_comp₁ _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl

theorem cubeEdgeCoh_id {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b : Δ.Obj} (F : Diag1Cell Δ a b)
    (φ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F) :
    CubeCoh (cubeEdgeSpec e₁ e₂ σ) φ φ (Diag2Cell.id F) :=
  CubeCoh_id (cubeEdgeSpec e₁ e₂ σ) F φ rfl rfl

theorem cubeEdgeCoh_vcomp {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b : Δ.Obj} {F₁ F₂ F₃ : Diag1Cell Δ a b}
    (φ₁ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F₁)
    (φ₂ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F₂)
    (φ₃ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F₃)
    (θ₂ : Diag2Cell F₂ F₃) (θ₁ : Diag2Cell F₁ F₂)
    (h₂ : CubeCoh (cubeEdgeSpec e₁ e₂ σ) φ₂ φ₃ θ₂)
    (h₁ : CubeCoh (cubeEdgeSpec e₁ e₂ σ) φ₁ φ₂ θ₁) :
    CubeCoh (cubeEdgeSpec e₁ e₂ σ) φ₁ φ₃ (θ₂.vcomp θ₁) :=
  CubeCoh_vcomp (cubeEdgeSpec e₁ e₂ σ) φ₁ φ₂ φ₃ θ₂ θ₁ h₂ h₁ rfl rfl

theorem cubeEdgeCoh_whiskerL {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b c : Δ.Obj} (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b}
    (φG : CubePhi (cubeEdgeSpec e₁ e₂ σ) G)
    (φF₁ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F₁)
    (φF₂ : CubePhi (cubeEdgeSpec e₁ e₂ σ) F₂)
    (θ : Diag2Cell F₁ F₂)
    (hθ : CubeCoh (cubeEdgeSpec e₁ e₂ σ) φF₁ φF₂ θ) :
    CubeCoh (cubeEdgeSpec e₁ e₂ σ)
      (cubeEdgePhiComp e₁ e₂ σ φG φF₁)
      (cubeEdgePhiComp e₁ e₂ σ φG φF₂)
      (Diag2Cell.whiskerL G θ) := by
  refine Strict2Mod.ext fun x => ?_
  let B := Δ.K c z'
  dsimp only [CubeCoh] at hθ
  have hθx := congrArg (fun (m : Strict2Mod _ _) => m.app x) hθ
  s2_psnat_app_at hθx
  dsimp only [cubeEdgeSpec] at hθx
  have hF := s2_map_cubeCoh_core (G.app z') (φF₁.app x) (φF₂.app x)
    ((θ.nat e₁).app x) ((θ.nat e₂).app x) ((θ.app z').natHom ((σ a).app x))
    ((σ b).natHom ((θ.app z).app x)) hθx
  have h0x := congrArg (fun (m : Strict2Mod _ _) => m.app x)
    (cube_inter_G_lemma (σ b) (σ c) φG (θ.app z))
  dsimp only [CubePhi] at h0x
  s2_psnat_app_at h0x
  have hG := s2_strip_interG_core B
    (φG.app ((F₁.app z).mapObj x)) (φG.app ((F₂.app z).mapObj x))
    ((G.nat e₁).natHom ((θ.app z).app x)) ((G.nat e₂).natHom ((θ.app z).app x))
    ((σ c).natHom ((G.app z).mapHom ((θ.app z).app x)))
    ((G.app z').mapHom2 ((σ b).natHom ((θ.app z).app x)))
    ((G.app z').map_comp₁ _ _).symm ((G.app z').map_comp₁ _ _) h0x
  have hcore := cube_whiskerL_core B _ _ _ _ _ _ _ _ _ _ _ hF hG
  obtain ⟨_, _, _, hw1⟩ := diag2_whiskerL_nat_app G θ e₁ x
  obtain ⟨_, _, _, hw2⟩ := diag2_whiskerL_nat_app G θ e₂ x
  dsimp only [CubeCoh]
  s2_psnat_app
  dsimp only [cubeEdgeSpec, cubeEdgePhiComp]
  rw [hw1, hw2]
  dsimp only [Diag2Cell.whiskerL]
  s2_psnat_app
  simp only [diag1_comp_app, diag1_comp_nat, s2fun_comp_obj, s2fun_comp_hom]
  exact s2_wrap_whiskerL_core B ((G.app z').mapHom2 (φF₁.app x)) ((G.app z').mapHom2 (φF₂.app x))
    (φG.app ((F₁.app z).mapObj x)) (φG.app ((F₂.app z).mapObj x))
    ((G.app z').mapHom2 ((θ.nat e₁).app x)) ((G.app z').mapHom2 ((θ.nat e₂).app x))
    ((G.nat e₁).natHom ((θ.app z).app x)) ((G.nat e₂).natHom ((θ.app z).app x))
    ((Strict2PsNat.whiskerL (G.app z') (θ.app z')).natHom ((σ a).app x))
    ((σ c).natHom ((G.app z).mapHom ((θ.app z).app x)))
    hcore rfl rfl rfl rfl rfl rfl rfl rfl

theorem cubeEdgeCoh_whiskerR {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b c : Δ.Obj} {G₁ G₂ : Diag1Cell Δ b c} (η : Diag2Cell G₁ G₂)
    (F : Diag1Cell Δ a b)
    (φG₁ : CubePhi (cubeEdgeSpec e₁ e₂ σ) G₁)
    (φG₂ : CubePhi (cubeEdgeSpec e₁ e₂ σ) G₂)
    (φF : CubePhi (cubeEdgeSpec e₁ e₂ σ) F)
    (hη : CubeCoh (cubeEdgeSpec e₁ e₂ σ) φG₁ φG₂ η) :
    CubeCoh (cubeEdgeSpec e₁ e₂ σ)
      (cubeEdgePhiComp e₁ e₂ σ φG₁ φF)
      (cubeEdgePhiComp e₁ e₂ σ φG₂ φF)
      (Diag2Cell.whiskerR η F) := by
  refine Strict2Mod.ext fun x => ?_
  let B := Δ.K c z'
  dsimp only [CubeCoh] at hη
  have hηx := congrArg (fun (m : Strict2Mod _ _) => m.app ((F.app z).mapObj x)) hη
  s2_psnat_app_at hηx
  dsimp only [cubeEdgeSpec] at hηx
  have h0x := congrArg (fun (m : Strict2Mod _ _) => m.app x)
    (cube_inter_F_lemma (σ a) (σ b) φF (η.app z'))
  dsimp only [CubePhi] at h0x
  s2_psnat_app_at h0x
  have hF := s2_strip_interF_core B
    (B.vcomp (B.eqToHom₂ ((G₁.app z').map_comp₁ _ _)) (B.vcomp ((G₁.app z').mapHom2 (φF.app x)) (B.eqToHom₂ ((G₁.app z').map_comp₁ _ _).symm)))
    (B.vcomp (B.eqToHom₂ ((G₂.app z').map_comp₁ _ _)) (B.vcomp ((G₂.app z').mapHom2 (φF.app x)) (B.eqToHom₂ ((G₂.app z').map_comp₁ _ _).symm)))
    ((η.app z').natInv ((F.nat e₁).app x)) ((η.app z').natInv ((F.nat e₂).app x))
    ((η.app z').natHom ((F.app z').mapHom ((σ a).app x)))
    ((η.app z').natHom ((σ b).app ((F.app z).mapObj x))) h0x
  have hcore := cube_whiskerR_core B _ _ _ _ _ _ _ _ _ _ _ hηx hF
  dsimp only [CubeCoh]
  s2_psnat_app
  dsimp only [cubeEdgeSpec, cubeEdgePhiComp]
  rw [diag2_whiskerR_nat_app, diag2_whiskerR_nat_app]
  dsimp only [Diag2Cell.whiskerR]
  s2_psnat_app
  simp only [diag1_comp_app, diag1_comp_nat, s2fun_comp_obj, s2fun_comp_hom]
  exact s2_wrap_whiskerR_core B ((G₁.app z').mapHom2 (φF.app x)) ((G₂.app z').mapHom2 (φF.app x))
    (φG₁.app ((F.app z).mapObj x)) (φG₂.app ((F.app z).mapObj x))
    ((η.app z').natInv ((F.nat e₁).app x)) ((η.app z').natInv ((F.nat e₂).app x))
    ((η.nat e₁).app ((F.app z).mapObj x)) ((η.nat e₂).app ((F.app z).mapObj x))
    ((η.app z').natHom ((F.app z').mapHom ((σ a).app x))) ((σ c).natHom ((η.app z).app ((F.app z).mapObj x)))
    hcore rfl rfl rfl rfl rfl rfl rfl rfl

end CubeEdgeCoherence

/-! ## 3. 2-Cell Naturality Sub-Gray-Category Predicate (`gpsNat2CellPred`) -/

section GPSNat2CellPred

private theorem gpsNat2Cell_F_lem (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    {x y : T.Hom₁ z a} (β : T.Hom₂ x y) :
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let F_assoc := (T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))
    let u₁ : B.Hom ((f, x), k) ((f, x), k') := ((T.id₂ f, T.id₂ x), Φ)
    let u₂ : B.Hom ((f, x), k') ((f, y), k') := ((T.id₂ f, β), T.id₂ k')
    let v₁ : B.Hom ((f, x), k) ((f, y), k) := ((T.id₂ f, β), T.id₂ k)
    let v₂ : B.Hom ((f, y), k) ((f, y), k') := ((T.id₂ f, T.id₂ y), Φ)
    let ψ : B.Hom2 (B.comp₁ v₂ v₁) (B.comp₁ u₂ u₁) :=
      (((T.hom a b).id₂ ((T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)),
        (T.hom z a).vcomp ((T.hom z a).rightUnitorInv β) ((T.hom z a).leftUnitorHom β)),
       (T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv Φ) ((T.hom z' z).rightUnitorHom Φ))
    C.vcomp (F_assoc.mapCompInv u₂ u₁)
      (C.vcomp (F_assoc.mapHom2 ψ)
        (C.vcomp (F_assoc.mapCompHom v₂ v₁)
          (C.hcomp ((T.comp z' z b).mapHom2 ((T.comp z a b).mapIdHom (f, y), (T.hom z' z).id₂ Φ))
                   (C.id₂ (F_assoc.mapHom v₁))))) =
    C.vcomp (C.hcomp (C.id₂ (F_assoc.mapHom u₂))
                     ((T.comp z' z b).mapHom2 ((T.comp z a b).mapIdHom (f, x), (T.hom z' z).id₂ Φ)))
      (((gpsCompR₂ T z' z b Φ).whiskerR (gpsCompL T z a b f)).natHom β) := by
  intro B C F_assoc u₁ u₂ v₁ v₂ ψ
  dsimp only [F_assoc, gpsCompR₂, gpsCompL, gpsCompR, psNatWhiskerL, fixRight₂,
    PseudonaturalTrans.whiskerR, Pseudofunctor.comp, Pseudofunctor.fixLeft,
    Pseudofunctor.fixRight, Pseudofunctor.prod, Pseudofunctor.id, u₁, u₂, v₁, v₂, ψ, C]
  simp only [(T.hom z' b).vcomp_assoc]
  -- Push `mapIdHom (f, y)` across `mapCompHom` on LHS
  have hIdK :
      (T.hom z' b).id₂ ((T.comp z' z b).mapHom
        ((((T.comp z a b).mapHom (T.id₂ f, β), T.id₂ k) :
          ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, y), k)))) =
      (T.comp z' z b).mapHom2
        (((T.hom z b).prod (T.hom z' z)).id₂
          ((((T.comp z a b).mapHom (T.id₂ f, β), T.id₂ k) :
            ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, y), k)))) :=
    ((T.comp z' z b).map_id₂ _).symm
  rw [hIdK, ← (T.comp z' z b).mapComp_natural]
  -- Push `mapIdHom (f, x)` across `mapCompInv` on RHS
  have hIdK' :
      (T.hom z' b).id₂ ((T.comp z' z b).mapHom
        ((((T.comp z a b).mapHom (T.id₂ f, β), T.id₂ k') :
          ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k') ((T.comp z a b).mapObj (f, y), k')))) =
      (T.comp z' z b).mapHom2
        (((T.hom z b).prod (T.hom z' z)).id₂
          ((((T.comp z a b).mapHom (T.id₂ f, β), T.id₂ k') :
            ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k') ((T.comp z a b).mapObj (f, y), k')))) :=
    ((T.comp z' z b).map_id₂ _).symm
  rw [hIdK', ← (T.hom z' b).vcomp_assoc _ ((T.comp z' z b).mapCompInv _ _),
      (T.comp z' z b).mapCompInv_natural, (T.hom z' b).vcomp_assoc]
  -- Now both sides have `mapCompInv` on the outside and `mapCompHom` on the inside
  refine congrArg ((T.hom z' b).vcomp _) ?_
  -- Combine `mapHom2` compositions on both sides
  simp only [← (T.hom z' b).vcomp_assoc]
  refine congrArg (fun m => (T.hom z' b).vcomp m _) ?_
  rw [← (T.comp z' z b).map_vcomp, ← (T.comp z' z b).map_vcomp, ← (T.comp z' z b).map_vcomp,
      ← (T.comp z' z b).map_vcomp]
  congr 1
  refine Prod.ext ?_ ?_
  · -- First component (in `T.hom z b`): `T.comp z a b` left/right unitor coherence
    dsimp only [Bicategory.prod]
    let Q := T.comp z a b
    let H := T.hom z b
    have hL := Q.map_leftUnitor (a := (f, x)) (b := (f, y)) (T.id₂ f, β)
    have hR := Q.map_rightUnitor (a := (f, x)) (b := (f, y)) (T.id₂ f, β)
    have hRinv :
        H.vcomp (Q.mapCompInv (a := (f, x)) (b := (f, x)) (c := (f, y)) (T.id₂ f, β) (T.id₂ f, T.id₂ x))
          (Q.mapHom2 (a := (f, x)) (b := (f, y)) ((T.hom a b).rightUnitorInv (T.id₂ f), (T.hom z a).rightUnitorInv β)) =
        H.vcomp (H.hcomp (H.id₂ (Q.mapHom (a := (f, x)) (b := (f, y)) (T.id₂ f, β))) (Q.mapIdHom (f, x)))
          (H.rightUnitorInv (Q.mapHom (a := (f, x)) (b := (f, y)) (T.id₂ f, β))) := by
      have h1 := congrArg (fun m => H.vcomp (Q.mapCompInv (a := (f, x)) (b := (f, x)) (c := (f, y)) (T.id₂ f, β) (T.id₂ f, T.id₂ x))
        (H.vcomp (Q.mapHom2 (a := (f, x)) (b := (f, y)) ((T.hom a b).rightUnitorInv (T.id₂ f), (T.hom z a).rightUnitorInv β))
          (H.vcomp m (H.rightUnitorInv (Q.mapHom (a := (f, x)) (b := (f, y)) (T.id₂ f, β)))))) hR
      dsimp only [Bicategory.prod] at h1
      rw [H.rightUnitor_hom_inv, H.vcomp_id] at h1
      dsimp only [H] at h1
      simp only [(T.hom z b).vcomp_assoc] at h1
      rw [← (T.hom z b).vcomp_assoc (Q.mapHom2 _) (Q.mapHom2 _), ← Q.map_vcomp] at h1
      have hProdInv := ((T.hom a b).prod (T.hom z a)).rightUnitor_inv_hom (a := (f, x)) (b := (f, y)) (T.id₂ f, β)
      rw [hProdInv, Q.map_id₂, (T.hom z b).id_vcomp, ← (T.hom z b).vcomp_assoc (Q.mapCompInv _ _),
          Q.mapComp_inv_hom, (T.hom z b).id_vcomp] at h1
      exact h1.symm
    let P := (T.hom a b).prod (T.hom z a)
    let uL : P.Hom (f, x) (f, y) := P.comp₁ (a := (f, x)) (b := (f, y)) (c := (f, y)) (T.id₂ f, T.id₂ y) (T.id₂ f, β)
    let uR : P.Hom (f, x) (f, y) := P.comp₁ (a := (f, x)) (b := (f, x)) (c := (f, y)) (T.id₂ f, β) (T.id₂ f, T.id₂ x)
    have hIdComp :
        P.vcomp (f := uL) (g := (T.id₂ f, β)) (h := uR)
          ((T.hom a b).rightUnitorInv (T.id₂ f), (T.hom z a).rightUnitorInv β)
          ((T.hom a b).leftUnitorHom (T.id₂ f), (T.hom z a).leftUnitorHom β) =
        (((T.hom a b).id₂ ((T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)),
          (T.hom z a).vcomp ((T.hom z a).rightUnitorInv β) ((T.hom z a).leftUnitorHom β)) :
          P.Hom2 uL uR) := by
      refine Prod.ext ?_ rfl
      dsimp only [P, Bicategory.prod]
      rw [(T.hom a b).leftUnitor_id_eq_rightUnitor_id f, (T.hom a b).rightUnitor_inv_hom]
    rw [← hIdComp, Q.map_vcomp]
    simp only [Bicategory.vcomp_assoc]
    rw [hL, ← H.vcomp_assoc, hRinv, H.vcomp_assoc]
  · -- Second component (in `T.hom z' z`): pure identity cancellations
    dsimp only [Bicategory.prod]
    rw [(T.hom z' z).hcomp_id, (T.hom z' z).hcomp_id, (T.hom z' z).vcomp_id,
        (T.hom z' z).id_vcomp, (T.hom z' z).vcomp_id]

private theorem gpsNat2Cell_G_lem (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    {x y : T.Hom₁ z a} (β : T.Hom₂ x y) :
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let G_assoc := (T.comp z' a b).comp
      (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
        (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))
    let u₁ : B.Hom ((f, x), k) ((f, x), k') := ((T.id₂ f, T.id₂ x), Φ)
    let u₂ : B.Hom ((f, x), k') ((f, y), k') := ((T.id₂ f, β), T.id₂ k')
    let v₁ : B.Hom ((f, x), k) ((f, y), k) := ((T.id₂ f, β), T.id₂ k)
    let v₂ : B.Hom ((f, y), k) ((f, y), k') := ((T.id₂ f, T.id₂ y), Φ)
    let ψ : B.Hom2 (B.comp₁ v₂ v₁) (B.comp₁ u₂ u₁) :=
      (((T.hom a b).id₂ ((T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)),
        (T.hom z a).vcomp ((T.hom z a).rightUnitorInv β) ((T.hom z a).leftUnitorHom β)),
       (T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv Φ) ((T.hom z' z).rightUnitorHom Φ))
    C.vcomp (G_assoc.mapCompInv u₂ u₁)
      (C.vcomp (G_assoc.mapHom2 ψ) (G_assoc.mapCompHom v₂ v₁)) =
    (psNatWhiskerL (gpsCompL T z' a b f) (gpsCompR₂ T z' z a Φ)).natHom β := by
  intro B C G_assoc u₁ u₂ v₁ v₂ ψ
  dsimp only [G_assoc, psNatWhiskerL, gpsCompL, gpsCompR₂, gpsCompR, fixRight₂,
    Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc,
    Pseudofunctor.fixLeft, Pseudofunctor.fixRight, u₁, u₂, v₁, v₂, ψ, C]
  simp only [(T.hom z' b).vcomp_assoc]
  refine congrArg ((T.hom z' b).vcomp _) ?_
  simp only [← (T.hom z' b).vcomp_assoc]
  refine congrArg (fun m => (T.hom z' b).vcomp m _) ?_
  rw [← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp,
      ← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp]
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom a b).id_vcomp, (T.hom a b).id_vcomp, (T.hom a b).id_vcomp,
        (T.hom a b).vcomp_id, (T.hom a b).leftUnitor_inv_hom]
  · dsimp only [Bicategory.prod]
    rw [(T.comp z' z a).map_id₂, (T.comp z' z a).map_id₂,
        (T.hom z' a).vcomp_id, (T.hom z' a).id_vcomp, (T.hom z' a).vcomp_id, (T.hom z' a).id_vcomp]
    simp only [(T.hom z' a).vcomp_assoc]

private def gpsNat2Cell_mId (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') (x : T.Hom₁ z a) :
    let P := (T.hom z b).prod (T.hom z' z)
    let p₁ : P.Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, x), k') :=
      ((T.hom z b).id₁ ((T.comp z a b).mapObj (f, x)), Φ)
    let p₂ : P.Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, x), k') :=
      ((T.comp z a b).mapHom (T.id₂ f, T.id₂ x), Φ)
    (T.hom z' b).Hom2 ((T.comp z' z b).mapHom p₁) ((T.comp z' z b).mapHom p₂) :=
  (T.comp z' z b).mapHom2
    (f := (((T.hom z b).id₁ ((T.comp z a b).mapObj (f, x)), Φ) :
      ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, x), k')))
    (g := (((T.comp z a b).mapHom (T.id₂ f, T.id₂ x), Φ) :
      ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, x), k')))
    ((T.comp z a b).mapIdHom (f, x), (T.hom z' z).id₂ Φ)

/-- Modification witnessing naturality of `gpsAssocPsNat` along a 2-cell `Φ : T.Hom₂ k k'`. -/
def gpsNat2CellMod (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') :
    Modification
      ((gpsAssocPsNat T z' z a b f k').vcomp ((gpsCompR₂ T z' z b Φ).whiskerR (gpsCompL T z a b f)))
      ((psNatWhiskerL (gpsCompL T z' a b f) (gpsCompR₂ T z' z a Φ)).vcomp (gpsAssocPsNat T z' z a b f k)) where
  app x :=
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let u : B.Hom ((f, x), k) ((f, x), k') := ((T.id₂ f, T.id₂ x), Φ)
    (T.hom z' b).vcomp
      ((T.assoc z' z a b).toFun.natHom u)
      ((T.hom z' b).hcomp
        ((T.hom z' b).id₂ ((T.assoc z' z a b).toFun.app ((f, x), k')))
        (gpsNat2Cell_mId T z' z a b f Φ x))
  naturality {x y} β := by
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let M := (T.assoc z' z a b).toFun
    let F_assoc := (T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))
    let G_assoc := (T.comp z' a b).comp
      (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
        (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))
    let u₁ : B.Hom ((f, x), k) ((f, x), k') := ((T.id₂ f, T.id₂ x), Φ)
    let u₂ : B.Hom ((f, x), k') ((f, y), k') := ((T.id₂ f, β), T.id₂ k')
    let v₁ : B.Hom ((f, x), k) ((f, y), k) := ((T.id₂ f, β), T.id₂ k)
    let v₂ : B.Hom ((f, y), k) ((f, y), k') := ((T.id₂ f, T.id₂ y), Φ)
    let ψ : B.Hom2 (B.comp₁ v₂ v₁) (B.comp₁ u₂ u₁) :=
      (((T.hom a b).id₂ ((T.hom a b).comp₁ (T.id₂ f) (T.id₂ f)),
        (T.hom z a).vcomp ((T.hom z a).rightUnitorInv β) ((T.hom z a).leftUnitorHom β)),
       (T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv Φ) ((T.hom z' z).rightUnitorHom Φ))
    let mIdX := gpsNat2Cell_mId T z' z a b f Φ x
    let mIdY := gpsNat2Cell_mId T z' z a b f Φ y
    -- Step 1: Naturality of `M` on `ψ : v₂ ∘ v₁ ⇒ u₂ ∘ u₁`
    have hNat :
        C.vcomp (C.hcomp (G_assoc.mapHom2 ψ) (C.id₂ (M.app ((f, x), k)))) (M.natHom (B.comp₁ v₂ v₁)) =
        C.vcomp (M.natHom (B.comp₁ u₂ u₁)) (C.hcomp (C.id₂ (M.app ((f, y), k'))) (F_assoc.mapHom2 ψ)) :=
      M.nat_naturality ψ
    have hCompV :
        C.vcomp (M.natHom (B.comp₁ v₂ v₁)) (C.hcomp (C.id₂ (M.app ((f, y), k'))) (F_assoc.mapCompHom v₂ v₁)) =
        C.vcomp (C.hcomp (G_assoc.mapCompHom v₂ v₁) (C.id₂ (M.app ((f, x), k))))
          (C.vcomp (C.assocInv (G_assoc.mapHom v₂) (G_assoc.mapHom v₁) (M.app ((f, x), k)))
            (C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom v₂)) (M.natHom v₁))
              (C.vcomp (C.assocHom (G_assoc.mapHom v₂) (M.app ((f, y), k)) (F_assoc.mapHom v₁))
                (C.vcomp (C.hcomp (M.natHom v₂) (C.id₂ (F_assoc.mapHom v₁)))
                  (C.assocInv (M.app ((f, y), k')) (F_assoc.mapHom v₂) (F_assoc.mapHom v₁)))))) :=
      M.nat_comp v₂ v₁
    have hCompU :
        C.vcomp (M.natHom (B.comp₁ u₂ u₁)) (C.hcomp (C.id₂ (M.app ((f, y), k'))) (F_assoc.mapCompHom u₂ u₁)) =
        C.vcomp (C.hcomp (G_assoc.mapCompHom u₂ u₁) (C.id₂ (M.app ((f, x), k))))
          (C.vcomp (C.assocInv (G_assoc.mapHom u₂) (G_assoc.mapHom u₁) (M.app ((f, x), k)))
            (C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (M.natHom u₁))
              (C.vcomp (C.assocHom (G_assoc.mapHom u₂) (M.app ((f, x), k')) (F_assoc.mapHom u₁))
                (C.vcomp (C.hcomp (M.natHom u₂) (C.id₂ (F_assoc.mapHom u₁)))
                  (C.assocInv (M.app ((f, y), k')) (F_assoc.mapHom u₂) (F_assoc.mapHom u₁)))))) :=
      M.nat_comp u₂ u₁
    -- Step 2: Precompose with `id ⊗ F_assoc.mapCompHom v₂ v₁` and postcompose with `G_assoc.mapCompInv u₂ u₁ ⊗ id`
    have h1 := congrArg (fun t =>
      C.vcomp (C.hcomp (G_assoc.mapCompInv u₂ u₁) (C.id₂ (M.app ((f, x), k))))
        (C.vcomp t (C.hcomp (C.id₂ (M.app ((f, y), k'))) (F_assoc.mapCompHom v₂ v₁)))) hNat
    simp only [C.vcomp_assoc] at h1
    rw [hCompV] at h1
    -- Combine `G_assoc.mapCompInv • G_assoc.mapHom2 ψ • G_assoc.mapCompHom` on LHS (keep `G_assoc` typed until end)
    rw [← C.vcomp_assoc (C.hcomp (G_assoc.mapCompInv u₂ u₁) _), C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.vcomp (G_assoc.mapCompInv u₂ u₁) _) _), C.interchange, C.id_vcomp,
        C.vcomp_assoc (G_assoc.mapCompInv u₂ u₁)] at h1
    -- On RHS, insert `F_assoc.mapCompHom u₂ u₁ • F_assoc.mapCompInv u₂ u₁ = id`
    have hR_ins :
        C.vcomp (M.natHom (B.comp₁ u₂ u₁))
          (C.vcomp (C.hcomp (C.id₂ (M.app ((f, y), k'))) (F_assoc.mapHom2 ψ))
            (C.hcomp (C.id₂ (M.app ((f, y), k'))) (F_assoc.mapCompHom v₂ v₁))) =
        C.vcomp (C.vcomp (M.natHom (B.comp₁ u₂ u₁))
                  (C.hcomp (C.id₂ (M.app ((f, y), k'))) (F_assoc.mapCompHom u₂ u₁)))
          (C.hcomp (C.id₂ (M.app ((f, y), k')))
            (C.vcomp (F_assoc.mapCompInv u₂ u₁) (C.vcomp (F_assoc.mapHom2 ψ) (F_assoc.mapCompHom v₂ v₁)))) := by
      rw [C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
          ← C.vcomp_assoc (F_assoc.mapCompHom u₂ u₁), F_assoc.mapComp_hom_inv, C.id_vcomp]
    rw [hR_ins, hCompU] at h1
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (C.hcomp (G_assoc.mapCompInv u₂ u₁) _), C.interchange, C.id_vcomp,
        G_assoc.mapComp_inv_hom, C.hcomp_id, C.id_vcomp] at h1
    let natG : C.Hom2 (C.comp₁ (G_assoc.mapHom v₂) (G_assoc.mapHom v₁))
                      (C.comp₁ (G_assoc.mapHom u₂) (G_assoc.mapHom u₁)) :=
      (psNatWhiskerL (gpsCompL T z' a b f) (gpsCompR₂ T z' z a Φ)).natHom β
    have hG_lem :
        C.vcomp (G_assoc.mapCompInv u₂ u₁)
          (C.vcomp (G_assoc.mapHom2 ψ) (G_assoc.mapCompHom v₂ v₁)) = natG :=
      gpsNat2Cell_G_lem T z' z a b f Φ β
    rw [hG_lem] at h1
    -- Now precompose both sides with `(id ⊗ (mIdY ⊗ id)) • assocHom` and postcompose with `assocHom`
    let pY : ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, y), k) ((T.comp z a b).mapObj (f, y), k') :=
      ((T.hom z b).id₁ ((T.comp z a b).mapObj (f, y)), Φ)
    let pX : ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, x), k') :=
      ((T.hom z b).id₁ ((T.comp z a b).mapObj (f, x)), Φ)
    let natF : C.Hom2 (C.comp₁ ((T.comp z' z b).mapHom pY) (F_assoc.mapHom v₁))
                      (C.comp₁ (F_assoc.mapHom u₂) ((T.comp z' z b).mapHom pX)) :=
      ((gpsCompR₂ T z' z b Φ).whiskerR (gpsCompL T z a b f)).natHom β
    have h2 := congrArg (fun t =>
      C.vcomp (C.assocHom (G_assoc.mapHom u₂) (G_assoc.mapHom u₁) (M.app ((f, x), k)))
        (C.vcomp t
          (C.vcomp (C.hcomp (C.id₂ (M.app ((f, y), k'))) (C.hcomp mIdY (C.id₂ (F_assoc.mapHom v₁))))
            (C.assocHom (M.app ((f, y), k')) ((T.comp z' z b).mapHom pY) (F_assoc.mapHom v₁))))) h1
    simp only [C.vcomp_assoc] at h2
    -- Clean up RHS of `h2` using `gpsNat2Cell_F_lem`
    rw [← C.vcomp_assoc (C.assocHom (G_assoc.mapHom u₂) (G_assoc.mapHom u₁) (M.app ((f, x), k))) (C.assocInv _ _ _),
        C.assoc_hom_inv, C.id_vcomp] at h2
    have hF_lem :
        C.vcomp (F_assoc.mapCompInv u₂ u₁)
          (C.vcomp (F_assoc.mapHom2 ψ)
            (C.vcomp (F_assoc.mapCompHom v₂ v₁) (C.hcomp mIdY (C.id₂ (F_assoc.mapHom v₁))))) =
        C.vcomp (C.hcomp (C.id₂ (F_assoc.mapHom u₂)) mIdX) natF :=
      gpsNat2Cell_F_lem T z' z a b f Φ β
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (M.app ((f, y), k'))) (C.vcomp (F_assoc.mapCompInv u₂ u₁) _)),
        C.interchange, C.id_vcomp, C.vcomp_assoc (F_assoc.mapCompInv u₂ u₁),
        C.vcomp_assoc (F_assoc.mapHom2 ψ), hF_lem] at h2
    -- Split `hcomp id (vcomp (hcomp id mIdX) natF)` on RHS of `h2`
    have hSplit :
        C.hcomp (C.id₂ (M.app ((f, y), k'))) (C.vcomp (C.hcomp (C.id₂ (F_assoc.mapHom u₂)) mIdX) natF) =
        C.vcomp (C.hcomp (C.id₂ (M.app ((f, y), k'))) (C.hcomp (C.id₂ (F_assoc.mapHom u₂)) mIdX))
                (C.hcomp (C.id₂ (M.app ((f, y), k'))) natF) := by
      rw [C.interchange, C.id_vcomp]
    rw [hSplit] at h2
    -- Push `hcomp id (hcomp id mIdX)` leftward past `assocInv`, `hcomp (natHom u₂) id`, `assocHom`, `hcomp id (natHom u₁)`
    simp only [C.vcomp_assoc] at h2
    rw [← C.vcomp_assoc (C.assocInv (M.app ((f, y), k')) (F_assoc.mapHom u₂) (F_assoc.mapHom u₁)),
        ← C.assocInv_natural (C.id₂ (M.app ((f, y), k'))) (C.id₂ (F_assoc.mapHom u₂)) mIdX,
        C.vcomp_assoc] at h2
    have hSwap :
        C.vcomp (C.hcomp (M.natHom u₂) (C.id₂ (F_assoc.mapHom u₁)))
          (C.hcomp (C.hcomp (C.id₂ (M.app ((f, y), k'))) (C.id₂ (F_assoc.mapHom u₂))) mIdX) =
        C.vcomp (C.hcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (C.id₂ (M.app ((f, x), k')))) mIdX)
          (C.hcomp (M.natHom u₂) (C.id₂ ((T.comp z' z b).mapHom pX))) := by
      rw [C.hcomp_id, C.hcomp_id, C.interchange, C.vcomp_id, C.id_vcomp,
          C.interchange, C.id_vcomp, C.vcomp_id]
    rw [← C.vcomp_assoc (C.hcomp (M.natHom u₂) (C.id₂ (F_assoc.mapHom u₁))),
        hSwap, C.vcomp_assoc] at h2
    rw [← C.vcomp_assoc (C.assocHom (G_assoc.mapHom u₂) (M.app ((f, x), k')) (F_assoc.mapHom u₁)),
        ← C.assoc_natural (C.id₂ (G_assoc.mapHom u₂)) (C.id₂ (M.app ((f, x), k'))) mIdX,
        C.vcomp_assoc] at h2
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (M.natHom u₁)),
        C.interchange, C.id_vcomp] at h2
    -- Now clean up LHS of `h2`: push `hcomp id (hcomp mIdY id)` leftward past `assocInv`, `hcomp (natHom v₂) id`
    rw [← C.vcomp_assoc (C.assocInv (M.app ((f, y), k')) (F_assoc.mapHom v₂) (F_assoc.mapHom v₁)),
        ← C.assocInv_natural (C.id₂ (M.app ((f, y), k'))) mIdY (C.id₂ (F_assoc.mapHom v₁)),
        C.vcomp_assoc] at h2
    rw [← C.vcomp_assoc (C.hcomp (M.natHom v₂) (C.id₂ (F_assoc.mapHom v₁))),
        C.interchange, C.id_vcomp] at h2
    -- Collapse `assocInv • assocHom` at the far right of LHS of `h2`
    erw [C.assoc_inv_hom, C.vcomp_id] at h2
    dsimp only [PseudonaturalTrans.vcomp, gpsAssocPsNat, PseudonaturalTrans.whiskerR]
    simp only [(T.hom z' b).vcomp_assoc]
    exact h2.symm

/-- `CubeSpec` for 2-cell naturality along `Φ : T.Hom₂ k k'`. -/
abbrev gpsNat2CellSpec (T : GPSTricategory) (z' z : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') :
    CubeSpec (gpsDiagData T) z z' :=
  cubeEdgeSpec (Δ := gpsDiagData T) k k' (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ))

/-- Prism modification `CubePhi (gpsNat2CellSpec T z' z Φ) (y₁ T f)` for a single 1-cell `f`. -/
def gpsNat2CellPhi_y1 (T : GPSTricategory) (z' z : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    {a b : T.Obj} (f : T.Hom₁ a b) :
    CubePhi (gpsNat2CellSpec T z' z Φ) (y₁ T f) :=
  let P := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z' b))
  let L := gpsCompL T z a b f
  let L' := gpsCompL T z' a b f
  let Ra := gpsCompR T z' z a k
  let Ra' := gpsCompR T z' z a k'
  let Rb := gpsCompR T z' z b k
  let Rb' := gpsCompR T z' z b k'
  let Φa := gpsCompR₂ T z' z a Φ
  let Φb := gpsCompR₂ T z' z b Φ
  let Ak := gpsAssocPsNat T z' z a b f k
  let Ak' := gpsAssocPsNat T z' z a b f k'
  let cFrom' := strictifyMapCompFrom L' Ra'
  let cFrom := strictifyMapCompFrom L' Ra
  let cTo' := strictifyMapCompTo Rb' L
  let cTo := strictifyMapCompTo Rb L
  let sΦa := strictifyPsNat Φa
  let sΦb := strictifyPsNat Φb
  let sAk := strictifyPsNat Ak
  let sAk' := strictifyPsNat Ak'
  let sWL := strictifyPsNat (psNatWhiskerL L' Φa)
  let sWR := strictifyPsNat (Φb.whiskerR L)
  -- Step 1: (cFrom' • (sAk' • cTo')) • (sΦb ▷ sL) ⇒ cFrom' • (sAk' • (sWR • cTo))
  let step1 : P.Hom2
      ((cFrom'.vcomp (sAk'.vcomp cTo')).vcomp (sΦb.whiskerR (strictifyMap L)))
      (cFrom'.vcomp ((sAk'.vcomp sWR).vcomp cTo)) :=
    P.vcomp
      (P.hcomp (P.id₂ cFrom') (P.eqToHom₂ (P.assoc₁ sAk' sWR cTo).symm))
      (P.vcomp
        (P.hcomp (P.id₂ cFrom') (P.hcomp (P.id₂ sAk') (strictifyPsNat_whiskerR_compTo_inv Φb L)))
        (P.vcomp
          (P.hcomp (P.id₂ cFrom') (P.eqToHom₂ (P.assoc₁ sAk' cTo' (sΦb.whiskerR (strictifyMap L)))))
          (P.eqToHom₂ (P.assoc₁ cFrom' (sAk'.vcomp cTo') (sΦb.whiskerR (strictifyMap L))))))
  -- Step 2: cFrom' • ((sAk' • sWR) • cTo) ⇒ cFrom' • ((sWL • sAk) • cTo)
  let mid : P.Hom2 (sAk'.vcomp sWR) (sWL.vcomp sAk) :=
    P.vcomp (strictifyPsNat_vcomp_from (psNatWhiskerL L' Φa) Ak)
      (P.vcomp (strictifyMod (gpsNat2CellMod T z' z a b f Φ))
        (strictifyPsNat_vcomp_to Ak' (Φb.whiskerR L)))
  let step2 : P.Hom2
      (cFrom'.vcomp ((sAk'.vcomp sWR).vcomp cTo))
      (cFrom'.vcomp ((sWL.vcomp sAk).vcomp cTo)) :=
    P.hcomp (P.id₂ cFrom') (P.hcomp mid (P.id₂ cTo))
  -- Step 3: cFrom' • ((sWL • sAk) • cTo) ⇒ (sΦa ◁ sL') • (cFrom • (sAk • cTo))
  let step3 : P.Hom2
      (cFrom'.vcomp ((sWL.vcomp sAk).vcomp cTo))
      ((sΦa.whiskerL (strictifyMap L')).vcomp (cFrom.vcomp (sAk.vcomp cTo))) :=
    P.vcomp
      (P.eqToHom₂ (P.assoc₁ (sΦa.whiskerL (strictifyMap L')) cFrom (sAk.vcomp cTo)))
      (P.vcomp
        (P.hcomp (strictifyPsNat_whiskerL_compFrom L' Φa) (P.id₂ (sAk.vcomp cTo)))
        (P.vcomp
          (P.eqToHom₂ (P.assoc₁ cFrom' sWL (sAk.vcomp cTo)).symm)
          (P.hcomp (P.id₂ cFrom') (P.eqToHom₂ (P.assoc₁ sWL sAk cTo)))))
  P.vcomp step3 (P.vcomp step2 step1)

/-- Prism modification `CubePhi (gpsNat2CellSpec T z' z Φ) (eval1G T p)` for a path `p : Path₁ T a b`. -/
def gpsNat2CellPhiPath (T : GPSTricategory) (z' z : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    {a b : T.Obj} : (p : Path₁ T a b) → CubePhi (gpsNat2CellSpec T z' z Φ) (eval1G T p)
  | .nil => cubeEdgePhiId (Δ := gpsDiagData T) k k' (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ)) _
  | .cons f p =>
      cubeEdgePhiComp (Δ := gpsDiagData T) k k' (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ))
        (gpsNat2CellPhi_y1 T z' z Φ f)
        (gpsNat2CellPhiPath T z' z Φ p)

private theorem eval1G_append_comp (T : GPSTricategory) {a b c : T.Obj}
    (q : Path₁ T b c) (p : Path₁ T a b) :
    eval1G T (q.append p) = Diag1Cell.comp (eval1G T q) (eval1G T p) :=
  eval1G_append T q p

theorem gpsNat2CellPhiPath_append (T : GPSTricategory) (z' z : T.Obj)
    {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    {a b c : T.Obj} :
    ∀ (q : Path₁ T b c) (p : Path₁ T a b),
      eval1G_append_comp T q p ▸ gpsNat2CellPhiPath T z' z Φ (q.append p) =
        cubeEdgePhiComp (Δ := gpsDiagData T) k k' (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
          (gpsNat2CellPhiPath T z' z Φ q)
          (gpsNat2CellPhiPath T z' z Φ p)
  | .nil, p =>
      cubeEdgePhiComp_idL (Δ := gpsDiagData T) k k'
        (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
        (eval1G T p) (gpsNat2CellPhiPath T z' z Φ p)
  | .cons f q, p => by
      have ih := gpsNat2CellPhiPath_append T z' z Φ q p
      have hStep :
          ∀ {F F' : Diag1Cell (gpsDiagData T) a _} (h : F = F')
            (φF : CubePhi (gpsNat2CellSpec T z' z Φ) F)
            (φF' : CubePhi (gpsNat2CellSpec T z' z Φ) F'),
            h ▸ φF = φF' →
            (congrArg (Diag1Cell.comp (y₁ T f)) h) ▸
              cubeEdgePhiComp (Δ := gpsDiagData T) k k'
                (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
                (gpsNat2CellPhi_y1 T z' z Φ f) φF =
            cubeEdgePhiComp (Δ := gpsDiagData T) k k'
              (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
              (gpsNat2CellPhi_y1 T z' z Φ f) φF' := by
        intro F F' h φF φF' hφ
        cases h; cases hφ; rfl
      have h1 := hStep (eval1G_append_comp T q p) (gpsNat2CellPhiPath T z' z Φ (q.append p)) _ ih
      have h2 := cubeEdgePhiComp_assoc (Δ := gpsDiagData T) k k'
        (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
        (y₁ T f) (eval1G T q) (eval1G T p)
        (gpsNat2CellPhi_y1 T z' z Φ f)
        (gpsNat2CellPhiPath T z' z Φ q)
        (gpsNat2CellPhiPath T z' z Φ p)
      have hTrans : ∀ {α : Type} {P : α → Type} {x y z : α} (hA : x = y) (hB : y = z) (v : P x),
          (hA.trans hB) ▸ v = hB ▸ (hA ▸ v) := by
        intro α P x y z hA hB v; cases hA; cases hB; rfl
      refine Eq.trans ?_ h2
      refine Eq.trans ?_ (congrArg (fun v => (Diag1Cell.comp_assoc (y₁ T f) (eval1G T q) (eval1G T p)).symm ▸ v) h1)
      exact hTrans (congrArg (Diag1Cell.comp (y₁ T f)) (eval1G_append_comp T q p))
        (Diag1Cell.comp_assoc (y₁ T f) (eval1G T q) (eval1G T p)).symm _

/-- The 2-cell naturality (`nat_2cell`) sub-Gray-category predicate on `gpsRawGray T`. -/
def gpsNat2CellPred (T : GPSTricategory) : GraySub2Pred (gpsRawGray T) where
  P {_ _} {p q} θ :=
    ∀ (z' z : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k'),
      CubeCoh (gpsNat2CellSpec T z' z Φ)
        (gpsNat2CellPhiPath T z' z Φ p)
        (gpsNat2CellPhiPath T z' z Φ q)
        θ
  P_id {_ _} p := fun z' z _ _ Φ =>
    cubeEdgeCoh_id (Δ := gpsDiagData T) _ _ (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ))
      (eval1G T p) (gpsNat2CellPhiPath T z' z Φ p)
  P_comp {_ _} {p q r} {θ₂ θ₁} h₂ h₁ := fun z' z _ _ Φ =>
    cubeEdgeCoh_vcomp (Δ := gpsDiagData T) _ _ (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ))
      (gpsNat2CellPhiPath T z' z Φ p)
      (gpsNat2CellPhiPath T z' z Φ q)
      (gpsNat2CellPhiPath T z' z Φ r)
      θ₂ θ₁ (h₂ z' z Φ) (h₁ z' z Φ)
  P_whiskerL {_ _ _} q {p₁ p₂} {θ} hθ := fun z' z _ _ Φ =>
    CubeCoh_transport (gpsNat2CellSpec T z' z Φ)
      (eval1G_append_comp T q p₁) (eval1G_append_comp T q p₂)
      _ _ _ _
      (gpsNat2CellPhiPath_append T z' z Φ q p₁)
      (gpsNat2CellPhiPath_append T z' z Φ q p₂)
      (Diag2Cell.whiskerL (eval1G T q) θ)
      (cubeEdgeCoh_whiskerL (Δ := gpsDiagData T) _ _ (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
        (eval1G T q)
        (gpsNat2CellPhiPath T z' z Φ q)
        (gpsNat2CellPhiPath T z' z Φ p₁)
        (gpsNat2CellPhiPath T z' z Φ p₂)
        θ (hθ z' z Φ))
  P_whiskerR {_ _ _} {q₁ q₂} {η} p hη := fun z' z _ _ Φ =>
    CubeCoh_transport (gpsNat2CellSpec T z' z Φ)
      (eval1G_append_comp T q₁ p) (eval1G_append_comp T q₂ p)
      _ _ _ _
      (gpsNat2CellPhiPath_append T z' z Φ q₁ p)
      (gpsNat2CellPhiPath_append T z' z Φ q₂ p)
      (Diag2Cell.whiskerR η (eval1G T p))
      (cubeEdgeCoh_whiskerR (Δ := gpsDiagData T) _ _ (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
        η (eval1G T p)
        (gpsNat2CellPhiPath T z' z Φ q₁)
        (gpsNat2CellPhiPath T z' z Φ q₂)
        (gpsNat2CellPhiPath T z' z Φ p)
        (hη z' z Φ))

end GPSNat2CellPred

/-! ### Section 4A: Generic Composite-Edge Cube Coherence (`CubeCompCoherence`) -/

section CubeCompCoherence

local macro "s2_psnat_app" : tactic => `(tactic| (
  dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.inter, Strict2Mod.interInv, s2ModEq]
  repeat rw [PsNat2Cat_eqToHom₂_app]
  simp only [s2psnat_vcomp_app, s2psnat_id_app, s2psnat_whiskerL_app, s2psnat_whiskerR_app,
    s2fun_comp_obj, s2fun_comp_hom, s2fun_comp_hom2,
    s2fun_id_obj, s2fun_id_hom, s2fun_id_hom2]
))

local macro "s2_psnat_app_at" h:ident : tactic => `(tactic| (
  dsimp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.inter, Strict2Mod.interInv, s2ModEq] at $h:ident
  repeat rw [PsNat2Cat_eqToHom₂_app] at $h:ident
  simp only [s2psnat_vcomp_app, s2psnat_id_app, s2psnat_whiskerL_app, s2psnat_whiskerR_app,
    s2fun_comp_obj, s2fun_comp_hom, s2fun_comp_hom2,
    s2fun_id_obj, s2fun_id_hom, s2fun_id_hom2] at $h:ident
))

local macro "s2_eq_norm" B:term : tactic => `(tactic| (
  simp only [s2_hcomp_id_vcomp $B, s2_hcomp_id_eqToHom₂ $B,
    s2_hcomp_vcomp_id $B, s2_hcomp_eqToHom₂_id $B,
    ($B).vcomp_assoc, s2_eqToHom₂_vcomp_assoc $B, s2_eqToHom₂_vcomp_left $B,
    s2_eqToHom₂_eq_id $B, ($B).id_vcomp, ($B).vcomp_id]
))

private theorem s2_whiskerL_whiskerR {A B C D : Strict2Cat}
    (H : Strict2Functor C D) {G₁ G₂ : Strict2Functor B C}
    (θ : Strict2PsNat G₁ G₂) (F : Strict2Functor A B) :
    (θ.whiskerR F).whiskerL H = (θ.whiskerL H).whiskerR F := by
  refine Strict2PsNat.ext (fun _ => rfl) (fun _ => ?_)
  dsimp only [Strict2PsNat.whiskerL, Strict2PsNat.whiskerR]
  repeat erw [D.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc D]
  repeat erw [s2_eqToHom₂_vcomp_left D]
  rfl

private theorem s2_whiskerR_comp_functor {A B C D : Strict2Cat}
    {H₁ H₂ : Strict2Functor C D} (θ : Strict2PsNat H₁ H₂)
    (G : Strict2Functor B C) (F : Strict2Functor A B) :
    (θ.whiskerR G).whiskerR F = θ.whiskerR (G.comp F) := by
  refine Strict2PsNat.ext (fun _ => rfl) (fun _ => ?_)
  dsimp only [Strict2PsNat.whiskerR, Strict2Functor.comp]
  repeat erw [D.vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc D]
  repeat erw [s2_eqToHom₂_vcomp_left D]
  erw [s2_eqToHom₂_eq_id D, s2_eqToHom₂_eq_id D, D.id_vcomp, D.vcomp_id]

private theorem s2_psnat_natInv_naturality {A B : Strict2Cat}
    {F G : Strict2Functor A B} (α : Strict2PsNat F G)
    {a b : A.Obj} {f g : A.Hom a b} (φ : A.Hom2 f g) :
    B.vcomp (α.natInv g) (B.hcomp (G.mapHom2 φ) (B.id₂ (α.app a))) =
    B.vcomp (B.hcomp (B.id₂ (α.app b)) (F.mapHom2 φ)) (α.natInv f) := by
  have h1 := congrArg (fun m => B.vcomp (α.natInv g) (B.vcomp m (α.natInv f))) (α.nat_naturality φ)
  simp only [B.vcomp_assoc] at h1
  rw [α.nat_hom_inv, B.vcomp_id] at h1
  rw [← B.vcomp_assoc (α.natInv g) (α.natHom g), α.nat_inv_hom, B.id_vcomp] at h1
  exact h1.symm

private theorem s2_psnat_natInv_comp {A B : Strict2Cat}
    {F G : Strict2Functor A B} (α : Strict2PsNat F G)
    {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b) :
    α.natInv (A.comp₁ g f) =
    B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app c) (F.mapHom g) (F.mapHom f)).trans
        (congrArg (B.comp₁ (α.app c)) (F.map_comp₁ g f).symm)))
      (B.vcomp (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app b) (F.mapHom f)).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f))
            (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app a)) (G.map_comp₁ g f)).trans
              (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app a))))))) := by
  have hcomp := α.nat_comp g f
  let rhs :=
    B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app c) (F.mapHom g) (F.mapHom f)).trans
        (congrArg (B.comp₁ (α.app c)) (F.map_comp₁ g f).symm)))
      (B.vcomp (B.hcomp (α.natInv g) (B.id₂ (F.mapHom f)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app b) (F.mapHom f)).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f))
            (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app a)) (G.map_comp₁ g f)).trans
              (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app a)))))))
  have hcomp' : B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t (α.app a)) (G.map_comp₁ g f)).trans
        (B.assoc₁ (G.mapHom g) (G.mapHom f) (α.app a)))) (α.natHom (A.comp₁ g f)) =
      B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (α.natHom f))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom g) (α.app b) (F.mapHom f)))
          (B.vcomp (B.hcomp (α.natHom g) (B.id₂ (F.mapHom f)))
            (B.eqToHom₂ ((congrArg (B.comp₁ (α.app c)) (F.map_comp₁ g f)).trans
              (B.assoc₁ (α.app c) (F.mapHom g) (F.mapHom f)).symm)))) := by
    have h1 := congrArg (fun m => B.vcomp m (B.eqToHom₂ ((congrArg (B.comp₁ (α.app c)) (F.map_comp₁ g f)).trans
      (B.assoc₁ (α.app c) (F.mapHom g) (F.mapHom f)).symm))) hcomp
    simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_left B, s2_eqToHom₂_eq_id B, B.vcomp_id] at h1
    exact h1
  have hinv : B.vcomp rhs (α.natHom (A.comp₁ g f)) = B.id₂ _ := by
    dsimp only [rhs]
    simp only [B.vcomp_assoc]
    rw [hcomp']
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom g)) (α.natInv f)), B.interchange,
        B.id_vcomp, α.nat_inv_hom, B.hcomp_id, B.id_vcomp]
    rw [s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_eq_id B, B.id_vcomp]
    rw [← B.vcomp_assoc (B.hcomp (α.natInv g) _), B.interchange,
        α.nat_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp]
    rw [s2_eqToHom₂_vcomp_left B, s2_eqToHom₂_eq_id B]
  calc α.natInv (A.comp₁ g f)
      = B.vcomp (B.id₂ _) (α.natInv (A.comp₁ g f)) := (B.id_vcomp _).symm
    _ = B.vcomp (B.vcomp rhs (α.natHom (A.comp₁ g f))) (α.natInv (A.comp₁ g f)) := by rw [hinv]
    _ = B.vcomp rhs (B.vcomp (α.natHom (A.comp₁ g f)) (α.natInv (A.comp₁ g f))) := B.vcomp_assoc _ _ _
    _ = B.vcomp rhs (B.id₂ _) := by rw [α.nat_hom_inv]
    _ = rhs := B.vcomp_id _

private theorem s2_mod_natInv_naturality {A B : Strict2Cat}
    {F G : Strict2Functor A B} {α β : Strict2PsNat F G} (m : Strict2Mod α β)
    {a b : A.Obj} (f : A.Hom a b) :
    B.vcomp (B.hcomp (m.app b) (B.id₂ (F.mapHom f))) (α.natInv f) =
    B.vcomp (β.natInv f) (B.hcomp (B.id₂ (G.mapHom f)) (m.app a)) := by
  have h1 := congrArg (fun u => B.vcomp (β.natInv f) (B.vcomp u (α.natInv f))) (m.naturality f)
  simp only [B.vcomp_assoc] at h1
  rw [α.nat_hom_inv, B.vcomp_id] at h1
  rw [← B.vcomp_assoc (β.natInv f) (β.natHom f), β.nat_inv_hom, B.id_vcomp] at h1
  exact h1

/-- A `CubeSpec Δ z z''` comparing the composite of two edges `e' : Δ.E z'' z'` and
`e : Δ.E z' z` against a single edge `e₁₂ : Δ.E z'' z`, linked by
`σ c : (Δ.D c e').comp (Δ.D c e) ⇒ Δ.D c e₁₂`. -/
abbrev cubeCompSpec {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂)) :
    CubeSpec Δ z z'' where
  D₁ c := (Δ.D c e').comp (Δ.D c e)
  D₂ c := Δ.D c e₁₂
  σ := σ
  nat₁ {a b} F := ((F.nat e').whiskerR (Δ.D a e)).vcomp ((F.nat e).whiskerL (Δ.D b e'))
  nat₂ F := F.nat e₁₂
  m₁ {a b} {F₁ F₂} θ :=
    let P := PsNat2Cat (Δ.K a z) (Δ.K b z'')
    let fn2' := (F₂.nat e').whiskerR (Δ.D a e)
    let fn2  := (F₂.nat e).whiskerL (Δ.D b e')
    let fn1' := (F₁.nat e').whiskerR (Δ.D a e)
    let fn1  := (F₁.nat e).whiskerL (Δ.D b e')
    let tz   := (θ.app z).whiskerL ((Δ.D b e').comp (Δ.D b e))
    let tz'  := ((θ.app z').whiskerL (Δ.D b e')).whiskerR (Δ.D a e)
    let tz'' := (θ.app z'').whiskerR ((Δ.D a e').comp (Δ.D a e))
    let mE : P.Hom2 (P.comp₁ fn2 tz) (P.comp₁ tz' fn1) :=
      P.vcomp
        (s2ModEq ((Strict2PsNat.whiskerL_vcomp (Δ.D b e') ((θ.app z').whiskerR (Δ.D a e)) (F₁.nat e)).trans
          (congrArg (fun t => Strict2PsNat.vcomp t fn1) (s2_whiskerL_whiskerR (Δ.D b e') (θ.app z') (Δ.D a e)))))
        (P.vcomp ((θ.nat e).whiskerL (Δ.D b e'))
          (s2ModEq ((congrArg (Strict2PsNat.vcomp fn2) (s2_whiskerL_comp_functor (Δ.D b e') (Δ.D b e) (θ.app z))).trans
            (Strict2PsNat.whiskerL_vcomp (Δ.D b e') (F₂.nat e) ((θ.app z).whiskerL (Δ.D b e))).symm)))
    let mE' : P.Hom2 (P.comp₁ fn2' tz') (P.comp₁ tz'' fn1') :=
      P.vcomp
        (s2ModEq ((Strict2PsNat.whiskerR_vcomp ((θ.app z'').whiskerR (Δ.D a e')) (F₁.nat e') (Δ.D a e)).trans
          (congrArg (fun t => Strict2PsNat.vcomp t fn1') (s2_whiskerR_comp_functor (θ.app z'') (Δ.D a e') (Δ.D a e)))))
        (P.vcomp ((θ.nat e').whiskerR (Δ.D a e))
          (s2ModEq (Strict2PsNat.whiskerR_vcomp (F₂.nat e') ((θ.app z').whiskerL (Δ.D b e')) (Δ.D a e)).symm))
    P.vcomp (s2ModEq (P.assoc₁ tz'' fn1' fn1))
      (P.vcomp (P.hcomp mE' (P.id₂ fn1))
        (P.vcomp (s2ModEq (P.assoc₁ fn2' tz' fn1).symm)
          (P.vcomp (P.hcomp (P.id₂ fn2') mE)
            (s2ModEq (P.assoc₁ fn2' fn2 tz)))))
  m₂ θ := θ.nat e₁₂

/-- Identity prism `CubePhi` on `Diag1Cell.id Δ a` for `cubeCompSpec`. -/
def cubeCompPhiId {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    (a : Δ.Obj) :
    CubePhi (cubeCompSpec e' e e₁₂ σ) (Diag1Cell.id Δ a) :=
  let hNat1 : (cubeCompSpec e' e e₁₂ σ).nat₁ (Diag1Cell.id Δ a) =
      Strict2PsNat.id ((Δ.D a e').comp (Δ.D a e)) := by
    dsimp only [cubeCompSpec, Diag1Cell.id]
    erw [Strict2PsNat.whiskerR_id, Strict2PsNat.whiskerL_id, Strict2PsNat.vcomp_id]
    rfl
  let h : Strict2PsNat.vcomp (Strict2PsNat.id (Δ.D a e₁₂)) ((σ a).whiskerR (Strict2Functor.id (Δ.K a z))) =
          Strict2PsNat.vcomp ((σ a).whiskerL (Strict2Functor.id (Δ.K a z'')))
            ((cubeCompSpec e' e e₁₂ σ).nat₁ (Diag1Cell.id Δ a)) :=
    (Strict2PsNat.id_vcomp _).trans
      ((Strict2PsNat.vcomp_id _).symm.trans
        ((congrArg (fun (t : Strict2PsNat _ _) => t.vcomp (Strict2PsNat.id _))
          (s2_whiskerL_id_functor (σ a)).symm).trans
          (congrArg (Strict2PsNat.vcomp _) hNat1.symm)))
  s2ModEq h

/-- The middle interchanger swapping `((nat₁ F) ◁ G_{z''}) • ((nat₁ G) ▷ F_z)` into
`nat₁ (G.comp F)` via `Strict2Mod.interInv (G.nat e') (F.nat e)`. -/
def cubeCompSwap {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z)
    {a b c : Δ.Obj} (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b) :
    (PsNat2Cat (Δ.K a z) (Δ.K c z'')).Hom2
      ((PsNat2Cat (Δ.K a z) (Δ.K c z'')).comp₁
        ((((F.nat e').whiskerR (Δ.D a e)).vcomp ((F.nat e).whiskerL (Δ.D b e'))).whiskerL (G.app z''))
        ((((G.nat e').whiskerR (Δ.D b e)).vcomp ((G.nat e).whiskerL (Δ.D c e'))).whiskerR (F.app z)))
      ((((G.comp F).nat e').whiskerR (Δ.D a e)).vcomp (((G.comp F).nat e).whiskerL (Δ.D c e'))) :=
  let P := PsNat2Cat (Δ.K a z) (Δ.K c z'')
  let top  := ((F.nat e').whiskerL (G.app z'')).whiskerR (Δ.D a e)
  let m1L  := (F.nat e).whiskerL ((G.app z'').comp (Δ.D b e'))
  let m1R  := (G.nat e').whiskerR ((Δ.D b e).comp (F.app z))
  let m2L  := (G.nat e').whiskerR ((F.app z').comp (Δ.D a e))
  let m2R  := (F.nat e).whiskerL ((Δ.D c e').comp (G.app z'))
  let bot  := ((G.nat e).whiskerR (F.app z)).whiskerL (Δ.D c e')
  have hSrc :
      P.comp₁
        ((((F.nat e').whiskerR (Δ.D a e)).vcomp ((F.nat e).whiskerL (Δ.D b e'))).whiskerL (G.app z''))
        ((((G.nat e').whiskerR (Δ.D b e)).vcomp ((G.nat e).whiskerL (Δ.D c e'))).whiskerR (F.app z)) =
      P.comp₁ top (P.comp₁ (P.comp₁ m1L m1R) bot) :=
    (congr (congrArg Strict2PsNat.vcomp
      ((Strict2PsNat.whiskerL_vcomp (G.app z'') ((F.nat e').whiskerR (Δ.D a e)) ((F.nat e).whiskerL (Δ.D b e'))).trans
        (congr (congrArg Strict2PsNat.vcomp (s2_whiskerL_whiskerR (G.app z'') (F.nat e') (Δ.D a e)))
          (s2_whiskerL_comp_functor (G.app z'') (Δ.D b e') (F.nat e)).symm)))
      ((Strict2PsNat.whiskerR_vcomp ((G.nat e').whiskerR (Δ.D b e)) ((G.nat e).whiskerL (Δ.D c e')) (F.app z)).trans
        (congr (congrArg Strict2PsNat.vcomp (s2_whiskerR_comp_functor (G.nat e') (Δ.D b e) (F.app z)))
          (s2_whiskerL_whiskerR (Δ.D c e') (G.nat e) (F.app z)).symm))).trans
    ((Strict2PsNat.vcomp_assoc top m1L (m1R.vcomp bot)).trans
      (congrArg (Strict2PsNat.vcomp top) (Strict2PsNat.vcomp_assoc m1L m1R bot).symm))
  have hTgt :
      P.comp₁ top (P.comp₁ (P.comp₁ m2L m2R) bot) =
      (((G.comp F).nat e').whiskerR (Δ.D a e)).vcomp (((G.comp F).nat e).whiskerL (Δ.D c e')) :=
    ((Strict2PsNat.vcomp_assoc top (m2L.vcomp m2R) bot).symm.trans
      ((congrArg (fun t => t.vcomp bot) (Strict2PsNat.vcomp_assoc top m2L m2R).symm).trans
        (Strict2PsNat.vcomp_assoc (top.vcomp m2L) m2R bot))).trans
    (congr (congrArg Strict2PsNat.vcomp
      ((congrArg (Strict2PsNat.vcomp top) (s2_whiskerR_comp_functor (G.nat e') (F.app z') (Δ.D a e)).symm).trans
        (Strict2PsNat.whiskerR_vcomp ((F.nat e').whiskerL (G.app z'')) ((G.nat e').whiskerR (F.app z')) (Δ.D a e)).symm))
      ((congrArg (fun t => t.vcomp bot) (s2_whiskerL_comp_functor (Δ.D c e') (G.app z') (F.nat e))).trans
        (Strict2PsNat.whiskerL_vcomp (Δ.D c e') ((F.nat e).whiskerL (G.app z')) ((G.nat e).whiskerR (F.app z))).symm))
  P.vcomp (s2ModEq hTgt)
    (P.vcomp
      (P.hcomp (P.id₂ top) (P.hcomp (Strict2Mod.interInv (G.nat e') (F.nat e)) (P.id₂ bot)))
      (s2ModEq hSrc))

/-- Raw (pre-swap) composite prism on `G.comp F` for `cubeCompSpec`. -/
private def cubeCompRawPhiComp {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} {G : Diag1Cell Δ b c} {F : Diag1Cell Δ a b}
    (φG : CubePhi (cubeCompSpec e' e e₁₂ σ) G)
    (φF : CubePhi (cubeCompSpec e' e e₁₂ σ) F) :
    let S := cubeCompSpec e' e e₁₂ σ
    let P := PsNat2Cat (Δ.K a z) (Δ.K c z'')
    P.Hom2
      (P.comp₁ (S.nat₂ (G.comp F)) ((σ c).whiskerR ((G.app z).comp (F.app z))))
      (P.comp₁ ((σ a).whiskerL ((G.app z'').comp (F.app z'')))
        (P.comp₁ ((S.nat₁ F).whiskerL (G.app z'')) ((S.nat₁ G).whiskerR (F.app z)))) :=
  let S := cubeCompSpec e' e e₁₂ σ
  let P := PsNat2Cat (Δ.K a z) (Δ.K c z'')
  let sa : P.Hom (((G.app z'').comp (F.app z'')).comp (S.D₁ a)) (((G.app z'').comp (F.app z'')).comp (S.D₂ a)) :=
    (σ a).whiskerL ((G.app z'').comp (F.app z''))
  let sbm : P.Hom ((G.app z'').comp ((S.D₁ b).comp (F.app z))) ((G.app z'').comp ((S.D₂ b).comp (F.app z))) :=
    ((σ b).whiskerR (F.app z)).whiskerL (G.app z'')
  let sb : P.Hom ((S.D₁ c).comp ((G.app z).comp (F.app z))) ((S.D₂ c).comp ((G.app z).comp (F.app z))) :=
    (σ c).whiskerR ((G.app z).comp (F.app z))
  let fn1 := (S.nat₁ F).whiskerL (G.app z'')
  let fn2 := (S.nat₂ F).whiskerL (G.app z'')
  let gn1 := (S.nat₁ G).whiskerR (F.app z)
  let gn2 := (S.nat₂ G).whiskerR (F.app z)
  let pF_src : P.comp₁ fn2 sbm = ((S.nat₂ F).vcomp ((σ b).whiskerR (F.app z))).whiskerL (G.app z'') :=
    (Strict2PsNat.whiskerL_vcomp (G.app z'') (S.nat₂ F) ((σ b).whiskerR (F.app z))).symm
  let pF_tgt : (((σ a).whiskerL (F.app z'')).vcomp (S.nat₁ F)).whiskerL (G.app z'') = P.comp₁ sa fn1 :=
    (Strict2PsNat.whiskerL_vcomp (G.app z'') ((σ a).whiskerL (F.app z'')) (S.nat₁ F)).trans
      (congrArg (fun t => Strict2PsNat.vcomp t fn1) (s2_whiskerL_comp_functor (G.app z'') (F.app z'') (σ a)).symm)
  let φF' : P.Hom2 (P.comp₁ fn2 sbm) (P.comp₁ sa fn1) :=
    P.vcomp (s2ModEq pF_tgt) (P.vcomp (φF.whiskerL (G.app z'')) (s2ModEq pF_src))
  let pG_src : P.comp₁ gn2 sb = ((S.nat₂ G).vcomp ((σ c).whiskerR (G.app z))).whiskerR (F.app z) :=
    (Strict2PsNat.whiskerR_vcomp (S.nat₂ G) ((σ c).whiskerR (G.app z)) (F.app z)).symm
  let pG_tgt : (((σ b).whiskerL (G.app z'')).vcomp (S.nat₁ G)).whiskerR (F.app z) = P.comp₁ sbm gn1 :=
    Strict2PsNat.whiskerR_vcomp ((σ b).whiskerL (G.app z'')) (S.nat₁ G) (F.app z)
  let φG' : P.Hom2 (P.comp₁ gn2 sb) (P.comp₁ sbm gn1) :=
    P.vcomp (s2ModEq pG_tgt) (P.vcomp (φG.whiskerR (F.app z)) (s2ModEq pG_src))
  P.vcomp (s2ModEq (P.assoc₁ sa fn1 gn1))
    (P.vcomp (P.hcomp φF' (P.id₂ gn1))
      (P.vcomp (s2ModEq (P.assoc₁ fn2 sbm gn1).symm)
        (P.vcomp (P.hcomp (P.id₂ fn2) φG')
          (s2ModEq (P.assoc₁ fn2 gn2 sb)))))

/-- Composite prism `CubePhi` on `G.comp F` for `cubeCompSpec`. -/
def cubeCompPhiComp {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} {G : Diag1Cell Δ b c} {F : Diag1Cell Δ a b}
    (φG : CubePhi (cubeCompSpec e' e e₁₂ σ) G)
    (φF : CubePhi (cubeCompSpec e' e e₁₂ σ) F) :
    CubePhi (cubeCompSpec e' e e₁₂ σ) (G.comp F) :=
  let P := PsNat2Cat (Δ.K a z) (Δ.K c z'')
  P.vcomp
    (P.hcomp (P.id₂ ((σ a).whiskerL ((G.app z'').comp (F.app z'')))) (cubeCompSwap e' e G F))
    (cubeCompRawPhiComp e' e e₁₂ σ φG φF)

private theorem cubeCompPhi_cast {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj}
    {app : ∀ i : Δ.I, Strict2Functor (Δ.K a i) (Δ.K b i)}
    {nat₁ nat₂ : ∀ {i j : Δ.I} (k : Δ.E i j),
      Strict2PsNat ((Δ.D b k).comp (app j)) ((app i).comp (Δ.D a k))}
    (h : (⟨app, @nat₁⟩ : Diag1Cell Δ a b) = ⟨app, @nat₂⟩)
    (φ₁ : CubePhi (cubeCompSpec e' e e₁₂ σ) ⟨app, @nat₁⟩)
    (φ₂ : CubePhi (cubeCompSpec e' e e₁₂ σ) ⟨app, @nat₂⟩)
    (hpt : ∀ (x : (Δ.K a z).Obj),
      let hn : @nat₁ = @nat₂ := eq_of_heq (Diag1Cell.mk.inj h).2
      (Δ.K b z'').vcomp ((Δ.K b z'').eqToHom₂ (congrArg (fun (n : ∀ {i j : Δ.I} (k : Δ.E i j),
          Strict2PsNat ((Δ.D b k).comp (app j)) ((app i).comp (Δ.D a k))) =>
          (((σ a).whiskerL (app z'')).vcomp (((n e').whiskerR (Δ.D a e)).vcomp ((n e).whiskerL (Δ.D b e')))).app x) hn))
        ((Δ.K b z'').vcomp (φ₁.app x)
          ((Δ.K b z'').eqToHom₂ (congrArg (fun (n : ∀ {i j : Δ.I} (k : Δ.E i j),
            Strict2PsNat ((Δ.D b k).comp (app j)) ((app i).comp (Δ.D a k))) =>
            ((n e₁₂).vcomp ((σ b).whiskerR (app z))).app x) hn.symm))) =
      φ₂.app x) :
    h ▸ φ₁ = φ₂ := by
  have hn : @nat₁ = @nat₂ := eq_of_heq (Diag1Cell.mk.inj h).2
  cases hn
  refine Strict2Mod.ext fun x => ?_
  have h0 := hpt x
  dsimp only at h0
  erw [s2_eqToHom₂_eq_id (Δ.K b z''), s2_eqToHom₂_eq_id (Δ.K b z''),
    (Δ.K b z'').vcomp_id, (Δ.K b z'').id_vcomp] at h0
  exact h0

private theorem s2_cube_comp_idL_core (B : Strict2Cat) {a c d e1 e2 e3 : B.Obj}
    {f g : B.Hom a d} (α : B.Hom2 f g)
    {k : B.Hom c d} {m₂ m₄ m₅ : B.Hom a d}
    {u₁ u₂ u₃ u₄ : B.Hom a c} {id0 : B.Hom a a}
    {s0 : B.Hom e1 d} {r1 r2 : B.Hom a e1} {r3 : B.Hom e3 e1}
    {w1 w2 : B.Hom e2 e3} {w3 : B.Hom a e2}
    (hid : id0 = B.id₁ a)
    (pL1 : g = B.comp₁ s0 r2) (pL2 : m₂ = f)
    (sw1 : B.comp₁ r3 (B.comp₁ w2 w3) = r2) (sw2 : w1 = w2) (sw3 : r1 = B.comp₁ r3 (B.comp₁ w1 w3))
    (q1 : B.comp₁ m₄ id0 = B.comp₁ s0 r1) (q2 : g = m₄) (q3 : m₅ = f)
    (q4 : B.comp₁ k u₂ = B.comp₁ m₅ id0)
    (q6 : u₁ = u₂) (q7 : u₃ = u₁) (q8 : u₄ = u₃)
    (q10 : m₂ = B.comp₁ k u₄) :
    B.vcomp (B.eqToHom₂ pL1) (B.vcomp α (B.eqToHom₂ pL2)) =
      B.vcomp
        (B.hcomp (B.id₂ s0)
          (B.vcomp (B.eqToHom₂ sw1)
            (B.vcomp (B.hcomp (B.id₂ r3) (B.hcomp (B.eqToHom₂ sw2) (B.id₂ w3)))
              (B.eqToHom₂ sw3))))
        (B.vcomp (B.eqToHom₂ q1)
          (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ q2) (B.vcomp α (B.eqToHom₂ q3))) (B.id₂ id0))
            (B.vcomp (B.eqToHom₂ q4)
              (B.vcomp (B.hcomp (B.id₂ k) (B.vcomp (B.eqToHom₂ q6) (B.vcomp (B.eqToHom₂ q7) (B.eqToHom₂ q8))))
                (B.eqToHom₂ q10))))) := by
  cases hid; cases sw2; cases sw1; cases sw3
  cases pL1; cases pL2; cases q2; cases q3; cases q6; cases q7; cases q8
  s2_eq_norm B
  rw [B.hcomp_id, B.hcomp_id, B.hcomp_id, B.id_vcomp, s2_hcomp_id_right_eq B α]
  s2_eq_norm B
  rw [B.hcomp_id]
  s2_eq_norm B

theorem cubeCompPhiComp_idL {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} (F : Diag1Cell Δ a b)
    (φF : CubePhi (cubeCompSpec e' e e₁₂ σ) F) :
    (Diag1Cell.id_comp F).symm ▸ φF =
      cubeCompPhiComp e' e e₁₂ σ (cubeCompPhiId e' e e₁₂ σ b) φF := by
  refine cubeCompPhi_cast e' e e₁₂ σ (Diag1Cell.id_comp F).symm φF _ fun x => ?_
  let B := Δ.K b z''
  dsimp only [cubeCompPhiComp, cubeCompRawPhiComp, cubeCompSwap, cubeCompPhiId, CubePhi]
  s2_psnat_app
  simp only [diag1_id_app, diag1_id_nat, s2psnat_id_app]
  have hId0 : (((((Strict2PsNat.id (Δ.D b e')).whiskerR (Δ.D b e)).vcomp
      (Strict2PsNat.whiskerL (Δ.D b e') (Strict2PsNat.id (Δ.D b e)))).whiskerR (F.app z)).app x) =
      B.id₁ _ := by
    dsimp only [Strict2PsNat.vcomp, Strict2PsNat.whiskerR, Strict2PsNat.whiskerL, Strict2PsNat.id]
    erw [(Δ.D b e').map_id₁, B.id_comp₁]
    rfl
  exact s2_cube_comp_idL_core B (φF.app x) hId0 _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem s2_hcomp_assoc_l (B : Strict2Cat) {a b c d : B.Obj}
    {h₁ h₂ : B.Hom c d} {g₁ g₂ : B.Hom b c} {f₁ f₂ : B.Hom a b}
    (γ : B.Hom2 h₁ h₂) (β : B.Hom2 g₁ g₂) (α : B.Hom2 f₁ f₂) :
    B.hcomp γ (B.hcomp β α) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ h₂ g₂ f₂))
        (B.vcomp (B.hcomp (B.hcomp γ β) α) (B.eqToHom₂ (B.assoc₁ h₁ g₁ f₁).symm)) := by
  have h := B.hcomp_assoc γ β α
  have h1 := congrArg (fun t => B.vcomp t (B.eqToHom₂ (B.assoc₁ h₁ g₁ f₁).symm)) h
  simp only [B.vcomp_assoc] at h1
  rw [s2_eqToHom₂_vcomp_left B, s2_eqToHom₂_eq_id B, B.vcomp_id] at h1
  exact h1.symm

/-- Abstract 2×2 grid lemma in any strict 2-category `B` for `cubeCompCoh_vcomp`. -/
private theorem s2_vcomp_2x2_grid (B : Strict2Cat)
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
  s2_eq_norm B
  rw [s2_hcomp_assoc_r B (B.id₂ t2'') m1' (B.id₂ f1),
      s2_hcomp_assoc_r B m2' (B.id₂ t1') (B.id₂ f1),
      s2_hcomp_assoc_l B (B.id₂ f3') (B.id₂ t2') m1,
      s2_hcomp_assoc_l B (B.id₂ t2'') (B.id₂ f2') m1,
      s2_hcomp_assoc_r B m2' (B.id₂ f2) (B.id₂ t1z),
      s2_hcomp_assoc_r B (B.id₂ f3') m2 (B.id₂ t1z)]
  s2_eq_norm B
  rw [← B.vcomp_assoc (B.hcomp m2' (B.hcomp (B.id₂ t1') (B.id₂ f1))), B.interchange,
      B.hcomp_id, B.hcomp_id, B.vcomp_id, B.id_vcomp]
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ t2'') (B.id₂ f2')) m1), B.interchange,
      B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id]

private theorem s2_eqToHom₂_all (B : Strict2Cat) {a b c d : B.Obj}
    {f : B.Hom a b} {g : B.Hom c d}
    {u1 u2 : B.Hom a d}
    {v1 v2 v3 v4 : B.Hom b d} {w1 w2 w3 w4 : B.Hom a c}
    (p1 : B.comp₁ v4 f = u2) (p2a : v3 = v4) (p2b : v2 = v3) (p2c : v1 = v2)
    (p3 : B.comp₁ g w4 = B.comp₁ v1 f)
    (p4 : w3 = w4) (p5 : w2 = w3) (p6 : w1 = w2)
    (p7 : u1 = B.comp₁ g w1) (p8 : u1 = u2) :
    B.vcomp (B.eqToHom₂ p1)
      (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ p2a) (B.vcomp (B.eqToHom₂ p2b) (B.eqToHom₂ p2c))) (B.id₂ f))
        (B.vcomp (B.eqToHom₂ p3)
          (B.vcomp (B.hcomp (B.id₂ g) (B.vcomp (B.eqToHom₂ p4) (B.vcomp (B.eqToHom₂ p5) (B.eqToHom₂ p6))))
            (B.eqToHom₂ p7)))) = B.eqToHom₂ p8 := by
  cases p2a; cases p2b; cases p2c; cases p4; cases p5; cases p6; cases p1; cases p7
  s2_eq_norm B
  rw [B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id]

theorem cubeCompCoh_id {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} (F : Diag1Cell Δ a b)
    (φ : CubePhi (cubeCompSpec e' e e₁₂ σ) F) :
    CubeCoh (cubeCompSpec e' e e₁₂ σ) φ φ (Diag2Cell.id F) := by
  refine CubeCoh_id (cubeCompSpec e' e e₁₂ σ) F φ ?_ rfl
  refine Strict2Mod.ext fun x => ?_
  let B := Δ.K b z''
  dsimp only [cubeCompSpec, Diag2Cell.id]
  s2_psnat_app
  erw [(Δ.D b e').map_eqToHom₂]
  exact s2_eqToHom₂_all B _ _ _ _ _ _ _ _ _ _

private theorem s2_vcomp_2x2_grid_wrap (B : Strict2Cat)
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
  have h := s2_vcomp_2x2_grid B m2' m1' m2 m1
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _) (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
    (B.assoc₁ _ _ _) (B.assoc₁ _ _ _).symm
  s2_eq_norm B
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B] at h
  exact h

theorem cubeCompCoh_vcomp {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} {F₁ F₂ F₃ : Diag1Cell Δ a b}
    (φ₁ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₁)
    (φ₂ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₂)
    (φ₃ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₃)
    (θ₂ : Diag2Cell F₂ F₃) (θ₁ : Diag2Cell F₁ F₂)
    (h₂ : CubeCoh (cubeCompSpec e' e e₁₂ σ) φ₂ φ₃ θ₂)
    (h₁ : CubeCoh (cubeCompSpec e' e e₁₂ σ) φ₁ φ₂ θ₁) :
    CubeCoh (cubeCompSpec e' e e₁₂ σ) φ₁ φ₃ (θ₂.vcomp θ₁) := by
  refine CubeCoh_vcomp (cubeCompSpec e' e e₁₂ σ) φ₁ φ₂ φ₃ θ₂ θ₁ h₂ h₁ ?_ rfl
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
  s2_psnat_app
  repeat erw [PsNat2Cat_eqToHom₂_app]
  erw [hD2]
  repeat erw [s2_eqToHom₂_eq_id B]
  repeat erw [B.id_vcomp]
  repeat erw [B.vcomp_id]
  exact s2_vcomp_2x2_grid_wrap B
    ((θ₂.nat e').app ((Δ.D a e).mapObj x))
    ((θ₁.nat e').app ((Δ.D a e).mapObj x))
    ((Δ.D b e').mapHom2 ((θ₂.nat e).app x))
    ((Δ.D b e').mapHom2 ((θ₁.nat e).app x))
    ((Δ.D b e').map_comp₁ _ _).symm ((Δ.D b e').map_comp₁ _ _)
    ((Δ.D b e').map_comp₁ _ _).symm ((Δ.D b e').map_comp₁ _ _)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (congrArg (B.comp₁ _) (((Δ.D b e').comp (Δ.D b e)).map_comp₁ _ _)) rfl

/-- Abstract post-swap bridge in any strict 2-category `B`: given `CubeCoh` for `raw1`/`raw2`
with `m1_raw`, and swap compatibility `hSwap : m1_full • (sw2 ⊗ id t1z) = (id t1z'' ⊗ sw1) • m1_raw`,
deduce `CubeCoh` for `(id sa1 ⊗ sw1) • raw1` and `(id sa2 ⊗ sw2) • raw2` with `m1_full`. -/
private theorem s2_cube_post_swap (B : Strict2Cat)
    {u1 u2 w1 w2 v1 v2 y1 y2 : B.Obj}
    {r1_1 : B.Hom u1 v1} {r1_2 : B.Hom u2 v2}
    {n1_1 : B.Hom u1 v1} {n1_2 : B.Hom u2 v2}
    {n2_1 : B.Hom w1 y1} {n2_2 : B.Hom w2 y2}
    {sa1 : B.Hom v1 y1} {sa2 : B.Hom v2 y2}
    {sb1 : B.Hom u1 w1} {sb2 : B.Hom u2 w2}
    {t1z : B.Hom u1 u2} {t2z : B.Hom w1 w2}
    {t1z'' : B.Hom v1 v2} {t2z'' : B.Hom y1 y2}
    (raw1 : B.Hom2 (B.comp₁ n2_1 sb1) (B.comp₁ sa1 r1_1))
    (raw2 : B.Hom2 (B.comp₁ n2_2 sb2) (B.comp₁ sa2 r1_2))
    (sw1 : B.Hom2 r1_1 n1_1) (sw2 : B.Hom2 r1_2 n1_2)
    (m1_raw : B.Hom2 (B.comp₁ r1_2 t1z) (B.comp₁ t1z'' r1_1))
    (m1_full : B.Hom2 (B.comp₁ n1_2 t1z) (B.comp₁ t1z'' n1_1))
    (m2 : B.Hom2 (B.comp₁ n2_2 t2z) (B.comp₁ t2z'' n2_1))
    (iA : B.Hom2 (B.comp₁ t2z'' sa1) (B.comp₁ sa2 t1z''))
    (iB : B.Hom2 (B.comp₁ sb2 t1z) (B.comp₁ t2z sb1))
    (hSwap : B.vcomp m1_full (B.hcomp sw2 (B.id₂ t1z)) =
      B.vcomp (B.hcomp (B.id₂ t1z'') sw1) m1_raw)
    (hRaw :
      B.vcomp (B.hcomp (B.id₂ sa2) m1_raw)
        (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 r1_2 t1z))
          (B.vcomp (B.hcomp raw2 (B.id₂ t1z))
            (B.eqToHom₂ (B.assoc₁ n2_2 sb2 t1z).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 t1z'' r1_1))
        (B.vcomp (B.hcomp iA (B.id₂ r1_1))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z'' sa1 r1_1).symm)
            (B.vcomp (B.hcomp (B.id₂ t2z'') raw1)
              (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z'' n2_1 sb1))
                (B.vcomp (B.hcomp m2 (B.id₂ sb1))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ n2_2 t2z sb1).symm)
                    (B.hcomp (B.id₂ n2_2) iB)))))))) :
    B.vcomp (B.hcomp (B.id₂ sa2) m1_full)
      (B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 n1_2 t1z))
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp (B.id₂ sa2) sw2) raw2) (B.id₂ t1z))
          (B.eqToHom₂ (B.assoc₁ n2_2 sb2 t1z).symm))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ sa2 t1z'' n1_1))
      (B.vcomp (B.hcomp iA (B.id₂ n1_1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z'' sa1 n1_1).symm)
          (B.vcomp (B.hcomp (B.id₂ t2z'') (B.vcomp (B.hcomp (B.id₂ sa1) sw1) raw1))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ t2z'' n2_1 sb1))
              (B.vcomp (B.hcomp m2 (B.id₂ sb1))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ n2_2 t2z sb1).symm)
                  (B.hcomp (B.id₂ n2_2) iB))))))) := by
  rw [s2_hcomp_vcomp_id B, s2_hcomp_assoc_r B (B.id₂ sa2) sw2 (B.id₂ t1z)]
  rw [s2_hcomp_id_vcomp B, s2_hcomp_assoc_l B (B.id₂ t2z'') (B.id₂ sa1) sw1]
  s2_eq_norm B
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ sa2) m1_full) (B.hcomp (B.id₂ sa2) (B.hcomp sw2 (B.id₂ t1z))),
      B.interchange, B.id_vcomp, hSwap, s2_hcomp_id_vcomp B]
  have hR : B.vcomp (B.hcomp iA (B.id₂ n1_1)) (B.hcomp (B.hcomp (B.id₂ t2z'') (B.id₂ sa1)) sw1) =
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ sa2 t1z'')) sw1) (B.hcomp iA (B.id₂ r1_1)) := by
    rw [B.hcomp_id, B.interchange, B.vcomp_id, B.id_vcomp, B.interchange, B.id_vcomp, B.vcomp_id]
  rw [← B.vcomp_assoc (B.hcomp iA (B.id₂ n1_1)) (B.hcomp (B.hcomp (B.id₂ t2z'') (B.id₂ sa1)) sw1),
      hR, ← B.hcomp_id sa2 t1z'', s2_hcomp_assoc_r B (B.id₂ sa2) (B.id₂ t1z'') sw1]
  s2_eq_norm B
  refine congrArg (fun m => B.vcomp (B.hcomp (B.id₂ sa2) (B.hcomp (B.id₂ t1z'') sw1)) m) ?_
  exact hRaw

/-- Naturality square for `α.natInv` and `α.natHom` on any 2-cell `φ : a₂ • b₁ ⇒ b₂ • a₁`. -/
private theorem s2_psnat_natInv_square {A B : Strict2Cat}
    {F G : Strict2Functor A B} (α : Strict2PsNat F G)
    {x0 x1 x2 x3 : A.Obj}
    {b1 : A.Hom x0 x1} {a2 : A.Hom x1 x3} {a1 : A.Hom x0 x2} {b2 : A.Hom x2 x3}
    (φ : A.Hom2 (A.comp₁ a2 b1) (A.comp₁ b2 a1)) :
    B.vcomp (B.hcomp (α.natHom b2) (B.id₂ (F.mapHom a1)))
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (α.app x3) (F.mapHom b2) (F.mapHom a1)).symm)
        (B.vcomp (B.hcomp (B.id₂ (α.app x3))
          (B.vcomp (B.eqToHom₂ (F.map_comp₁ b2 a1))
            (B.vcomp (F.mapHom2 φ) (B.eqToHom₂ (F.map_comp₁ a2 b1).symm))))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (α.app x3) (F.mapHom a2) (F.mapHom b1)))
            (B.hcomp (α.natInv a2) (B.id₂ (F.mapHom b1)))))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom b2) (α.app x2) (F.mapHom a1)).symm)
      (B.vcomp (B.hcomp (B.id₂ (G.mapHom b2)) (α.natInv a1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom b2) (G.mapHom a1) (α.app x0)))
          (B.vcomp (B.hcomp
            (B.vcomp (B.eqToHom₂ (G.map_comp₁ b2 a1))
              (B.vcomp (G.mapHom2 φ) (B.eqToHom₂ (G.map_comp₁ a2 b1).symm)))
            (B.id₂ (α.app x0)))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom a2) (G.mapHom b1) (α.app x0)).symm)
              (B.vcomp (B.hcomp (B.id₂ (G.mapHom a2)) (α.natHom b1))
                (B.eqToHom₂ (B.assoc₁ (G.mapHom a2) (α.app x1) (F.mapHom b1)))))))) := by
  have hnat := α.nat_naturality φ
  have hc1 := α.nat_comp b2 a1
  have hc2 := α.nat_comp a2 b1
  have h1 := congrArg (fun m =>
    B.vcomp (B.hcomp (B.id₂ (G.mapHom b2)) (α.natInv a1))
      (B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x0)) (G.map_comp₁ b2 a1)).trans
          (B.assoc₁ (G.mapHom b2) (G.mapHom a1) (α.app x0))))
        (B.vcomp m
          (B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app x3) (F.mapHom a2) (F.mapHom b1)).trans
              (congrArg (B.comp₁ (α.app x3)) (F.map_comp₁ a2 b1).symm)))
            (B.hcomp (α.natInv a2) (B.id₂ (F.mapHom b1))))))) hnat
  have hL :
      B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x0)) (G.map_comp₁ b2 a1)).trans
          (B.assoc₁ (G.mapHom b2) (G.mapHom a1) (α.app x0))))
        (α.natHom (A.comp₁ b2 a1)) =
      B.vcomp (B.hcomp (B.id₂ (G.mapHom b2)) (α.natHom a1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom b2) (α.app x2) (F.mapHom a1)))
          (B.vcomp (B.hcomp (α.natHom b2) (B.id₂ (F.mapHom a1)))
            (B.eqToHom₂ ((B.assoc₁ (α.app x3) (F.mapHom b2) (F.mapHom a1)).trans
              (congrArg (B.comp₁ (α.app x3)) (F.map_comp₁ b2 a1).symm)).symm))) := by
    have h := congrArg (fun m => B.vcomp m
      (B.eqToHom₂ ((B.assoc₁ (α.app x3) (F.mapHom b2) (F.mapHom a1)).trans
        (congrArg (B.comp₁ (α.app x3)) (F.map_comp₁ b2 a1).symm)).symm)) hc1
    simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_left B, s2_eqToHom₂_eq_id B, B.vcomp_id] at h
    exact h
  have hR :
      B.vcomp (α.natHom (A.comp₁ a2 b1))
        (B.eqToHom₂ ((B.assoc₁ (α.app x3) (F.mapHom a2) (F.mapHom b1)).trans
          (congrArg (B.comp₁ (α.app x3)) (F.map_comp₁ a2 b1).symm))) =
      B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x0)) (G.map_comp₁ a2 b1)).trans
          (B.assoc₁ (G.mapHom a2) (G.mapHom b1) (α.app x0))).symm)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom a2)) (α.natHom b1))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom a2) (α.app x1) (F.mapHom b1)))
            (B.hcomp (α.natHom a2) (B.id₂ (F.mapHom b1))))) := by
    have h := congrArg (fun m => B.vcomp
      (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x0)) (G.map_comp₁ a2 b1)).trans
        (B.assoc₁ (G.mapHom a2) (G.mapHom b1) (α.app x0))).symm) m) hc2
    simp only [s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_eq_id B, B.id_vcomp] at h
    exact h
  simp only [B.vcomp_assoc] at h1
  rw [← B.vcomp_assoc (B.eqToHom₂ _) (α.natHom (A.comp₁ b2 a1)), hL] at h1
  rw [← B.vcomp_assoc (α.natHom (A.comp₁ a2 b1)) (B.eqToHom₂ _), hR] at h1
  simp only [B.vcomp_assoc] at h1
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom b2)) (α.natInv a1)) (B.hcomp (B.id₂ (G.mapHom b2)) (α.natHom a1)),
      B.interchange, B.id_vcomp, α.nat_inv_hom, B.hcomp_id, B.id_vcomp] at h1
  rw [B.interchange (α.natHom a2) (α.natInv a2) (B.id₂ (F.mapHom b1)) (B.id₂ (F.mapHom b1)),
      α.nat_hom_inv, B.id_vcomp, B.hcomp_id, B.vcomp_id] at h1
  have h2 := congrArg (fun m => B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom b2) (α.app x2) (F.mapHom a1)).symm) m) h1
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B,
    s2_eqToHom₂_eq_id B, B.id_vcomp] at h2 ⊢
  exact h2

/-- Disjoint 2-swap interchange in `B : Strict2Cat`. -/
private theorem s2_disjoint_swaps (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 : B.Obj}
    {a1 : B.Hom x5 x6} {a2 : B.Hom x3 x5}
    {c1 : B.Hom x4 x6} {c2 : B.Hom x3 x4}
    {d1 : B.Hom x1 x3} {d2 : B.Hom x0 x1}
    {e1 : B.Hom x2 x3} {e2 : B.Hom x0 x2}
    (swL : B.Hom2 (B.comp₁ a1 a2) (B.comp₁ c1 c2))
    (swR : B.Hom2 (B.comp₁ d1 d2) (B.comp₁ e1 e2))
    {s1 s2 : B.Hom x0 x6}
    (p1 : B.comp₁ c1 (B.comp₁ c2 (B.comp₁ e1 e2)) = s2)
    (p2 : B.comp₁ (B.comp₁ c1 c2) (B.comp₁ d1 d2) = B.comp₁ c1 (B.comp₁ c2 (B.comp₁ d1 d2)))
    (p3 : s1 = B.comp₁ (B.comp₁ a1 a2) (B.comp₁ d1 d2))
    (q1 : B.comp₁ (B.comp₁ c1 c2) (B.comp₁ e1 e2) = s2)
    (q2 : B.comp₁ a1 (B.comp₁ a2 (B.comp₁ e1 e2)) = B.comp₁ (B.comp₁ a1 a2) (B.comp₁ e1 e2))
    (q3 : s1 = B.comp₁ a1 (B.comp₁ a2 (B.comp₁ d1 d2))) :
    B.vcomp (B.eqToHom₂ p1)
      (B.vcomp (B.hcomp (B.id₂ c1) (B.hcomp (B.id₂ c2) swR))
        (B.vcomp (B.eqToHom₂ p2)
          (B.vcomp (B.hcomp swL (B.id₂ (B.comp₁ d1 d2)))
            (B.eqToHom₂ p3)))) =
    B.vcomp (B.eqToHom₂ q1)
      (B.vcomp (B.hcomp swL (B.id₂ (B.comp₁ e1 e2)))
        (B.vcomp (B.eqToHom₂ q2)
          (B.vcomp (B.hcomp (B.id₂ a1) (B.hcomp (B.id₂ a2) swR))
            (B.eqToHom₂ q3)))) := by
  cases q1; cases p3
  rw [s2_hcomp_assoc_l B (B.id₂ c1) (B.id₂ c2) swR,
      s2_hcomp_assoc_l B (B.id₂ a1) (B.id₂ a2) swR,
      B.hcomp_id c1 c2, B.hcomp_id a1 a2]
  s2_eq_norm B
  rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]

/-- Abstract swap-associativity lemma in `B : Strict2Cat` for `cubeCompSwap`. -/
private theorem s2_cubeCompSwap_assoc (B : Strict2Cat)
    {x0 x1 x3 x4 x5 x6 x7 x8 x9 x10 : B.Obj}
    {t : B.Hom x9 x10} {b : B.Hom x0 x1}
    {a1 : B.Hom x8 x9} {a2 : B.Hom x5 x8}
    {c1 : B.Hom x7 x9} {c2 : B.Hom x5 x7}
    {d1 : B.Hom x3 x5} {d2 : B.Hom x1 x3}
    {e1 : B.Hom x4 x5} {e2 : B.Hom x1 x4}
    {g1 : B.Hom x6 x7} {g2 : B.Hom x4 x6}
    (swGF_H : B.Hom2 (B.comp₁ a1 a2) (B.comp₁ c1 c2))
    (swH_g  : B.Hom2 (B.comp₁ d1 d2) (B.comp₁ e1 e2))
    (swH_Gf : B.Hom2 (B.comp₁ c2 e1) (B.comp₁ g1 g2)) :
    B.vcomp
      (B.hcomp (B.id₂ t)
        (B.hcomp (B.id₂ c1)
          (B.vcomp (B.hcomp swH_Gf (B.id₂ (B.comp₁ e2 b)))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ c2 e1 (B.comp₁ e2 b)).symm)
              (B.hcomp (B.id₂ c2)
                (B.vcomp (B.eqToHom₂ (B.assoc₁ e1 e2 b))
                  (B.vcomp (B.hcomp swH_g (B.id₂ b))
                    (B.eqToHom₂ (B.assoc₁ d1 d2 b).symm))))))))
      (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ t) (B.assoc₁ c1 c2 (B.comp₁ d1 (B.comp₁ d2 b)))))
        (B.hcomp (B.id₂ t) (B.hcomp swGF_H (B.id₂ (B.comp₁ d1 (B.comp₁ d2 b)))))) =
    B.vcomp
      (B.hcomp (B.id₂ t)
        (B.hcomp (B.id₂ c1)
          (B.hcomp swH_Gf (B.id₂ (B.comp₁ e2 b)))))
      (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ t) ((B.assoc₁ c1 c2 (B.comp₁ e1 (B.comp₁ e2 b))).trans
          (congrArg (B.comp₁ c1) (B.assoc₁ c2 e1 (B.comp₁ e2 b)).symm))))
        (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp swGF_H (B.id₂ (B.comp₁ e1 (B.comp₁ e2 b)))))
          (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ t) (B.assoc₁ a1 a2 (B.comp₁ e1 (B.comp₁ e2 b))).symm))
            (B.vcomp
              (B.hcomp (B.id₂ t)
                (B.hcomp (B.id₂ a1)
                  (B.hcomp (B.id₂ a2)
                    (B.vcomp (B.eqToHom₂ (B.assoc₁ e1 e2 b))
                      (B.vcomp (B.hcomp swH_g (B.id₂ b))
                        (B.eqToHom₂ (B.assoc₁ d1 d2 b).symm))))))
              (B.eqToHom₂ (congrArg (B.comp₁ t) (B.assoc₁ a1 a2 (B.comp₁ d1 (B.comp₁ d2 b))))))))) := by
  s2_eq_norm B
  congr 1
  have hInner := s2_disjoint_swaps B swGF_H
    (B.vcomp (B.eqToHom₂ (B.assoc₁ e1 e2 b))
      (B.vcomp (B.hcomp swH_g (B.id₂ b)) (B.eqToHom₂ (B.assoc₁ d1 d2 b).symm)))
    rfl (B.assoc₁ c1 c2 (B.comp₁ d1 (B.comp₁ d2 b))) rfl
    (B.assoc₁ c1 c2 (B.comp₁ e1 (B.comp₁ e2 b))) (B.assoc₁ a1 a2 (B.comp₁ e1 (B.comp₁ e2 b))).symm
    (B.assoc₁ a1 a2 (B.comp₁ d1 (B.comp₁ d2 b)))
  have hT := congrArg (B.hcomp (B.id₂ t)) hInner
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B,
    s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id] at hT
  have hT' := congrArg (fun m => B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ t) (congrArg (B.comp₁ c1) (B.assoc₁ c2 e1 (B.comp₁ e2 b)).symm))) m) hT
  simp only [s2_eqToHom₂_vcomp_assoc B] at hT'
  simpa only [B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B,
    s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id] using hT'

/-- Wrapper around `s2_cubeCompSwap_assoc` that absorbs unexpanded functorial `map_comp₁` equalities. -/
private theorem s2_cubeCompSwap_assoc_wrap (B : Strict2Cat)
    {x0 x1 x3 x4 x5 x6 x7 x8 x9 x10 : B.Obj}
    {t : B.Hom x9 x10} {b0 : B.Hom x0 x1}
    {a1 : B.Hom x8 x9} {a2 : B.Hom x5 x8}
    {c1 : B.Hom x7 x9} {c2 : B.Hom x5 x7}
    {d1 : B.Hom x3 x5} {d2 : B.Hom x1 x3}
    {e1 : B.Hom x4 x5} {e2 : B.Hom x1 x4}
    {g1 : B.Hom x6 x7} {g2 : B.Hom x4 x6}
    {u_tc1 : B.Hom x7 x10} {u_ta1 : B.Hom x8 x10}
    {u_e2b : B.Hom x0 x4} {u_d2b : B.Hom x0 x3}
    {u_a12 u_c12 : B.Hom x5 x9}
    (swGF_raw : B.Hom2 u_a12 u_c12)
    (swH_g'  : B.Hom2 (B.comp₁ d1 d2) (B.comp₁ e1 e2))
    (swH_Gf' : B.Hom2 (B.comp₁ c2 e1) (B.comp₁ g1 g2))
    (htc1 : u_tc1 = B.comp₁ t c1) (hta1 : u_ta1 = B.comp₁ t a1)
    (he2b : u_e2b = B.comp₁ e2 b0) (hd2b : u_d2b = B.comp₁ d2 b0)
    (ha12 : B.comp₁ a1 a2 = u_a12) (hc12 : u_c12 = B.comp₁ c1 c2)
    {s1 s2 : B.Hom x0 x10}
    {pL1 : B.comp₁ u_tc1 (B.comp₁ (B.comp₁ (B.comp₁ g1 g2) e2) b0) = s2}
    {pL2 pL3 : _}
    {pL4 : s1 = B.comp₁ (B.comp₁ t (B.comp₁ u_a12 d1)) u_d2b}
    {pR1 : B.comp₁ t (B.comp₁ (B.comp₁ c1 (B.comp₁ g1 g2)) u_e2b) = s2}
    {pR2 pR3 : _}
    {pR4 : s1 = B.comp₁ u_ta1 (B.comp₁ a2 (B.comp₁ (B.comp₁ d1 d2) b0))} :
    B.vcomp (B.eqToHom₂ pL1)
      (B.vcomp (B.hcomp (B.id₂ u_tc1) (B.hcomp (B.hcomp swH_Gf' (B.id₂ e2)) (B.id₂ b0)))
        (B.vcomp (B.eqToHom₂ pL2)
          (B.vcomp (B.hcomp (B.id₂ u_tc1) (B.hcomp (B.hcomp (B.id₂ c2) swH_g') (B.id₂ b0)))
            (B.vcomp (B.eqToHom₂ pL3)
              (B.vcomp (B.hcomp (B.hcomp (B.id₂ t) (B.hcomp swGF_raw (B.id₂ d1))) (B.id₂ u_d2b))
                (B.eqToHom₂ pL4)))))) =
    B.vcomp (B.eqToHom₂ pR1)
      (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp (B.hcomp (B.id₂ c1) swH_Gf') (B.id₂ u_e2b)))
        (B.vcomp (B.eqToHom₂ pR2)
          (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp (B.hcomp swGF_raw (B.id₂ e1)) (B.id₂ u_e2b)))
            (B.vcomp (B.eqToHom₂ pR3)
              (B.vcomp (B.hcomp (B.id₂ u_ta1) (B.hcomp (B.id₂ a2) (B.hcomp swH_g' (B.id₂ b0))))
                (B.eqToHom₂ pR4)))))) := by
  cases htc1; cases hta1; cases he2b; cases hd2b; cases ha12; cases hc12
  have hMain := s2_cubeCompSwap_assoc B (t := t) (b := b0) swGF_raw swH_g' swH_Gf'
  have hL :
      B.vcomp (B.eqToHom₂ pL1)
        (B.vcomp (B.hcomp (B.id₂ (B.comp₁ t c1)) (B.hcomp (B.hcomp swH_Gf' (B.id₂ e2)) (B.id₂ b0)))
          (B.vcomp (B.eqToHom₂ pL2)
            (B.vcomp (B.hcomp (B.id₂ (B.comp₁ t c1)) (B.hcomp (B.hcomp (B.id₂ c2) swH_g') (B.id₂ b0)))
              (B.vcomp (B.eqToHom₂ pL3)
                (B.vcomp (B.hcomp (B.hcomp (B.id₂ t) (B.hcomp swGF_raw (B.id₂ d1))) (B.id₂ (B.comp₁ d2 b0)))
                  (B.eqToHom₂ pL4)))))) =
      B.vcomp (B.eqToHom₂ ((B.assoc₁ t c1 (B.comp₁ (B.comp₁ g1 g2) (B.comp₁ e2 b0))).symm.trans
            ((congrArg (B.comp₁ (B.comp₁ t c1)) (B.assoc₁ (B.comp₁ g1 g2) e2 b0).symm).trans pL1)))
        (B.vcomp
          (B.vcomp
            (B.hcomp (B.id₂ t)
              (B.hcomp (B.id₂ c1)
                (B.vcomp (B.hcomp swH_Gf' (B.id₂ (B.comp₁ e2 b0)))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ c2 e1 (B.comp₁ e2 b0)).symm)
                    (B.hcomp (B.id₂ c2)
                      (B.vcomp (B.eqToHom₂ (B.assoc₁ e1 e2 b0))
                        (B.vcomp (B.hcomp swH_g' (B.id₂ b0))
                          (B.eqToHom₂ (B.assoc₁ d1 d2 b0).symm))))))))
            (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ t) (B.assoc₁ c1 c2 (B.comp₁ d1 (B.comp₁ d2 b0)))))
              (B.hcomp (B.id₂ t) (B.hcomp swGF_raw (B.id₂ (B.comp₁ d1 (B.comp₁ d2 b0)))))))
          (B.eqToHom₂ (pL4.trans ((B.assoc₁ t (B.comp₁ (B.comp₁ a1 a2) d1) (B.comp₁ d2 b0)).trans
            (congrArg (B.comp₁ t) (B.assoc₁ (B.comp₁ a1 a2) d1 (B.comp₁ d2 b0))))))) := by
    rw [← B.hcomp_id t c1,
        s2_hcomp_assoc_r B (B.id₂ t) (B.id₂ c1) (B.hcomp (B.hcomp swH_Gf' (B.id₂ e2)) (B.id₂ b0)),
        s2_hcomp_assoc_r B swH_Gf' (B.id₂ e2) (B.id₂ b0), B.hcomp_id e2 b0,
        s2_hcomp_assoc_r B (B.id₂ t) (B.id₂ c1) (B.hcomp (B.hcomp (B.id₂ c2) swH_g') (B.id₂ b0)),
        s2_hcomp_assoc_r B (B.id₂ c2) swH_g' (B.id₂ b0),
        s2_hcomp_assoc_r B (B.id₂ t) (B.hcomp swGF_raw (B.id₂ d1)) (B.id₂ (B.comp₁ d2 b0)),
        s2_hcomp_assoc_r B swGF_raw (B.id₂ d1) (B.id₂ (B.comp₁ d2 b0)),
        B.hcomp_id d1 (B.comp₁ d2 b0)]
    s2_eq_norm B
  have hR :
      B.vcomp (B.eqToHom₂ pR1)
        (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp (B.hcomp (B.id₂ c1) swH_Gf') (B.id₂ (B.comp₁ e2 b0))))
          (B.vcomp (B.eqToHom₂ pR2)
            (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp (B.hcomp swGF_raw (B.id₂ e1)) (B.id₂ (B.comp₁ e2 b0))))
              (B.vcomp (B.eqToHom₂ pR3)
                (B.vcomp (B.hcomp (B.id₂ (B.comp₁ t a1)) (B.hcomp (B.id₂ a2) (B.hcomp swH_g' (B.id₂ b0))))
                  (B.eqToHom₂ pR4)))))) =
      B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ t) (B.assoc₁ c1 (B.comp₁ g1 g2) (B.comp₁ e2 b0)).symm).trans pR1))
        (B.vcomp
          (B.vcomp
            (B.hcomp (B.id₂ t)
              (B.hcomp (B.id₂ c1)
                (B.hcomp swH_Gf' (B.id₂ (B.comp₁ e2 b0)))))
            (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ t) ((B.assoc₁ c1 c2 (B.comp₁ e1 (B.comp₁ e2 b0))).trans
                (congrArg (B.comp₁ c1) (B.assoc₁ c2 e1 (B.comp₁ e2 b0)).symm))))
              (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp swGF_raw (B.id₂ (B.comp₁ e1 (B.comp₁ e2 b0)))))
                (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ t) (B.assoc₁ a1 a2 (B.comp₁ e1 (B.comp₁ e2 b0))).symm))
                  (B.vcomp
                    (B.hcomp (B.id₂ t)
                      (B.hcomp (B.id₂ a1)
                        (B.hcomp (B.id₂ a2)
                          (B.vcomp (B.eqToHom₂ (B.assoc₁ e1 e2 b0))
                            (B.vcomp (B.hcomp swH_g' (B.id₂ b0))
                              (B.eqToHom₂ (B.assoc₁ d1 d2 b0).symm))))))
                    (B.eqToHom₂ (congrArg (B.comp₁ t) (B.assoc₁ a1 a2 (B.comp₁ d1 (B.comp₁ d2 b0))))))))))
          (B.eqToHom₂ (pR4.trans ((B.assoc₁ t a1 (B.comp₁ a2 (B.comp₁ (B.comp₁ d1 d2) b0))).trans
            (congrArg (B.comp₁ t) ((B.assoc₁ a1 a2 (B.comp₁ (B.comp₁ d1 d2) b0)).symm.trans
              (congrArg (B.comp₁ (B.comp₁ a1 a2)) (B.assoc₁ d1 d2 b0)))))))) := by
    rw [s2_hcomp_assoc_r B (B.id₂ c1) swH_Gf' (B.id₂ (B.comp₁ e2 b0)),
        s2_hcomp_assoc_r B swGF_raw (B.id₂ e1) (B.id₂ (B.comp₁ e2 b0)),
        B.hcomp_id e1 (B.comp₁ e2 b0),
        ← B.hcomp_id t a1,
        s2_hcomp_assoc_r B (B.id₂ t) (B.id₂ a1) (B.hcomp (B.id₂ a2) (B.hcomp swH_g' (B.id₂ b0)))]
    s2_eq_norm B
  rw [hL, hR, hMain]

/-- Abstract bridge absorbing the 5-step `s2_psnat_natInv_comp` expansion and stacked `eqToHom₂`s. -/
private theorem s2_cubeCompSwap_assoc_bridge (B : Strict2Cat)
    {x0 x1 x3 x4 x5 x6 x7 x8 x9 x10 : B.Obj}
    {t : B.Hom x9 x10} {b0 : B.Hom x0 x1}
    {a1 : B.Hom x8 x9} {a2 : B.Hom x5 x8}
    {c1 : B.Hom x7 x9} {c2 : B.Hom x5 x7}
    {d1 : B.Hom x3 x5} {d2 : B.Hom x1 x3}
    {e1 : B.Hom x4 x5} {e2 : B.Hom x1 x4}
    {g1 : B.Hom x6 x7} {g2 : B.Hom x4 x6}
    {u_tc1 : B.Hom x7 x10} {u_ta1 : B.Hom x8 x10}
    {u_e2b : B.Hom x0 x4} {u_d2b : B.Hom x0 x3}
    {u_a12 u_c12 : B.Hom x5 x9} {u_src : B.Hom x3 x10}
    (swGF_raw : B.Hom2 u_a12 u_c12)
    (swH_g'  : B.Hom2 (B.comp₁ d1 d2) (B.comp₁ e1 e2))
    (swH_Gf' : B.Hom2 (B.comp₁ c2 e1) (B.comp₁ g1 g2))
    (htc1 : u_tc1 = B.comp₁ t c1) (hta1 : u_ta1 = B.comp₁ t a1)
    (he2b : u_e2b = B.comp₁ e2 b0) (hd2b : u_d2b = B.comp₁ d2 b0)
    (ha12 : B.comp₁ a1 a2 = u_a12) (hc12 : u_c12 = B.comp₁ c1 c2)
    {s2 mL1 mL2 mR1 mR2 mR4 mR5 : B.Hom x0 x10}
    {mTop1 : B.Hom x3 x10}
    {mQ1 mQ2 : B.Hom x1 x7}
    {q1 : B.comp₁ (B.comp₁ g1 g2) e2 = mQ1}
    {q2 : B.comp₁ c2 (B.comp₁ e1 e2) = B.comp₁ (B.comp₁ c2 e1) e2}
    {q3 : mQ2 = B.comp₁ c2 (B.comp₁ d1 d2)}
    {pL0a : mL1 = s2} {pL0b : B.comp₁ u_tc1 (B.comp₁ mQ1 b0) = mL1}
    {pL1a : mL2 = B.comp₁ u_tc1 (B.comp₁ mQ2 b0)}
    {pL1b : B.comp₁ (B.comp₁ t (B.comp₁ u_c12 d1)) u_d2b = mL2}
    {pL2a : B.comp₁ mTop1 u_d2b = B.comp₁ (B.comp₁ t (B.comp₁ u_a12 d1)) u_d2b}
    {pL2b : u_src = mTop1}
    {pR0a : mR1 = s2} {pR0b : B.comp₁ t (B.comp₁ (B.comp₁ c1 (B.comp₁ g1 g2)) u_e2b) = mR1}
    {pR1 : B.comp₁ t (B.comp₁ (B.comp₁ u_c12 e1) u_e2b) = B.comp₁ t (B.comp₁ (B.comp₁ c1 (B.comp₁ c2 e1)) u_e2b)}
    {pR2a : mR2 = B.comp₁ t (B.comp₁ (B.comp₁ u_a12 e1) u_e2b)}
    {pR2b : mR4 = mR2}
    {pR2c : B.comp₁ u_ta1 (B.comp₁ a2 (B.comp₁ (B.comp₁ e1 e2) b0)) = mR4}
    {pR3a : mR5 = B.comp₁ u_ta1 (B.comp₁ a2 (B.comp₁ (B.comp₁ d1 d2) b0))}
    {pR3b : B.comp₁ u_src u_d2b = mR5} :
    B.vcomp (B.eqToHom₂ pL0a)
      (B.vcomp (B.eqToHom₂ pL0b)
        (B.vcomp
          (B.hcomp (B.id₂ u_tc1)
            (B.hcomp
              (B.vcomp (B.eqToHom₂ q1)
                (B.vcomp (B.hcomp swH_Gf' (B.id₂ e2))
                  (B.vcomp (B.eqToHom₂ q2)
                    (B.vcomp (B.hcomp (B.id₂ c2) swH_g')
                      (B.eqToHom₂ q3)))))
              (B.id₂ b0)))
          (B.vcomp (B.eqToHom₂ pL1a)
            (B.vcomp (B.eqToHom₂ pL1b)
              (B.vcomp (B.hcomp (B.hcomp (B.id₂ t) (B.hcomp swGF_raw (B.id₂ d1))) (B.id₂ u_d2b))
                (B.vcomp (B.eqToHom₂ pL2a)
                  (B.hcomp (B.eqToHom₂ pL2b) (B.id₂ u_d2b)))))))) =
    B.vcomp (B.eqToHom₂ pR0a)
      (B.vcomp (B.eqToHom₂ pR0b)
        (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp (B.hcomp (B.id₂ c1) swH_Gf') (B.id₂ u_e2b)))
          (B.vcomp (B.eqToHom₂ pR1)
            (B.vcomp (B.hcomp (B.id₂ t) (B.hcomp (B.hcomp swGF_raw (B.id₂ e1)) (B.id₂ u_e2b)))
              (B.vcomp (B.eqToHom₂ pR2a)
                (B.vcomp (B.eqToHom₂ pR2b)
                  (B.vcomp (B.eqToHom₂ pR2c)
                    (B.vcomp (B.hcomp (B.id₂ u_ta1) (B.hcomp (B.id₂ a2) (B.hcomp swH_g' (B.id₂ b0))))
                      (B.vcomp (B.eqToHom₂ pR3a) (B.eqToHom₂ pR3b)))))))))) := by
  s2_eq_norm B
  exact s2_cubeCompSwap_assoc_wrap B swGF_raw swH_g' swH_Gf' htc1 hta1 he2b hd2b ha12 hc12

/-- Pointwise swap-associativity for `cubeCompSwap`:
`sw_{H, GF} • ((sw_{G, F} ◁ H_{z''}) ⊗ id hn1) = sw_{HG, F} • (id fn1_F ⊗ (sw_{H, G} ▷ F_z))`. -/
private theorem cubeCompSwap_assoc_app {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z)
    {a b c d : Δ.Obj} (H : Diag1Cell Δ c d) (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b)
    (x : (Δ.K a z).Obj) :
    let B := Δ.K d z''
    let nat1 : ∀ {u v : Δ.Obj} (D : Diag1Cell Δ u v),
        Strict2PsNat (((Δ.D v e').comp (Δ.D v e)).comp (D.app z))
          ((D.app z'').comp ((Δ.D u e').comp (Δ.D u e))) :=
      fun D => ((D.nat e').whiskerR (Δ.D _ e)).vcomp ((D.nat e).whiskerL (Δ.D _ e'))
    let fn1_F := ((nat1 F).whiskerL ((H.app z'').comp (G.app z''))).app x
    let gn1_G := (((nat1 G).whiskerL (H.app z'')).whiskerR (F.app z)).app x
    let hn1_H := ((nat1 H).whiskerR ((G.app z).comp (F.app z))).app x
    let rGF0 := ((nat1 (G.comp F)).whiskerL (H.app z'')).app x
    let rHG0 := ((nat1 (H.comp G)).whiskerR (F.app z)).app x
    let swH_GF := (cubeCompSwap e' e H (G.comp F)).app x
    let swGF_H : B.Hom2 (B.comp₁ fn1_F gn1_G) rGF0 :=
      B.vcomp ((H.app z'').mapHom2 ((cubeCompSwap e' e G F).app x))
        (B.eqToHom₂ ((H.app z'').map_comp₁ _ _).symm)
    let swHG_F := (cubeCompSwap e' e (H.comp G) F).app x
    let swHG_0 : B.Hom2 (B.comp₁ gn1_G hn1_H) rHG0 :=
      (cubeCompSwap e' e H G).app ((F.app z).mapObj x)
    let hn : @(H.comp (G.comp F)).nat = @((H.comp G).comp F).nat := eq_of_heq (Diag1Cell.mk.inj (Diag1Cell.comp_assoc H G F).symm).2
    B.vcomp (B.eqToHom₂ (congrArg (fun (n : ∀ {i j : Δ.I} (k : Δ.E i j),
        Strict2PsNat ((Δ.D d k).comp ((H.comp (G.comp F)).app j)) (((H.comp (G.comp F)).app i).comp (Δ.D a k))) =>
        (((n e').whiskerR (Δ.D a e)).vcomp ((n e).whiskerL (Δ.D d e'))).app x) hn))
      (B.vcomp swH_GF (B.hcomp swGF_H (B.id₂ hn1_H))) =
    B.vcomp swHG_F (B.vcomp (B.hcomp (B.id₂ fn1_F) swHG_0) (B.eqToHom₂ (B.assoc₁ fn1_F gn1_G hn1_H))) := by
  intro B nat1 fn1_F gn1_G hn1_H rGF0 rHG0 swH_GF swGF_H swHG_F swHG_0 hn
  dsimp only [swH_GF, swGF_H, swHG_F, swHG_0, fn1_F, gn1_G, hn1_H, rGF0, rHG0, nat1, cubeCompSwap, Diag1Cell.comp]
  s2_psnat_app
  dsimp only [Strict2PsNat.vcomp, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR, Strict2Functor.comp]
  erw [s2_psnat_natInv_comp (H.nat e') ((G.app z').mapHom ((F.nat e).app x)) ((G.nat e).app ((F.app z).mapObj x))]
  simp only [(H.app z'').map_vcomp, (H.app z'').map_hcomp, (H.app z'').map_id₂]
  repeat erw [(H.app z'').map_eqToHom₂]
  dsimp only [B]
  s2_eq_norm (Δ.K d z'')
  erw [s2_hcomp_id_eqToHom₂ (Δ.K d z''), s2_hcomp_id_eqToHom₂ (Δ.K d z'')]
  repeat rw [(Δ.K d z'').vcomp_assoc]
  exact s2_cubeCompSwap_assoc_bridge (Δ.K d z'')
    ((H.app z'').mapHom2 ((G.nat e').natInv ((F.nat e).app x)))
    ((H.nat e').natInv ((G.nat e).app ((F.app z).mapObj x)))
    ((H.nat e').natInv ((G.app z').mapHom ((F.nat e).app x)))
    ((H.app z'').map_comp₁ _ _)
    (((H.app z'').comp (G.app z'')).map_comp₁ _ _)
    ((Δ.D d e').map_comp₁ _ _)
    rfl
    ((H.app z'').map_comp₁ _ _).symm
    ((H.app z'').map_comp₁ _ _)

/-- Abstract associativity bridge for `cubeCompPhiComp` in any strict 2-category `B`. -/
private theorem s2_cubeCompPhiComp_assoc_core (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x7 : B.Obj}
    {sa0 : B.Hom x3 x7} {sb0 : B.Hom x2 x5}
    {fn1_F : B.Hom x2 x3} {gn1_G : B.Hom x1 x2} {hn1_H : B.Hom x0 x1}
    {rGF0 : B.Hom x1 x3} {rHG0 : B.Hom x0 x2}
    {nL nR : B.Hom x0 x3}
    {nat_GF_12 : B.Hom x4 x7} {nat_F_12 : B.Hom x5 x7}
    {uGF : B.Hom x1 x3} {uL3 : B.Hom x1 x7} {gL_a gL_b : B.Hom x1 x7}
    {hL_a hL_b : B.Hom x0 x4} {hR_a : B.Hom x0 x5}
    {fR_a fR_b : B.Hom x2 x7}
    {vL1 vL2 : B.Hom x1 x7} {vR1 vR2 : B.Hom x2 x7}
    {wL1 wL2 : B.Hom x0 x4} {wR1 wR2 : B.Hom x0 x5}
    {sL sR : B.Hom x0 x7}
    (swH_GF : B.Hom2 (B.comp₁ rGF0 hn1_H) nL)
    (swGF_raw : B.Hom2 uGF rGF0)
    (swHG_F : B.Hom2 (B.comp₁ fn1_F rHG0) nR)
    (swHG_0 : B.Hom2 (B.comp₁ gn1_G hn1_H) rHG0)
    (rawGF_raw : B.Hom2 gL_a gL_b)
    (rawHG : B.Hom2 hR_a (B.comp₁ sb0 (B.comp₁ gn1_G hn1_H)))
    (φF : B.Hom2 fR_a fR_b)
    (φH : B.Hom2 hL_a hL_b)
    (huGF : B.comp₁ fn1_F gn1_G = uGF)
    (hgL_b : gL_b = B.comp₁ sa0 uGF)
    (hfR_a : B.comp₁ nat_F_12 sb0 = fR_a)
    (hfR_b : fR_b = B.comp₁ sa0 fn1_F)
    (pNat : nL = nR)
    (pTop : B.comp₁ sa0 nL = B.comp₁ sa0 nR)
    (pL1 : B.comp₁ vL2 hn1_H = B.comp₁ sa0 (B.comp₁ rGF0 hn1_H))
    (pL2 : uL3 = vL2)
    (pL3 : B.comp₁ sa0 rGF0 = uL3)
    (pL4 : gL_b = B.comp₁ sa0 uGF)
    (pL5 : vL1 = gL_a)
    (pL6 : B.comp₁ nat_GF_12 wL2 = B.comp₁ vL1 hn1_H)
    (pL7 : hL_b = wL2) (pL8 : wL1 = hL_a)
    (pL9 : sL = B.comp₁ nat_GF_12 wL1)
    (pBot : sR = sL)
    (pR1 : B.comp₁ vR2 rHG0 = B.comp₁ sa0 (B.comp₁ fn1_F rHG0))
    (pR2 : fR_b = vR2) (pR3 : vR1 = fR_a)
    (pR4 : B.comp₁ nat_F_12 wR2 = B.comp₁ vR1 rHG0)
    (pR5 : B.comp₁ sb0 rHG0 = wR2) (pR6 : wR1 = hR_a)
    (pR7 : sR = B.comp₁ nat_F_12 wR1)
    (hSwap : B.vcomp (B.eqToHom₂ pNat)
        (B.vcomp swH_GF (B.hcomp (B.vcomp swGF_raw (B.eqToHom₂ huGF)) (B.id₂ hn1_H))) =
      B.vcomp swHG_F (B.vcomp (B.hcomp (B.id₂ fn1_F) swHG_0) (B.eqToHom₂ (B.assoc₁ fn1_F gn1_G hn1_H))))
    (hRaw :
      B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ sa0) (B.assoc₁ fn1_F gn1_G hn1_H)))
        (B.vcomp
          (B.vcomp (B.eqToHom₂ (B.assoc₁ sa0 (B.comp₁ fn1_F gn1_G) hn1_H))
            (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ (hgL_b.trans (congrArg (B.comp₁ sa0) huGF.symm))) (B.vcomp rawGF_raw (B.eqToHom₂ rfl))) (B.id₂ hn1_H))
              (B.vcomp (B.eqToHom₂ ((congrArg (fun t => B.comp₁ t hn1_H) pL5).symm.trans pL6.symm).symm)
                (B.vcomp (B.hcomp (B.id₂ nat_GF_12) (B.vcomp (B.eqToHom₂ pL7) (B.vcomp φH (B.eqToHom₂ pL8))))
                  (B.eqToHom₂ (pBot.trans pL9))))))
          (B.eqToHom₂ rfl)) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ sa0 fn1_F (B.comp₁ gn1_G hn1_H)))
        (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ hfR_b) (B.vcomp φF (B.eqToHom₂ hfR_a))) (B.id₂ (B.comp₁ gn1_G hn1_H)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ nat_F_12 sb0 (B.comp₁ gn1_G hn1_H)).symm)
            (B.vcomp (B.hcomp (B.id₂ nat_F_12) (B.vcomp (B.eqToHom₂ rfl) (B.vcomp rawHG (B.eqToHom₂ pR6))))
              (B.eqToHom₂ pR7))))) :
    B.vcomp (B.eqToHom₂ pTop)
      (B.vcomp
        (B.vcomp (B.hcomp (B.id₂ sa0) swH_GF)
          (B.vcomp (B.eqToHom₂ pL1)
            (B.vcomp (B.hcomp
              (B.vcomp (B.eqToHom₂ pL2)
                (B.vcomp
                  (B.vcomp
                    (B.vcomp (B.eqToHom₂ pL3)
                      (B.vcomp (B.hcomp (B.id₂ sa0) swGF_raw) (B.eqToHom₂ pL4)))
                    rawGF_raw)
                  (B.eqToHom₂ pL5)))
              (B.id₂ hn1_H))
              (B.vcomp (B.eqToHom₂ pL6)
                (B.vcomp (B.hcomp (B.id₂ nat_GF_12) (B.vcomp (B.eqToHom₂ pL7) (B.vcomp φH (B.eqToHom₂ pL8))))
                  (B.eqToHom₂ pL9))))))
        (B.eqToHom₂ pBot)) =
    B.vcomp (B.hcomp (B.id₂ sa0) swHG_F)
      (B.vcomp (B.eqToHom₂ pR1)
        (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ pR2) (B.vcomp φF (B.eqToHom₂ pR3))) (B.id₂ rHG0))
          (B.vcomp (B.eqToHom₂ pR4)
            (B.vcomp (B.hcomp (B.id₂ nat_F_12)
              (B.vcomp (B.eqToHom₂ pR5) (B.vcomp (B.vcomp (B.hcomp (B.id₂ sb0) swHG_0) rawHG) (B.eqToHom₂ pR6))))
              (B.eqToHom₂ pR7))))) := by
  cases huGF; cases hgL_b; cases hfR_a; cases hfR_b
  cases pL3; cases pL2; cases pL5; cases pL7; cases pL8; cases pBot
  cases pR2; cases pR3; cases pR5; cases pR6
  s2_eq_norm B
  rw [s2_hcomp_assoc_r B (B.id₂ sa0) swGF_raw (B.id₂ hn1_H)]
  rw [s2_hcomp_assoc_l B (B.id₂ nat_F_12) (B.id₂ sb0) swHG_0, B.hcomp_id]
  s2_eq_norm B
  have hComm :
      B.vcomp (B.hcomp φF (B.id₂ rHG0)) (B.hcomp (B.id₂ (B.comp₁ nat_F_12 sb0)) swHG_0) =
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ sa0 fn1_F)) swHG_0) (B.hcomp φF (B.id₂ (B.comp₁ gn1_G hn1_H))) := by
    rw [B.interchange, B.vcomp_id, B.id_vcomp, B.interchange, B.id_vcomp, B.vcomp_id]
  rw [← B.vcomp_assoc (B.hcomp φF (B.id₂ rHG0)), hComm, ← B.hcomp_id sa0 fn1_F,
      s2_hcomp_assoc_r B (B.id₂ sa0) (B.id₂ fn1_F) swHG_0]
  s2_eq_norm B
  have hSwL := congrArg (B.hcomp (B.id₂ sa0)) hSwap
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    s2_eqToHom₂_eq_id B, B.vcomp_id] at hSwL
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ sa0) swH_GF), ← B.vcomp_assoc (B.eqToHom₂ _), hSwL]
  s2_eq_norm B
  refine congrArg (B.vcomp (B.hcomp (B.id₂ sa0) swHG_F)) ?_
  refine congrArg (B.vcomp (B.hcomp (B.id₂ sa0) (B.hcomp (B.id₂ fn1_F) swHG_0))) ?_
  simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B,
    s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id] at hRaw
  exact hRaw

theorem cubeCompPhiComp_assoc {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c d : Δ.Obj} (H : Diag1Cell Δ c d) (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b)
    (φH : CubePhi (cubeCompSpec e' e e₁₂ σ) H)
    (φG : CubePhi (cubeCompSpec e' e e₁₂ σ) G)
    (φF : CubePhi (cubeCompSpec e' e e₁₂ σ) F) :
    (Diag1Cell.comp_assoc H G F).symm ▸ cubeCompPhiComp e' e e₁₂ σ φH (cubeCompPhiComp e' e e₁₂ σ φG φF) =
      cubeCompPhiComp e' e e₁₂ σ (cubeCompPhiComp e' e e₁₂ σ φH φG) φF := by
  refine cubeCompPhi_cast e' e e₁₂ σ (Diag1Cell.comp_assoc H G F).symm _ _ fun x => ?_
  let B := Δ.K d z''
  let S := cubeCompSpec e' e e₁₂ σ
  let sa0 := (H.app z'').mapHom ((G.app z'').mapHom ((F.app z'').mapHom ((σ a).app x)))
  let fn1_F := ((S.nat₁ F).whiskerL ((H.app z'').comp (G.app z''))).app x
  let gn1_G := (((S.nat₁ G).whiskerL (H.app z'')).whiskerR (F.app z)).app x
  let hn1_H := ((S.nat₁ H).whiskerR ((G.app z).comp (F.app z))).app x
  let swHG_0 := (cubeCompSwap e' e H G).app ((F.app z).mapObj x)
  let rawHG := (cubeCompRawPhiComp e' e e₁₂ σ φH φG).app ((F.app z).mapObj x)
  have hSwap := cubeCompSwap_assoc_app e' e H G F x
  have hLHS_step : (cubeCompPhiComp e' e e₁₂ σ φG φF).app x =
      (Δ.K c z'').vcomp
        ((Δ.K c z'').hcomp ((Δ.K c z'').id₂ (((G.app z'').comp (F.app z'')).mapHom ((σ a).app x))) ((cubeCompSwap e' e G F).app x))
        ((cubeCompRawPhiComp e' e e₁₂ σ φG φF).app x) := rfl
  have hRHS_step : (cubeCompPhiComp e' e e₁₂ σ φH φG).app ((F.app z).mapObj x) =
      B.vcomp (B.hcomp (B.id₂ ((H.app z'').mapHom ((G.app z'').mapHom ((σ b).app ((F.app z).mapObj x))))) swHG_0) rawHG := rfl
  generalize hφGF : cubeCompPhiComp e' e e₁₂ σ φG φF = φGF
  generalize hφHG : cubeCompPhiComp e' e e₁₂ σ φH φG = φHG
  dsimp only [cubeCompPhiComp, cubeCompRawPhiComp, CubePhi]
  s2_psnat_app
  subst hφGF; subst hφHG
  rw [hLHS_step, hRHS_step]
  erw [(H.app z'').map_vcomp, (H.app z'').map_hcomp, (H.app z'').map_id₂]
  refine s2_cubeCompPhiComp_assoc_core B
    ((cubeCompSwap e' e H (G.comp F)).app x)
    ((H.app z'').mapHom2 ((cubeCompSwap e' e G F).app x))
    ((cubeCompSwap e' e (H.comp G) F).app x)
    swHG_0
    ((H.app z'').mapHom2 ((cubeCompRawPhiComp e' e e₁₂ σ φG φF).app x))
    rawHG
    (((H.app z'').comp (G.app z'')).mapHom2 (φF.app x))
    (φH.app ((G.app z).mapObj ((F.app z).mapObj x)))
    ((H.app z'').map_comp₁ _ _).symm
    ((H.app z'').map_comp₁ _ _)
    (((H.app z'').comp (G.app z'')).map_comp₁ _ _).symm
    (((H.app z'').comp (G.app z'')).map_comp₁ _ _)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hSwap ?_
  dsimp only [rawHG, cubeCompRawPhiComp]
  s2_psnat_app
  erw [s2_map_paste2 (H.app z'') ((G.app z'').mapHom2 (φF.app x)) (φG.app ((F.app z).mapObj x))]
  exact s2_cube_assoc_core B
    ((H.app z'').mapHom2 ((G.app z'').mapHom2 (φF.app x)))
    ((H.app z'').mapHom2 (φG.app ((F.app z).mapObj x)))
    (φH.app ((G.app z).mapObj ((F.app z).mapObj x)))
    _ _ _ _ _ _ _ _ _ _ ((H.app z'').map_comp₁ _ _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl

/-- Abstract swap-naturality lemma for `cubeCompCoh_whiskerL` in `B : Strict2Cat`. -/
private theorem s2_cubeComp_whiskerL_swap (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : B.Obj}
    {t1z : B.Hom x0 x1} {t1z'' : B.Hom x10 x11}
    {g1 : B.Hom x0 x2} {g2 : B.Hom x1 x3}
    {dtzb : B.Hom x2 x3} {tzb : B.Hom x4 x5}
    {g1b' : B.Hom x2 x4} {g2b' : B.Hom x3 x5}
    {df1 : B.Hom x2 x6} {df2 : B.Hom x3 x7}
    {dtz' : B.Hom x6 x7} {tz' : B.Hom x8 x9}
    {g1' : B.Hom x6 x8} {g2' : B.Hom x7 x9}
    {f1 : B.Hom x4 x8} {f2 : B.Hom x5 x9}
    {f1' : B.Hom x8 x10} {f2' : B.Hom x9 x11}
    (mTop : B.Hom2 (B.comp₁ f2' tz') (B.comp₁ t1z'' f1'))
    (mBot : B.Hom2 (B.comp₁ g2 t1z) (B.comp₁ dtzb g1))
    (sw1_mid : B.Hom2 (B.comp₁ f1 g1b') (B.comp₁ g1' df1))
    (sw2_mid : B.Hom2 (B.comp₁ f2 g2b') (B.comp₁ g2' df2))
    (hG_nat_tz' : B.Hom2 (B.comp₁ g2' dtz') (B.comp₁ tz' g1'))
    (hG_nat_tzb : B.Hom2 (B.comp₁ g2b' dtzb) (B.comp₁ tzb g1b'))
    (mF_e : B.Hom2 (B.comp₁ f2 tzb) (B.comp₁ tz' f1))
    (dmF_e : B.Hom2 (B.comp₁ df2 dtzb) (B.comp₁ dtz' df1))
    (hMid :
      B.vcomp (B.hcomp hG_nat_tz' (B.id₂ df1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' dtz' df1).symm)
          (B.vcomp (B.hcomp (B.id₂ g2') dmF_e)
            (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' df2 dtzb))
              (B.hcomp sw2_mid (B.id₂ dtzb))))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ tz' g1' df1).symm)
        (B.vcomp (B.hcomp (B.id₂ tz') sw1_mid)
          (B.vcomp (B.eqToHom₂ (B.assoc₁ tz' f1 g1b'))
            (B.vcomp (B.hcomp mF_e (B.id₂ g1b'))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ f2 tzb g1b').symm)
                (B.vcomp (B.hcomp (B.id₂ f2) hG_nat_tzb)
                  (B.eqToHom₂ (B.assoc₁ f2 g2b' dtzb))))))))
    {s1 s2 : B.Hom x0 x11}
    {pL0 : B.comp₁ (B.comp₁ t1z'' f1') (B.comp₁ (B.comp₁ g1' df1) g1) = s2}
    {pL5 : s1 = B.comp₁ (B.comp₁ f2' (B.comp₁ (B.comp₁ f2 g2b') g2)) t1z}
    {pR0 : B.comp₁ t1z'' (B.comp₁ f1' (B.comp₁ (B.comp₁ g1' df1) g1)) = s2}
    {pR5 : s1 = B.comp₁ (B.comp₁ (B.comp₁ f2' f2) g2b') (B.comp₁ g2 t1z)} :
    B.vcomp (B.eqToHom₂ pL0)
      (B.vcomp (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ g1' df1) g1)))
        (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
          (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp hG_nat_tz' (B.id₂ (B.comp₁ df1 g1))))
            (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
              (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' g2')) (B.hcomp dmF_e (B.id₂ g1)))
                (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                  (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' g2') df2)) mBot)
                    (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                      (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2))) (B.id₂ t1z))
                        (B.eqToHom₂ pL5)))))))))) =
    B.vcomp (B.eqToHom₂ pR0)
      (B.vcomp (B.hcomp (B.id₂ t1z'') (B.hcomp (B.id₂ f1') (B.hcomp sw1_mid (B.id₂ g1))))
        (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
          (B.vcomp (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ f1 g1b') g1)))
            (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
              (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp mF_e (B.id₂ (B.comp₁ g1b' g1))))
                (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                  (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' f2)) (B.hcomp hG_nat_tzb (B.id₂ g1)))
                    (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                      (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' f2) g2b')) mBot)
                        (B.eqToHom₂ pR5)))))))))) := by
  -- Push sw2_mid past mBot on LHS, push sw1_mid past mTop on RHS, then apply hMid
  have hBotSwap :
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' g2') df2)) mBot)
        (B.vcomp (B.eqToHom₂ (by
            exact (congrArg (fun u => B.comp₁ u t1z)
              ((B.assoc₁ f2' (B.comp₁ g2' df2) g2).symm.trans
                (congrArg (fun u => B.comp₁ u g2) (B.assoc₁ f2' g2' df2).symm))).trans
              (B.assoc₁ (B.comp₁ (B.comp₁ f2' g2') df2) g2 t1z)))
          (B.hcomp (B.hcomp (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2))) (B.id₂ t1z))) =
      B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ f2') (B.assoc₁ (B.comp₁ g2' df2) dtzb g1)).trans
          ((B.assoc₁ f2' (B.comp₁ g2' df2) (B.comp₁ dtzb g1)).symm.trans
            (congrArg (fun u => B.comp₁ u (B.comp₁ dtzb g1)) (B.assoc₁ f2' g2' df2).symm))))
        (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp (B.hcomp sw2_mid (B.id₂ dtzb)) (B.id₂ g1)))
          (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ f2') (B.assoc₁ (B.comp₁ f2 g2b') dtzb g1)).trans
              ((B.assoc₁ f2' (B.comp₁ f2 g2b') (B.comp₁ dtzb g1)).symm.trans
                (congrArg (fun u => B.comp₁ u (B.comp₁ dtzb g1)) (B.assoc₁ f2' f2 g2b').symm))).symm)
            (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' f2) g2b')) mBot)
              (B.eqToHom₂ ((B.assoc₁ (B.comp₁ (B.comp₁ f2' f2) g2b') g2 t1z).symm.trans
                (congrArg (fun u => B.comp₁ u t1z)
                  ((congrArg (fun u => B.comp₁ u g2) (B.assoc₁ f2' f2 g2b')).trans
                    (B.assoc₁ f2' (B.comp₁ f2 g2b') g2)))).symm)))) := by
    rw [s2_hcomp_assoc_r B (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2)) (B.id₂ t1z),
        s2_hcomp_assoc_r B sw2_mid (B.id₂ g2) (B.id₂ t1z),
        B.hcomp_id g2 t1z,
        s2_hcomp_eq_left B (B.assoc₁ f2' g2' df2) mBot,
        ← B.hcomp_id f2' (B.comp₁ g2' df2),
        s2_hcomp_assoc_r B (B.id₂ f2') (B.id₂ (B.comp₁ g2' df2)) mBot,
        s2_hcomp_eq_left B (B.assoc₁ f2' f2 g2b') mBot,
        ← B.hcomp_id f2' (B.comp₁ f2 g2b'),
        s2_hcomp_assoc_r B (B.id₂ f2') (B.id₂ (B.comp₁ f2 g2b')) mBot,
        s2_hcomp_assoc_r B sw2_mid (B.id₂ dtzb) (B.id₂ g1), B.hcomp_id dtzb g1]
    have hInter :
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ g2' df2)) mBot)
          (B.hcomp sw2_mid (B.id₂ (B.comp₁ g2 t1z))) =
        B.vcomp (B.hcomp sw2_mid (B.id₂ (B.comp₁ dtzb g1)))
          (B.hcomp (B.id₂ (B.comp₁ f2 g2b')) mBot) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
    have hInter' := congrArg (B.hcomp (B.id₂ f2')) hInter
    simp only [s2_hcomp_id_vcomp B] at hInter'
    s2_eq_norm B
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ f2') (B.hcomp (B.id₂ (B.comp₁ g2' df2)) mBot)), hInter']
    s2_eq_norm B
  have hTopSwap :
      B.vcomp (B.hcomp (B.id₂ t1z'') (B.hcomp (B.id₂ f1') (B.hcomp sw1_mid (B.id₂ g1))))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ t1z'' f1' (B.comp₁ (B.comp₁ f1 g1b') g1)))
          (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ f1 g1b') g1)))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ t1z'' f1' (B.comp₁ (B.comp₁ g1' df1) g1)))
        (B.vcomp (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ g1' df1) g1)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ f2' tz' (B.comp₁ (B.comp₁ g1' df1) g1)).symm)
            (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp (B.id₂ tz') (B.hcomp sw1_mid (B.id₂ g1))))
              (B.eqToHom₂ (B.assoc₁ f2' tz' (B.comp₁ (B.comp₁ f1 g1b') g1)))))) := by
    rw [s2_hcomp_assoc_l B (B.id₂ t1z'') (B.id₂ f1') (B.hcomp sw1_mid (B.id₂ g1))]
    rw [B.hcomp_id t1z'' f1']
    s2_eq_norm B
    rw [B.interchange, B.id_vcomp, B.vcomp_id,
        ← B.vcomp_id mTop, ← B.id_vcomp (B.hcomp sw1_mid (B.id₂ g1)), ← B.interchange]
    rw [← B.hcomp_id f2' tz', s2_hcomp_assoc_r B (B.id₂ f2') (B.id₂ tz') (B.hcomp sw1_mid (B.id₂ g1))]
    simp only [B.hcomp_id, B.id_vcomp, B.vcomp_id]
  have hM :
      B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp hG_nat_tz' (B.id₂ (B.comp₁ df1 g1))))
        (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (B.comp₁ f2' g2')) (B.assoc₁ dtz' df1 g1)).trans
            ((B.assoc₁ f2' g2' (B.comp₁ dtz' (B.comp₁ df1 g1))).trans
              (congrArg (B.comp₁ f2') (B.assoc₁ g2' dtz' (B.comp₁ df1 g1)).symm))))
          (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' g2')) (B.hcomp dmF_e (B.id₂ g1)))
            (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (B.comp₁ f2' g2')) (B.assoc₁ df2 dtzb g1)).trans
                ((B.assoc₁ f2' g2' (B.comp₁ df2 (B.comp₁ dtzb g1))).trans
                  (congrArg (B.comp₁ f2') ((B.assoc₁ g2' df2 (B.comp₁ dtzb g1)).symm.trans
                    (B.assoc₁ (B.comp₁ g2' df2) dtzb g1).symm)))).symm)
              (B.hcomp (B.id₂ f2') (B.hcomp (B.hcomp sw2_mid (B.id₂ dtzb)) (B.id₂ g1)))))) =
      B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ f2')
          ((congrArg (fun u => B.comp₁ tz' u) (B.assoc₁ g1' df1 g1)).trans
            (B.assoc₁ tz' g1' (B.comp₁ df1 g1)).symm)))
        (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp (B.id₂ tz') (B.hcomp sw1_mid (B.id₂ g1))))
          (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ f2')
            ((B.assoc₁ tz' f1 (B.comp₁ g1b' g1)).trans
              (congrArg (fun u => B.comp₁ tz' u) (B.assoc₁ f1 g1b' g1).symm))))
            (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp mF_e (B.id₂ (B.comp₁ g1b' g1))))
              (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (B.comp₁ f2' f2)) (B.assoc₁ tzb g1b' g1)).trans
                  ((B.assoc₁ f2' f2 (B.comp₁ tzb (B.comp₁ g1b' g1))).trans
                    (congrArg (B.comp₁ f2') (B.assoc₁ f2 tzb (B.comp₁ g1b' g1)).symm))))
                (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' f2)) (B.hcomp hG_nat_tzb (B.id₂ g1)))
                  (B.eqToHom₂ ((B.assoc₁ f2' f2 (B.comp₁ (B.comp₁ g2b' dtzb) g1)).trans
                    (congrArg (B.comp₁ f2') ((congrArg (B.comp₁ f2) (B.assoc₁ g2b' dtzb g1)).trans
                      ((B.assoc₁ f2 g2b' (B.comp₁ dtzb g1)).symm.trans
                        (B.assoc₁ (B.comp₁ f2 g2b') dtzb g1).symm)))).symm)))))) := by
    have h1 := congrArg (fun m => B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ f2') (B.assoc₁ (B.comp₁ tz' g1') df1 g1))) (B.hcomp (B.id₂ f2') (B.hcomp m (B.id₂ g1)))) hMid
    simp only [s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B,
      s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B] at h1
    rw [s2_hcomp_assoc_r B hG_nat_tz' (B.id₂ df1) (B.id₂ g1), B.hcomp_id df1 g1,
        s2_hcomp_assoc_r B (B.id₂ g2') dmF_e (B.id₂ g1),
        s2_hcomp_assoc_r B (B.id₂ tz') sw1_mid (B.id₂ g1),
        s2_hcomp_assoc_r B mF_e (B.id₂ g1b') (B.id₂ g1), B.hcomp_id g1b' g1,
        s2_hcomp_assoc_r B (B.id₂ f2) hG_nat_tzb (B.id₂ g1)] at h1
    rw [← B.hcomp_id f2' g2', s2_hcomp_assoc_r B (B.id₂ f2') (B.id₂ g2') (B.hcomp dmF_e (B.id₂ g1)),
        ← B.hcomp_id f2' f2, s2_hcomp_assoc_r B (B.id₂ f2') (B.id₂ f2) (B.hcomp hG_nat_tzb (B.id₂ g1))]
    simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
      B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B,
      s2_eqToHom₂_eq_id B, B.id_vcomp] at h1
    s2_eq_norm B
    exact h1
  -- Assemble LHS = RHS
  have hLHS :
      B.vcomp (B.eqToHom₂ pL0)
        (B.vcomp (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ g1' df1) g1)))
          (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
            (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp hG_nat_tz' (B.id₂ (B.comp₁ df1 g1))))
              (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' g2')) (B.hcomp dmF_e (B.id₂ g1)))
                  (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                    (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' g2') df2)) mBot)
                      (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                        (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2))) (B.id₂ t1z))
                          (B.eqToHom₂ pL5)))))))))) =
      B.vcomp (B.eqToHom₂ pL0)
        (B.vcomp (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ g1' df1) g1)))
          (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
            (B.vcomp
              (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp hG_nat_tz' (B.id₂ (B.comp₁ df1 g1))))
                (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (B.comp₁ f2' g2')) (B.assoc₁ dtz' df1 g1)).trans
                    ((B.assoc₁ f2' g2' (B.comp₁ dtz' (B.comp₁ df1 g1))).trans
                      (congrArg (B.comp₁ f2') (B.assoc₁ g2' dtz' (B.comp₁ df1 g1)).symm))))
                  (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' g2')) (B.hcomp dmF_e (B.id₂ g1)))
                    (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (B.comp₁ f2' g2')) (B.assoc₁ df2 dtzb g1)).trans
                        ((B.assoc₁ f2' g2' (B.comp₁ df2 (B.comp₁ dtzb g1))).trans
                          (congrArg (B.comp₁ f2') ((B.assoc₁ g2' df2 (B.comp₁ dtzb g1)).symm.trans
                            (B.assoc₁ (B.comp₁ g2' df2) dtzb g1).symm)))).symm)
                      (B.hcomp (B.id₂ f2') (B.hcomp (B.hcomp sw2_mid (B.id₂ dtzb)) (B.id₂ g1)))))))
              (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ f2') (B.assoc₁ (B.comp₁ f2 g2b') dtzb g1)).trans
                  ((B.assoc₁ f2' (B.comp₁ f2 g2b') (B.comp₁ dtzb g1)).symm.trans
                    (congrArg (fun u => B.comp₁ u (B.comp₁ dtzb g1)) (B.assoc₁ f2' f2 g2b').symm))).symm)
                (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' f2) g2b')) mBot)
                  (B.eqToHom₂ pR5)))))) := by
    rw [← B.vcomp_assoc (B.eqToHom₂ (by simp only [B.assoc₁]))
        (B.hcomp (B.hcomp (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2))) (B.id₂ t1z)) (B.eqToHom₂ pL5),
        ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' g2') df2)) mBot) _ (B.eqToHom₂ pL5)]
    rw [hBotSwap]
    s2_eq_norm B
  rw [hLHS, hM]
  s2_eq_norm B
  rw [← B.vcomp_assoc (B.eqToHom₂ (by simp only [B.assoc₁]))
      (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ f1 g1b') g1))),
      ← B.vcomp_assoc (B.hcomp (B.id₂ t1z'') (B.hcomp (B.id₂ f1') (B.hcomp sw1_mid (B.id₂ g1))))]
  rw [hTopSwap]
  s2_eq_norm B

/-- Abstract swap-naturality lemma for `cubeCompCoh_whiskerR` in `B : Strict2Cat`. -/
private theorem s2_cubeComp_whiskerR_swap (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : B.Obj}
    {t1z : B.Hom x0 x1} {t1z'' : B.Hom x10 x11}
    {g1 : B.Hom x0 x2} {g2 : B.Hom x1 x3}
    {tzb : B.Hom x2 x3}
    {g1b' : B.Hom x2 x4} {g2b' : B.Hom x3 x5}
    {tz' : B.Hom x4 x5}
    {df1 : B.Hom x2 x6} {df2 : B.Hom x3 x7}
    {dtz' : B.Hom x6 x7}
    {g1' : B.Hom x6 x8} {g2' : B.Hom x7 x9}
    {tz'' : B.Hom x8 x9}
    {f1 : B.Hom x4 x8} {f2 : B.Hom x5 x9}
    {f1' : B.Hom x8 x10} {f2' : B.Hom x9 x11}
    (mTop : B.Hom2 (B.comp₁ f2' tz'') (B.comp₁ t1z'' f1'))
    (mBot : B.Hom2 (B.comp₁ g2 t1z) (B.comp₁ tzb g1))
    (sw1_mid : B.Hom2 (B.comp₁ f1 g1b') (B.comp₁ g1' df1))
    (sw2_mid : B.Hom2 (B.comp₁ f2 g2b') (B.comp₁ g2' df2))
    (mEta_e'_1 : B.Hom2 (B.comp₁ g2' dtz') (B.comp₁ tz'' g1'))
    (mEta_e'_2 : B.Hom2 (B.comp₁ g2b' tzb) (B.comp₁ tz' g1b'))
    (hEta_z'_f : B.Hom2 (B.comp₁ df2 tzb) (B.comp₁ dtz' df1))
    (hEta_z''_df : B.Hom2 (B.comp₁ f2 tz') (B.comp₁ tz'' f1))
    (hMid :
      B.vcomp (B.hcomp mEta_e'_1 (B.id₂ df1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' dtz' df1).symm)
          (B.vcomp (B.hcomp (B.id₂ g2') hEta_z'_f)
            (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' df2 tzb))
              (B.hcomp sw2_mid (B.id₂ tzb))))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ tz'' g1' df1).symm)
        (B.vcomp (B.hcomp (B.id₂ tz'') sw1_mid)
          (B.vcomp (B.eqToHom₂ (B.assoc₁ tz'' f1 g1b'))
            (B.vcomp (B.hcomp hEta_z''_df (B.id₂ g1b'))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ f2 tz' g1b').symm)
                (B.vcomp (B.hcomp (B.id₂ f2) mEta_e'_2)
                  (B.eqToHom₂ (B.assoc₁ f2 g2b' tzb))))))))
    {s1 s2 : B.Hom x0 x11}
    {pL0 : B.comp₁ (B.comp₁ t1z'' f1') (B.comp₁ (B.comp₁ g1' df1) g1) = s2}
    {pL5 : s1 = B.comp₁ (B.comp₁ f2' (B.comp₁ (B.comp₁ f2 g2b') g2)) t1z}
    {pR0 : B.comp₁ t1z'' (B.comp₁ f1' (B.comp₁ (B.comp₁ g1' df1) g1)) = s2}
    {pR5 : s1 = B.comp₁ (B.comp₁ (B.comp₁ f2' f2) g2b') (B.comp₁ g2 t1z)} :
    B.vcomp (B.eqToHom₂ pL0)
      (B.vcomp (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ g1' df1) g1)))
        (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
          (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp mEta_e'_1 (B.id₂ (B.comp₁ df1 g1))))
            (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
              (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' g2')) (B.hcomp hEta_z'_f (B.id₂ g1)))
                (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                  (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' g2') df2)) mBot)
                    (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                      (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2))) (B.id₂ t1z))
                        (B.eqToHom₂ pL5)))))))))) =
    B.vcomp (B.eqToHom₂ pR0)
      (B.vcomp (B.hcomp (B.id₂ t1z'') (B.hcomp (B.id₂ f1') (B.hcomp sw1_mid (B.id₂ g1))))
        (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
          (B.vcomp (B.hcomp mTop (B.id₂ (B.comp₁ (B.comp₁ f1 g1b') g1)))
            (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
              (B.vcomp (B.hcomp (B.id₂ f2') (B.hcomp hEta_z''_df (B.id₂ (B.comp₁ g1b' g1))))
                (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                  (B.vcomp (B.hcomp (B.id₂ (B.comp₁ f2' f2)) (B.hcomp mEta_e'_2 (B.id₂ g1)))
                    (B.vcomp (B.eqToHom₂ (by simp only [B.assoc₁]))
                      (B.vcomp (B.hcomp (B.id₂ (B.comp₁ (B.comp₁ f2' f2) g2b')) mBot)
                        (B.eqToHom₂ pR5)))))))))) :=
  s2_cubeComp_whiskerL_swap B mTop mBot sw1_mid sw2_mid mEta_e'_1 mEta_e'_2 hEta_z''_df hEta_z'_f hMid

private theorem s2_assoc5_bridge (B : Strict2Cat) {x0 x1 x2 x3 x4 x5 : B.Obj}
    (a : B.Hom x4 x5) (b : B.Hom x3 x4) (c : B.Hom x2 x3) (d : B.Hom x1 x2) (e : B.Hom x0 x1) :
    B.comp₁ (B.comp₁ a (B.comp₁ (B.comp₁ b c) d)) e =
    B.comp₁ (B.comp₁ (B.comp₁ a b) c) (B.comp₁ d e) := by
  simp only [B.assoc₁]

private theorem s2_eq_vcomp6_cancel_right {B : Strict2Cat} {a b : B.Obj}
    {f0 f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 : B.Hom a b}
    {α1 : B.Hom2 f5 f6} {α2 : B.Hom2 f4 f5} {α3 : B.Hom2 f3 f4}
    {α4 : B.Hom2 f2 f3} {α5 : B.Hom2 f1 f2} {p : f0 = f1}
    {β1 : B.Hom2 g5 f6} {β2 : B.Hom2 g4 g5} {β3 : B.Hom2 g3 g4}
    {β4 : B.Hom2 g2 g3} {β5 : B.Hom2 g1 g2} {β6 : B.Hom2 f0 g1}
    (hEq : B.vcomp α1 (B.vcomp α2 (B.vcomp α3 (B.vcomp α4 (B.vcomp α5 (B.eqToHom₂ p))))) =
      B.vcomp β1 (B.vcomp β2 (B.vcomp β3 (B.vcomp β4 (B.vcomp β5 β6))))) :
    B.vcomp α1 (B.vcomp α2 (B.vcomp α3 (B.vcomp α4 α5))) =
      B.vcomp β1 (B.vcomp β2 (B.vcomp β3 (B.vcomp β4 (B.vcomp β5 (B.vcomp β6 (B.eqToHom₂ p.symm)))))) := by
  have h1 := congrArg (fun m => B.vcomp m (B.eqToHom₂ p.symm)) hEq
  simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_left B, s2_eqToHom₂_eq_id B, B.vcomp_id] at h1
  exact h1

/-- Unwrapped version of `s2_cubeComp_whiskerL_swap` where all `eqToHom₂` wrappers on `mTop`, `mBot`,
`mF_e`, `dmF_e` are pulled outside `B.hcomp` in abstract `B : Strict2Cat`. -/
private theorem s2_cubeComp_whiskerL_swap_unwrapped (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : B.Obj}
    {t1z : B.Hom x0 x1} {t1z'' : B.Hom x10 x11}
    {g1 : B.Hom x0 x2} {g2 : B.Hom x1 x3}
    {dtzb : B.Hom x2 x3} {tzb : B.Hom x4 x5}
    {g1b' : B.Hom x2 x4} {g2b' : B.Hom x3 x5}
    {df1 : B.Hom x2 x6} {df2 : B.Hom x3 x7}
    {dtz' : B.Hom x6 x7} {tz' : B.Hom x8 x9}
    {g1' : B.Hom x6 x8} {g2' : B.Hom x7 x9}
    {f1 : B.Hom x4 x8} {f2 : B.Hom x5 x9}
    {f1' : B.Hom x8 x10} {f2' : B.Hom x9 x11}
    {mTop_s mTop_t : B.Hom x8 x11} {mBot_s mBot_t : B.Hom x0 x3}
    {mF_s mF_t : B.Hom x4 x9} {dmF_s dmF_t : B.Hom x2 x7}
    (mTop0 : B.Hom2 mTop_s mTop_t) (qTop1 : mTop_t = B.comp₁ t1z'' f1') (qTop2 : B.comp₁ f2' tz' = mTop_s)
    (mBot0 : B.Hom2 mBot_s mBot_t) (qBot1 : mBot_t = B.comp₁ dtzb g1) (qBot2 : B.comp₁ g2 t1z = mBot_s)
    (sw1_mid : B.Hom2 (B.comp₁ f1 g1b') (B.comp₁ g1' df1))
    (sw2_mid : B.Hom2 (B.comp₁ f2 g2b') (B.comp₁ g2' df2))
    (hG_nat_tz' : B.Hom2 (B.comp₁ g2' dtz') (B.comp₁ tz' g1'))
    (hG_nat_tzb : B.Hom2 (B.comp₁ g2b' dtzb) (B.comp₁ tzb g1b'))
    (mF0 : B.Hom2 mF_s mF_t) (qF1 : mF_t = B.comp₁ tz' f1) (qF2 : B.comp₁ f2 tzb = mF_s)
    (dmF0 : B.Hom2 dmF_s dmF_t) (qDF1 : dmF_t = B.comp₁ dtz' df1) (qDF2 : B.comp₁ df2 dtzb = dmF_s)
    (hMid :
      B.vcomp (B.hcomp hG_nat_tz' (B.id₂ df1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' dtz' df1).symm)
          (B.vcomp (B.hcomp (B.id₂ g2') (B.vcomp (B.eqToHom₂ qDF1) (B.vcomp dmF0 (B.eqToHom₂ qDF2))))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' df2 dtzb))
              (B.hcomp sw2_mid (B.id₂ dtzb))))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ tz' g1' df1).symm)
        (B.vcomp (B.hcomp (B.id₂ tz') sw1_mid)
          (B.vcomp (B.eqToHom₂ (B.assoc₁ tz' f1 g1b'))
            (B.vcomp (B.hcomp (B.vcomp (B.eqToHom₂ qF1) (B.vcomp mF0 (B.eqToHom₂ qF2))) (B.id₂ g1b'))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ f2 tzb g1b').symm)
                (B.vcomp (B.hcomp (B.id₂ f2) hG_nat_tzb)
                  (B.eqToHom₂ (B.assoc₁ f2 g2b' dtzb))))))))
    {k1 : B.Hom x0 x6} (qK1 : k1 = B.comp₁ df1 g1)
    {k2 : B.Hom x7 x11} (qK2 : k2 = B.comp₁ f2' g2')
    {k7 : B.Hom x0 x4} (qK7 : k7 = B.comp₁ g1b' g1)
    {k8 : B.Hom x5 x11} (qK8 : k8 = B.comp₁ f2' f2)
    {s1 s2 : B.Hom x0 x11}
    {pL0 : B.comp₁ (B.comp₁ mTop_t g1') k1 = s2}
    {pL1 pL2 pL3 pL4 : _}
    {pL5 : s1 = B.comp₁ (B.comp₁ f2' (B.comp₁ (B.comp₁ f2 g2b') g2)) t1z}
    {pR0 : B.comp₁ t1z'' (B.comp₁ f1' (B.comp₁ (B.comp₁ g1' df1) g1)) = s2}
    {pR1 pR2 pR3 pR4 : _}
    {pR5 : s1 = B.comp₁ k8 (B.comp₁ g2b' mBot_s)} :
    B.vcomp (B.eqToHom₂ pL0)
      (B.vcomp (B.hcomp (B.hcomp mTop0 (B.id₂ g1')) (B.id₂ k1))
        (B.vcomp (B.eqToHom₂ pL1)
          (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') hG_nat_tz') (B.id₂ k1))
            (B.vcomp (B.eqToHom₂ pL2)
              (B.vcomp (B.hcomp (B.id₂ k2) (B.hcomp dmF0 (B.id₂ g1)))
                (B.vcomp (B.eqToHom₂ pL3)
                  (B.vcomp (B.hcomp (B.id₂ k2) (B.hcomp (B.id₂ df2) mBot0))
                    (B.vcomp (B.eqToHom₂ pL4)
                      (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2))) (B.id₂ t1z))
                        (B.eqToHom₂ pL5)))))))))) =
    B.vcomp (B.eqToHom₂ pR0)
      (B.vcomp (B.hcomp (B.id₂ t1z'') (B.hcomp (B.id₂ f1') (B.hcomp sw1_mid (B.id₂ g1))))
        (B.vcomp (B.eqToHom₂ pR1)
          (B.vcomp (B.hcomp (B.hcomp mTop0 (B.id₂ f1)) (B.id₂ k7))
            (B.vcomp (B.eqToHom₂ pR2)
              (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') mF0) (B.id₂ k7))
                (B.vcomp (B.eqToHom₂ pR3)
                  (B.vcomp (B.hcomp (B.id₂ k8) (B.hcomp hG_nat_tzb (B.id₂ g1)))
                    (B.vcomp (B.eqToHom₂ pR4)
                      (B.vcomp (B.hcomp (B.id₂ k8) (B.hcomp (B.id₂ g2b') mBot0))
                        (B.eqToHom₂ pR5)))))))))) := by
  subst qK1 qK2 qK7 qK8
  rw [s2_hcomp_assoc_r B mTop0 (B.id₂ g1') (B.id₂ (B.comp₁ df1 g1)), B.hcomp_id g1' (B.comp₁ df1 g1),
      s2_hcomp_eq_right B mTop0 (B.assoc₁ g1' df1 g1).symm,
      s2_hcomp_assoc_r B (B.id₂ f2') hG_nat_tz' (B.id₂ (B.comp₁ df1 g1)),
      s2_hcomp_assoc_l B (B.id₂ (B.comp₁ f2' g2')) (B.id₂ df2) mBot0, B.hcomp_id (B.comp₁ f2' g2') df2,
      s2_hcomp_assoc_r B mTop0 (B.id₂ f1) (B.id₂ (B.comp₁ g1b' g1)), B.hcomp_id f1 (B.comp₁ g1b' g1),
      s2_hcomp_eq_right B mTop0 (B.assoc₁ f1 g1b' g1).symm,
      s2_hcomp_assoc_r B (B.id₂ f2') mF0 (B.id₂ (B.comp₁ g1b' g1)),
      s2_hcomp_assoc_l B (B.id₂ (B.comp₁ f2' f2)) (B.id₂ g2b') mBot0, B.hcomp_id (B.comp₁ f2' f2) g2b']
  s2_eq_norm B
  have h := s2_cubeComp_whiskerL_swap B
    (B.vcomp (B.eqToHom₂ qTop1) (B.vcomp mTop0 (B.eqToHom₂ qTop2)))
    (B.vcomp (B.eqToHom₂ qBot1) (B.vcomp mBot0 (B.eqToHom₂ qBot2)))
    sw1_mid sw2_mid hG_nat_tz' hG_nat_tzb
    (B.vcomp (B.eqToHom₂ qF1) (B.vcomp mF0 (B.eqToHom₂ qF2)))
    (B.vcomp (B.eqToHom₂ qDF1) (B.vcomp dmF0 (B.eqToHom₂ qDF2)))
    hMid
    (pL0 := by rw [← pL0, qTop1]; simp only [B.assoc₁])
    (pL5 := pL5)
    (pR0 := pR0)
    (pR5 := by rw [pR5, qBot2]; simp only [B.assoc₁])
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B] at h
  exact h

/-- Unwrapped version for `cubeCompSwap_whiskerR_app` where `mTop0` and `mF0` have no `eqToHom₂` wrappers. -/
private theorem s2_cubeComp_whiskerR_swap_unwrapped (B : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : B.Obj}
    {t1z : B.Hom x0 x1} {t1z'' : B.Hom x10 x11}
    {g1 : B.Hom x0 x2} {g2 : B.Hom x1 x3}
    {dtzb : B.Hom x2 x3} {tzb : B.Hom x4 x5}
    {g1b' : B.Hom x2 x4} {g2b' : B.Hom x3 x5}
    {df1 : B.Hom x2 x6} {df2 : B.Hom x3 x7}
    {dtz' : B.Hom x6 x7} {tz' : B.Hom x8 x9}
    {g1' : B.Hom x6 x8} {g2' : B.Hom x7 x9}
    {f1 : B.Hom x4 x8} {f2 : B.Hom x5 x9}
    {f1' : B.Hom x8 x10} {f2' : B.Hom x9 x11}
    {mBot_s mBot_t : B.Hom x0 x3} {dmF_s dmF_t : B.Hom x2 x7}
    (mTop0 : B.Hom2 (B.comp₁ f2' tz') (B.comp₁ t1z'' f1'))
    (mBot0 : B.Hom2 mBot_s mBot_t) (qBot1 : mBot_t = B.comp₁ dtzb g1) (qBot2 : B.comp₁ g2 t1z = mBot_s)
    (sw1_mid : B.Hom2 (B.comp₁ f1 g1b') (B.comp₁ g1' df1))
    (sw2_mid : B.Hom2 (B.comp₁ f2 g2b') (B.comp₁ g2' df2))
    (hG_nat_tz' : B.Hom2 (B.comp₁ g2' dtz') (B.comp₁ tz' g1'))
    (hG_nat_tzb : B.Hom2 (B.comp₁ g2b' dtzb) (B.comp₁ tzb g1b'))
    (mF0 : B.Hom2 (B.comp₁ f2 tzb) (B.comp₁ tz' f1))
    (dmF0 : B.Hom2 dmF_s dmF_t) (qDF1 : dmF_t = B.comp₁ dtz' df1) (qDF2 : B.comp₁ df2 dtzb = dmF_s)
    (hMid :
      B.vcomp (B.hcomp hG_nat_tz' (B.id₂ df1))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' dtz' df1).symm)
          (B.vcomp (B.hcomp (B.id₂ g2') (B.vcomp (B.eqToHom₂ qDF1) (B.vcomp dmF0 (B.eqToHom₂ qDF2))))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ g2' df2 dtzb))
              (B.hcomp sw2_mid (B.id₂ dtzb))))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ tz' g1' df1).symm)
        (B.vcomp (B.hcomp (B.id₂ tz') sw1_mid)
          (B.vcomp (B.eqToHom₂ (B.assoc₁ tz' f1 g1b'))
            (B.vcomp (B.hcomp mF0 (B.id₂ g1b'))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ f2 tzb g1b').symm)
                (B.vcomp (B.hcomp (B.id₂ f2) hG_nat_tzb)
                  (B.eqToHom₂ (B.assoc₁ f2 g2b' dtzb))))))))
    {k1 : B.Hom x0 x6} (qK1 : k1 = B.comp₁ df1 g1)
    {k2 : B.Hom x7 x11} (qK2 : k2 = B.comp₁ f2' g2')
    {k7 : B.Hom x0 x4} (qK7 : k7 = B.comp₁ g1b' g1)
    {k8 : B.Hom x5 x11} (qK8 : k8 = B.comp₁ f2' f2)
    {s1 s2 : B.Hom x0 x11}
    {pL0 : B.comp₁ (B.comp₁ (B.comp₁ t1z'' f1') g1') k1 = s2}
    {pL1 pL2 pL3 pL4 : _}
    {pL5 : s1 = B.comp₁ (B.comp₁ f2' (B.comp₁ (B.comp₁ f2 g2b') g2)) t1z}
    {pR0 : B.comp₁ t1z'' (B.comp₁ f1' (B.comp₁ (B.comp₁ g1' df1) g1)) = s2}
    {pR1 pR2 pR3 pR4 : _}
    {pR5 : s1 = B.comp₁ k8 (B.comp₁ g2b' mBot_s)} :
    B.vcomp (B.eqToHom₂ pL0)
      (B.vcomp (B.hcomp (B.hcomp mTop0 (B.id₂ g1')) (B.id₂ k1))
        (B.vcomp (B.eqToHom₂ pL1)
          (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') hG_nat_tz') (B.id₂ k1))
            (B.vcomp (B.eqToHom₂ pL2)
              (B.vcomp (B.hcomp (B.id₂ k2) (B.hcomp dmF0 (B.id₂ g1)))
                (B.vcomp (B.eqToHom₂ pL3)
                  (B.vcomp (B.hcomp (B.id₂ k2) (B.hcomp (B.id₂ df2) mBot0))
                    (B.vcomp (B.eqToHom₂ pL4)
                      (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') (B.hcomp sw2_mid (B.id₂ g2))) (B.id₂ t1z))
                        (B.eqToHom₂ pL5)))))))))) =
    B.vcomp (B.eqToHom₂ pR0)
      (B.vcomp (B.hcomp (B.id₂ t1z'') (B.hcomp (B.id₂ f1') (B.hcomp sw1_mid (B.id₂ g1))))
        (B.vcomp (B.eqToHom₂ pR1)
          (B.vcomp (B.hcomp (B.hcomp mTop0 (B.id₂ f1)) (B.id₂ k7))
            (B.vcomp (B.eqToHom₂ pR2)
              (B.vcomp (B.hcomp (B.hcomp (B.id₂ f2') mF0) (B.id₂ k7))
                (B.vcomp (B.eqToHom₂ pR3)
                  (B.vcomp (B.hcomp (B.id₂ k8) (B.hcomp hG_nat_tzb (B.id₂ g1)))
                    (B.vcomp (B.eqToHom₂ pR4)
                      (B.vcomp (B.hcomp (B.id₂ k8) (B.hcomp (B.id₂ g2b') mBot0))
                        (B.eqToHom₂ pR5)))))))))) := by
  exact s2_cubeComp_whiskerL_swap_unwrapped B mTop0 rfl rfl mBot0 qBot1 qBot2
    sw1_mid sw2_mid hG_nat_tz' hG_nat_tzb mF0 rfl rfl dmF0 qDF1 qDF2
    (by simp only [s2_eqToHom₂_eq_id B, B.id_vcomp, B.vcomp_id]; exact hMid)
    qK1 qK2 qK7 qK8

/-- Fast functoriality helper for mapping a 5-step vertical pasting without repeated `erw`. -/
private theorem s2_map_nat5 {A B : Strict2Cat} (F : Strict2Functor A B)
    {a c d e : A.Obj} {s t : A.Hom a e}
    {g1 g2 : A.Hom c e} {f1 : A.Hom a c}
    {h2 : A.Hom d e} {k1 k2 : A.Hom a d}
    (α : A.Hom2 g1 g2) (β : A.Hom2 k1 k2)
    (p1 : A.comp₁ g2 f1 = t) (p2 : A.comp₁ h2 k2 = A.comp₁ g1 f1) (p3 : s = A.comp₁ h2 k1) :
    F.mapHom2 (A.vcomp (A.eqToHom₂ p1)
      (A.vcomp (A.hcomp α (A.id₂ f1))
        (A.vcomp (A.eqToHom₂ p2)
          (A.vcomp (A.hcomp (A.id₂ h2) β)
            (A.eqToHom₂ p3))))) =
    B.vcomp (B.eqToHom₂ ((F.map_comp₁ g2 f1).symm.trans (congrArg F.mapHom p1)))
      (B.vcomp (B.hcomp (F.mapHom2 α) (B.id₂ (F.mapHom f1)))
        (B.vcomp (B.eqToHom₂ ((F.map_comp₁ h2 k2).symm.trans ((congrArg F.mapHom p2).trans (F.map_comp₁ g1 f1))))
          (B.vcomp (B.hcomp (B.id₂ (F.mapHom h2)) (F.mapHom2 β))
            (B.eqToHom₂ ((congrArg F.mapHom p3).trans (F.map_comp₁ h2 k1)))))) := by
  simp only [F.map_vcomp, F.map_hcomp, F.map_id₂, F.map_eqToHom₂,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B]

private theorem s2_map_nat5_vcomp3 {A B : Strict2Cat} (F : Strict2Functor A B)
    {a c d e : A.Obj} {s t : A.Hom a e}
    {g0 g1 g2 g3 : A.Hom c e} {f1 : A.Hom a c}
    {h2 : A.Hom d e} {k0 k1 k2 k3 : A.Hom a d}
    (q1 : g2 = g3) (α : A.Hom2 g1 g2) (q2 : g0 = g1)
    (r1 : k2 = k3) (β : A.Hom2 k1 k2) (r2 : k0 = k1)
    (p1 : A.comp₁ g3 f1 = t) (p2 : A.comp₁ h2 k3 = A.comp₁ g0 f1) (p3 : s = A.comp₁ h2 k0) :
    F.mapHom2 (A.vcomp (A.eqToHom₂ p1)
      (A.vcomp (A.hcomp (A.vcomp (A.eqToHom₂ q1) (A.vcomp α (A.eqToHom₂ q2))) (A.id₂ f1))
        (A.vcomp (A.eqToHom₂ p2)
          (A.vcomp (A.hcomp (A.id₂ h2) (A.vcomp (A.eqToHom₂ r1) (A.vcomp β (A.eqToHom₂ r2))))
            (A.eqToHom₂ p3))))) =
    B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (F.mapHom f1)) (congrArg F.mapHom q1)).trans ((F.map_comp₁ g3 f1).symm.trans (congrArg F.mapHom p1))))
      (B.vcomp (B.hcomp (F.mapHom2 α) (B.id₂ (F.mapHom f1)))
        (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (F.mapHom h2)) (congrArg F.mapHom r1)).trans ((F.map_comp₁ h2 k3).symm.trans ((congrArg F.mapHom p2).trans ((F.map_comp₁ g0 f1).trans (congrArg (fun u => B.comp₁ u (F.mapHom f1)) (congrArg F.mapHom q2)))))))
          (B.vcomp (B.hcomp (B.id₂ (F.mapHom h2)) (F.mapHom2 β))
            (B.eqToHom₂ ((congrArg F.mapHom p3).trans ((F.map_comp₁ h2 k0).trans (congrArg (B.comp₁ (F.mapHom h2)) (congrArg F.mapHom r2)))))))) := by
  simp only [F.map_vcomp, F.map_hcomp, F.map_id₂, F.map_eqToHom₂,
    s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B, s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B,
    B.vcomp_assoc, s2_eqToHom₂_vcomp_assoc B, s2_eqToHom₂_vcomp_left B]

private theorem s2_hcomp_vcomp3_id (B : Strict2Cat) {a c d : B.Obj}
    {f0 f1 f2 f3 : B.Hom c d} {k : B.Hom a c}
    {p1 : f2 = f3} {α : B.Hom2 f1 f2} {p2 : f0 = f1} :
    B.hcomp (B.vcomp (B.eqToHom₂ p1) (B.vcomp α (B.eqToHom₂ p2))) (B.id₂ k) =
    B.vcomp (B.eqToHom₂ (congrArg (fun u => B.comp₁ u k) p1))
      (B.vcomp (B.hcomp α (B.id₂ k)) (B.eqToHom₂ (congrArg (fun u => B.comp₁ u k) p2))) := by
  simp only [s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B]

private theorem s2_hcomp_id_vcomp3 (B : Strict2Cat) {a c d : B.Obj}
    {f0 f1 f2 f3 : B.Hom a c} {k : B.Hom c d}
    {p1 : f2 = f3} {α : B.Hom2 f1 f2} {p2 : f0 = f1} :
    B.hcomp (B.id₂ k) (B.vcomp (B.eqToHom₂ p1) (B.vcomp α (B.eqToHom₂ p2))) =
    B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ k) p1))
      (B.vcomp (B.hcomp (B.id₂ k) α) (B.eqToHom₂ (congrArg (B.comp₁ k) p2))) := by
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B]

private theorem s2_hcomp_vcomp5_id (B : Strict2Cat) {a c d : B.Obj}
    {f0 f1 f2 f3 f4 f5 : B.Hom c d} {k : B.Hom a c}
    {p1 : f4 = f5} {α : B.Hom2 f3 f4} {p2 : f2 = f3} {β : B.Hom2 f1 f2} {p3 : f0 = f1} :
    B.hcomp (B.vcomp (B.eqToHom₂ p1) (B.vcomp α (B.vcomp (B.eqToHom₂ p2) (B.vcomp β (B.eqToHom₂ p3))))) (B.id₂ k) =
    B.vcomp (B.eqToHom₂ (congrArg (fun u => B.comp₁ u k) p1))
      (B.vcomp (B.hcomp α (B.id₂ k))
        (B.vcomp (B.eqToHom₂ (congrArg (fun u => B.comp₁ u k) p2))
          (B.vcomp (B.hcomp β (B.id₂ k)) (B.eqToHom₂ (congrArg (fun u => B.comp₁ u k) p3))))) := by
  simp only [s2_hcomp_vcomp_id B, s2_hcomp_eqToHom₂_id B]

private theorem s2_hcomp_id_vcomp5 (B : Strict2Cat) {a c d : B.Obj}
    {f0 f1 f2 f3 f4 f5 : B.Hom a c} {k : B.Hom c d}
    {p1 : f4 = f5} {α : B.Hom2 f3 f4} {p2 : f2 = f3} {β : B.Hom2 f1 f2} {p3 : f0 = f1} :
    B.hcomp (B.id₂ k) (B.vcomp (B.eqToHom₂ p1) (B.vcomp α (B.vcomp (B.eqToHom₂ p2) (B.vcomp β (B.eqToHom₂ p3))))) =
    B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ k) p1))
      (B.vcomp (B.hcomp (B.id₂ k) α)
        (B.vcomp (B.eqToHom₂ (congrArg (B.comp₁ k) p2))
          (B.vcomp (B.hcomp (B.id₂ k) β) (B.eqToHom₂ (congrArg (B.comp₁ k) p3))))) := by
  simp only [s2_hcomp_id_vcomp B, s2_hcomp_id_eqToHom₂ B]

set_option maxHeartbeats 800000 in
/-- Pointwise swap-naturality for left whiskering (`cubeCompCoh_whiskerL`). -/
private theorem cubeCompSwap_whiskerL_app {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b}
    (θ : Diag2Cell F₁ F₂) (x : (Δ.K a z).Obj) :
    let B := Δ.K c z''
    let S := cubeCompSpec e' e e₁₂ σ
    let m1_raw : B.Hom2
        (B.comp₁ (B.comp₁ ((G.app z'').mapHom ((S.nat₁ F₂).app x)) ((S.nat₁ G).app ((F₂.app z).mapObj x)))
          (((Δ.D c e').comp (Δ.D c e)).mapHom ((G.app z).mapHom ((θ.app z).app x))))
        (B.comp₁ ((G.app z'').mapHom ((θ.app z'').app (((Δ.D a e').comp (Δ.D a e)).mapObj x)))
          (B.comp₁ ((G.app z'').mapHom ((S.nat₁ F₁).app x)) ((S.nat₁ G).app ((F₁.app z).mapObj x)))) :=
      B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u _) ((G.app z'').map_comp₁ _ _)).trans (B.assoc₁ _ _ _)))
        (B.vcomp (B.hcomp ((G.app z'').mapHom2 ((S.m₁ θ).app x)) (B.id₂ ((S.nat₁ G).app ((F₁.app z).mapObj x))))
          (B.vcomp (B.eqToHom₂ ((B.assoc₁ _ _ _).symm.trans (congrArg (fun u => B.comp₁ u _) ((G.app z'').map_comp₁ _ _).symm)))
            (B.vcomp (B.hcomp (B.id₂ ((G.app z'').mapHom ((S.nat₁ F₂).app x))) ((S.nat₁ G).natHom ((θ.app z).app x)))
              (B.eqToHom₂ (B.assoc₁ _ _ _)))))
    B.vcomp ((S.m₁ (Diag2Cell.whiskerL G θ)).app x)
      (B.hcomp ((cubeCompSwap e' e G F₂).app x)
        (B.id₂ (((Δ.D c e').comp (Δ.D c e)).mapHom ((G.app z).mapHom ((θ.app z).app x))))) =
    B.vcomp (B.hcomp (B.id₂ ((G.app z'').mapHom ((θ.app z'').app (((Δ.D a e').comp (Δ.D a e)).mapObj x))))
        ((cubeCompSwap e' e G F₁).app x))
      m1_raw := by
  intro B S m1_raw
  have hMid := s2_psnat_natInv_square (G.nat e') ((θ.nat e).app x)
  obtain ⟨_, _, _, hw'⟩ := diag2_whiskerL_nat_app G θ e' ((Δ.D a e).mapObj x)
  obtain ⟨_, _, _, hw⟩ := diag2_whiskerL_nat_app G θ e x
  have hDe := (congrArg (Δ.D c e').mapHom2 hw).trans (s2_map_nat5 (Δ.D c e') _ _ _ _ _)
  dsimp only [m1_raw, S, cubeCompSpec, cubeCompSwap]
  s2_psnat_app
  erw [hw', hDe]
  erw [s2_map_nat5_vcomp3 (G.app z'')]
  dsimp only [Diag1Cell.comp, Diag2Cell.whiskerL, Strict2PsNat.vcomp, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR, Strict2Functor.comp]
  dsimp only [B]
  simp only [(Δ.K c z'').vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K c z'')]
  repeat erw [s2_eqToHom₂_vcomp_left (Δ.K c z'')]
  repeat erw [s2_hcomp_vcomp5_id (Δ.K c z'')]
  repeat erw [s2_hcomp_id_vcomp5 (Δ.K c z'')]
  repeat erw [s2_hcomp_vcomp3_id (Δ.K c z'')]
  repeat erw [s2_hcomp_id_vcomp3 (Δ.K c z'')]
  repeat erw [s2_hcomp_vcomp3_id (Δ.K c z'')]
  repeat erw [s2_hcomp_id_vcomp3 (Δ.K c z'')]
  simp only [(Δ.K c z'').vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_left (Δ.K c z'')]
  repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K c z'')]
  exact s2_cubeComp_whiskerL_swap_unwrapped (Δ.K c z'')
    ((G.app z'').mapHom2 ((θ.nat e').app ((Δ.D a e).mapObj x))) ((G.app z'').map_comp₁ _ _) ((G.app z'').map_comp₁ _ _).symm
    ((Δ.D c e').mapHom2 ((G.nat e).natHom ((θ.app z).app x))) ((Δ.D c e').map_comp₁ _ _) ((Δ.D c e').map_comp₁ _ _).symm
    ((G.nat e').natInv ((F₁.nat e).app x))
    ((G.nat e').natInv ((F₂.nat e).app x))
    ((G.nat e').natHom ((θ.app z').app ((Δ.D a e).mapObj x)))
    ((G.nat e').natHom ((Δ.D b e).mapHom ((θ.app z).app x)))
    ((G.app z'').mapHom2 ((Δ.D b e').mapHom2 ((θ.nat e).app x))) (((G.app z'').comp (Δ.D b e')).map_comp₁ _ _) (((G.app z'').comp (Δ.D b e')).map_comp₁ _ _).symm
    ((Δ.D c e').mapHom2 ((G.app z').mapHom2 ((θ.nat e).app x))) (((Δ.D c e').comp (G.app z')).map_comp₁ _ _) (((Δ.D c e').comp (G.app z')).map_comp₁ _ _).symm
    hMid ((Δ.D c e').map_comp₁ _ _) rfl rfl ((G.app z'').map_comp₁ _ _)

/-- Left whiskering preserves `CubeCoh` for `cubeCompSpec`. -/
theorem cubeCompCoh_whiskerL {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b}
    (φG : CubePhi (cubeCompSpec e' e e₁₂ σ) G)
    (φF₁ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₁)
    (φF₂ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₂)
    (θ : Diag2Cell F₁ F₂)
    (hθ : CubeCoh (cubeCompSpec e' e e₁₂ σ) φF₁ φF₂ θ) :
    CubeCoh (cubeCompSpec e' e e₁₂ σ)
      (cubeCompPhiComp e' e e₁₂ σ φG φF₁)
      (cubeCompPhiComp e' e e₁₂ σ φG φF₂)
      (Diag2Cell.whiskerL G θ) := by
  refine Strict2Mod.ext fun x => ?_
  let B := Δ.K c z''
  let S := cubeCompSpec e' e e₁₂ σ
  dsimp only [CubeCoh] at hθ
  have hθx := congrArg (fun (m : Strict2Mod _ _) => m.app x) hθ
  s2_psnat_app_at hθx
  have hF := s2_map_cubeCoh_core (G.app z'') (φF₁.app x) (φF₂.app x)
    ((S.m₁ θ).app x) ((θ.nat e₁₂).app x) ((θ.app z'').natHom ((σ a).app x))
    ((σ b).natHom ((θ.app z).app x)) hθx
  have h0x := congrArg (fun (m : Strict2Mod _ _) => m.app x)
    (cube_inter_G_lemma (σ b) (σ c) φG (θ.app z))
  dsimp only [CubePhi] at h0x
  s2_psnat_app_at h0x
  have hG := s2_strip_interG_core B
    (φG.app ((F₁.app z).mapObj x)) (φG.app ((F₂.app z).mapObj x))
    ((S.nat₁ G).natHom ((θ.app z).app x)) ((G.nat e₁₂).natHom ((θ.app z).app x))
    ((σ c).natHom ((G.app z).mapHom ((θ.app z).app x)))
    ((G.app z'').mapHom2 ((σ b).natHom ((θ.app z).app x)))
    ((G.app z'').map_comp₁ _ _).symm ((G.app z'').map_comp₁ _ _) h0x
  have hcore := cube_whiskerL_core B _ _ _ _ _ _ _ _ _ _ _ hF hG
  let m1_raw : B.Hom2
      (B.comp₁ (B.comp₁ ((G.app z'').mapHom ((S.nat₁ F₂).app x)) ((S.nat₁ G).app ((F₂.app z).mapObj x)))
        (((Δ.D c e').comp (Δ.D c e)).mapHom ((G.app z).mapHom ((θ.app z).app x))))
      (B.comp₁ ((G.app z'').mapHom ((θ.app z'').app (((Δ.D a e').comp (Δ.D a e)).mapObj x)))
        (B.comp₁ ((G.app z'').mapHom ((S.nat₁ F₁).app x)) ((S.nat₁ G).app ((F₁.app z).mapObj x)))) :=
    B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u _) ((G.app z'').map_comp₁ _ _)).trans (B.assoc₁ _ _ _)))
      (B.vcomp (B.hcomp ((G.app z'').mapHom2 ((S.m₁ θ).app x)) (B.id₂ ((S.nat₁ G).app ((F₁.app z).mapObj x))))
        (B.vcomp (B.eqToHom₂ ((B.assoc₁ _ _ _).symm.trans (congrArg (fun u => B.comp₁ u _) ((G.app z'').map_comp₁ _ _).symm)))
          (B.vcomp (B.hcomp (B.id₂ ((G.app z'').mapHom ((S.nat₁ F₂).app x))) ((S.nat₁ G).natHom ((θ.app z).app x)))
            (B.eqToHom₂ (B.assoc₁ _ _ _)))))
  have hSwap := cubeCompSwap_whiskerL_app e' e e₁₂ σ G θ x
  obtain ⟨_, _, _, hw12⟩ := diag2_whiskerL_nat_app G θ e₁₂ x
  have hRaw :
      B.vcomp (B.hcomp (B.id₂ ((G.app z'').mapHom ((F₂.app z'').mapHom ((σ a).app x)))) m1_raw)
        (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
          (B.vcomp (B.hcomp ((cubeCompRawPhiComp e' e e₁₂ σ φG φF₂).app x)
              (B.id₂ (((Δ.D c e').comp (Δ.D c e)).mapHom ((G.app z).mapHom ((θ.app z).app x)))))
            (B.eqToHom₂ (B.assoc₁ _ _ _).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
        (B.vcomp (B.hcomp ((Strict2PsNat.whiskerL (G.app z'') (θ.app z'')).natHom ((σ a).app x))
            (B.id₂ (B.comp₁ ((G.app z'').mapHom ((S.nat₁ F₁).app x)) ((S.nat₁ G).app ((F₁.app z).mapObj x)))))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
            (B.vcomp (B.hcomp (B.id₂ ((G.app z'').mapHom ((θ.app z'').app ((Δ.D a e₁₂).mapObj x))))
                ((cubeCompRawPhiComp e' e e₁₂ σ φG φF₁).app x))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
                (B.vcomp (B.hcomp (((Diag2Cell.whiskerL G θ).nat e₁₂).app x)
                    (B.id₂ ((σ c).app ((G.app z).mapObj ((F₁.app z).mapObj x)))))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
                    (B.hcomp (B.id₂ (((G.comp F₂).nat e₁₂).app x))
                      ((σ c).natHom ((G.app z).mapHom ((θ.app z).app x)))))))))) := by
    dsimp only [m1_raw, cubeCompRawPhiComp]
    rw [hw12]
    s2_psnat_app
    simp only [diag1_comp_app, diag1_comp_nat, s2fun_comp_obj]
    exact s2_wrap_whiskerL_core B ((G.app z'').mapHom2 (φF₁.app x)) ((G.app z'').mapHom2 (φF₂.app x))
      (φG.app ((F₁.app z).mapObj x)) (φG.app ((F₂.app z).mapObj x))
      ((G.app z'').mapHom2 ((S.m₁ θ).app x)) ((G.app z'').mapHom2 ((θ.nat e₁₂).app x))
      ((S.nat₁ G).natHom ((θ.app z).app x)) ((G.nat e₁₂).natHom ((θ.app z).app x))
      ((Strict2PsNat.whiskerL (G.app z'') (θ.app z'')).natHom ((σ a).app x))
      ((σ c).natHom ((G.app z).mapHom ((θ.app z).app x)))
      hcore rfl rfl rfl rfl rfl rfl rfl rfl
  have hPost := s2_cube_post_swap B
    ((cubeCompRawPhiComp e' e e₁₂ σ φG φF₁).app x)
    ((cubeCompRawPhiComp e' e e₁₂ σ φG φF₂).app x)
    ((cubeCompSwap e' e G F₁).app x)
    ((cubeCompSwap e' e G F₂).app x)
    m1_raw
    ((S.m₁ (Diag2Cell.whiskerL G θ)).app x)
    (((Diag2Cell.whiskerL G θ).nat e₁₂).app x)
    ((Strict2PsNat.whiskerL (G.app z'') (θ.app z'')).natHom ((σ a).app x))
    ((σ c).natHom ((G.app z).mapHom ((θ.app z).app x)))
    hSwap hRaw
  dsimp only [CubeCoh, cubeCompPhiComp]
  s2_psnat_app
  exact hPost

set_option maxHeartbeats 800000 in
/-- Pointwise swap-naturality for right whiskering (`cubeCompCoh_whiskerR`). -/
private theorem cubeCompSwap_whiskerR_app {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} {G₁ G₂ : Diag1Cell Δ b c} (η : Diag2Cell G₁ G₂)
    (F : Diag1Cell Δ a b) (x : (Δ.K a z).Obj) :
    let B := Δ.K c z''
    let S := cubeCompSpec e' e e₁₂ σ
    let m1_raw : B.Hom2
        (B.comp₁ (B.comp₁ ((G₂.app z'').mapHom ((S.nat₁ F).app x)) ((S.nat₁ G₂).app ((F.app z).mapObj x)))
          (((Δ.D c e').comp (Δ.D c e)).mapHom ((η.app z).app ((F.app z).mapObj x))))
        (B.comp₁ ((η.app z'').app ((F.app z'').mapObj (((Δ.D a e').comp (Δ.D a e)).mapObj x)))
          (B.comp₁ ((G₁.app z'').mapHom ((S.nat₁ F).app x)) ((S.nat₁ G₁).app ((F.app z).mapObj x)))) :=
      B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
        (B.vcomp (B.hcomp ((η.app z'').natInv ((S.nat₁ F).app x)) (B.id₂ ((S.nat₁ G₁).app ((F.app z).mapObj x))))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
            (B.vcomp (B.hcomp (B.id₂ ((G₂.app z'').mapHom ((S.nat₁ F).app x))) ((S.m₁ η).app ((F.app z).mapObj x)))
              (B.eqToHom₂ (B.assoc₁ _ _ _)))))
    B.vcomp ((S.m₁ (Diag2Cell.whiskerR η F)).app x)
      (B.hcomp ((cubeCompSwap e' e G₂ F).app x)
        (B.id₂ (((Δ.D c e').comp (Δ.D c e)).mapHom ((η.app z).app ((F.app z).mapObj x))))) =
    B.vcomp (B.hcomp (B.id₂ ((η.app z'').app ((F.app z'').mapObj (((Δ.D a e').comp (Δ.D a e)).mapObj x))))
        ((cubeCompSwap e' e G₁ F).app x))
      m1_raw := by
  intro B S m1_raw
  have hMid0 := s2_mod_natInv_naturality (η.nat e') ((F.nat e).app x)
  dsimp only [Strict2PsNat.vcomp, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR] at hMid0
  simp only [s2fun_comp_obj, s2fun_comp_hom, (Δ.K c z'').vcomp_assoc] at hMid0
  have hMid := s2_eq_vcomp6_cancel_right hMid0
  have hDe := (congrArg (Δ.D c e').mapHom2 (diag2_whiskerR_nat_app η F e x)).trans (s2_map_nat5 (Δ.D c e') _ _ _ _ _)
  dsimp only [m1_raw, S, cubeCompSpec, cubeCompSwap]
  s2_psnat_app
  erw [diag2_whiskerR_nat_app, hDe]
  dsimp only [Diag2Cell.whiskerR]
  repeat erw [PsNat2Cat_eqToHom₂_app]
  dsimp only [Diag1Cell.comp, Strict2PsNat.vcomp, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR, Strict2Functor.comp]
  erw [s2_psnat_natInv_comp (η.app z'') ((F.nat e').app ((Δ.D a e).mapObj x)) ((Δ.D b e').mapHom ((F.nat e).app x))]
  dsimp only [B]
  simp only [(Δ.K c z'').vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K c z'')]
  repeat erw [s2_eqToHom₂_vcomp_left (Δ.K c z'')]
  repeat erw [s2_hcomp_vcomp5_id (Δ.K c z'')]
  repeat erw [s2_hcomp_id_vcomp5 (Δ.K c z'')]
  repeat erw [s2_hcomp_vcomp3_id (Δ.K c z'')]
  repeat erw [s2_hcomp_id_vcomp3 (Δ.K c z'')]
  repeat erw [s2_hcomp_vcomp3_id (Δ.K c z'')]
  repeat erw [s2_hcomp_id_vcomp3 (Δ.K c z'')]
  simp only [(Δ.K c z'').vcomp_assoc]
  repeat erw [s2_eqToHom₂_vcomp_left (Δ.K c z'')]
  repeat erw [s2_eqToHom₂_vcomp_assoc (Δ.K c z'')]
  exact s2_cubeComp_whiskerR_swap_unwrapped (Δ.K c z'')
    ((η.app z'').natInv ((F.nat e').app ((Δ.D a e).mapObj x)))
    ((Δ.D c e').mapHom2 ((η.nat e).app ((F.app z).mapObj x))) ((Δ.D c e').map_comp₁ _ _) ((Δ.D c e').map_comp₁ _ _).symm
    ((G₁.nat e').natInv ((F.nat e).app x))
    ((G₂.nat e').natInv ((F.nat e).app x))
    ((η.nat e').app ((F.app z').mapObj ((Δ.D a e).mapObj x)))
    ((η.nat e').app ((Δ.D b e).mapObj ((F.app z).mapObj x)))
    ((η.app z'').natInv ((Δ.D b e').mapHom ((F.nat e).app x)))
    ((Δ.D c e').mapHom2 ((η.app z').natInv ((F.nat e).app x))) ((Δ.D c e').map_comp₁ _ _) ((Δ.D c e').map_comp₁ _ _).symm
    hMid ((Δ.D c e').map_comp₁ _ _) rfl rfl ((G₂.app z'').map_comp₁ _ _)

/-- Right whiskering preserves `CubeCoh` for `cubeCompSpec`. -/
theorem cubeCompCoh_whiskerR {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} {G₁ G₂ : Diag1Cell Δ b c} (η : Diag2Cell G₁ G₂)
    (F : Diag1Cell Δ a b)
    (φG₁ : CubePhi (cubeCompSpec e' e e₁₂ σ) G₁)
    (φG₂ : CubePhi (cubeCompSpec e' e e₁₂ σ) G₂)
    (φF : CubePhi (cubeCompSpec e' e e₁₂ σ) F)
    (hη : CubeCoh (cubeCompSpec e' e e₁₂ σ) φG₁ φG₂ η) :
    CubeCoh (cubeCompSpec e' e e₁₂ σ)
      (cubeCompPhiComp e' e e₁₂ σ φG₁ φF)
      (cubeCompPhiComp e' e e₁₂ σ φG₂ φF)
      (Diag2Cell.whiskerR η F) := by
  refine Strict2Mod.ext fun x => ?_
  let B := Δ.K c z''
  let S := cubeCompSpec e' e e₁₂ σ
  dsimp only [CubeCoh] at hη
  have hηx := congrArg (fun (m : Strict2Mod _ _) => m.app ((F.app z).mapObj x)) hη
  s2_psnat_app_at hηx
  have h0x := congrArg (fun (m : Strict2Mod _ _) => m.app x)
    (cube_inter_F_lemma (σ a) (σ b) φF (η.app z''))
  dsimp only [CubePhi] at h0x
  s2_psnat_app_at h0x
  have hF := s2_strip_interF_core B
    (B.vcomp (B.eqToHom₂ ((G₁.app z'').map_comp₁ _ _)) (B.vcomp ((G₁.app z'').mapHom2 (φF.app x)) (B.eqToHom₂ ((G₁.app z'').map_comp₁ _ _).symm)))
    (B.vcomp (B.eqToHom₂ ((G₂.app z'').map_comp₁ _ _)) (B.vcomp ((G₂.app z'').mapHom2 (φF.app x)) (B.eqToHom₂ ((G₂.app z'').map_comp₁ _ _).symm)))
    ((η.app z'').natInv ((S.nat₁ F).app x)) ((η.app z'').natInv ((F.nat e₁₂).app x))
    ((η.app z'').natHom ((F.app z'').mapHom ((σ a).app x)))
    ((η.app z'').natHom ((σ b).app ((F.app z).mapObj x))) h0x
  have hcore := cube_whiskerR_core B _ _ _ _ _ _ _ _ _ _ _ hηx hF
  let m1_raw : B.Hom2
      (B.comp₁ (B.comp₁ ((G₂.app z'').mapHom ((S.nat₁ F).app x)) ((S.nat₁ G₂).app ((F.app z).mapObj x)))
        (((Δ.D c e').comp (Δ.D c e)).mapHom ((η.app z).app ((F.app z).mapObj x))))
      (B.comp₁ ((η.app z'').app ((F.app z'').mapObj (((Δ.D a e').comp (Δ.D a e)).mapObj x)))
        (B.comp₁ ((G₁.app z'').mapHom ((S.nat₁ F).app x)) ((S.nat₁ G₁).app ((F.app z).mapObj x)))) :=
    B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
      (B.vcomp (B.hcomp ((η.app z'').natInv ((S.nat₁ F).app x)) (B.id₂ ((S.nat₁ G₁).app ((F.app z).mapObj x))))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
          (B.vcomp (B.hcomp (B.id₂ ((G₂.app z'').mapHom ((S.nat₁ F).app x))) ((S.m₁ η).app ((F.app z).mapObj x)))
            (B.eqToHom₂ (B.assoc₁ _ _ _)))))
  have hSwap := cubeCompSwap_whiskerR_app e' e e₁₂ σ η F x
  have hRaw :
      B.vcomp (B.hcomp (B.id₂ ((G₂.app z'').mapHom ((F.app z'').mapHom ((σ a).app x)))) m1_raw)
        (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
          (B.vcomp (B.hcomp ((cubeCompRawPhiComp e' e e₁₂ σ φG₂ φF).app x)
              (B.id₂ (((Δ.D c e').comp (Δ.D c e)).mapHom ((η.app z).app ((F.app z).mapObj x)))))
            (B.eqToHom₂ (B.assoc₁ _ _ _).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
        (B.vcomp (B.hcomp ((η.app z'').natHom ((F.app z'').mapHom ((σ a).app x)))
            (B.id₂ (B.comp₁ ((G₁.app z'').mapHom ((S.nat₁ F).app x)) ((S.nat₁ G₁).app ((F.app z).mapObj x)))))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
            (B.vcomp (B.hcomp (B.id₂ ((η.app z'').app ((F.app z'').mapObj ((Δ.D a e₁₂).mapObj x))))
                ((cubeCompRawPhiComp e' e e₁₂ σ φG₁ φF).app x))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
                (B.vcomp (B.hcomp (((Diag2Cell.whiskerR η F).nat e₁₂).app x)
                    (B.id₂ ((σ c).app ((G₁.app z).mapObj ((F.app z).mapObj x)))))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
                    (B.hcomp (B.id₂ (((G₂.comp F).nat e₁₂).app x))
                      ((σ c).natHom ((η.app z).app ((F.app z).mapObj x)))))))))) := by
    dsimp only [m1_raw, cubeCompRawPhiComp]
    rw [diag2_whiskerR_nat_app]
    s2_psnat_app
    simp only [diag1_comp_app, diag1_comp_nat, s2fun_comp_obj]
    exact s2_wrap_whiskerR_core B ((G₁.app z'').mapHom2 (φF.app x)) ((G₂.app z'').mapHom2 (φF.app x))
      (φG₁.app ((F.app z).mapObj x)) (φG₂.app ((F.app z).mapObj x))
      ((η.app z'').natInv ((S.nat₁ F).app x)) ((η.app z'').natInv ((F.nat e₁₂).app x))
      ((S.m₁ η).app ((F.app z).mapObj x)) ((η.nat e₁₂).app ((F.app z).mapObj x))
      ((η.app z'').natHom ((F.app z'').mapHom ((σ a).app x))) ((σ c).natHom ((η.app z).app ((F.app z).mapObj x)))
      hcore rfl rfl rfl rfl rfl rfl rfl rfl
  have hPost := s2_cube_post_swap B
    ((cubeCompRawPhiComp e' e e₁₂ σ φG₁ φF).app x)
    ((cubeCompRawPhiComp e' e e₁₂ σ φG₂ φF).app x)
    ((cubeCompSwap e' e G₁ F).app x)
    ((cubeCompSwap e' e G₂ F).app x)
    m1_raw
    ((S.m₁ (Diag2Cell.whiskerR η F)).app x)
    (((Diag2Cell.whiskerR η F).nat e₁₂).app x)
    ((η.app z'').natHom ((F.app z'').mapHom ((σ a).app x)))
    ((σ c).natHom ((η.app z).app ((F.app z).mapObj x)))
    hSwap hRaw
  dsimp only [CubeCoh, cubeCompPhiComp]
  s2_psnat_app
  exact hPost

end CubeCompCoherence

end TriDHTT
