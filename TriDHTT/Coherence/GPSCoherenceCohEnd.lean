import TriDHTT.Coherence.GPSCoherenceUnmate

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 2: Gray Unmating Helpers & `S2AdjEquiv` Lifts -/

section GrayUnmateHelpers

/-- `G.toGPSTricategory.comp₃ Ψ (id₃ (id₂ f))` equals `G.whiskerR₃ Ψ f` up to `eqToHom₂`. -/
theorem gray_comp₃_id_right_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂}
    (Ψ : G.Hom₃ β₁ β₂) (f : G.Hom₁ a b) :
    G.toGPSTricategory.comp₃ Ψ (G.toGPSTricategory.id₃ (G.toGPSTricategory.id₂ f)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β₂ f).symm)
        ((G.hom a c).vcomp (G.whiskerR₃ Ψ f)
          ((G.hom a c).eqToHom₂ (G.interSrc_id_right β₁ f))) := by
  dsimp only [GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₃, GPSTricategoryData.id₃,
    GPSTricategoryData.id₂, Bicategory.ofStrict2Cat, GrayCore.interSrc]
  have hL : G.whiskerL₃ g₁ ((G.hom a b).id₂ ((G.hom a b).id₁ f)) =
      (G.hom a c).id₂ (G.whiskerL₂ g₁ ((G.hom a b).id₁ f)) := G.whiskerL₃_id g₁ _
  rw [hL]
  have hEq := (G.hom a c).hcomp_eqToHom₂_right_comm (G.whiskerR₃ Ψ f) (G.whiskerL₂_id g₁ f)
  have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ (G.whiskerR₂ β₂ f)) (G.whiskerL₂_id g₁ f).symm))) hEq
  rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
  rw [h1]
  have h2 := (G.hom a c).hcomp_id_right (G.whiskerR₃ Ψ f)
  have h2' := congrArg (fun w => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id (G.whiskerR₂ β₂ f)).symm) w) h2
  rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h2'
  rw [h2']
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- `G.toGPSTricategory.comp₃ (id₃ (id₂ h)) Φ` equals `G.whiskerL₃ h Φ` up to `eqToHom₂`. -/
theorem gray_comp₃_id_left_eq (G : GrayCategory) {a b c : G.Obj}
    (h : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} {α₁ α₂ : G.Hom₂ f₁ f₂}
    (Φ : G.Hom₃ α₁ α₂) :
    G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.id₂ h)) Φ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_left h α₂).symm)
        ((G.hom a c).vcomp (G.whiskerL₃ h Φ)
          ((G.hom a c).eqToHom₂ (G.interSrc_id_left h α₁))) := by
  dsimp only [GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₃, GPSTricategoryData.id₃,
    GPSTricategoryData.id₂, Bicategory.ofStrict2Cat, GrayCore.interSrc]
  have hR : G.whiskerR₃ ((G.hom b c).id₂ ((G.hom b c).id₁ h)) f₂ =
      (G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ h) f₂) := G.whiskerR₃_id _ f₂
  rw [hR]
  have hEq := (G.hom a c).hcomp_eqToHom₂_left_comm (G.whiskerR₂_id h f₂) (G.whiskerL₃ h Φ)
  have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w (G.whiskerL₂ h α₂)) (G.whiskerR₂_id h f₂).symm))) hEq
  rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
  rw [h1]
  have h2 := (G.hom a c).id_hcomp (G.whiskerL₃ h Φ)
  have h2' := congrArg (fun w => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ (G.whiskerL₂ h α₂)).symm) w) h2
  rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h2'
  rw [h2']
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- `comp2R_merge` in `G.toGPSTricategory` is an `eqToHom₂`. -/
theorem gray_comp2R_merge_isEqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    ∃ h, G.toGPSTricategory.comp2R_merge β₂ β₁ f = (G.hom a c).eqToHom₂ h := by
  dsimp only [GPSTricategoryPre.comp2R_merge, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GrayCategory.compMapCompHom, Bicategory.ofStrict2Cat, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃, GPSTricategoryData.id₂,
    GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂]
  have h1' := G.interInv_id_right β₁ f
  have h2 : G.whiskerR₃ ((G.hom b c).id₂ ((G.hom b c).comp₁ β₂ β₁)) f =
      (G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).comp₁ β₂ β₁) f) := G.whiskerR₃_id _ f
  have h3 : G.whiskerL₃ g₁ ((G.hom a b).eqToHom₂ ((G.hom a b).id_comp₁ ((G.hom a b).id₁ f))) =
      (G.hom a c).eqToHom₂ (congrArg (G.whiskerL₂ g₁) ((G.hom a b).id_comp₁ ((G.hom a b).id₁ f))) :=
    G.whiskerL₃_eqToHom₂ g₁ _
  rw [h2, h3, h1']
  refine ⟨by simp only [G.interSrc_id_right, G.whiskerR₂_comp], ?_⟩
  simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- `comp2L_merge` in `G.toGPSTricategory` is an `eqToHom₂`. -/
theorem gray_comp2L_merge_isEqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    (h : G.Hom₁ b c) {f₁ f₂ f₃ : G.Hom₁ a b} (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    ∃ h', G.toGPSTricategory.comp2L_merge h α₂ α₁ = (G.hom a c).eqToHom₂ h' := by
  dsimp only [GPSTricategoryPre.comp2L_merge, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GrayCategory.compMapCompHom, Bicategory.ofStrict2Cat, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃, GPSTricategoryData.id₂,
    GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂]
  have h1' := G.interInv_id_left h α₂
  have h2 : G.whiskerL₃ h ((G.hom a b).id₂ ((G.hom a b).comp₁ α₂ α₁)) =
      (G.hom a c).id₂ (G.whiskerL₂ h ((G.hom a b).comp₁ α₂ α₁)) := G.whiskerL₃_id h _
  have h3 : G.whiskerR₃ ((G.hom b c).eqToHom₂ ((G.hom b c).id_comp₁ ((G.hom b c).id₁ h))) f₃ =
      (G.hom a c).eqToHom₂ (congrArg (fun w => G.whiskerR₂ w f₃) ((G.hom b c).id_comp₁ ((G.hom b c).id₁ h))) :=
    G.whiskerR₃_eqToHom₂ _ f₃
  rw [h2, h3, h1']
  refine ⟨by simp only [G.interSrc_id_left, G.whiskerL₂_comp], ?_⟩
  simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- `S2AdjEquiv` lift of `grayGammaEquiv`. -/
def grayGammaAdjEquiv (G : GrayCategory) {a b : G.Obj}
    {iB : G.Hom₁ b b} {f : G.Hom₁ a b} {fi : G.Hom₁ a b}
    (eU : S2AdjEquiv (G.hom b b) (G.id₁ b) iB)
    (eB : S2AdjEquiv (G.hom a b) (G.comp₁ iB f) fi) :
    S2AdjEquiv (G.hom a b) (G.comp₁ (G.id₁ b) f) fi :=
  (eB.comp (eU.whiskerR_gray f)).rebind
    (congrArg ((G.hom a b).comp₁ eB.to) (G.interSrc_id_right eU.to f)) rfl

/-- `S2AdjEquiv` lift of `grayDeltaEquiv`. -/
def grayDeltaAdjEquiv (G : GrayCategory) {a b : G.Obj}
    {iA : G.Hom₁ a a} {f : G.Hom₁ a b} {fi : G.Hom₁ a b}
    (eU : S2AdjEquiv (G.hom a a) (G.id₁ a) iA)
    (eB : S2AdjEquiv (G.hom a b) (G.comp₁ f iA) fi) :
    S2AdjEquiv (G.hom a b) (G.comp₁ f (G.id₁ a)) fi :=
  (eB.comp (eU.whiskerL_gray f)).rebind
    (congrArg ((G.hom a b).comp₁ eB.to) (G.interSrc_id_left f eU.to)) rfl

/-- `S2AdjEquiv` lift of `grayOmegaLEquiv`. -/
def grayOmegaLAdjEquiv (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {hg : G.Hom₁ b d} {hgf : G.Hom₁ a d}
    (eHG : S2AdjEquiv (G.hom b d) (G.comp₁ h g) hg)
    (eHGF : S2AdjEquiv (G.hom a d) (G.comp₁ hg f) hgf) :
    S2AdjEquiv (G.hom a d) (G.comp₁ (G.comp₁ h g) f) hgf :=
  (eHGF.comp (eHG.whiskerR_gray f)).rebind
    (congrArg ((G.hom a d).comp₁ eHGF.to) (G.interSrc_id_right eHG.to f)) rfl

/-- `S2AdjEquiv` lift of `grayOmegaREquiv`. -/
def grayOmegaRAdjEquiv (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gf : G.Hom₁ a c} {hgf : G.Hom₁ a d}
    (eGF : S2AdjEquiv (G.hom a c) (G.comp₁ g f) gf)
    (eHGF : S2AdjEquiv (G.hom a d) (G.comp₁ h gf) hgf) :
    S2AdjEquiv (G.hom a d) (G.comp₁ h (G.comp₁ g f)) hgf :=
  (eHGF.comp (eGF.whiskerL_gray h)).rebind
    (congrArg ((G.hom a d).comp₁ eHGF.to) (G.interSrc_id_left h eGF.to)) rfl

/-- Unmating the Gray middle-whiskering coherence `eqToHom₂ (G.whisker_mid₂ h e.to f)`
between `(e.whiskerL_gray h).whiskerR_gray f` and `(e.whiskerR_gray f).whiskerL_gray h`
yields `eqToHom₂ (G.whisker_mid₂ h e.inv f).symm`. -/
theorem s2UnmateNat_eqToHom₂_whiskerLR_gray (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) {g g' : G.Hom₁ b c}
    (e : S2AdjEquiv (G.hom b c) g g') (f : G.Hom₁ a b) :
    s2UnmateNat ((e.whiskerL_gray h).whiskerR_gray f).toS2Equiv
        ((e.whiskerR_gray f).whiskerL_gray h).toS2Equiv
        ((G.hom a d).eqToHom₂ (G.whisker_mid₂ h e.to f)) =
      (G.hom a d).eqToHom₂ (G.whisker_mid₂ h e.inv f).symm := by
  unfold s2UnmateNat
  dsimp only [S2AdjEquiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray,
    S2Equiv.whiskerL_gray, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a d).id_vcomp, (G.hom a d).vcomp_id]
  have hMidEps := G.whisker_mid₃ h e.εInv f
  have hPullEps :
      (G.hom a d).hcomp ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f)))
        (G.whiskerR₃ (G.whiskerL₃ h e.εInv) f) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.whisker_mid₂ h ((G.hom b c).comp₁ e.to e.inv) f).symm)
        ((G.hom a d).vcomp ((G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerR₃ e.εInv f))
            ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))))
          ((G.hom a d).eqToHom₂ (G.whisker_mid₂ h ((G.hom b c).id₁ g') f))) := by
    have h0 := congrArg ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.whisker_mid₂ h ((G.hom b c).comp₁ e.to e.inv) f).symm)) hMidEps
    rw [← (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_cancel_left, (G.hom a d).id_vcomp] at h0
    exact h0
  have hReassocEps :
      (G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerR₂ e.inv f)))
        ((G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerR₃ e.εInv f)) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f)))) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerR₂ e.inv f))
            (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).comp₁ e.to e.inv) f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))))
        ((G.hom a d).vcomp ((G.hom a d).hcomp ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerR₂ e.inv f)))
              (G.whiskerL₃ h (G.whiskerR₃ e.εInv f))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))))
          ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerR₂ e.inv f))
            (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).id₁ g') f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))).symm)) := by
    have h0 := s2_assoc_nat (G.hom a d) ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerR₂ e.inv f)))
      (G.whiskerL₃ h (G.whiskerR₃ e.εInv f)) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f)))
    have h1 := congrArg (fun w => (G.hom a d).vcomp w ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerR₂ e.inv f))
      (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).id₁ g') f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))).symm)) h0
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a d).vcomp_id] at h1
    exact h1.symm
  rw [hPullEps]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, (G.hom a d).vcomp_assoc]
  rw [hReassocEps]
  have hReassocEta :
      (G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerR₃ e.ηInv f))
        ((G.hom a d).id₂ ((G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) (G.whiskerR₂ (G.whiskerL₂ h e.inv) f))) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).id₁ g) f))) (G.whisker_mid₂ h e.inv f).symm))
        ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).id₁ g) f)) (G.whiskerL₂ h (G.whiskerR₂ e.inv f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))))
          ((G.hom a d).vcomp ((G.hom a d).hcomp ((G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerR₃ e.ηInv f))
                ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerR₂ e.inv f)))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))))
            ((G.hom a d).eqToHom₂ ((congrArg ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).comp₁ e.inv e.to) f))) (G.whisker_mid₂ h e.inv f)).trans
              ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).comp₁ e.inv e.to) f)) (G.whiskerL₂ h (G.whiskerR₂ e.inv f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))).symm)))) := by
    have h0 := (G.hom a d).hcomp_eqToHom₂_right_comm (G.whiskerL₃ h (G.whiskerR₃ e.ηInv f)) (G.whisker_mid₂ h e.inv f)
    have h0' := congrArg ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).id₁ g) f))) (G.whisker_mid₂ h e.inv f).symm))) h0
    rw [← (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_cancel_left, (G.hom a d).id_vcomp] at h0'
    rw [h0', ← (G.hom a d).hcomp_id (G.whiskerL₂ h (G.whiskerR₂ e.inv f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))]
    have hA := s2_assoc_nat (G.hom a d) (G.whiskerL₃ h (G.whiskerR₃ e.ηInv f))
      ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerR₂ e.inv f))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f)))
    have hA1 := congrArg (fun w => (G.hom a d).vcomp w ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerR₂ ((G.hom b c).comp₁ e.inv e.to) f)) (G.whiskerL₂ h (G.whiskerR₂ e.inv f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))).symm)) hA
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a d).vcomp_id] at hA1
    rw [← hA1]
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [hReassocEta]
  simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a d).id_vcomp, (G.hom a d).vcomp_id]
  have hTri := congrArg (fun w => (G.hom a d).hcomp w ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))))
    ((e.whiskerR_gray f).whiskerL_gray h).triangle_right_inv
  dsimp only [S2AdjEquiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray,
    S2Equiv.whiskerL_gray, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃] at hTri
  rw [(G.hom a d).hcomp_id (G.whiskerL₂ h (G.whiskerR₂ e.inv f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g' f))] at hTri
  simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a d).id_vcomp, (G.hom a d).vcomp_id] at hTri
  have hTri' := congrArg (fun w => (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.whisker_mid₂ h e.inv f).symm) w) hTri
  rw [(G.hom a d).vcomp_id] at hTri'
  repeat erw [s2_eqToHom₂_hcomp_id_right] at hTri'
  repeat erw [(G.hom a d).vcomp_assoc] at hTri'
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc] at hTri'
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq] at hTri'
  repeat erw [s2_eqToHom₂_hcomp_id_left]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
  exact hTri'

/-- `S2AdjEquiv` for the 3-fold source equivalence `u3 • (u2 • u1)` in `unitCohLHS/RHS`. -/
def grayUnitLAdjEquiv (G : GrayCategory) {a b c : G.Obj}
    {iB : G.Hom₁ b b} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gI : G.Hom₁ b c} {gIf : G.Hom₁ a c}
    (eU : S2AdjEquiv (G.hom b b) (G.id₁ b) iB)
    (eGI : S2AdjEquiv (G.hom b c) (G.comp₁ g iB) gI)
    (eGIf : S2AdjEquiv (G.hom a c) (G.comp₁ gI f) gIf) :
    S2AdjEquiv (G.hom a c) (G.comp₁ (G.comp₁ g (G.id₁ b)) f) gIf :=
  (eGIf.comp ((grayDeltaAdjEquiv G eU eGI).whiskerR_gray f)).rebind
    (by
      change (G.hom a c).comp₁ eGIf.to
          ((G.hom a c).comp₁ (G.interSrc eGI.to ((G.hom a b).id₁ f))
            (G.interSrc (G.interSrc ((G.hom b c).id₁ g) eU.to) ((G.hom a b).id₁ f))) =
        (G.hom a c).comp₁ eGIf.to
          (G.whiskerR₂ ((G.hom b c).comp₁ eGI.to (G.interSrc ((G.hom b c).id₁ g) eU.to)) f)
      rw [G.whiskerR₂_comp, G.interSrc_id_right, G.interSrc_id_right])
    rfl

/-- An equality `h : x = y` in a `Strict2Cat` yields an `S2AdjEquiv`. -/
def S2AdjEquiv.ofEq (C : Strict2Cat) {x y : C.Obj} (h : x = y) : S2AdjEquiv C x y where
  to := C.eqToHom₁ h
  inv := C.eqToHom₁ h.symm
  η := C.eqToHom₂ (by subst h; exact (C.id_comp₁ (C.id₁ x)).symm)
  ηInv := C.eqToHom₂ (by subst h; exact C.id_comp₁ (C.id₁ x))
  ε := C.eqToHom₂ (by subst h; exact C.id_comp₁ (C.id₁ x))
  εInv := C.eqToHom₂ (by subst h; exact (C.id_comp₁ (C.id₁ x)).symm)
  η_hom_inv := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  η_inv_hom := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  ε_hom_inv := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  ε_inv_hom := by rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_self]
  triangle_left := by
    subst h
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self]
  triangle_right := by
    subst h
    simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self]

/-- Unmating against `eR.comp (S2AdjEquiv.ofEq C h)` reduces to unmating against `eR`. -/
theorem s2UnmateNat_ofEq_comp {C : Strict2Cat} {x x' x'' y z : C.Obj}
    (eL : S2Equiv C x y) (eR : S2Equiv C x'' z) (h : x' = x'')
    {p : C.Hom x x'} {q : C.Hom y z}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ (eR.comp (S2AdjEquiv.ofEq C h).toS2Equiv).to p)) :
    s2UnmateNat eL (eR.comp (S2AdjEquiv.ofEq C h).toS2Equiv) Φ =
      C.vcomp (C.eqToHom₂ (by
          subst h
          change C.comp₁ (C.id₁ x') (C.comp₁ (C.comp₁ (C.id₁ x') p) eL.inv) = C.comp₁ p eL.inv
          rw [C.id_comp₁, C.id_comp₁]))
        (C.vcomp (C.hcomp (C.id₂ (C.eqToHom₁ h.symm))
            (s2UnmateNat eL eR (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to (C.eqToHom₁ h) p)) Φ)))
          (C.eqToHom₂ (C.assoc₁ (C.eqToHom₁ h.symm) eR.inv q))) := by
  subst h
  change s2UnmateNat eL (eR.comp (S2AdjEquiv.id C x').toS2Equiv) Φ =
    C.vcomp (C.eqToHom₂ _) (C.vcomp (C.hcomp (C.id₂ (C.id₁ x'))
      (s2UnmateNat eL eR (C.vcomp (C.eqToHom₂ (C.assoc₁ eR.to (C.id₁ x') p)) Φ))) (C.eqToHom₂ _))
  unfold s2UnmateNat
  dsimp only [S2Equiv.comp, S2AdjEquiv.id]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have h1 : ∀ {u v : C.Hom y x'} (Ψ : C.Hom2 u v),
      C.hcomp (C.id₂ (C.id₁ x')) Ψ =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ v).symm)
        (C.vcomp Ψ (C.eqToHom₂ (C.id_comp₁ u))) := by
    intro u v Ψ
    have h0 := C.id_hcomp Ψ
    have h0' := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ v).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
    exact h0'
  have h2 :
      C.hcomp (C.hcomp (C.id₂ (C.id₁ x')) (C.hcomp eR.ηInv (C.id₂ (C.id₁ x'))))
        (C.id₂ (C.comp₁ p eL.inv)) =
      C.vcomp (C.eqToHom₂ (by simp only [C.id_comp₁, C.comp₁_id]))
        (C.vcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p eL.inv)))
          (C.eqToHom₂ (by simp only [C.id_comp₁, C.comp₁_id, C.assoc₁]))) := by
    have hA := C.id_hcomp (C.hcomp eR.ηInv (C.id₂ (C.id₁ x')))
    have hA' := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ _).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA'
    have hB := C.hcomp_id_right eR.ηInv
    have hB' := congrArg (C.vcomp (C.eqToHom₂ (C.comp₁_id _).symm)) hB
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB'
    rw [hA', hB']
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have h3 : ∀ {u v : C.Hom y z} (Ψ : C.Hom2 u v),
      C.hcomp (C.id₂ (C.comp₁ (C.id₁ x') eR.inv)) Ψ =
      C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w v) (C.id_comp₁ eR.inv).symm))
        (C.vcomp (C.hcomp (C.id₂ eR.inv) Ψ)
          (C.eqToHom₂ (congrArg (fun w => C.comp₁ w u) (C.id_comp₁ eR.inv)))) := by
    intro u v Ψ
    have h0 := C.hcomp_eqToHom₂_left_comm (C.id_comp₁ eR.inv) Ψ
    have h0' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w v) (C.id_comp₁ eR.inv).symm))) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
    exact h0'
  have h4 :
      C.hcomp eR.ηInv (C.id₂ (C.comp₁ (C.comp₁ (C.id₁ x') p) eL.inv)) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x')) (congrArg (fun w => C.comp₁ w eL.inv) (C.id_comp₁ p).symm)))
        (C.vcomp (C.hcomp eR.ηInv (C.id₂ (C.comp₁ p eL.inv)))
          (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ eR.inv eR.to)) (congrArg (fun w => C.comp₁ w eL.inv) (C.id_comp₁ p))))) := by
    have h0 := C.hcomp_eqToHom₂_right_comm eR.ηInv (congrArg (fun w => C.comp₁ w eL.inv) (C.id_comp₁ p))
    have h0' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x')) (congrArg (fun w => C.comp₁ w eL.inv) (C.id_comp₁ p).symm)))) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
    exact h0'
  rw [h2, h4]
  repeat rw [h3]
  repeat rw [h1]
  erw [s2_hcomp_vcomp_left]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_left,
    C.vcomp_assoc, s2_eqToHom₂_vcomp, C.vcomp_eqToHom₂_assoc, C.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  repeat erw [C.vcomp_eqToHom₂_assoc]
  repeat erw [C.vcomp_eqToHom₂_eq]

/-- Unmating against `eR` expressed via `eR.comp ((S2AdjEquiv.ofEq h).whiskerR_gray f)`. -/
theorem s2UnmateNat_ofEq_whiskerR_comp (G : GrayCategory) {a b c : G.Obj}
    {x y z : G.Hom₁ a c} {g₁ g₂ : G.Hom₁ b c} (h : g₁ = g₂) (f : G.Hom₁ a b)
    (eL : S2Equiv (G.hom a c) x y) (eR : S2Equiv (G.hom a c) (G.comp₁ g₂ f) z)
    {p : G.Hom₂ x (G.comp₁ g₁ f)} {q : G.Hom₂ y z}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q eL.to)
      ((G.hom a c).comp₁ (eR.comp ((S2AdjEquiv.ofEq (G.hom b c) h).whiskerR_gray f).toS2Equiv).to p)) :
    s2UnmateNat eL eR
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ eR.to
            (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f) p)) Φ) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
          subst h
          change (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)
              ((G.hom a c).comp₁ p eL.inv) =
            (G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f) p) eL.inv
          exact ((G.hom a c).assoc₁ _ _ _).symm))
        ((G.hom a c).vcomp ((G.hom a c).hcomp
            ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f))
            (s2UnmateNat eL (eR.comp ((S2AdjEquiv.ofEq (G.hom b c) h).whiskerR_gray f).toS2Equiv) Φ))
          ((G.hom a c).eqToHom₂ (by
            subst h
            change (G.hom a c).comp₁ eR.inv q =
              (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)
                ((G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f) eR.inv) q)
            rw [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).id_comp₁]))) := by
  subst h
  change s2UnmateNat eL eR ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ eR.to
        (G.whiskerR₂ ((G.hom b c).id₁ g₁) f) p)) Φ) =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ _) ((G.hom a c).vcomp ((G.hom a c).hcomp
        ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f))
        (s2UnmateNat eL (eR.comp ((S2AdjEquiv.id (G.hom b c) g₁).whiskerR_gray f).toS2Equiv) Φ))
      ((G.hom a c).eqToHom₂ _))
  unfold s2UnmateNat
  dsimp only [S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
    S2AdjEquiv.id, GrayCore.eqToHom₃]
  simp only [G.whiskerR₃_eqToHom₂, s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]
  have hStripW : ∀ {w₀ : G.Hom₁ a c} {u v : G.Hom₂ w₀ (G.comp₁ g₁ f)} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)) Ψ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((congrArg (fun w => (G.hom a c).comp₁ w v) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ v)).symm)
        ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ ((congrArg (fun w => (G.hom a c).comp₁ w u) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ u)))) := by
    intro _ u v Ψ
    have hA := (G.hom a c).hcomp_eqToHom₂_left_comm (G.whiskerR₂_id g₁ f) Ψ
    have hA' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w v) (G.whiskerR₂_id g₁ f)).symm)) hA
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hA'
    rw [hA']
    have hB := (G.hom a c).id_hcomp Ψ
    have hB' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ v).symm)) hB
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hB'
    rw [hB']
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hStripWR : ∀ {w₀ : G.Hom₁ a c} {u v : G.Hom₂ (G.comp₁ g₁ f) w₀} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp Ψ ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((congrArg ((G.hom a c).comp₁ v) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).comp₁_id v)).symm)
        ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ ((congrArg ((G.hom a c).comp₁ u) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).comp₁_id u)))) := by
    intro _ u v Ψ
    have hA := (G.hom a c).hcomp_eqToHom₂_right_comm Ψ (G.whiskerR₂_id g₁ f)
    have hA' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ v) (G.whiskerR₂_id g₁ f)).symm)) hA
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hA'
    rw [hA']
    have hB := (G.hom a c).hcomp_id_right Ψ
    have hB' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id v).symm)) hB
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hB'
    rw [hB']
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hCompInv : ∀ {u v : G.Hom₂ y z} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f) eR.inv)) Ψ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w v) ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ eR.inv))).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ eR.inv) Ψ)
          ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w u) ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ eR.inv))))) := by
    intro u v Ψ
    have h0 := (G.hom a c).hcomp_eqToHom₂_left_comm ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ eR.inv)) Ψ
    have h0' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w v) ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ eR.inv))).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h0'
    exact h0'
  have hEtaStrip : (G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)) ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)))) ((G.hom a c).id₂ ((G.hom a c).comp₁ p eL.inv)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ ((G.hom a c).comp₁ p eL.inv)))
          ((G.hom a c).eqToHom₂ (by simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id, (G.hom a c).assoc₁]))) := by
    rw [hStripW ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f))), hStripWR eR.ηInv]
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hEtaArg : (G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ ((G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f) p) eL.inv)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ ((G.hom a c).id₁ (G.comp₁ g₁ f))) (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ p)))).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ ((G.hom a c).comp₁ p eL.inv)))
          ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ ((G.hom a c).comp₁ eR.inv eR.to)) (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ p)))))) := by
    have h0 := (G.hom a c).hcomp_eqToHom₂_right_comm eR.ηInv (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ p)))
    have h0' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ ((G.hom a c).id₁ (G.comp₁ g₁ f))) (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerR₂_id g₁ f)).trans ((G.hom a c).id_comp₁ p)))).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h0'
    exact h0'
  rw [hEtaStrip, hEtaArg]
  repeat rw [hCompInv]
  repeat rw [hStripW]
  erw [s2_hcomp_vcomp_left]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_left,
    (G.hom a c).vcomp_assoc, s2_eqToHom₂_vcomp,
    (G.hom a c).vcomp_eqToHom₂_assoc, (G.hom a c).vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]
  repeat erw [(G.hom a c).vcomp_eqToHom₂_assoc]
  repeat erw [(G.hom a c).vcomp_eqToHom₂_eq]

/-- Unmating against `eR` expressed via `eR.comp ((S2AdjEquiv.ofEq h).whiskerL_gray g)`. -/
theorem s2UnmateNat_ofEq_whiskerL_comp (G : GrayCategory) {a b c : G.Obj}
    {x y z : G.Hom₁ a c} (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} (h : f₁ = f₂)
    (eL : S2Equiv (G.hom a c) x y) (eR : S2Equiv (G.hom a c) (G.comp₁ g f₂) z)
    {p : G.Hom₂ x (G.comp₁ g f₁)} {q : G.Hom₂ y z}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q eL.to)
      ((G.hom a c).comp₁ (eR.comp ((S2AdjEquiv.ofEq (G.hom a b) h).whiskerL_gray g).toS2Equiv).to p)) :
    s2UnmateNat eL eR
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ eR.to
            (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h)) p)) Φ) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
          subst h
          change (G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))
              ((G.hom a c).comp₁ p eL.inv) =
            (G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)) p) eL.inv
          exact ((G.hom a c).assoc₁ _ _ _).symm))
        ((G.hom a c).vcomp ((G.hom a c).hcomp
            ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h)))
            (s2UnmateNat eL (eR.comp ((S2AdjEquiv.ofEq (G.hom a b) h).whiskerL_gray g).toS2Equiv) Φ))
          ((G.hom a c).eqToHom₂ (by
            subst h
            change (G.hom a c).comp₁ eR.inv q =
              (G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))
                ((G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)) eR.inv) q)
            rw [G.whiskerL₂_id, (G.hom a c).id_comp₁, (G.hom a c).id_comp₁]))) := by
  subst h
  change s2UnmateNat eL eR ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ eR.to
        (G.whiskerL₂ g ((G.hom a b).id₁ f₁)) p)) Φ) =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ _) ((G.hom a c).vcomp ((G.hom a c).hcomp
        ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)))
        (s2UnmateNat eL (eR.comp ((S2AdjEquiv.id (G.hom a b) f₁).whiskerL_gray g).toS2Equiv) Φ))
      ((G.hom a c).eqToHom₂ _))
  unfold s2UnmateNat
  dsimp only [S2Equiv.comp, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray,
    S2AdjEquiv.id, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_eqToHom₂, s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]
  have hStripW : ∀ {w₀ : G.Hom₁ a c} {u v : G.Hom₂ w₀ (G.comp₁ g f₁)} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))) Ψ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((congrArg (fun w => (G.hom a c).comp₁ w v) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ v)).symm)
        ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ ((congrArg (fun w => (G.hom a c).comp₁ w u) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ u)))) := by
    intro _ u v Ψ
    have hA := (G.hom a c).hcomp_eqToHom₂_left_comm (G.whiskerL₂_id g f₁) Ψ
    have hA' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w v) (G.whiskerL₂_id g f₁)).symm)) hA
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hA'
    rw [hA']
    have hB := (G.hom a c).id_hcomp Ψ
    have hB' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ v).symm)) hB
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hB'
    rw [hB']
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hStripWR : ∀ {w₀ : G.Hom₁ a c} {u v : G.Hom₂ (G.comp₁ g f₁) w₀} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp Ψ ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((congrArg ((G.hom a c).comp₁ v) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).comp₁_id v)).symm)
        ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ ((congrArg ((G.hom a c).comp₁ u) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).comp₁_id u)))) := by
    intro _ u v Ψ
    have hA := (G.hom a c).hcomp_eqToHom₂_right_comm Ψ (G.whiskerL₂_id g f₁)
    have hA' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ v) (G.whiskerL₂_id g f₁)).symm)) hA
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hA'
    rw [hA']
    have hB := (G.hom a c).hcomp_id_right Ψ
    have hB' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id v).symm)) hB
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hB'
    rw [hB']
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hCompInv : ∀ {u v : G.Hom₂ y z} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)) eR.inv)) Ψ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w v) ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ eR.inv))).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ eR.inv) Ψ)
          ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w u) ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ eR.inv))))) := by
    intro u v Ψ
    have h0 := (G.hom a c).hcomp_eqToHom₂_left_comm ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ eR.inv)) Ψ
    have h0' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w v) ((congrArg (fun w => (G.hom a c).comp₁ w eR.inv) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ eR.inv))).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h0'
    exact h0'
  have hEtaStrip : (G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))) ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))))) ((G.hom a c).id₂ ((G.hom a c).comp₁ p eL.inv)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerL₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ ((G.hom a c).comp₁ p eL.inv)))
          ((G.hom a c).eqToHom₂ (by simp only [G.whiskerL₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id, (G.hom a c).assoc₁]))) := by
    rw [hStripW ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)))), hStripWR eR.ηInv]
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hEtaArg : (G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ ((G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)) p) eL.inv)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ ((G.hom a c).id₁ (G.comp₁ g f₁))) (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ p)))).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp eR.ηInv ((G.hom a c).id₂ ((G.hom a c).comp₁ p eL.inv)))
          ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ ((G.hom a c).comp₁ eR.inv eR.to)) (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ p)))))) := by
    have h0 := (G.hom a c).hcomp_eqToHom₂_right_comm eR.ηInv (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ p)))
    have h0' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ ((G.hom a c).id₁ (G.comp₁ g f₁))) (congrArg (fun w => (G.hom a c).comp₁ w eL.inv) ((congrArg (fun w => (G.hom a c).comp₁ w p) (G.whiskerL₂_id g f₁)).trans ((G.hom a c).id_comp₁ p)))).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h0'
    exact h0'
  rw [hEtaStrip, hEtaArg]
  repeat rw [hCompInv]
  repeat rw [hStripW]
  erw [s2_hcomp_vcomp_left]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_left,
    (G.hom a c).vcomp_assoc, s2_eqToHom₂_vcomp,
    (G.hom a c).vcomp_eqToHom₂_assoc, (G.hom a c).vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]
  repeat erw [(G.hom a c).vcomp_eqToHom₂_assoc]
  repeat erw [(G.hom a c).vcomp_eqToHom₂_eq]

/-- Replacing `eL` by `eL'` in `s2UnmateNat` when `to`, `inv`, and `εInv` agree up to `eqToHom₂`. -/
theorem s2UnmateNat_congr_left {C : Strict2Cat} {x x' y z : C.Obj}
    (eL₁ eL₂ : S2Equiv C x y) (eR : S2Equiv C x' z)
    (hto : eL₁.to = eL₂.to) (hinv : eL₁.inv = eL₂.inv)
    (hεInv : eL₁.εInv = C.vcomp (C.eqToHom₂ (by rw [hto, hinv])) eL₂.εInv)
    {p : C.Hom x x'} {q : C.Hom y z}
    (Φ : C.Hom2 (C.comp₁ q eL₁.to) (C.comp₁ eR.to p)) :
    s2UnmateNat eL₁ eR Φ =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) hinv.symm))
        (s2UnmateNat eL₂ eR (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) hto.symm)))) := by
  cases eL₁ with | mk to₁ inv₁ η₁ ηInv₁ ε₁ εInv₁ _ _ _ _ =>
  cases eL₂ with | mk to₂ inv₂ η₂ ηInv₂ ε₂ εInv₂ _ _ _ _ =>
  dsimp only at hto hinv hεInv
  subst hto; subst hinv
  dsimp only [s2_eqToHom₂_self] at hεInv
  rw [C.id_vcomp] at hεInv
  subst hεInv
  unfold s2UnmateNat
  simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]

/-- Associativity of `S2Equiv.comp` on the left argument of `s2UnmateNat`. -/
theorem s2UnmateNat_comp_assoc_left {C : Strict2Cat} {w x y z x' z' : C.Obj}
    (e₁ : S2Equiv C w x) (e₂ : S2Equiv C x y) (e₃ : S2Equiv C y z)
    (eR : S2Equiv C x' z') {p : C.Hom w x'} {q : C.Hom z z'}
    (Φ : C.Hom2 (C.comp₁ q (e₃.comp (e₂.comp e₁)).to) (C.comp₁ eR.to p)) :
    s2UnmateNat (e₃.comp (e₂.comp e₁)) eR Φ =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) (C.assoc₁ e₁.inv e₂.inv e₃.inv).symm))
        (s2UnmateNat ((e₃.comp e₂).comp e₁) eR
          (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) (C.assoc₁ e₃.to e₂.to e₁.to))))) := by
  apply s2UnmateNat_congr_left (e₃.comp (e₂.comp e₁)) ((e₃.comp e₂).comp e₁) eR
    (C.assoc₁ e₃.to e₂.to e₁.to).symm (C.assoc₁ e₁.inv e₂.inv e₃.inv)
  dsimp only [S2Equiv.comp]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  have h1 : C.hcomp (C.id₂ (C.comp₁ e₃.to e₂.to)) (C.hcomp e₁.εInv (C.id₂ (C.comp₁ e₂.inv e₃.inv))) =
      C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
        (C.vcomp (C.hcomp (C.id₂ e₃.to) (C.hcomp (C.hcomp (C.id₂ e₂.to) (C.hcomp e₁.εInv (C.id₂ e₂.inv))) (C.id₂ e₃.inv)))
          (C.eqToHom₂ (by simp only [C.assoc₁]))) := by
    rw [← C.hcomp_id e₃.to e₂.to]
    have hA := s2_assoc_nat C (C.id₂ e₃.to) (C.id₂ e₂.to) (C.hcomp e₁.εInv (C.id₂ (C.comp₁ e₂.inv e₃.inv)))
    have hA' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ e₃.to e₂.to (C.comp₁ (C.comp₁ e₁.to e₁.inv) (C.comp₁ e₂.inv e₃.inv))).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA'
    rw [hA']
    have hB : C.hcomp e₁.εInv (C.id₂ (C.comp₁ e₂.inv e₃.inv)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₁.to e₁.inv) e₂.inv e₃.inv))
          (C.vcomp (C.hcomp (C.hcomp e₁.εInv (C.id₂ e₂.inv)) (C.id₂ e₃.inv))
            (C.eqToHom₂ (C.assoc₁ (C.id₁ x) e₂.inv e₃.inv).symm)) := by
      rw [← C.hcomp_id e₂.inv e₃.inv]
      have h0 := s2_assoc_nat C e₁.εInv (C.id₂ e₂.inv) (C.id₂ e₃.inv)
      have h0' := congrArg (fun u => C.vcomp u (C.eqToHom₂ (C.assoc₁ (C.id₁ x) e₂.inv e₃.inv).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h0'
      exact h0'.symm
    rw [hB]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
    have hC := s2_assoc_nat C (C.id₂ e₂.to) (C.hcomp e₁.εInv (C.id₂ e₂.inv)) (C.id₂ e₃.inv)
    have hC' := congrArg (fun u => C.vcomp u (C.eqToHom₂ (C.assoc₁ e₂.to (C.comp₁ (C.id₁ x) e₂.inv) e₃.inv).symm)) hC
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hC'
    rw [← hC']
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [h1]
  simp only [C.vcomp_assoc, C.vcomp_eqToHom₂_assoc]
  erw [C.vcomp_eqToHom₂_assoc]

/-- Distributing Gray right-whiskering over `S2Equiv.comp` on the left argument of `s2UnmateNat`. -/
theorem s2UnmateNat_whiskerR_comp_left {G : GrayCategory} {a b c : G.Obj}
    {u v w : G.Hom₁ b c} (d : S2Equiv (G.hom b c) v w) (e : S2Equiv (G.hom b c) u v)
    (f : G.Hom₁ a b) {x' z' : G.Hom₁ a c} (eR : S2Equiv (G.hom a c) x' z')
    {p : G.Hom₂ (G.comp₁ u f) x'} {q : G.Hom₂ (G.comp₁ w f) z'}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q ((d.comp e).whiskerR_gray f).to) ((G.hom a c).comp₁ eR.to p)) :
    s2UnmateNat ((d.comp e).whiskerR_gray f) eR Φ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ p) (G.whiskerR₂_comp e.inv d.inv f).symm))
        (s2UnmateNat ((d.whiskerR_gray f).comp (e.whiskerR_gray f)) eR
          ((G.hom a c).vcomp Φ ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ q) (G.whiskerR₂_comp d.to e.to f).symm)))) := by
  apply s2UnmateNat_congr_left ((d.comp e).whiskerR_gray f) ((d.whiskerR_gray f).comp (e.whiskerR_gray f)) eR
    (G.whiskerR₂_comp d.to e.to f) (G.whiskerR₂_comp e.inv d.inv f)
  have hWRh : ∀ {r s t : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ s t} {α₁ α₂ : G.Hom₂ r s}
      (Ψ : G.Hom₃ β₁ β₂) (Χ : G.Hom₃ α₁ α₂),
      G.whiskerR₃ ((G.hom b c).hcomp Ψ Χ) f =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₂ α₂ f).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ f) (G.whiskerR₃ Χ f))
            ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₁ α₁ f))) := by
    intro _ _ _ _ _ _ _ Ψ Χ
    have h0 := G.whiskerR₃_hcomp Ψ Χ f
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp _ _ f).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  dsimp only [S2Equiv.comp, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, hWRh, G.whiskerR₃_id,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc]
  simp only [(G.hom a c).vcomp_eqToHom₂_assoc, (G.hom a c).vcomp_eqToHom₂_eq]
  erw [(G.hom a c).vcomp_eqToHom₂_assoc]

/-- Distributing Gray left-whiskering over `S2Equiv.comp` on the left argument of `s2UnmateNat`. -/
theorem s2UnmateNat_whiskerL_comp_left {G : GrayCategory} {a b c : G.Obj}
    (g : G.Hom₁ b c) {u v w : G.Hom₁ a b} (d : S2Equiv (G.hom a b) v w) (e : S2Equiv (G.hom a b) u v)
    {x' z' : G.Hom₁ a c} (eR : S2Equiv (G.hom a c) x' z')
    {p : G.Hom₂ (G.comp₁ g u) x'} {q : G.Hom₂ (G.comp₁ g w) z'}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q ((d.comp e).whiskerL_gray g).to) ((G.hom a c).comp₁ eR.to p)) :
    s2UnmateNat ((d.comp e).whiskerL_gray g) eR Φ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ p) (G.whiskerL₂_comp g e.inv d.inv).symm))
        (s2UnmateNat ((d.whiskerL_gray g).comp (e.whiskerL_gray g)) eR
          ((G.hom a c).vcomp Φ ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ q) (G.whiskerL₂_comp g d.to e.to).symm)))) := by
  apply s2UnmateNat_congr_left ((d.comp e).whiskerL_gray g) ((d.whiskerL_gray g).comp (e.whiskerL_gray g)) eR
    (G.whiskerL₂_comp g d.to e.to) (G.whiskerL₂_comp g e.inv d.inv)
  have hWLh : ∀ {r s t : G.Hom₁ a b} {β₁ β₂ : G.Hom₂ s t} {α₁ α₂ : G.Hom₂ r s}
      (Ψ : G.Hom₃ β₁ β₂) (Χ : G.Hom₃ α₁ α₂),
      G.whiskerL₃ g ((G.hom a b).hcomp Ψ Χ) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g β₂ α₂).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ g Ψ) (G.whiskerL₃ g Χ))
            ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g β₁ α₁))) := by
    intro _ _ _ _ _ _ _ Ψ Χ
    have h0 := G.whiskerL₃_hcomp g Ψ Χ
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g _ _).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  dsimp only [S2Equiv.comp, S2Equiv.whiskerL_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, hWLh, G.whiskerL₃_id,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc]
  simp only [(G.hom a c).vcomp_eqToHom₂_assoc, (G.hom a c).vcomp_eqToHom₂_eq]
  erw [(G.hom a c).vcomp_eqToHom₂_assoc]

/-- Cleanly typed `S2AdjEquiv` for `F.ι a` without leaking `Prod`/`Pseudofunctor.comp` projections. -/
def trihomIotaAdjEquiv {S : GPSTricategory} {G : GrayCategory}
    (F : TrihomomorphismData S G.toGPSTricategory) (a : S.Obj) :
    S2AdjEquiv (G.hom (F.mapObj a) (F.mapObj a)) (G.id₁ (F.mapObj a)) (F.F₁ (S.id₁ a)) :=
  S2AdjEquiv.ofPsNatAdjEquiv (F.ι a) ()

/-- Cleanly typed `S2AdjEquiv` for `F.χ a b c` at `(g, f)` without leaking `Prod` projections. -/
def trihomChiAdjEquiv {S : GPSTricategory} {G : GrayCategory}
    (F : TrihomomorphismData S G.toGPSTricategory) {a b c : S.Obj}
    (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    S2AdjEquiv (G.hom (F.mapObj a) (F.mapObj c)) (G.comp₁ (F.F₁ g) (F.F₁ f)) (F.F₁ (S.comp₁ g f)) :=
  S2AdjEquiv.ofPsNatAdjEquiv (F.χ a b c) (g, f)

end GrayUnmateHelpers

/-! ## Section 3: Middle-Unit Coherence (`gray_unit_coh` & `yoneda_unit_coh`) -/

section UnitCoherence

private theorem s2_eqToHom₁_comp_symm (C : Strict2Cat) {x y : C.Obj} (h : x = y) :
    C.comp₁ (C.eqToHom₁ h) (C.eqToHom₁ h.symm) = C.id₁ y := by
  cases h; exact C.id_comp₁ _

private theorem trihomChiAdjEquiv_to {S : GPSTricategory} {G : GrayCategory}
    (F : TrihomomorphismData S G.toGPSTricategory) {a b c : S.Obj}
    (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    (trihomChiAdjEquiv F g f).to = F.χ₂ g f := rfl

private theorem trihomIotaAdjEquiv_to {S : GPSTricategory} {G : GrayCategory}
    (F : TrihomomorphismData S G.toGPSTricategory) (a : S.Obj) :
    (trihomIotaAdjEquiv F a).to = F.ι₂ a := rfl

private theorem gray_id₁_eq (G : GrayCategory) (a : G.Obj) :
    G.toGPSTricategoryData.id₁ a = G.id₁ a := rfl

private theorem gray_rightUnitor₂_eq (G : GrayCategory) {a b : G.Obj} (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.rightUnitor₂ f = (G.hom a b).eqToHom₁ (G.comp₁_id f) := rfl

private theorem gray_leftUnitor₂_eq (G : GrayCategory) {a b : G.Obj} (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.leftUnitor₂ f = (G.hom a b).eqToHom₁ (G.id_comp₁ f) := rfl

private theorem gray_assoc₂_eq (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.assoc₂ h g f = (G.hom a d).eqToHom₁ (G.assoc₁ h g f) := rfl

private theorem gray_vcomp₃_eq (G : GrayCategory) {a b : G.toGPSTricategoryData.Obj}
    {f g : G.toGPSTricategoryData.Hom₁ a b}
    {α β γ : G.toGPSTricategoryData.Hom₂ f g}
    (Ψ : G.toGPSTricategoryData.Hom₃ β γ) (Φ : G.toGPSTricategoryData.Hom₃ α β) :
    G.toGPSTricategoryData.vcomp₃ Ψ Φ = (G.hom a b).vcomp Ψ Φ := rfl

private theorem gray_hcomp₃_eq (G : GrayCategory) {a b : G.toGPSTricategoryData.Obj}
    {f g h : G.toGPSTricategoryData.Hom₁ a b}
    {β₁ β₂ : G.toGPSTricategoryData.Hom₂ g h} {α₁ α₂ : G.toGPSTricategoryData.Hom₂ f g}
    (Ψ : G.toGPSTricategoryData.Hom₃ β₁ β₂) (Φ : G.toGPSTricategoryData.Hom₃ α₁ α₂) :
    G.toGPSTricategoryData.hcomp₃ Ψ Φ = (G.hom a b).hcomp Ψ Φ := rfl

private theorem gray_id₃_eq (G : GrayCategory) {a b : G.toGPSTricategoryData.Obj}
    {f g : G.toGPSTricategoryData.Hom₁ a b}
    (α : G.toGPSTricategoryData.Hom₂ f g) :
    G.toGPSTricategoryData.id₃ α = (G.hom a b).id₂ α := rfl

private theorem gray_assocHom_eq (G : GrayCategory) {a b : G.Obj} {f g h k : G.Hom₁ a b}
    (γ : G.Hom₂ h k) (β : G.Hom₂ g h) (α : G.Hom₂ f g) :
    (G.toGPSTricategory.hom a b).assocHom γ β α = (G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ γ β α) := rfl

private theorem gray_assocInv_eq (G : GrayCategory) {a b : G.Obj} {f g h k : G.Hom₁ a b}
    (γ : G.Hom₂ h k) (β : G.Hom₂ g h) (α : G.Hom₂ f g) :
    (G.toGPSTricategory.hom a b).assocInv γ β α = (G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ γ β α).symm := rfl

private theorem gray_assocEquiv_natHom_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    (G.assocEquiv a b c d).toFun.natHom
      (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α) =
      (G.hom a d).eqToHom₂ (G.assoc_homEq γ β α) := rfl

private theorem s2_hcomp_id_right_comp {C : Strict2Cat} {w x y z : C.Obj}
    {f₁ f₂ : C.Hom y z} (Ψ : C.Hom2 f₁ f₂) (α : C.Hom x y) (β : C.Hom w x) :
    C.hcomp (C.hcomp Ψ (C.id₂ α)) (C.id₂ β) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ f₂ α β).symm)
        (C.vcomp (C.hcomp Ψ (C.id₂ (C.comp₁ α β)))
          (C.eqToHom₂ (C.assoc₁ f₁ α β))) := by
  rw [← C.hcomp_id α β]
  have h := s2_assoc_nat C Ψ (C.id₂ α) (C.id₂ β)
  have h' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ f₂ α β).symm)) h
  rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h'
  exact h'

private theorem s2_hcomp_assoc_mid {C : Strict2Cat} {w x y z : C.Obj}
    (α : C.Hom y z) {g₁ g₂ : C.Hom x y} (Ψ : C.Hom2 g₁ g₂) (β : C.Hom w x) :
    C.hcomp (C.hcomp (C.id₂ α) Ψ) (C.id₂ β) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ α g₂ β).symm)
        (C.vcomp (C.hcomp (C.id₂ α) (C.hcomp Ψ (C.id₂ β)))
          (C.eqToHom₂ (C.assoc₁ α g₁ β))) := by
  have h := s2_assoc_nat C (C.id₂ α) Ψ (C.id₂ β)
  have h' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ α g₂ β).symm)) h
  rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h'
  exact h'

private theorem s2_hcomp_id_right_eq' {C : Strict2Cat} {x y z : C.Obj}
    {g₁ g₂ : C.Hom y z} (Ψ : C.Hom2 g₁ g₂) {f₁ f₂ : C.Hom x y} (h : f₁ = f₂) :
    C.hcomp Ψ (C.id₂ f₁) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ g₂) h.symm))
        (C.vcomp (C.hcomp Ψ (C.id₂ f₂))
          (C.eqToHom₂ (congrArg (C.comp₁ g₁) h))) := by
  cases h; simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]

private theorem gray_vcomp₂_eq (G : GrayCategory) {a b : G.Obj} {f g h : G.Hom₁ a b}
    (β : G.Hom₂ g h) (α : G.Hom₂ f g) :
    G.toGPSTricategoryData.vcomp₂ β α = (G.hom a b).comp₁ β α := rfl

private theorem gray_comp₂_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b} (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    G.toGPSTricategoryData.comp₂ β α = G.interSrc β α := rfl

private theorem gray_id₂_eq (G : GrayCategory) {a b : G.Obj} (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.id₂ f = (G.hom a b).id₁ f := rfl

private theorem gray_comp₃_id_right_eq_data (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂}
    (Ψ : G.Hom₃ β₁ β₂) (f : G.Hom₁ a b) :
    G.toGPSTricategoryData.comp₃ Ψ ((G.hom a b).id₂ (G.toGPSTricategoryData.id₂ f)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_right β₂ f).symm)
        ((G.hom a c).vcomp (G.whiskerR₃ Ψ f)
          ((G.hom a c).eqToHom₂ (G.interSrc_id_right β₁ f))) :=
  gray_comp₃_id_right_eq G Ψ f

private theorem gray_comp₃_id_left_eq_data (G : GrayCategory) {a b c : G.Obj}
    (h : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} {α₁ α₂ : G.Hom₂ f₁ f₂}
    (Φ : G.Hom₃ α₁ α₂) :
    G.toGPSTricategoryData.comp₃ ((G.hom b c).id₂ (G.toGPSTricategoryData.id₂ h)) Φ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_id_left h α₂).symm)
        ((G.hom a c).vcomp (G.whiskerL₃ h Φ)
          ((G.hom a c).eqToHom₂ (G.interSrc_id_left h α₁))) :=
  gray_comp₃_id_left_eq G h Φ

private theorem gray_comp2R_merge_isEqToHom₂_pre (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    ∃ h, G.toGPSTricategoryPre.comp2R_merge β₂ β₁ f = (G.hom a c).eqToHom₂ h :=
  gray_comp2R_merge_isEqToHom₂ G β₂ β₁ f

private theorem gray_comp2L_merge_isEqToHom₂_pre (G : GrayCategory) {a b c : G.Obj}
    (h : G.Hom₁ b c) {f₁ f₂ f₃ : G.Hom₁ a b} (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    ∃ h', G.toGPSTricategoryPre.comp2L_merge h α₂ α₁ = (G.hom a c).eqToHom₂ h' :=
  gray_comp2L_merge_isEqToHom₂ G h α₂ α₁

private theorem s2UnmateNat_rebind_left {C : Strict2Cat} {x y x' z' : C.Obj}
    (e : S2Equiv C x y) {to' : C.Hom x y} (hto : to' = e.to) (hinv : e.inv = e.inv)
    (eR : S2Equiv C x' z') {p : C.Hom x x'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q (e.rebind hto hinv).to) (C.comp₁ eR.to p)) :
    s2UnmateNat (e.rebind hto hinv) eR Φ =
      s2UnmateNat e eR (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) hto.symm))) := by
  have h := s2UnmateNat_congr_left (e.rebind hto hinv) e eR hto rfl (by
    cases hto; rfl) Φ
  erw [s2_eqToHom₂_self, C.id_vcomp] at h
  exact h

private theorem gray_hcomp_whiskerR_eqToHom₁_cancel (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (h : g₁ = g₂) (f : G.Hom₁ a b)
    {x : G.Hom₁ a c} {α β : (G.hom a c).Hom x (G.comp₁ g₂ f)}
    (Ψ : (G.hom a c).Hom2 α β) :
    (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f))
      ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h.symm) f)) Ψ) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (show β =
          (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f)
            ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h.symm) f) β) by
          rw [← (G.hom a c).assoc₁, ← G.whiskerR₂_comp, s2_eqToHom₁_comp_symm (G.hom b c) h,
            G.whiskerR₂_id, (G.hom a c).id_comp₁]))
        ((G.hom a c).vcomp Ψ
          ((G.hom a c).eqToHom₂ (show
            (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f)
              ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h.symm) f) α) = α by
            rw [← (G.hom a c).assoc₁, ← G.whiskerR₂_comp, s2_eqToHom₁_comp_symm (G.hom b c) h,
              G.whiskerR₂_id, (G.hom a c).id_comp₁]))) := by
  cases h
  have h1 : G.whiskerR₂ ((G.hom b c).id₁ g₁) f = (G.hom a c).id₁ (G.comp₁ g₁ f) := G.whiskerR₂_id g₁ f
  have hL : ∀ {u v : (G.hom a c).Hom x (G.comp₁ g₁ f)} (m : (G.hom a c).Hom2 u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)) m =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (show v = (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f) v by
            rw [h1, (G.hom a c).id_comp₁]))
          ((G.hom a c).vcomp m ((G.hom a c).eqToHom₂ (show (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f) u = u by
            rw [h1, (G.hom a c).id_comp₁]))) := by
    intro u v m
    generalize G.whiskerR₂ ((G.hom b c).id₁ g₁) f = w at h1 ⊢
    cases h1
    exact s2_hcomp_id_left_eq (G.hom a c) m
  change (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f))
    ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₁) f)) Ψ) = _
  rw [hL, hL]
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rfl

private theorem gray_hcomp_whiskerL_eqToHom₁_cancel (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} (h : f₁ = f₂)
    {x : G.Hom₁ a c} {α β : (G.hom a c).Hom x (G.comp₁ g f₂)}
    (Ψ : (G.hom a c).Hom2 α β) :
    (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h)))
      ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h.symm))) Ψ) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (show β =
          (G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h))
            ((G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h.symm)) β) by
          rw [← (G.hom a c).assoc₁, ← G.whiskerL₂_comp, s2_eqToHom₁_comp_symm (G.hom a b) h,
            G.whiskerL₂_id, (G.hom a c).id_comp₁]))
        ((G.hom a c).vcomp Ψ
          ((G.hom a c).eqToHom₂ (show
            (G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h))
              ((G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).eqToHom₁ h.symm)) α) = α by
            rw [← (G.hom a c).assoc₁, ← G.whiskerL₂_comp, s2_eqToHom₁_comp_symm (G.hom a b) h,
              G.whiskerL₂_id, (G.hom a c).id_comp₁]))) := by
  cases h
  have h1 : G.whiskerL₂ g ((G.hom a b).id₁ f₁) = (G.hom a c).id₁ (G.comp₁ g f₁) := G.whiskerL₂_id g f₁
  have hL : ∀ {u v : (G.hom a c).Hom x (G.comp₁ g f₁)} (m : (G.hom a c).Hom2 u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))) m =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (show v = (G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)) v by
            rw [h1, (G.hom a c).id_comp₁]))
          ((G.hom a c).vcomp m ((G.hom a c).eqToHom₂ (show (G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)) u = u by
            rw [h1, (G.hom a c).id_comp₁]))) := by
    intro u v m
    generalize G.whiskerL₂ g ((G.hom a b).id₁ f₁) = w at h1 ⊢
    cases h1
    exact s2_hcomp_id_left_eq (G.hom a c) m
  change (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁)))
    ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g ((G.hom a b).id₁ f₁))) Ψ) = _
  rw [hL, hL]
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rfl

private theorem gray_unitCohLHS_cleanup (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (h : g₁ = g₂) (f : G.Hom₁ a b)
    {u₀ u₁ u₄ u₁₀ : G.Hom₁ a c}
    {p₀ p₀' : (G.hom a c).Hom u₁ (G.comp₁ g₂ f)} (hp0 : p₀ = p₀')
    {k₀ : (G.hom a c).Hom u₀ u₁}
    {k₁ : (G.hom a c).Hom u₀ u₄}
    {k₂ : (G.hom a c).Hom u₁₀ (G.comp₁ g₂ f)}
    {aδ bδ aδ' bδ' : (G.hom a c).Hom u₄ (G.comp₁ g₁ f)}
    (ψδ : (G.hom a c).Hom2 aδ bδ)
    {aId bId : (G.hom a c).Hom u₄ (G.comp₁ g₂ f)}
    (ψId : (G.hom a c).Hom2 aId bId)
    {aMu bMu : (G.hom a c).Hom u₀ u₁₀}
    (ψMu : (G.hom a c).Hom2 aMu bMu)
    (ψNat : (G.hom a c).Hom2 ((G.hom a c).comp₁ k₂ bMu) ((G.hom a c).comp₁ aId k₁))
    {v₁ v₇ : (G.hom a c).Hom u₀ (G.comp₁ g₁ f)}
    {bNat' : (G.hom a c).Hom u₀ (G.comp₁ g₂ f)}
    (hp1 : (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f) v₁ = (G.hom a c).comp₁ p₀ k₀)
    (hp2 : (G.hom a c).comp₁ bδ' k₁ = v₁)
    (hp3 : bδ = bδ') (hp4 : aδ' = aδ)
    (hp5 : (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h.symm) f) bNat' = (G.hom a c).comp₁ aδ' k₁)
    (hp6 : (G.hom a c).comp₁ bId k₁ = bNat')
    (hp7 : v₇ = (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h.symm) f) ((G.hom a c).comp₁ k₂ bMu))
    (hp8 : (G.hom a c).comp₁ k₂ bMu = (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f) v₇)
    (hq1 : (G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f) bδ) k₁ = (G.hom a c).comp₁ p₀' k₀)
    (hq2 : (G.hom a c).comp₁ bId k₁ = (G.hom a c).comp₁ ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f) aδ) k₁) :
    (G.hom a c).vcomp
      ((G.hom a c).vcomp
        ((G.hom a c).hcomp ((G.hom a c).eqToHom₂ hp0) ((G.hom a c).id₂ k₀))
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hp1)
          ((G.hom a c).vcomp
            ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f))
              ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hp2)
                ((G.hom a c).vcomp
                  ((G.hom a c).hcomp ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hp3) ((G.hom a c).vcomp ψδ ((G.hom a c).eqToHom₂ hp4))) ((G.hom a c).id₂ k₁))
                  ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hp5)
                    ((G.hom a c).vcomp
                      ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h.symm) f))
                        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hp6)
                          ((G.hom a c).vcomp ((G.hom a c).hcomp ψId ((G.hom a c).id₂ k₁)) ψNat)))
                      ((G.hom a c).eqToHom₂ hp7))))))
            ((G.hom a c).eqToHom₂ hp8))))
      ((G.hom a c).hcomp ((G.hom a c).id₂ k₂) ψMu) =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ hq1)
      ((G.hom a c).vcomp
        ((G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f)) ψδ) ((G.hom a c).id₂ k₁))
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ hq2)
          ((G.hom a c).vcomp ((G.hom a c).hcomp ψId ((G.hom a c).id₂ k₁))
            ((G.hom a c).vcomp ψNat ((G.hom a c).hcomp ((G.hom a c).id₂ k₂) ψMu))))) := by
  simp only [s2_hcomp_vcomp_right (G.hom a c), s2_hcomp_vcomp_left (G.hom a c),
    s2_eqToHom₂_hcomp_id_right (G.hom a c), s2_eqToHom₂_hcomp_id_left (G.hom a c),
    gray_hcomp_whiskerR_eqToHom₁_cancel G, s2_hcomp_assoc_mid,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]

set_option maxHeartbeats 2000000 in
/-- Unmating `F.unitCohLHS g f` between `grayUnitLAdjEquiv` and `trihomChiAdjEquiv F g f`
expresses it purely in terms of `F.F₃ (S.muHom g f)`, `(F.χ a b c).invFun.natHom`, `mapIdInv f`,
and `G.whiskerR₃ δInv (F.F₁ f)`. -/
theorem gray_unitCohLHS_unmate (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (δInv : G.Hom₃
      ((G.hom (F.mapObj b) (F.mapObj c)).comp₁
        ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm)
        (F.F₂ (S.rightUnitor₂ g)))
      (grayDeltaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
        (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))).inv)
    (hδ : s2UnmateNat
        (grayDeltaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))).toS2Equiv
        (S2AdjEquiv.ofEq (G.hom (F.mapObj b) (F.mapObj c)) (G.comp₁_id (F.F₁ g))).toS2Equiv
        ((G.hom (F.mapObj b) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₂
            ((G.hom (F.mapObj b) (F.mapObj c)).comp₁_id
              ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)))).symm)
          (F.δHom g)) =
      (G.hom (F.mapObj b) (F.mapObj c)).vcomp
        ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₂
          ((G.hom (F.mapObj b) (F.mapObj c)).id_comp₁
            (grayDeltaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
              (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))).inv).symm)
        δInv) :
    s2UnmateNat
        (grayUnitLAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)).toS2Equiv
        (trihomChiAdjEquiv F.toTrihomomorphismData g f).toS2Equiv
        (F.unitCohLHS g f) =
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp
        ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (by
          rw [gray_rightUnitor₂_eq]
          dsimp only [grayUnitLAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
            S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
            GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₂,
            GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
          rw [G.interSrc_id_right, (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]))
        ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g))) (F.F₁ f)))
              (G.whiskerR₃ δInv (F.F₁ f)))
            ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f).inv))
          ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (by
              have h1 : G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).comp₁
                  ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm)
                  (F.F₂ (S.rightUnitor₂ g))) (F.F₁ f) =
                (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                  (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm) (F.F₁ f))
                  (G.whiskerR₂ (F.F₂ (S.rightUnitor₂ g)) (F.F₁ f)) := G.whiskerR₂_comp _ _ _
              rw [h1, ← (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]
              have h2 : (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                  (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g))) (F.F₁ f))
                  (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm) (F.F₁ f)) =
                (G.hom (F.mapObj a) (F.mapObj c)).id₁ (G.comp₁ (F.F₁ g) (F.F₁ f)) := by
                rw [← G.whiskerR₂_comp]
                rw [s2_eqToHom₁_comp_symm (G.hom (F.mapObj b) (F.mapObj c)) (G.comp₁_id (F.F₁ g)), G.whiskerR₂_id]
              rw [h2, (G.hom (F.mapObj a) (F.mapObj c)).id_comp₁, ← G.interSrc_id_right]))
            ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                (G.toGPSTricategory.comp₃
                  (G.toGPSTricategory.id₃ (F.F₂ (S.rightUnitor₂ g)))
                  ((F.mapHom (a := a) (b := b)).mapIdInv f))
                ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f).inv))
              ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                ((F.χ a b c).invFun.natHom ((S.rightUnitor₂ g, S.id₂ f) :
                  ((S.hom b c).prod (S.hom a b)).Hom (S.comp₁ g (S.id₁ b), f) (g, f)))
                ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                  ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (trihomChiAdjEquiv F.toTrihomomorphismData g f).inv)
                  (F.F₃ (S.muHom g f))))))) := by
  let C := G.hom (F.mapObj a) (F.mapObj c)
  let Cbc := G.hom (F.mapObj b) (F.mapObj c)
  let eU := trihomIotaAdjEquiv F.toTrihomomorphismData b
  let eGI := trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b)
  let eGIf := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f
  let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
  let eDelta := grayDeltaAdjEquiv G eU eGI
  let eDeltaR := eDelta.whiskerR_gray (F.F₁ f)
  let eL := grayUnitLAdjEquiv G eU eGI eGIf
  let eRg := S2AdjEquiv.ofEq Cbc (G.comp₁_id (F.F₁ g))
  let eRgR := eRg.whiskerR_gray (F.F₁ f)
  change s2UnmateNat eL.toS2Equiv eGF.toS2Equiv (F.unitCohLHS g f) = _
  dsimp only [TrihomomorphismPre.unitCohLHS]
  refine Eq.trans (congrArg (s2UnmateNat eL.toS2Equiv eGF.toS2Equiv) (C.vcomp_assoc _ _ _).symm) ?_
  refine Eq.trans (s2UnmateNat_vcomp_left eL.toS2Equiv eGF.toS2Equiv _ (F.F₃ (S.muHom g f))) ?_
  dsimp only [eL, grayUnitLAdjEquiv, S2AdjEquiv.rebind]
  refine Eq.trans (congrArg (fun z => C.vcomp z _)
    (s2UnmateNat_rebind_left (eGIf.comp eDeltaR).toS2Equiv _ _ eGF.toS2Equiv _)) ?_
  let Φ₁ : C.Hom2 (C.comp₁ (G.whiskerR₂ (F.F₂ (S.rightUnitor₂ g)) (F.F₁ f)) eDeltaR.to)
      (C.comp₁ eRgR.to (G.whiskerR₂ (Cbc.id₁ (G.comp₁ (F.F₁ g) (G.id₁ (F.mapObj b)))) (F.F₁ f))) :=
    C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp eRg.to (Cbc.id₁ (G.comp₁ (F.F₁ g) (G.id₁ (F.mapObj b)))) (F.F₁ f)))
      (C.vcomp (G.whiskerR₃ (Cbc.vcomp (Cbc.eqToHom₂ (Cbc.comp₁_id eRg.to).symm) (F.δHom g)) (F.F₁ f))
        (C.eqToHom₂ (G.whiskerR₂_comp (F.F₂ (S.rightUnitor₂ g)) eDelta.to (F.F₁ f)).symm))
  let Φ₂ : C.Hom2 (C.comp₁ (F.F₂ (S.comp₂ (S.rightUnitor₂ g) (S.id₂ f))) eGIf.to)
      (C.comp₁ eGF.to (G.whiskerR₂ (F.F₂ (S.rightUnitor₂ g)) (F.F₁ f))) :=
    C.vcomp (C.hcomp (C.id₂ eGF.to)
        (C.vcomp (C.eqToHom₂ (G.interSrc_id_right (F.F₂ (S.rightUnitor₂ g)) (F.F₁ f)))
          (G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ (F.F₂ (S.rightUnitor₂ g)))
            ((F.mapHom (a := a) (b := b)).mapIdInv f))))
      ((F.χ a b c).toFun.natInv ((S.rightUnitor₂ g, S.id₂ f) :
        ((S.hom b c).prod (S.hom a b)).Hom (S.comp₁ g (S.id₁ b), f) (g, f)))
  refine Eq.trans
    (congrArg (fun z => C.vcomp z _)
      (congrArg (s2UnmateNat (eGIf.comp eDeltaR).toS2Equiv eGF.toS2Equiv)
        (a₂ := C.vcomp (C.hcomp (C.id₂ eGF.to) (C.eqToHom₂ (by
            dsimp only [eRgR, eRg, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.ofEq]
            rw [G.whiskerR₂_id, C.comp₁_id]
            exact (G.interSrc_id_right _ _).symm)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eGF.to eRgR.to _))
            (s2HPaste eDeltaR.toS2Equiv eGIf.toS2Equiv eRgR.toS2Equiv eGF.toS2Equiv Φ₁ Φ₂)))
        (by
          obtain ⟨_, hMerge1⟩ := gray_comp2R_merge_isEqToHom₂_pre G (F.F₂ (S.rightUnitor₂ g))
            (G.toGPSTricategoryData.vcomp₂ (F.χ₂ g (S.id₁ b)) (G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.id₂ (F.F₁ g)) (F.ι₂ b))) (F.F₁ f)
          obtain ⟨_, hMerge2⟩ := gray_comp2R_merge_isEqToHom₂_pre G (F.χ₂ g (S.id₁ b))
            (G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.id₂ (F.F₁ g)) (F.ι₂ b)) (F.F₁ f)
          have hDeltaR := gray_comp₃_id_right_eq_data G (F.δHom g) (F.F₁ f)
          have hWδ := G.whiskerR₃_vcomp (Cbc.eqToHom₂ (Cbc.comp₁_id eRg.to).symm) (F.δHom g) (F.F₁ f)
          have hu21 : G.toGPSTricategoryData.vcomp₂
              (G.toGPSTricategoryData.comp₂ (F.χ₂ g (S.id₁ b)) (G.toGPSTricategoryData.id₂ (F.F₁ f)))
              (G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.id₂ (F.F₁ g)) (F.ι₂ b)) (G.toGPSTricategoryData.id₂ (F.F₁ f))) =
              eDeltaR.to := by
            dsimp only [eDeltaR, eDelta, eGI, eU, grayDeltaAdjEquiv,
              S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2AdjEquiv.comp, S2AdjEquiv.rebind,
              S2AdjEquiv.toS2Equiv, S2Equiv.whiskerR_gray, S2Equiv.whiskerL_gray, S2Equiv.comp, S2Equiv.rebind,
              GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
              GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂, GPSTricategoryData.id₂,
              Bicategory.ofStrict2Cat]
            simp only [trihomChiAdjEquiv_to, trihomIotaAdjEquiv_to, G.whiskerR₂_comp, G.interSrc_id_right]
          conv =>
            lhs
            simp only [gray_vcomp₃_eq, gray_hcomp₃_eq, gray_id₃_eq, gray_assocHom_eq, gray_assocInv_eq,
              hDeltaR, hMerge1, hMerge2]
            simp only [s2_hcomp_id_right_eq' _ hu21]
          conv =>
            rhs
            dsimp only [s2HPaste, Φ₁, Φ₂]
            rw [hWδ, G.whiskerR₃_eqToHom₂]
            simp only [gray_id₃_eq]
          dsimp only [C, Cbc, eGF, eGIf, eDeltaR, eDelta, eRgR, eRg, eGI, eU,
            grayDeltaAdjEquiv, S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray,
            S2AdjEquiv.comp, S2AdjEquiv.rebind, S2AdjEquiv.ofEq, S2AdjEquiv.toS2Equiv,
            S2Equiv.whiskerR_gray, S2Equiv.whiskerL_gray, S2Equiv.comp, S2Equiv.rebind]
          generalize G.toGPSTricategoryData.comp₃
            ((G.hom (F.mapObj b) (F.mapObj c)).id₂ (F.F₂ (S.rightUnitor₂ g)))
            ((F.mapHom (a := a) (b := b)).mapIdInv f) = ψId
          generalize (F.χ a b c).toFun.natInv ((S.rightUnitor₂ g, S.id₂ f) :
            ((S.hom b c).prod (S.hom a b)).Hom (S.comp₁ g (S.id₁ b), f) (g, f)) = ψNat
          simp only [trihomChiAdjEquiv_to, trihomIotaAdjEquiv_to,
            s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c)),
            s2_hcomp_vcomp_right (G.hom (F.mapObj a) (F.mapObj c)),
            s2_eqToHom₂_hcomp_id_left (G.hom (F.mapObj a) (F.mapObj c)),
            s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c)),
            s2_hcomp_assoc_mid,
            (G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc,
            s2_eqToHom₂_vcomp (G.hom (F.mapObj a) (F.mapObj c)),
            (G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_assoc,
            (G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_eq,
            s2_eqToHom₂_self, (G.hom (F.mapObj a) (F.mapObj c)).id_vcomp,
            (G.hom (F.mapObj a) (F.mapObj c)).vcomp_id]
          repeat erw [s2_eqToHom₂_hcomp_id_left (G.hom (F.mapObj a) (F.mapObj c))]
          repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc]
          repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_assoc]
          repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_eq]
          rfl))) ?_
  dsimp only [S2AdjEquiv.comp]
  refine Eq.trans (congrArg (fun z => C.vcomp z _)
    (s2UnmateNat_vcomp_right (eGIf.toS2Equiv.comp eDeltaR.toS2Equiv) eGF.toS2Equiv _ _)) ?_
  have hU1 : s2UnmateNat eDeltaR.toS2Equiv eRgR.toS2Equiv Φ₁ =
      C.vcomp (C.eqToHom₂ (by
          dsimp only [eDeltaR, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
          rw [G.whiskerR₂_id, C.id_comp₁]))
        (C.vcomp (G.whiskerR₃ δInv (F.F₁ f))
          (C.eqToHom₂ (G.whiskerR₂_comp eRg.inv (F.F₂ (S.rightUnitor₂ g)) (F.F₁ f)).symm)) := by
    have hWR := s2UnmateNat_whiskerR_gray eDelta.toS2Equiv eRg.toS2Equiv
      (Cbc.vcomp (Cbc.eqToHom₂ (Cbc.comp₁_id eRg.to).symm) (F.δHom g)) (F.F₁ f)
    have hδ' : s2UnmateNat eDelta.toS2Equiv eRg.toS2Equiv
        (Cbc.vcomp (Cbc.eqToHom₂ (Cbc.comp₁_id eRg.to).symm) (F.δHom g)) =
        Cbc.vcomp (Cbc.eqToHom₂ (Cbc.id_comp₁ eDelta.inv).symm) δInv := hδ
    rw [hδ'] at hWR
    dsimp only [Φ₁, C, eDeltaR, eRgR, S2AdjEquiv.whiskerR_gray]
    refine Eq.trans hWR ?_
    dsimp only [Cbc, eRg, S2AdjEquiv.ofEq]
    simp only [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂,
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    rfl
  have hU2 : s2UnmateNat eGIf.toS2Equiv eGF.toS2Equiv Φ₂ =
      C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w eGIf.inv)
          (G.interSrc_id_right (F.F₂ (S.rightUnitor₂ g)) (F.F₁ f))))
        (C.vcomp (C.hcomp (G.toGPSTricategoryData.comp₃
            (G.toGPSTricategoryData.id₃ (F.F₂ (S.rightUnitor₂ g)))
            ((F.mapHom (a := a) (b := b)).mapIdInv f)) (C.id₂ eGIf.inv))
          ((F.χ a b c).invFun.natHom ((S.rightUnitor₂ g, S.id₂ f) :
            ((S.hom b c).prod (S.hom a b)).Hom (S.comp₁ g (S.id₁ b), f) (g, f)))) := by
    dsimp only [Φ₂, C]
    erw [s2UnmateNat_vcomp_right eGIf.toS2Equiv eGF.toS2Equiv,
         s2UnmateNat_psNatInv (F.χ a b c) ((S.rightUnitor₂ g, S.id₂ f) :
           ((S.hom b c).prod (S.hom a b)).Hom (S.comp₁ g (S.id₁ b), f) (g, f))]
    simp only [s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c)),
      s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c))]
    exact (G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc _ _ _
  have hStep := s2UnmateNat_ofEq_whiskerR_comp G (G.comp₁_id (F.F₁ g)) (F.F₁ f)
      (eGIf.toS2Equiv.comp eDeltaR.toS2Equiv) eGF.toS2Equiv
      (s2HPaste eDeltaR.toS2Equiv eGIf.toS2Equiv eRgR.toS2Equiv eGF.toS2Equiv Φ₁ Φ₂)
  rw [s2UnmateNat_hpaste, hU1, hU2] at hStep
  refine Eq.trans (congrArg (fun z => C.vcomp (C.vcomp _ z) _) hStep) ?_
  dsimp only [C, Cbc, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.ofEq]
  exact gray_unitCohLHS_cleanup G (G.comp₁_id (F.F₁ g)) (F.F₁ f) _ (G.whiskerR₃ δInv (F.F₁ f))
    (G.toGPSTricategoryData.comp₃ (G.toGPSTricategoryData.id₃ (F.F₂ (S.rightUnitor₂ g)))
      ((F.mapHom (a := a) (b := b)).mapIdInv f))
    (F.F₃ (S.muHom g f))
    ((F.χ a b c).invFun.natHom ((S.rightUnitor₂ g, S.id₂ f) :
      ((S.hom b c).prod (S.hom a b)).Hom (S.comp₁ g (S.id₁ b), f) (g, f)))
    _ _ _ _ _ _ _ _ _ _

private theorem s2UnmateNat_comp_congr_right {C : Strict2Cat} {w x y x' z' : C.Obj}
    (d : S2Equiv C x y) (e₁ e₂ : S2Equiv C w x)
    (hto : e₁.to = e₂.to) (hinv : e₁.inv = e₂.inv)
    (hεInv : e₁.εInv = C.vcomp (C.eqToHom₂ (by rw [hto, hinv])) e₂.εInv)
    (eR : S2Equiv C x' z') {p : C.Hom w x'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q (d.comp e₁).to) (C.comp₁ eR.to p)) :
    s2UnmateNat (d.comp e₁) eR Φ =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) (congrArg (fun u => C.comp₁ u d.inv) hinv.symm)))
        (s2UnmateNat (d.comp e₂) eR
          (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) (congrArg (C.comp₁ d.to) hto.symm))))) := by
  cases e₁ with | mk to₁ inv₁ η₁ ηInv₁ ε₁ εInv₁ _ _ _ _ =>
  cases e₂ with | mk to₂ inv₂ η₂ ηInv₂ ε₂ εInv₂ _ _ _ _ =>
  dsimp only at hto hinv hεInv
  subst hto; subst hinv
  dsimp only [s2_eqToHom₂_self] at hεInv
  rw [C.id_vcomp] at hεInv
  subst hεInv
  have h := s2UnmateNat_congr_left
    (d.comp ⟨to₁, inv₁, η₁, ηInv₁, ε₁, εInv₁, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    (d.comp ⟨to₁, inv₁, η₂, ηInv₂, ε₂, εInv₁, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    eR rfl rfl (C.id_vcomp _).symm Φ
  exact h

private theorem s2UnmateNat_rebind_comp_left {C : Strict2Cat} {w x y x' z' : C.Obj}
    (d : S2Equiv C x y) (e : S2Equiv C w x) {to' : C.Hom x y} (hto : to' = d.to) (hinv : d.inv = d.inv)
    (eR : S2Equiv C x' z') {p : C.Hom w x'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q ((d.rebind hto hinv).comp e).to) (C.comp₁ eR.to p)) :
    s2UnmateNat ((d.rebind hto hinv).comp e) eR Φ =
      s2UnmateNat (d.comp e) eR
        (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) (congrArg (fun u => C.comp₁ u e.to) hto.symm)))) := by
  have h := s2UnmateNat_congr_left ((d.rebind hto hinv).comp e) (d.comp e) eR
    (congrArg (fun u => C.comp₁ u e.to) hto) rfl (by
      cases hto; dsimp only [S2Equiv.comp, S2Equiv.rebind]
      simp only [s2_eqToHom₂_self, C.id_vcomp]
      exact (C.id_vcomp _).symm) Φ
  erw [s2_eqToHom₂_self, C.id_vcomp] at h
  exact h

private theorem s2UnmateNat_comp_rebind_whiskerR_left {G : GrayCategory} {a b c : G.Obj}
    {u v : G.Hom₁ b c} {w : G.Hom₁ a c} (f : G.Hom₁ a b)
    (d : S2Equiv (G.hom a c) (G.comp₁ v f) w) (e : S2Equiv (G.hom b c) u v)
    {to' : G.Hom₂ u v} (hto : to' = e.to) (hinv : e.inv = e.inv)
    {x' z' : G.Hom₁ a c} (eR : S2Equiv (G.hom a c) x' z')
    {p : G.Hom₂ (G.comp₁ u f) x'} {q : G.Hom₂ w z'}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q (d.comp ((e.rebind hto hinv).whiskerR_gray f)).to) ((G.hom a c).comp₁ eR.to p)) :
    s2UnmateNat (d.comp ((e.rebind hto hinv).whiskerR_gray f)) eR Φ =
      s2UnmateNat (d.comp (e.whiskerR_gray f)) eR
        ((G.hom a c).vcomp Φ ((G.hom a c).eqToHom₂
          (congrArg ((G.hom a c).comp₁ q) (congrArg ((G.hom a c).comp₁ d.to) (congrArg (fun k => G.whiskerR₂ k f) hto.symm))))) := by
  have h := s2UnmateNat_comp_congr_right d ((e.rebind hto hinv).whiskerR_gray f) (e.whiskerR_gray f)
    (congrArg (fun k => G.whiskerR₂ k f) hto) rfl (by
      cases hto; dsimp only [S2Equiv.whiskerR_gray, S2Equiv.rebind]
      simp only [s2_eqToHom₂_self, (G.hom b c).id_vcomp]
      exact ((G.hom a c).id_vcomp _).symm) eR Φ
  erw [s2_eqToHom₂_self, (G.hom a c).id_vcomp] at h
  exact h

private theorem s2UnmateNat_comp_rebind_whiskerL_left {G : GrayCategory} {a b c : G.Obj}
    (g : G.Hom₁ b c) {u v : G.Hom₁ a b} {w : G.Hom₁ a c}
    (d : S2Equiv (G.hom a c) (G.comp₁ g v) w) (e : S2Equiv (G.hom a b) u v)
    {to' : G.Hom₂ u v} (hto : to' = e.to) (hinv : e.inv = e.inv)
    {x' z' : G.Hom₁ a c} (eR : S2Equiv (G.hom a c) x' z')
    {p : G.Hom₂ (G.comp₁ g u) x'} {q : G.Hom₂ w z'}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q (d.comp ((e.rebind hto hinv).whiskerL_gray g)).to) ((G.hom a c).comp₁ eR.to p)) :
    s2UnmateNat (d.comp ((e.rebind hto hinv).whiskerL_gray g)) eR Φ =
      s2UnmateNat (d.comp (e.whiskerL_gray g)) eR
        ((G.hom a c).vcomp Φ ((G.hom a c).eqToHom₂
          (congrArg ((G.hom a c).comp₁ q) (congrArg ((G.hom a c).comp₁ d.to) (congrArg (G.whiskerL₂ g) hto.symm))))) := by
  have h := s2UnmateNat_comp_congr_right d ((e.rebind hto hinv).whiskerL_gray g) (e.whiskerL_gray g)
    (congrArg (G.whiskerL₂ g) hto) rfl (by
      cases hto; dsimp only [S2Equiv.whiskerL_gray, S2Equiv.rebind]
      simp only [s2_eqToHom₂_self, (G.hom a b).id_vcomp]
      exact ((G.hom a c).id_vcomp _).symm) eR Φ
  erw [s2_eqToHom₂_self, (G.hom a c).id_vcomp] at h
  exact h

private theorem s2UnmateNat_comp_assoc_left_inv {C : Strict2Cat} {w x y z x' z' : C.Obj}
    (e₁ : S2Equiv C w x) (e₂ : S2Equiv C x y) (e₃ : S2Equiv C y z)
    (eR : S2Equiv C x' z') {p : C.Hom w x'} {q : C.Hom z z'}
    (Φ : C.Hom2 (C.comp₁ q ((e₃.comp e₂).comp e₁).to) (C.comp₁ eR.to p)) :
    s2UnmateNat ((e₃.comp e₂).comp e₁) eR Φ =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) (C.assoc₁ e₁.inv e₂.inv e₃.inv)))
        (s2UnmateNat (e₃.comp (e₂.comp e₁)) eR
          (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) (C.assoc₁ e₃.to e₂.to e₁.to).symm)))) := by
  have h := s2UnmateNat_comp_assoc_left e₁ e₂ e₃ eR
    (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) (C.assoc₁ e₃.to e₂.to e₁.to).symm)))
  rw [C.vcomp_assoc, C.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h
  have h' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) (C.assoc₁ e₁.inv e₂.inv e₃.inv)))) h
  have hL : C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) (C.assoc₁ e₁.inv e₂.inv e₃.inv)))
      (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) (C.assoc₁ e₁.inv e₂.inv e₃.inv).symm))
        (s2UnmateNat ((e₃.comp e₂).comp e₁) eR Φ)) =
      s2UnmateNat ((e₃.comp e₂).comp e₁) eR Φ := by
    exact (Strict2Cat.vcomp_eqToHom₂_assoc _ _ _ _).trans (by erw [s2_eqToHom₂_self, C.id_vcomp])
  exact hL.symm.trans h'.symm

private theorem s2Equiv_whiskerR_comp_εInv {G : GrayCategory} {a b c : G.Obj}
    {u v w : G.Hom₁ b c} (d : S2Equiv (G.hom b c) v w) (e : S2Equiv (G.hom b c) u v)
    (f : G.Hom₁ a b) :
    ((d.comp e).whiskerR_gray f).εInv =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
        dsimp only [S2Equiv.comp, S2Equiv.whiskerR_gray]
        rw [G.whiskerR₂_comp, G.whiskerR₂_comp]))
        ((d.whiskerR_gray f).comp (e.whiskerR_gray f)).εInv := by
  have hWRh : ∀ {r s t : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ s t} {α₁ α₂ : G.Hom₂ r s}
      (Ψ : G.Hom₃ β₁ β₂) (Χ : G.Hom₃ α₁ α₂),
      G.whiskerR₃ ((G.hom b c).hcomp Ψ Χ) f =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₂ α₂ f).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ Ψ f) (G.whiskerR₃ Χ f))
            ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp β₁ α₁ f))) := by
    intro _ _ _ _ _ _ _ Ψ Χ
    have h0 := G.whiskerR₃_hcomp Ψ Χ f
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp _ _ f).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  dsimp only [S2Equiv.comp, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, hWRh, G.whiskerR₃_id,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_assoc]
  erw [(G.hom a c).vcomp_eqToHom₂_assoc]

private theorem s2Equiv_whiskerL_comp_εInv {G : GrayCategory} {a b c : G.Obj}
    (g : G.Hom₁ b c) {u v w : G.Hom₁ a b} (d : S2Equiv (G.hom a b) v w) (e : S2Equiv (G.hom a b) u v) :
    ((d.comp e).whiskerL_gray g).εInv =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
        dsimp only [S2Equiv.comp, S2Equiv.whiskerL_gray]
        rw [G.whiskerL₂_comp, G.whiskerL₂_comp]))
        ((d.whiskerL_gray g).comp (e.whiskerL_gray g)).εInv := by
  have hWLh : ∀ {r s t : G.Hom₁ a b} {β₁ β₂ : G.Hom₂ s t} {α₁ α₂ : G.Hom₂ r s}
      (Ψ : G.Hom₃ β₁ β₂) (Χ : G.Hom₃ α₁ α₂),
      G.whiskerL₃ g ((G.hom a b).hcomp Ψ Χ) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g β₂ α₂).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ g Ψ) (G.whiskerL₃ g Χ))
            ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g β₁ α₁))) := by
    intro _ _ _ _ _ _ _ Ψ Χ
    have h0 := G.whiskerL₃_hcomp g Ψ Χ
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g _ _).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  dsimp only [S2Equiv.comp, S2Equiv.whiskerL_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, hWLh, G.whiskerL₃_id,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_assoc]
  erw [(G.hom a c).vcomp_eqToHom₂_assoc]

/-- Reassociating `grayUnitLAdjEquiv` on the left of `s2UnmateNat` to `eOmL.comp eU_LR`. -/
theorem s2UnmateNat_grayUnitL_to_omegaL (G : GrayCategory) {a b c : G.Obj}
    {iB : G.Hom₁ b b} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gI : G.Hom₁ b c} {gIf : G.Hom₁ a c}
    (eU : S2AdjEquiv (G.hom b b) (G.id₁ b) iB)
    (eGI : S2AdjEquiv (G.hom b c) (G.comp₁ g iB) gI)
    (eGIf : S2AdjEquiv (G.hom a c) (G.comp₁ gI f) gIf)
    {x' z' : G.Hom₁ a c} (eR : S2Equiv (G.hom a c) x' z')
    {p : G.Hom₂ (G.comp₁ (G.comp₁ g (G.id₁ b)) f) x'} {q : G.Hom₂ gIf z'}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q (grayUnitLAdjEquiv G eU eGI eGIf).to) ((G.hom a c).comp₁ eR.to p)) :
    s2UnmateNat (grayUnitLAdjEquiv G eU eGI eGIf).toS2Equiv eR Φ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
          dsimp only [grayUnitLAdjEquiv, grayDeltaAdjEquiv, grayOmegaLAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          rw [G.whiskerR₂_comp, (G.hom a c).assoc₁]))
        (s2UnmateNat ((grayOmegaLAdjEquiv G eGI eGIf).comp ((eU.whiskerL_gray g).whiskerR_gray f)).toS2Equiv eR
          ((G.hom a c).vcomp Φ ((G.hom a c).eqToHom₂ (by
            dsimp only [grayUnitLAdjEquiv, grayDeltaAdjEquiv, grayOmegaLAdjEquiv,
              S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
              S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
              S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            rw [G.interSrc_id_right, G.interSrc_id_right,
                G.interSrc_id_left, (G.hom a c).assoc₁])))) := by
  dsimp only [grayUnitLAdjEquiv, grayDeltaAdjEquiv, grayOmegaLAdjEquiv,
    S2AdjEquiv.rebind, S2AdjEquiv.comp, S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray]
  refine Eq.trans (s2UnmateNat_rebind_left _ _ _ eR _) ?_
  refine Eq.trans (s2UnmateNat_comp_rebind_whiskerR_left f eGIf.toS2Equiv
    (eGI.toS2Equiv.comp (eU.toS2Equiv.whiskerL_gray g)) _ _ eR _) ?_
  refine Eq.trans (s2UnmateNat_comp_congr_right eGIf.toS2Equiv
    ((eGI.toS2Equiv.comp (eU.toS2Equiv.whiskerL_gray g)).whiskerR_gray f)
    ((eGI.toS2Equiv.whiskerR_gray f).comp ((eU.toS2Equiv.whiskerL_gray g).whiskerR_gray f))
    (G.whiskerR₂_comp eGI.to (G.whiskerL₂ g eU.to) f)
    (G.whiskerR₂_comp (G.whiskerL₂ g eU.inv) eGI.inv f)
    (s2Equiv_whiskerR_comp_εInv eGI.toS2Equiv (eU.toS2Equiv.whiskerL_gray g) f) eR _) ?_
  refine Eq.trans (congrArg ((G.hom a c).vcomp _)
    (s2UnmateNat_comp_assoc_left ((eU.toS2Equiv.whiskerL_gray g).whiskerR_gray f)
      (eGI.toS2Equiv.whiskerR_gray f) eGIf.toS2Equiv eR _)) ?_
  symm
  refine Eq.trans (congrArg ((G.hom a c).vcomp _)
    (s2UnmateNat_rebind_comp_left (eGIf.toS2Equiv.comp (eGI.toS2Equiv.whiskerR_gray f))
      ((eU.toS2Equiv.whiskerL_gray g).whiskerR_gray f) _ _ eR _)) ?_
  refine Eq.trans ?_ (Strict2Cat.vcomp_eqToHom₂_assoc (G.hom a c) _ _ _).symm
  refine congrArg ((G.hom a c).vcomp _) (congrArg (s2UnmateNat _ eR) ?_)
  repeat erw [(G.hom a c).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-- Reassociating `eOmR.comp eU_RL` on the left of `s2UnmateNat` to `eGIfR.comp (eGam.whiskerL_gray g)`. -/
theorem s2UnmateNat_grayUnitM_to_gamL (G : GrayCategory) {a b c : G.Obj}
    {iB : G.Hom₁ b b} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {If : G.Hom₁ a b} {gIfR : G.Hom₁ a c}
    (eU : S2AdjEquiv (G.hom b b) (G.id₁ b) iB)
    (eIf : S2AdjEquiv (G.hom a b) (G.comp₁ iB f) If)
    (eGIfR : S2AdjEquiv (G.hom a c) (G.comp₁ g If) gIfR)
    {x' z' : G.Hom₁ a c} (eR : S2Equiv (G.hom a c) x' z')
    {p : G.Hom₂ (G.comp₁ g (G.comp₁ (G.id₁ b) f)) x'} {q : G.Hom₂ gIfR z'}
    (Φ : G.Hom₃ ((G.hom a c).comp₁ q
        ((grayOmegaRAdjEquiv G eIf eGIfR).comp ((eU.whiskerR_gray f).whiskerL_gray g)).to)
      ((G.hom a c).comp₁ eR.to p)) :
    s2UnmateNat ((grayOmegaRAdjEquiv G eIf eGIfR).comp ((eU.whiskerR_gray f).whiskerL_gray g)).toS2Equiv eR Φ =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
          dsimp only [grayOmegaRAdjEquiv, grayGammaAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          rw [G.whiskerL₂_comp, (G.hom a c).assoc₁]))
        (s2UnmateNat (eGIfR.comp ((grayGammaAdjEquiv G eU eIf).whiskerL_gray g)).toS2Equiv eR
          ((G.hom a c).vcomp Φ ((G.hom a c).eqToHom₂ (by
            dsimp only [grayOmegaRAdjEquiv, grayGammaAdjEquiv,
              S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
              S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
              S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            simp only [G.interSrc_id_left, G.interSrc_id_right, G.whiskerL₂_comp, (G.hom a c).assoc₁])))) := by
  dsimp only [grayOmegaRAdjEquiv, grayGammaAdjEquiv,
    S2AdjEquiv.rebind, S2AdjEquiv.comp, S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray]
  refine Eq.trans (s2UnmateNat_rebind_comp_left (eGIfR.toS2Equiv.comp (eIf.toS2Equiv.whiskerL_gray g))
    ((eU.toS2Equiv.whiskerR_gray f).whiskerL_gray g) _ _ eR _) ?_
  refine Eq.trans (s2UnmateNat_comp_assoc_left_inv ((eU.toS2Equiv.whiskerR_gray f).whiskerL_gray g)
    (eIf.toS2Equiv.whiskerL_gray g) eGIfR.toS2Equiv eR _) ?_
  symm
  refine Eq.trans (congrArg ((G.hom a c).vcomp _)
    (s2UnmateNat_comp_rebind_whiskerL_left g eGIfR.toS2Equiv
      (eIf.toS2Equiv.comp (eU.toS2Equiv.whiskerR_gray f)) _ _ eR _)) ?_
  refine Eq.trans (congrArg ((G.hom a c).vcomp _)
    (s2UnmateNat_comp_congr_right eGIfR.toS2Equiv
      ((eIf.toS2Equiv.comp (eU.toS2Equiv.whiskerR_gray f)).whiskerL_gray g)
      ((eIf.toS2Equiv.whiskerL_gray g).comp ((eU.toS2Equiv.whiskerR_gray f).whiskerL_gray g))
      (G.whiskerL₂_comp g eIf.to (G.whiskerR₂ eU.to f))
      (G.whiskerL₂_comp g (G.whiskerR₂ eU.inv f) eIf.inv)
      (s2Equiv_whiskerL_comp_εInv g eIf.toS2Equiv (eU.toS2Equiv.whiskerR_gray f)) eR _)) ?_
  refine (Strict2Cat.vcomp_eqToHom₂_assoc (G.hom a c) _ _ _).trans
    (congrArg ((G.hom a c).vcomp _) (congrArg (s2UnmateNat _ eR) ?_))
  repeat erw [(G.hom a c).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

private theorem gray_whiskerL₂_eqToHom₁ (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} (h : f₁ = f₂) :
    G.whiskerL₂ g ((G.hom a b).eqToHom₁ h) = (G.hom a c).eqToHom₁ (congrArg (G.comp₁ g) h) := by
  cases h; exact G.whiskerL₂_id g f₁

private theorem gray_whiskerR₂_eqToHom₁ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (h : g₁ = g₂) (f : G.Hom₁ a b) :
    G.whiskerR₂ ((G.hom b c).eqToHom₁ h) f = (G.hom a c).eqToHom₁ (congrArg (fun w => G.comp₁ w f) h) := by
  cases h; exact G.whiskerR₂_id g₁ f

private theorem gray_unit_eqToHom₁_eq (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.hom a c).comp₁
      (G.whiskerL₂ g ((G.hom a b).eqToHom₁ (G.id_comp₁ f)))
      ((G.hom a c).eqToHom₁ (G.assoc₁ g (G.id₁ b) f)) =
    G.whiskerR₂ ((G.hom b c).eqToHom₁ (G.comp₁_id g)) f := by
  have h1 : ∀ {x y z : G.Hom₁ a c} (p : x = y) (q : y = z),
      (G.hom a c).comp₁ ((G.hom a c).eqToHom₁ q) ((G.hom a c).eqToHom₁ p) =
      (G.hom a c).eqToHom₁ (p.trans q) := by
    intro _ _ _ p q; cases p; cases q; exact (G.hom a c).id_comp₁ _
  rw [gray_whiskerL₂_eqToHom₁ G g (G.id_comp₁ f), gray_whiskerR₂_eqToHom₁ G (G.comp₁_id g) f, h1]

private theorem gray_unitCohRHS_codEq (G : GrayCategory) {a b c : G.Obj}
    {iB : G.Hom₁ b b} (g : G.Hom₁ b c) (f : G.Hom₁ a b)
    {gI : G.Hom₁ b c} {gIf : G.Hom₁ a c}
    (eU : S2AdjEquiv (G.hom b b) (G.id₁ b) iB)
    (eGI : S2AdjEquiv (G.hom b c) (G.comp₁ g iB) gI)
    (eGIf : S2AdjEquiv (G.hom a c) (G.comp₁ gI f) gIf) :
    (G.hom a c).comp₁
      (G.whiskerL₂ g ((G.hom a b).eqToHom₁ (G.id_comp₁ f)))
      ((G.hom a c).comp₁
        (G.whiskerL₂ g (G.whiskerR₂ eU.inv f))
        ((G.hom a c).comp₁
          ((G.hom a c).eqToHom₁ (G.assoc₁ g iB f))
          (grayOmegaLAdjEquiv G eGI eGIf).inv)) =
    (G.hom a c).comp₁
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.rightUnitor₂ g) (G.toGPSTricategory.id₂ f))
      (grayUnitLAdjEquiv G eU eGI eGIf).inv := by
  rw [gray_rightUnitor₂_eq]
  dsimp only [grayUnitLAdjEquiv, grayDeltaAdjEquiv, grayOmegaLAdjEquiv,
    S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
    S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
    S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray,
    GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₂,
    GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
  rw [G.interSrc_id_right, G.whiskerR₂_comp, ← gray_unit_eqToHom₁_eq G g f,
      (G.hom a c).assoc₁, (G.hom a c).assoc₁,
      ← (G.hom a c).assoc₁ ((G.hom a c).eqToHom₁ (G.assoc₁ g (G.id₁ b) f))
        (G.whiskerR₂ (G.whiskerL₂ g eU.inv) f),
      ← (G.hom a c).assoc₁ (G.whiskerL₂ g (G.whiskerR₂ eU.inv f)) ((G.hom a c).eqToHom₁ (G.assoc₁ g iB f)),
      G.whisker_mid₂ g eU.inv f]

set_option maxHeartbeats 2000000 in
/-- Unmating `F.unitCohRHS g f` between `grayUnitLAdjEquiv` and `trihomChiAdjEquiv F g f`
expresses it purely in terms of `mapCompInv`, `γInv`, `ωInv`, `mapIdInv g`, and
`(F.χ a b c).invFun.natHom`. -/
theorem gray_unitCohRHS_unmate (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (γInv : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj b)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)
        (F.F₂ (S.leftUnitor₂ f)))
      (grayGammaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
        (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)).inv)
    (hγ : s2UnmateNat
        (grayGammaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)).toS2Equiv
        (S2AdjEquiv.ofEq (G.hom (F.mapObj a) (F.mapObj b)) (G.id_comp₁ (F.F₁ f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj b)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj b)).comp₁_id
              ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)))).symm)
          (F.γHom f)) =
      (G.hom (F.mapObj a) (F.mapObj b)).vcomp
        ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₂
          ((G.hom (F.mapObj a) (F.mapObj b)).id_comp₁
            (grayGammaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
              (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)).inv).symm)
        γInv)
    (ωInv : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj c)).comp₁
        (grayOmegaRAdjEquiv G (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f))).inv
        (F.F₂ (S.assoc₂ g (S.id₁ b) f)))
      ((G.hom (F.mapObj a) (F.mapObj c)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₁ (G.assoc₁ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f)))
        (grayOmegaLAdjEquiv G (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)).inv))
    (hω : s2UnmateNat
        (grayOmegaLAdjEquiv G (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)).toS2Equiv
        (grayOmegaRAdjEquiv G (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj c)).assoc₁ _ _ _).symm)
          (F.ωHom g (S.id₁ b) f)) =
      ωInv) :
    s2UnmateNat
        (grayUnitLAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)).toS2Equiv
        (trihomChiAdjEquiv F.toTrihomomorphismData g f).toS2Equiv
        (F.unitCohRHS g f) =
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp
        ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂
          (gray_unitCohRHS_codEq G (F.F₁ g) (F.F₁ f)
            (trihomIotaAdjEquiv F.toTrihomomorphismData b)
            (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
            (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)))
        ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).id₂
              (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)))))
            ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                (G.whiskerL₂ (F.F₁ g) (G.whiskerR₂ (trihomIotaAdjEquiv F.toTrihomomorphismData b).inv (F.F₁ f))))
              ωInv))
          ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (by
              dsimp only [grayGammaAdjEquiv, grayOmegaRAdjEquiv,
                S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
                S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
                S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
              simp only [G.whiskerL₂_comp, (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]))
            ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                  ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                    ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)))))
                    (G.whiskerL₃ (F.F₁ g) γInv))
                  ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                    (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f)).inv))
                ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (F.F₂ (S.assoc₂ g (S.id₁ b) f))))
              ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (by
                  have h1 : G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).comp₁
                      ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)
                      (F.F₂ (S.leftUnitor₂ f))) =
                    (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm))
                      (G.whiskerL₂ (F.F₁ g) (F.F₂ (S.leftUnitor₂ f))) := G.whiskerL₂_comp _ _ _
                  rw [h1, ← (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]
                  have h2 : (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f))))
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)) =
                    (G.hom (F.mapObj a) (F.mapObj c)).id₁ (G.comp₁ (F.F₁ g) (F.F₁ f)) := by
                    rw [← G.whiskerL₂_comp]
                    rw [s2_eqToHom₁_comp_symm (G.hom (F.mapObj a) (F.mapObj b)) (G.id_comp₁ (F.F₁ f)), G.whiskerL₂_id]
                  rw [h2, (G.hom (F.mapObj a) (F.mapObj c)).id_comp₁, ← G.interSrc_id_left]))
                ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                  ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                    ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                      ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                        (G.toGPSTricategory.comp₃
                          ((F.mapHom (a := b) (b := c)).mapIdInv g)
                          (G.toGPSTricategory.id₃ (F.F₂ (S.leftUnitor₂ f))))
                        ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f)).inv))
                      ((F.χ a b c).invFun.natHom ((S.id₂ g, S.leftUnitor₂ f) :
                        ((S.hom b c).prod (S.hom a b)).Hom (g, S.comp₁ (S.id₁ b) f) (g, f))))
                    ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (F.F₂ (S.assoc₂ g (S.id₁ b) f))))
                  ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                    ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂
                      ((G.hom (F.mapObj a) (F.mapObj c)).assoc₁
                        (trihomChiAdjEquiv F.toTrihomomorphismData g f).inv
                        (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f)))
                        (F.F₂ (S.assoc₂ g (S.id₁ b) f))).symm)
                    ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                      ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                        (trihomChiAdjEquiv F.toTrihomomorphismData g f).inv)
                      ((F.mapHom (a := a) (b := c)).mapCompInv
                        (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f)) (S.assoc₂ g (S.id₁ b) f))))))))) := by
  let C := G.hom (F.mapObj a) (F.mapObj c)
  let Cab := G.hom (F.mapObj a) (F.mapObj b)
  let eU := trihomIotaAdjEquiv F.toTrihomomorphismData b
  let eGI := trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b)
  let eGIf := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f
  let eIf := trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f
  let eGIfR := trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f)
  let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
  let eL := grayUnitLAdjEquiv G eU eGI eGIf
  let eU_LR := (eU.whiskerL_gray (F.F₁ g)).whiskerR_gray (F.F₁ f)
  let eU_RL := (eU.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ g)
  let eOmL := grayOmegaLAdjEquiv G eGI eGIf
  let eOmR := grayOmegaRAdjEquiv G eIf eGIfR
  let eGam := grayGammaAdjEquiv G eU eIf
  let eGamL := eGam.whiskerL_gray (F.F₁ g)
  let eLf := S2AdjEquiv.ofEq Cab (G.id_comp₁ (F.F₁ f))
  let eLfL := eLf.whiskerL_gray (F.F₁ g)
  let eM := eOmR.comp eU_RL
  change s2UnmateNat eL.toS2Equiv eGF.toS2Equiv (F.unitCohRHS g f) = _
  dsimp only [TrihomomorphismPre.unitCohRHS]
  refine Eq.trans (congrArg (s2UnmateNat eL.toS2Equiv eGF.toS2Equiv) (C.vcomp_assoc _ _ _).symm) ?_
  refine Eq.trans (congrArg (s2UnmateNat eL.toS2Equiv eGF.toS2Equiv) (C.vcomp_assoc _ _ _).symm) ?_
  refine Eq.trans (congrArg (s2UnmateNat eL.toS2Equiv eGF.toS2Equiv) (C.vcomp_assoc _ _ _).symm) ?_
  refine Eq.trans (s2UnmateNat_vcomp_left eL.toS2Equiv eGF.toS2Equiv _
        ((F.mapHom (a := a) (b := c)).mapCompInv (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f)) (S.assoc₂ g (S.id₁ b) f))) ?_
  refine Eq.trans (congrArg (fun z => C.vcomp z _)
    (s2UnmateNat_grayUnitL_to_omegaL G eU eGI eGIf eGF.toS2Equiv _)) ?_
  let Φ_mid : C.Hom2 (C.comp₁ (C.eqToHom₁ (G.assoc₁ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f))) eU_LR.to)
      (C.comp₁ eU_RL.to (C.eqToHom₁ (G.assoc₁ (F.F₁ g) (G.id₁ (F.mapObj b)) (F.F₁ f)))) :=
    C.eqToHom₂ (G.whisker_mid₂ (F.F₁ g) eU.to (F.F₁ f))
  let Φ_ω : C.Hom2 (C.comp₁ (F.F₂ (S.assoc₂ g (S.id₁ b) f)) eOmL.to)
      (C.comp₁ eOmR.to (C.eqToHom₁ (G.assoc₁ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f)))) :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom g (S.id₁ b) f)
  let Φ_bot := s2HPaste eU_LR.toS2Equiv eOmL.toS2Equiv eU_RL.toS2Equiv eOmR.toS2Equiv Φ_mid Φ_ω
  let Φ_γ : C.Hom2 (C.comp₁ (G.whiskerL₂ (F.F₁ g) (F.F₂ (S.leftUnitor₂ f))) eGamL.to)
      (C.comp₁ eLfL.to (G.whiskerL₂ (F.F₁ g) (Cab.id₁ (G.comp₁ (G.id₁ (F.mapObj b)) (F.F₁ f))))) :=
    C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ g) eLf.to (Cab.id₁ (G.comp₁ (G.id₁ (F.mapObj b)) (F.F₁ f)))))
      (C.vcomp (G.whiskerL₃ (F.F₁ g) (Cab.vcomp (Cab.eqToHom₂ (Cab.comp₁_id eLf.to).symm) (F.γHom f)))
        (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ g) (F.F₂ (S.leftUnitor₂ f)) eGam.to).symm))
  let Φ_χL : C.Hom2 (C.comp₁ (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f))) eGIfR.to)
      (C.comp₁ eGF.to (G.whiskerL₂ (F.F₁ g) (F.F₂ (S.leftUnitor₂ f)))) :=
    C.vcomp (C.hcomp (C.id₂ eGF.to)
        (C.vcomp (C.eqToHom₂ (G.interSrc_id_left (F.F₁ g) (F.F₂ (S.leftUnitor₂ f))))
          (G.toGPSTricategory.comp₃ ((F.mapHom (a := b) (b := c)).mapIdInv g)
            (G.toGPSTricategory.id₃ (F.F₂ (S.leftUnitor₂ f))))))
      ((F.χ a b c).toFun.natInv ((S.id₂ g, S.leftUnitor₂ f) :
        ((S.hom b c).prod (S.hom a b)).Hom (g, S.comp₁ (S.id₁ b) f) (g, f)))
  let Φ_top_raw := s2HPaste eGamL.toS2Equiv eGIfR.toS2Equiv eLfL.toS2Equiv eGF.toS2Equiv Φ_γ Φ_χL
  let Φ_top : C.Hom2 (C.comp₁ (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f))) eM.to)
      (C.comp₁ eGF.to (G.whiskerL₂ (F.F₁ g) (Cab.eqToHom₁ (G.id_comp₁ (F.F₁ f))))) :=
    C.vcomp (C.hcomp (C.id₂ eGF.to) (C.eqToHom₂ (by
        dsimp only [eLfL, eLf, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.ofEq]
        rw [G.whiskerL₂_id, C.comp₁_id])))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ eGF.to eLfL.to _))
        (C.vcomp Φ_top_raw (C.eqToHom₂ (by
          dsimp only [eM, eOmR, eU_RL, eGIfR, eGamL, eGam, grayOmegaRAdjEquiv, grayGammaAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          rw [G.interSrc_id_left, G.whiskerL₂_comp, G.interSrc_id_right, C.assoc₁]))))
  have hCodPaste : C.comp₁ (G.whiskerL₂ (F.F₁ g) (Cab.eqToHom₁ (G.id_comp₁ (F.F₁ f))))
      (C.eqToHom₁ (G.assoc₁ (F.F₁ g) (G.id₁ (F.mapObj b)) (F.F₁ f))) =
    G.toGPSTricategory.comp₂ (G.toGPSTricategory.rightUnitor₂ (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)) := by
    rw [gray_rightUnitor₂_eq]
    dsimp only [GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₂,
      GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
    rw [G.interSrc_id_right, gray_unit_eqToHom₁_eq G (F.F₁ g) (F.F₁ f)]
  refine Eq.trans
    (congrArg (fun z => C.vcomp z _)
      (congrArg (C.vcomp _)
        (congrArg (s2UnmateNat (eOmL.comp eU_LR).toS2Equiv eGF.toS2Equiv)
          (a₂ := C.vcomp (C.hcomp (C.id₂ eGF.to) (C.eqToHom₂ hCodPaste))
            (s2VPaste (eOmL.comp eU_LR).toS2Equiv eM.toS2Equiv eGF.toS2Equiv Φ_top Φ_bot))
          (by
            obtain ⟨_, hMerge1⟩ := gray_comp2L_merge_isEqToHom₂_pre G (F.F₁ g) (F.F₂ (S.leftUnitor₂ f))
              (G.toGPSTricategoryData.vcomp₂ (F.χ₂ (S.id₁ b) f) (G.toGPSTricategoryData.comp₂ (F.ι₂ b) (G.toGPSTricategoryData.id₂ (F.F₁ f))))
            obtain ⟨_, hMerge2⟩ := gray_comp2L_merge_isEqToHom₂_pre G (F.F₁ g) (F.χ₂ (S.id₁ b) f)
              (G.toGPSTricategoryData.comp₂ (F.ι₂ b) (G.toGPSTricategoryData.id₂ (F.F₁ f)))
            have hGamL := gray_comp₃_id_left_eq_data G (F.F₁ g) (F.γHom f)
            have hAssocNat := gray_assocEquiv_natHom_eq G (G.toGPSTricategory.id₂ (F.F₁ g)) (F.ι₂ b) (G.toGPSTricategory.id₂ (F.F₁ f))
            have hWγ := G.whiskerL₃_vcomp (F.F₁ g) (Cab.eqToHom₂ (Cab.comp₁_id eLf.to).symm) (F.γHom f)
            have hu1 : G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.id₂ (F.F₁ g)) (F.ι₂ b)) (G.toGPSTricategoryData.id₂ (F.F₁ f)) =
                eU_LR.to := by
              dsimp only [eU_LR, eU, S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray,
                S2AdjEquiv.toS2Equiv, S2Equiv.whiskerR_gray, S2Equiv.whiskerL_gray,
                GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
                GPSTricategoryData.comp₂, GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
              simp only [trihomIotaAdjEquiv_to, G.interSrc_id_right, G.interSrc_id_left]
            have hR2_w : G.toGPSTricategoryData.vcomp₂
                (G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.id₂ (F.F₁ g)) (F.χ₂ (S.id₁ b) f))
                (G.toGPSTricategoryData.vcomp₂
                  (G.toGPSTricategoryData.comp₂ (G.toGPSTricategoryData.id₂ (F.F₁ g)) (G.toGPSTricategoryData.comp₂ (F.ι₂ b) (G.toGPSTricategoryData.id₂ (F.F₁ f))))
                  (G.toGPSTricategoryData.assoc₂ (F.F₁ g) (G.toGPSTricategoryData.id₁ (F.mapObj b)) (F.F₁ f))) =
                C.comp₁ eGamL.to (C.eqToHom₁ (G.assoc₁ (F.F₁ g) (G.id₁ (F.mapObj b)) (F.F₁ f))) := by
              rw [gray_assoc₂_eq]
              dsimp only [C, eGamL, eGam, eIf, eU, grayGammaAdjEquiv,
                S2AdjEquiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray, S2AdjEquiv.comp, S2AdjEquiv.rebind,
                S2AdjEquiv.toS2Equiv, S2Equiv.whiskerL_gray, S2Equiv.whiskerR_gray, S2Equiv.comp, S2Equiv.rebind,
                GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
                GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂, GPSTricategoryData.id₂,
                GPSTricategoryData.id₁, Bicategory.ofStrict2Cat]
              simp only [trihomChiAdjEquiv_to, trihomIotaAdjEquiv_to, G.whiskerL₂_comp,
                G.interSrc_id_left, G.interSrc_id_right, Strict2CatCore.assoc₁]
            have hAssoc_w : G.toGPSTricategoryData.assoc₂ (F.F₁ g) (G.toGPSTricategoryData.id₁ (F.mapObj b)) (F.F₁ f) =
                C.eqToHom₁ (G.assoc₁ (F.F₁ g) (G.id₁ (F.mapObj b)) (F.F₁ f)) := rfl
            conv =>
              lhs
              simp only [gray_vcomp₃_eq, gray_hcomp₃_eq, gray_id₃_eq, gray_assocHom_eq, gray_assocInv_eq]
              rw [hGamL, hMerge1, hMerge2, hAssocNat]
              simp only [s2_hcomp_id_right_eq' _ hu1, s2_hcomp_id_right_eq' _ hR2_w,
                s2_hcomp_id_right_eq' _ hAssoc_w]
            conv =>
              rhs
              dsimp only [s2VPaste, Φ_top, Φ_top_raw, Φ_bot, s2HPaste, Φ_mid, Φ_ω, Φ_γ, Φ_χL]
              simp only [gray_id₃_eq, hWγ, G.whiskerL₃_eqToHom₂]
            dsimp only [C, Cab, eGF, eGIfR, eGIf, eIf, eGI, eU, eU_LR, eU_RL, eOmL, eOmR, eM, eGamL, eGam, eLfL, eLf,
              grayOmegaLAdjEquiv, grayOmegaRAdjEquiv, grayGammaAdjEquiv,
              S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray,
              S2AdjEquiv.comp, S2AdjEquiv.rebind, S2AdjEquiv.ofEq, S2AdjEquiv.toS2Equiv,
              S2Equiv.whiskerR_gray, S2Equiv.whiskerL_gray, S2Equiv.comp, S2Equiv.rebind]
            generalize G.toGPSTricategoryData.comp₃ ((F.mapHom (a := b) (b := c)).mapIdInv g)
              ((G.hom (F.mapObj a) (F.mapObj b)).id₂ (F.F₂ (S.leftUnitor₂ f))) = ψId
            generalize (F.χ a b c).toFun.natInv ((S.id₂ g, S.leftUnitor₂ f) :
              ((S.hom b c).prod (S.hom a b)).Hom (g, S.comp₁ (S.id₁ b) f) (g, f)) = ψNat
            simp only [trihomChiAdjEquiv_to, trihomIotaAdjEquiv_to,
              s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c)),
              s2_hcomp_vcomp_right (G.hom (F.mapObj a) (F.mapObj c)),
              s2_eqToHom₂_hcomp_id_left (G.hom (F.mapObj a) (F.mapObj c)),
              s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c)),
              s2_hcomp_assoc_mid, s2_hcomp_id_right_comp,
              (G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc,
              s2_eqToHom₂_vcomp (G.hom (F.mapObj a) (F.mapObj c)),
              (G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_assoc,
              (G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_eq,
              s2_eqToHom₂_self, (G.hom (F.mapObj a) (F.mapObj c)).id_vcomp,
              (G.hom (F.mapObj a) (F.mapObj c)).vcomp_id]
            erw [hWγ, G.whiskerL₃_eqToHom₂]
            repeat erw [s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c))]
            repeat erw [s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c))]
            repeat erw [s2_hcomp_vcomp_right (G.hom (F.mapObj a) (F.mapObj c))]
            repeat erw [s2_eqToHom₂_hcomp_id_left (G.hom (F.mapObj a) (F.mapObj c))]
            repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc]
            repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_assoc]
            repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_eq]
            rfl)))) ?_
  rw [s2UnmateNat_vcomp_right (eOmL.comp eU_LR).toS2Equiv eGF.toS2Equiv,
      s2UnmateNat_vpaste (eOmL.comp eU_LR).toS2Equiv eM eGF.toS2Equiv Φ_top Φ_bot]
  have hBot : s2UnmateNat (eOmL.comp eU_LR).toS2Equiv eM.toS2Equiv Φ_bot =
      C.vcomp (C.eqToHom₂ (C.assoc₁ (C.eqToHom₁ (G.assoc₁ (F.F₁ g) (G.id₁ (F.mapObj b)) (F.F₁ f)))
          eU_LR.inv eOmL.inv))
        (C.vcomp (C.hcomp (C.eqToHom₂ (G.whisker_mid₂ (F.F₁ g) eU.inv (F.F₁ f)).symm) (C.id₂ eOmL.inv))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ eU_RL.inv (C.eqToHom₁ (G.assoc₁ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f))) eOmL.inv).symm)
            (C.vcomp (C.hcomp (C.id₂ eU_RL.inv) ωInv)
              (C.eqToHom₂ (C.assoc₁ eU_RL.inv eOmR.inv (F.F₂ (S.assoc₂ g (S.id₁ b) f))))))) := by
    dsimp only [Φ_bot, eM, S2AdjEquiv.comp]
    rw [s2UnmateNat_hpaste,
        s2UnmateNat_eqToHom₂_whiskerLR_gray G (F.F₁ g) eU (F.F₁ f),
        show s2UnmateNat eOmL.toS2Equiv eOmR.toS2Equiv Φ_ω = ωInv from hω]
    rfl
  have hTop : s2UnmateNat eM.toS2Equiv eGF.toS2Equiv Φ_top =
      C.vcomp (C.eqToHom₂ (by
          dsimp only [eM, eOmR, eU_RL, eGam, grayOmegaRAdjEquiv, grayGammaAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          rw [G.whiskerL₂_comp, C.assoc₁, C.assoc₁]))
        (C.vcomp (C.hcomp
            (C.hcomp (C.id₂ (G.whiskerL₂ (F.F₁ g) (Cab.eqToHom₁ (G.id_comp₁ (F.F₁ f)))))
              (G.whiskerL₃ (F.F₁ g) γInv))
            (C.id₂ eGIfR.inv))
          (C.vcomp (C.eqToHom₂ (by
              have h1 : G.whiskerL₂ (F.F₁ g) (Cab.comp₁
                  (Cab.eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)
                  (F.F₂ (S.leftUnitor₂ f))) =
                C.comp₁ (G.whiskerL₂ (F.F₁ g) (Cab.eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm))
                  (G.whiskerL₂ (F.F₁ g) (F.F₂ (S.leftUnitor₂ f))) := G.whiskerL₂_comp _ _ _
              rw [h1, ← C.assoc₁]
              have h2 : C.comp₁ (G.whiskerL₂ (F.F₁ g) (Cab.eqToHom₁ (G.id_comp₁ (F.F₁ f))))
                  (G.whiskerL₂ (F.F₁ g) (Cab.eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)) =
                C.id₁ (G.comp₁ (F.F₁ g) (F.F₁ f)) := by
                rw [← G.whiskerL₂_comp]
                rw [s2_eqToHom₁_comp_symm Cab (G.id_comp₁ (F.F₁ f)), G.whiskerL₂_id]
              rw [h2, C.id_comp₁, ← G.interSrc_id_left]))
            (C.vcomp (C.hcomp (G.toGPSTricategory.comp₃
                ((F.mapHom (a := b) (b := c)).mapIdInv g)
                (G.toGPSTricategory.id₃ (F.F₂ (S.leftUnitor₂ f)))) (C.id₂ eGIfR.inv))
              ((F.χ a b c).invFun.natHom ((S.id₂ g, S.leftUnitor₂ f) :
                ((S.hom b c).prod (S.hom a b)).Hom (g, S.comp₁ (S.id₁ b) f) (g, f)))))) := by
    dsimp only [Φ_top]
    rw [s2UnmateNat_vcomp_right eM.toS2Equiv eGF.toS2Equiv,
        s2UnmateNat_grayUnitM_to_gamL G eU eIf eGIfR eGF.toS2Equiv]
    refine Eq.trans (congrArg (C.vcomp _) (congrArg (C.vcomp _)
      (congrArg (s2UnmateNat _ eGF.toS2Equiv)
        (a₂ := C.vcomp (C.eqToHom₂ (C.assoc₁ eGF.to eLfL.to _)) Φ_top_raw)
        (by
          dsimp only [C]
          rw [Strict2CatCore.vcomp_assoc]
          erw [Strict2CatCore.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_self, Strict2CatCore.vcomp_id]
          rfl)))) ?_
    dsimp only [S2AdjEquiv.comp]
    refine Eq.trans (congrArg (C.vcomp _) (congrArg (C.vcomp _)
      (s2UnmateNat_ofEq_whiskerL_comp G (F.F₁ g) (G.id_comp₁ (F.F₁ f))
        (eGIfR.toS2Equiv.comp eGamL.toS2Equiv) eGF.toS2Equiv Φ_top_raw))) ?_
    dsimp only [Φ_top_raw]
    rw [s2UnmateNat_hpaste]
    have hUγ : s2UnmateNat eGamL.toS2Equiv eLfL.toS2Equiv Φ_γ =
        C.vcomp (C.eqToHom₂ (by
            dsimp only [eGamL, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            rw [G.whiskerL₂_id, C.id_comp₁]))
          (C.vcomp (G.whiskerL₃ (F.F₁ g) γInv)
            (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ g) eLf.inv (F.F₂ (S.leftUnitor₂ f))).symm)) := by
      have hWL := s2UnmateNat_whiskerL_gray (F.F₁ g) eGam.toS2Equiv eLf.toS2Equiv
        (Cab.vcomp (Cab.eqToHom₂ (Cab.comp₁_id eLf.to).symm) (F.γHom f))
      have hγ' : s2UnmateNat eGam.toS2Equiv eLf.toS2Equiv
          (Cab.vcomp (Cab.eqToHom₂ (Cab.comp₁_id eLf.to).symm) (F.γHom f)) =
          Cab.vcomp (Cab.eqToHom₂ (Cab.id_comp₁ eGam.inv).symm) γInv := hγ
      rw [hγ'] at hWL
      dsimp only [Φ_γ, C, eGamL, eLfL, S2AdjEquiv.whiskerL_gray]
      refine Eq.trans hWL ?_
      dsimp only [Cab, eLf, S2AdjEquiv.ofEq]
      simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂,
        (G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc,
        Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
      rfl
    have hUχL : s2UnmateNat eGIfR.toS2Equiv eGF.toS2Equiv Φ_χL =
        C.vcomp (C.eqToHom₂ (congrArg (fun w => C.comp₁ w eGIfR.inv)
            (G.interSrc_id_left (F.F₁ g) (F.F₂ (S.leftUnitor₂ f)))))
          (C.vcomp (C.hcomp (G.toGPSTricategory.comp₃
              ((F.mapHom (a := b) (b := c)).mapIdInv g)
              (G.toGPSTricategory.id₃ (F.F₂ (S.leftUnitor₂ f)))) (C.id₂ eGIfR.inv))
            ((F.χ a b c).invFun.natHom ((S.id₂ g, S.leftUnitor₂ f) :
              ((S.hom b c).prod (S.hom a b)).Hom (g, S.comp₁ (S.id₁ b) f) (g, f)))) := by
      dsimp only [Φ_χL, C]
      erw [s2UnmateNat_vcomp_right eGIfR.toS2Equiv eGF.toS2Equiv,
           s2UnmateNat_psNatInv (F.χ a b c) ((S.id₂ g, S.leftUnitor₂ f) :
             ((S.hom b c).prod (S.hom a b)).Hom (g, S.comp₁ (S.id₁ b) f) (g, f))]
      simp only [s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c)),
        s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c))]
      exact (G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc _ _ _
    dsimp only [C, Cab, eM, eOmR, eOmL, eU_RL, eGam, eGamL, eLf, eLfL,
      grayOmegaLAdjEquiv, grayOmegaRAdjEquiv, grayGammaAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.ofEq] at hUγ hUχL ⊢
    rw [hUγ, hUχL]
    simp only [s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c)),
      s2_hcomp_vcomp_right (G.hom (F.mapObj a) (F.mapObj c)),
      s2_eqToHom₂_hcomp_id_left (G.hom (F.mapObj a) (F.mapObj c)),
      s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c)),
      s2_hcomp_assoc_mid, s2_hcomp_id_right_comp,
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc,
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_assoc,
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self, (G.hom (F.mapObj a) (F.mapObj c)).id_vcomp,
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp_id]
    erw [gray_hcomp_whiskerL_eqToHom₁_cancel G]
    repeat erw [s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c))]
    repeat erw [s2_eqToHom₂_hcomp_id_left (G.hom (F.mapObj a) (F.mapObj c))]
    repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc]
    repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_assoc]
    repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_eq]
    erw [s2_eqToHom₂_self, (G.hom (F.mapObj a) (F.mapObj c)).vcomp_id]
    rfl
  dsimp only [C, Cab, eM, eOmR, eOmL, eU_RL, eU_LR, eGam, eGamL, eLf, eLfL,
    grayOmegaLAdjEquiv, grayOmegaRAdjEquiv, grayGammaAdjEquiv,
    S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
    S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
    S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.ofEq] at hBot hTop ⊢
  rw [hBot, hTop]
  conv =>
    lhs
    repeat erw [s2_hcomp_vcomp_right (G.hom (F.mapObj a) (F.mapObj c))]
    erw [s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c))]
    erw [s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c))]
    erw [s2_hcomp_vcomp_left (G.hom (F.mapObj a) (F.mapObj c))]
  repeat erw [s2_eqToHom₂_hcomp_id_right (G.hom (F.mapObj a) (F.mapObj c))]
  repeat erw [s2_eqToHom₂_hcomp_id_left (G.hom (F.mapObj a) (F.mapObj c))]
  repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_assoc]
  repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_assoc]
  repeat erw [(G.hom (F.mapObj a) (F.mapObj c)).vcomp_eqToHom₂_eq]
  rfl

/-- Master polymorphic reduction of `F.unitCohLHS g f = F.unitCohRHS g f` for any
pre-trihomomorphism `F : S → G.toGPSTricategory` into a Gray category `G`:
by `s2UnmateNat_inj`, it suffices to prove the unmated equality between the `δInv` side
and the `(ωInv, γInv)` side. -/
theorem gray_unit_coh (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c : S.Obj} (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (δInv : G.Hom₃
      ((G.hom (F.mapObj b) (F.mapObj c)).comp₁
        ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm)
        (F.F₂ (S.rightUnitor₂ g)))
      (grayDeltaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
        (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))).inv)
    (hδ : s2UnmateNat
        (grayDeltaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))).toS2Equiv
        (S2AdjEquiv.ofEq (G.hom (F.mapObj b) (F.mapObj c)) (G.comp₁_id (F.F₁ g))).toS2Equiv
        ((G.hom (F.mapObj b) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₂
            ((G.hom (F.mapObj b) (F.mapObj c)).comp₁_id
              ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)))).symm)
          (F.δHom g)) =
      (G.hom (F.mapObj b) (F.mapObj c)).vcomp
        ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₂
          ((G.hom (F.mapObj b) (F.mapObj c)).id_comp₁
            (grayDeltaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
              (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))).inv).symm)
        δInv)
    (γInv : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj b)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)
        (F.F₂ (S.leftUnitor₂ f)))
      (grayGammaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
        (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)).inv)
    (hγ : s2UnmateNat
        (grayGammaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)).toS2Equiv
        (S2AdjEquiv.ofEq (G.hom (F.mapObj a) (F.mapObj b)) (G.id_comp₁ (F.F₁ f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj b)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj b)).comp₁_id
              ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)))).symm)
          (F.γHom f)) =
      (G.hom (F.mapObj a) (F.mapObj b)).vcomp
        ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₂
          ((G.hom (F.mapObj a) (F.mapObj b)).id_comp₁
            (grayGammaAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
              (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)).inv).symm)
        γInv)
    (ωInv : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj c)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f))).inv
        (F.F₂ (S.assoc₂ g (S.id₁ b) f)))
      ((G.hom (F.mapObj a) (F.mapObj c)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₁ (G.assoc₁ (F.F₁ g) (F.F₁ (S.id₁ b)) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)).inv))
    (hω : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.id₁ b) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj c)).assoc₁ _ _ _).symm)
          (F.ωHom g (S.id₁ b) f)) = ωInv)
    (hUnmated :
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp
        ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (show _ =
          (G.hom (F.mapObj a) (F.mapObj c)).comp₁
            (G.toGPSTricategory.comp₂ (G.toGPSTricategory.rightUnitor₂ (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
            (grayUnitLAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
              (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
              (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)).inv by
          rw [gray_rightUnitor₂_eq]
          dsimp only [grayUnitLAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
            S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
            GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₂,
            GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
          rw [G.interSrc_id_right, (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]))
        ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g))) (F.F₁ f)))
              (G.whiskerR₃ δInv (F.F₁ f)))
            ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f).inv))
          ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (by
              have h1 : G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).comp₁
                  ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm)
                  (F.F₂ (S.rightUnitor₂ g))) (F.F₁ f) =
                (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                  (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm) (F.F₁ f))
                  (G.whiskerR₂ (F.F₂ (S.rightUnitor₂ g)) (F.F₁ f)) := G.whiskerR₂_comp _ _ _
              rw [h1, ← (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]
              have h2 : (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                  (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g))) (F.F₁ f))
                  (G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj c)).eqToHom₁ (G.comp₁_id (F.F₁ g)).symm) (F.F₁ f)) =
                (G.hom (F.mapObj a) (F.mapObj c)).id₁ (G.comp₁ (F.F₁ g) (F.F₁ f)) := by
                rw [← G.whiskerR₂_comp]
                rw [s2_eqToHom₁_comp_symm (G.hom (F.mapObj b) (F.mapObj c)) (G.comp₁_id (F.F₁ g)), G.whiskerR₂_id]
              rw [h2, (G.hom (F.mapObj a) (F.mapObj c)).id_comp₁, ← G.interSrc_id_right]))
            ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                (G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ (F.F₂ (S.rightUnitor₂ g)))
                  ((F.mapHom (a := a) (b := b)).mapIdInv f))
                ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f).inv))
              ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                ((F.χ a b c).invFun.natHom ((S.rightUnitor₂ g, S.id₂ f) :
                  ((S.hom b c).prod (S.hom a b)).Hom (S.comp₁ g (S.id₁ b), f) (g, f)))
                ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                  ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (trihomChiAdjEquiv F.toTrihomomorphismData g f).inv)
                  (F.F₃ (S.muHom g f))))))) =
      (G.hom (F.mapObj a) (F.mapObj c)).vcomp
        ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂
          (gray_unitCohRHS_codEq G (F.F₁ g) (F.F₁ f)
            (trihomIotaAdjEquiv F.toTrihomomorphismData b)
            (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
            (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f)))
        ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).id₂
              (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)))))
            ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                (G.whiskerL₂ (F.F₁ g) (G.whiskerR₂ (trihomIotaAdjEquiv F.toTrihomomorphismData b).inv (F.F₁ f))))
              ωInv))
          ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
            ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (by
              dsimp only [grayGammaAdjEquiv, grayOmegaRAdjEquiv,
                S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
                S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
                S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
              simp only [G.whiskerL₂_comp, (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]))
            ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
              ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                  ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                    ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)))))
                    (G.whiskerL₃ (F.F₁ g) γInv))
                  ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                    (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f)).inv))
                ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (F.F₂ (S.assoc₂ g (S.id₁ b) f))))
              ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂ (by
                  have h1 : G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).comp₁
                      ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)
                      (F.F₂ (S.leftUnitor₂ f))) =
                    (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm))
                      (G.whiskerL₂ (F.F₁ g) (F.F₂ (S.leftUnitor₂ f))) := G.whiskerL₂_comp _ _ _
                  rw [h1, ← (G.hom (F.mapObj a) (F.mapObj c)).assoc₁]
                  have h2 : (G.hom (F.mapObj a) (F.mapObj c)).comp₁
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f))))
                      (G.whiskerL₂ (F.F₁ g) ((G.hom (F.mapObj a) (F.mapObj b)).eqToHom₁ (G.id_comp₁ (F.F₁ f)).symm)) =
                    (G.hom (F.mapObj a) (F.mapObj c)).id₁ (G.comp₁ (F.F₁ g) (F.F₁ f)) := by
                    rw [← G.whiskerL₂_comp]
                    rw [s2_eqToHom₁_comp_symm (G.hom (F.mapObj a) (F.mapObj b)) (G.id_comp₁ (F.F₁ f)), G.whiskerL₂_id]
                  rw [h2, (G.hom (F.mapObj a) (F.mapObj c)).id_comp₁, ← G.interSrc_id_left]))
                ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                  ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                    ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                      ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                        (G.toGPSTricategory.comp₃
                          ((F.mapHom (a := b) (b := c)).mapIdInv g)
                          (G.toGPSTricategory.id₃ (F.F₂ (S.leftUnitor₂ f))))
                        ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                          (trihomChiAdjEquiv F.toTrihomomorphismData g (S.comp₁ (S.id₁ b) f)).inv))
                      ((F.χ a b c).invFun.natHom ((S.id₂ g, S.leftUnitor₂ f) :
                        ((S.hom b c).prod (S.hom a b)).Hom (g, S.comp₁ (S.id₁ b) f) (g, f))))
                    ((G.hom (F.mapObj a) (F.mapObj c)).id₂ (F.F₂ (S.assoc₂ g (S.id₁ b) f))))
                  ((G.hom (F.mapObj a) (F.mapObj c)).vcomp
                    ((G.hom (F.mapObj a) (F.mapObj c)).eqToHom₂
                      ((G.hom (F.mapObj a) (F.mapObj c)).assoc₁
                        (trihomChiAdjEquiv F.toTrihomomorphismData g f).inv
                        (F.F₂ (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f)))
                        (F.F₂ (S.assoc₂ g (S.id₁ b) f))).symm)
                    ((G.hom (F.mapObj a) (F.mapObj c)).hcomp
                      ((G.hom (F.mapObj a) (F.mapObj c)).id₂
                        (trihomChiAdjEquiv F.toTrihomomorphismData g f).inv)
                      ((F.mapHom (a := a) (b := c)).mapCompInv
                        (S.comp₂ (S.id₂ g) (S.leftUnitor₂ f)) (S.assoc₂ g (S.id₁ b) f)))))))))) :
    F.unitCohLHS g f = F.unitCohRHS g f :=
  s2UnmateNat_inj
    (grayUnitLAdjEquiv G (trihomIotaAdjEquiv F.toTrihomomorphismData b)
      (trihomChiAdjEquiv F.toTrihomomorphismData g (S.id₁ b))
      (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ g (S.id₁ b)) f))
    (trihomChiAdjEquiv F.toTrihomomorphismData g f)
    ((gray_unitCohLHS_unmate S G F g f δInv hδ).trans
      (hUnmated.trans (gray_unitCohRHS_unmate S G F g f γInv hγ ωInv hω).symm))

end UnitCoherence

end TriDHTT
