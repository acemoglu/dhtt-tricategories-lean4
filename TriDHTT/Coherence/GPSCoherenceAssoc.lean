/-
  TriDHTT — Polymorphic Gray-Category Associativity Coherence Reduction (`gray_assoc_coh`)
  Reduces `F.assocCohLHS k h g f = F.assocCohRHS k h g f` for any pre-trihomomorphism
  `F : TrihomomorphismPre S G.toGPSTricategory` into a Gray-category `G` via `s2UnmateNat_inj`
  to a pure `GrayCategory` unmated 3-cell equality in `G.hom (F.mapObj a) (F.mapObj e)`.
  100% polymorphic over `(S : GPSTricategory) (G : GrayCategory) (F : TrihomomorphismPre S G.toGPSTricategory)`,
  100% constructive (zero `Classical.choice`, zero `sorry`, default 200k heartbeats).
-/
import TriDHTT.Coherence.GPSCoherenceCohEnd

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 1: Public Polymorphic Gray Helpers for Associativity Coherence -/

section GrayAssocHelpers

/-- `comp2R_split` in `G.toGPSTricategory` is an `eqToHom₂`. -/
theorem gray_comp2R_split_isEqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    ∃ h, G.toGPSTricategory.comp2R_split β₂ β₁ f = (G.hom a c).eqToHom₂ h := by
  dsimp only [GPSTricategoryPre.comp2R_split, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GrayCategory.compMapCompInv, Bicategory.ofStrict2Cat, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃, GPSTricategoryData.id₂,
    GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂]
  have h1' : G.inter β₁ ((G.hom a b).id₁ f) =
      (G.hom a c).eqToHom₂ ((G.interSrc_id_right β₁ f).trans (G.interTgt_id_right β₁ f).symm) := by
    have h0 := G.inter_id_right β₁ f
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_right β₁ f).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp,
        Strict2Cat.vcomp_eqToHom₂_eq] at h1
    exact h1
  have h2 : G.whiskerR₃ ((G.hom b c).id₂ ((G.hom b c).comp₁ β₂ β₁)) f =
      (G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).comp₁ β₂ β₁) f) := G.whiskerR₃_id _ f
  have h3 : G.whiskerL₃ g₁ ((G.hom a b).eqToHom₂ ((G.hom a b).id_comp₁ ((G.hom a b).id₁ f)).symm) =
      (G.hom a c).eqToHom₂ (congrArg (G.whiskerL₂ g₁) ((G.hom a b).id_comp₁ ((G.hom a b).id₁ f)).symm) :=
    G.whiskerL₃_eqToHom₂ g₁ _
  rw [h2, h3, h1']
  refine ⟨by simp only [G.interSrc_id_right, G.whiskerR₂_comp], ?_⟩
  simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, Strict2Cat.vcomp_eqToHom₂_eq]

/-- `comp2L_split` in `G.toGPSTricategory` is an `eqToHom₂`. -/
theorem gray_comp2L_split_isEqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    (h : G.Hom₁ b c) {f₁ f₂ f₃ : G.Hom₁ a b} (α₂ : G.Hom₂ f₂ f₃) (α₁ : G.Hom₂ f₁ f₂) :
    ∃ h', G.toGPSTricategory.comp2L_split h α₂ α₁ = (G.hom a c).eqToHom₂ h' := by
  dsimp only [GPSTricategoryPre.comp2L_split, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GrayCategory.compMapCompInv, Bicategory.ofStrict2Cat, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃, GPSTricategoryData.id₂,
    GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂]
  have h1' : G.inter ((G.hom b c).id₁ h) α₂ =
      (G.hom a c).eqToHom₂ ((G.interSrc_id_left h α₂).trans (G.interTgt_id_left h α₂).symm) := by
    have h0 := G.inter_id_left h α₂
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left h α₂).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp,
        Strict2Cat.vcomp_eqToHom₂_eq] at h1
    exact h1
  have h2 : G.whiskerL₃ h ((G.hom a b).id₂ ((G.hom a b).comp₁ α₂ α₁)) =
      (G.hom a c).id₂ (G.whiskerL₂ h ((G.hom a b).comp₁ α₂ α₁)) := G.whiskerL₃_id h _
  have h3 : G.whiskerR₃ ((G.hom b c).eqToHom₂ ((G.hom b c).id_comp₁ ((G.hom b c).id₁ h)).symm) f₃ =
      (G.hom a c).eqToHom₂ (congrArg (fun w => G.whiskerR₂ w f₃) ((G.hom b c).id_comp₁ ((G.hom b c).id₁ h)).symm) :=
    G.whiskerR₃_eqToHom₂ _ f₃
  rw [h2, h3, h1']
  refine ⟨by simp only [G.interSrc_id_left, G.whiskerL₂_comp], ?_⟩
  simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, Strict2Cat.vcomp_eqToHom₂_eq]

/-- `(G.toGPSTricategory.comp a b c).mapIdHom (g, f)` is an `eqToHom₂`. -/
theorem gray_compMapIdHom_eq (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.toGPSTricategory.comp a b c).mapIdHom (g, f) =
      (G.hom a c).eqToHom₂ (G.compMap_id_eq g f) := rfl

/-- `(G.toGPSTricategory.comp a b c).mapIdInv (g, f)` is an `eqToHom₂`. -/
theorem gray_compMapIdInv_eq (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    (G.toGPSTricategory.comp a b c).mapIdInv (g, f) =
      (G.hom a c).eqToHom₂ (G.compMap_id_eq g f).symm := rfl

/-- In `G.toGPSTricategory`, `comp2NatL` on `(θ, θ, β, id₂ f₁, id₂ f₂, λ⁻¹ ∘ ρ)` reduces directly
to `G.interInv β θ` conjugated by `eqToHom₂`s. -/
theorem gray_comp2NatL_interInv_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) (θ : G.Hom₂ f₁ f₂) :
    G.toGPSTricategory.comp2NatL θ θ β
        (G.toGPSTricategory.id₂ f₁) (G.toGPSTricategory.id₂ f₂)
        (G.toGPSTricategory.vcomp₃ ((G.toGPSTricategory.hom a b).leftUnitorInv θ)
          ((G.toGPSTricategory.hom a b).rightUnitorHom θ)) =
      (G.hom a c).vcomp
        ((G.hom a c).eqToHom₂ (by
          change G.interSrc β θ =
            (G.hom a c).comp₁ (G.interSrc β ((G.hom a b).id₁ f₂))
              (G.interSrc ((G.hom b c).id₁ g₁) θ)
          rw [G.interSrc_id_right, G.interSrc_id_left]))
        ((G.hom a c).vcomp (G.interInv β θ)
          ((G.hom a c).eqToHom₂ (by
            change (G.hom a c).comp₁ (G.interSrc ((G.hom b c).id₁ g₂) θ)
                (G.interSrc β ((G.hom a b).id₁ f₁)) = G.interTgt β θ
            rw [G.interSrc_id_left, G.interSrc_id_right]))) := by
  dsimp only [GPSTricategoryData.comp2NatL, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GrayCategory.compMapCompHom, GrayCategory.compMapCompInv,
    Bicategory.ofStrict2Cat, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃,
    GPSTricategoryData.id₃, GPSTricategoryData.id₂, GPSTricategoryData.vcomp₂,
    GPSTricategoryData.comp₂]
  have hInt1 : G.inter ((G.hom b c).id₁ g₁) ((G.hom a b).id₁ f₂) =
      (G.hom a c).eqToHom₂ ((G.interSrc_id_left g₁ _).trans (G.interTgt_id_left g₁ _).symm) := by
    have h0 := G.inter_id_left g₁ ((G.hom a b).id₁ f₂)
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_left g₁ _).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp,
        Strict2Cat.vcomp_eqToHom₂_eq] at h1
    exact h1
  rw [hInt1, Strict2Cat.vcomp_eqToHom₂_eq, Strict2Cat.vcomp_eqToHom₂_eq,
      G.whiskerR₃_eqToHom₂, G.whiskerL₃_eqToHom₂]
  have hWRid : G.whiskerR₂ ((G.hom b c).id₁ g₂) f₂ = (G.hom a c).id₁ (G.comp₁ g₂ f₂) :=
    G.whiskerR₂_id g₂ f₂
  have hWLid : G.whiskerL₂ g₁ ((G.hom a b).id₁ f₁) = (G.hom a c).id₁ (G.comp₁ g₁ f₁) :=
    G.whiskerL₂_id g₁ f₁
  have hStripL : ∀ {u v : G.Hom₂ (G.comp₁ g₁ f₁) (G.comp₁ g₂ f₂)} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₂) f₂)) Ψ =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by rw [hWRid, (G.hom a c).id_comp₁]))
          ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ (by rw [hWRid, (G.hom a c).id_comp₁]))) := by
    intro u v Ψ
    have hA := (G.hom a c).hcomp_eqToHom₂_left_comm hWRid Ψ
    have hA' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun w => (G.hom a c).comp₁ w v) hWRid.symm))) hA
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hA'
    rw [hA', s2_hcomp_id_left_eq]
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hStripR : ∀ {u v : G.Hom₂ (G.comp₁ g₁ f₁) (G.comp₁ g₂ f₂)} (Ψ : G.Hom₃ u v),
      (G.hom a c).hcomp Ψ ((G.hom a c).id₂ (G.whiskerL₂ g₁ ((G.hom a b).id₁ f₁))) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by rw [hWLid, (G.hom a c).comp₁_id]))
          ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ (by rw [hWLid, (G.hom a c).comp₁_id]))) := by
    intro u v Ψ
    have hA := (G.hom a c).hcomp_eqToHom₂_right_comm Ψ hWLid
    have hA' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ v) hWLid.symm))) hA
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hA'
    rw [hA', s2_hcomp_id_right_eq]
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [hStripL, hStripR]
  simp only [(G.hom a c).hcomp_eqToHom₂, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Unmating the Gray right-right whiskering coherence `eqToHom₂ (G.whiskerR_comp₂ e.to g f)`
between `(e.whiskerR_gray g).whiskerR_gray f` and `e.whiskerR_gray (G.comp₁ g f)`
yields `eqToHom₂ (G.whiskerR_comp₂ e.inv g f).symm`. -/
theorem s2UnmateNat_eqToHom₂_whiskerRR_gray (G : GrayCategory) {a b c d : G.Obj}
    {h h' : G.Hom₁ c d} (e : S2AdjEquiv (G.hom c d) h h')
    (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    s2UnmateNat ((e.whiskerR_gray g).whiskerR_gray f).toS2Equiv
        (e.whiskerR_gray (G.comp₁ g f)).toS2Equiv
        ((G.hom a d).eqToHom₂ (G.whiskerR_comp₂ e.to g f)) =
      (G.hom a d).eqToHom₂ (G.whiskerR_comp₂ e.inv g f).symm := by
  unfold s2UnmateNat
  dsimp only [S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hPullEps :
      (G.hom a d).hcomp ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f)))
        (G.whiskerR₃ (G.whiskerR₃ e.εInv g) f) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.whiskerR_comp₂ ((G.hom c d).comp₁ e.to e.inv) g f).symm)
        ((G.hom a d).vcomp ((G.hom a d).hcomp (G.whiskerR₃ e.εInv (G.comp₁ g f))
            ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))))
          ((G.hom a d).eqToHom₂ (G.whiskerR_comp₂ ((G.hom c d).id₁ h') g f))) := by
    have h0 := congrArg ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.whiskerR_comp₂ ((G.hom c d).comp₁ e.to e.inv) g f).symm))
      (G.whiskerR_comp₃ e.εInv g f)
    rw [← (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_cancel_left, (G.hom a d).id_vcomp] at h0
    exact h0
  have hReassocEps :
      (G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerR₂ e.inv (G.comp₁ g f)))
        ((G.hom a d).hcomp (G.whiskerR₃ e.εInv (G.comp₁ g f)) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f)))) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerR₂ e.inv (G.comp₁ g f))
            (G.whiskerR₂ ((G.hom c d).comp₁ e.to e.inv) (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))))
        ((G.hom a d).vcomp ((G.hom a d).hcomp ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerR₂ e.inv (G.comp₁ g f)))
              (G.whiskerR₃ e.εInv (G.comp₁ g f))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))))
          ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerR₂ e.inv (G.comp₁ g f))
            (G.whiskerR₂ ((G.hom c d).id₁ h') (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))).symm)) := by
    have h0 := s2_assoc_nat (G.hom a d) ((G.hom a d).id₂ (G.whiskerR₂ e.inv (G.comp₁ g f)))
      (G.whiskerR₃ e.εInv (G.comp₁ g f)) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f)))
    have h1 := congrArg (fun w => (G.hom a d).vcomp w ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerR₂ e.inv (G.comp₁ g f))
      (G.whiskerR₂ ((G.hom c d).id₁ h') (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))).symm)) h0
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a d).vcomp_id] at h1
    exact h1.symm
  rw [hPullEps]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, (G.hom a d).vcomp_assoc]
  rw [hReassocEps]
  have hReassocEta :
      (G.hom a d).hcomp (G.whiskerR₃ e.ηInv (G.comp₁ g f))
        ((G.hom a d).id₂ ((G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) (G.whiskerR₂ (G.whiskerR₂ e.inv g) f))) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ (G.whiskerR₂ ((G.hom c d).id₁ h) (G.comp₁ g f))) (G.whiskerR_comp₂ e.inv g f).symm))
        ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerR₂ ((G.hom c d).id₁ h) (G.comp₁ g f)) (G.whiskerR₂ e.inv (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))))
          ((G.hom a d).vcomp ((G.hom a d).hcomp ((G.hom a d).hcomp (G.whiskerR₃ e.ηInv (G.comp₁ g f))
                ((G.hom a d).id₂ (G.whiskerR₂ e.inv (G.comp₁ g f)))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))))
            ((G.hom a d).eqToHom₂ ((congrArg ((G.hom a d).comp₁ (G.whiskerR₂ ((G.hom c d).comp₁ e.inv e.to) (G.comp₁ g f))) (G.whiskerR_comp₂ e.inv g f)).trans
              ((G.hom a d).assoc₁ (G.whiskerR₂ ((G.hom c d).comp₁ e.inv e.to) (G.comp₁ g f)) (G.whiskerR₂ e.inv (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))).symm)))) := by
    have h0 := (G.hom a d).hcomp_eqToHom₂_right_comm (G.whiskerR₃ e.ηInv (G.comp₁ g f)) (G.whiskerR_comp₂ e.inv g f)
    have h0' := congrArg ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ (G.whiskerR₂ ((G.hom c d).id₁ h) (G.comp₁ g f))) (G.whiskerR_comp₂ e.inv g f).symm))) h0
    rw [← (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_cancel_left, (G.hom a d).id_vcomp] at h0'
    rw [h0', ← (G.hom a d).hcomp_id (G.whiskerR₂ e.inv (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))]
    have hA := s2_assoc_nat (G.hom a d) (G.whiskerR₃ e.ηInv (G.comp₁ g f))
      ((G.hom a d).id₂ (G.whiskerR₂ e.inv (G.comp₁ g f))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f)))
    have hA1 := congrArg (fun w => (G.hom a d).vcomp w ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerR₂ ((G.hom c d).comp₁ e.inv e.to) (G.comp₁ g f)) (G.whiskerR₂ e.inv (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))).symm)) hA
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a d).vcomp_id] at hA1
    rw [← hA1]
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [hReassocEta]
  simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hTri := congrArg (fun w => (G.hom a d).hcomp w ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))))
    (e.whiskerR_gray (G.comp₁ g f)).triangle_right_inv
  dsimp only [S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃] at hTri
  rw [(G.hom a d).hcomp_id (G.whiskerR₂ e.inv (G.comp₁ g f)) ((G.hom a d).eqToHom₁ (G.assoc₁ h' g f))] at hTri
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a d).vcomp_assoc] at hTri
  have hTri' := congrArg (fun w => (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.whiskerR_comp₂ e.inv g f).symm) w) hTri
  rw [(G.hom a d).vcomp_id] at hTri'
  repeat erw [s2_eqToHom₂_hcomp_id_right] at hTri'
  repeat erw [(G.hom a d).vcomp_assoc] at hTri'
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc] at hTri'
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq] at hTri'
  repeat erw [s2_eqToHom₂_hcomp_id_left]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
  exact hTri'

/-- Unmating the Gray left-left whiskering coherence `eqToHom₂ (G.comp_whiskerL₂ h g e.to)`
between `e.whiskerL_gray (G.comp₁ h g)` and `(e.whiskerL_gray g).whiskerL_gray h`
yields `eqToHom₂ (G.comp_whiskerL₂ h g e.inv).symm`. -/
theorem s2UnmateNat_eqToHom₂_whiskerLL_gray (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) {f f' : G.Hom₁ a b}
    (e : S2AdjEquiv (G.hom a b) f f') :
    s2UnmateNat (e.whiskerL_gray (G.comp₁ h g)).toS2Equiv
        ((e.whiskerL_gray g).whiskerL_gray h).toS2Equiv
        ((G.hom a d).eqToHom₂ (G.comp_whiskerL₂ h g e.to)) =
      (G.hom a d).eqToHom₂ (G.comp_whiskerL₂ h g e.inv).symm := by
  unfold s2UnmateNat
  dsimp only [S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hPullEps :
      (G.hom a d).hcomp ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f')))
        (G.whiskerL₃ (G.comp₁ h g) e.εInv) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.comp_whiskerL₂ h g ((G.hom a b).comp₁ e.to e.inv)).symm)
        ((G.hom a d).vcomp ((G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerL₃ g e.εInv))
            ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))))
          ((G.hom a d).eqToHom₂ (G.comp_whiskerL₂ h g ((G.hom a b).id₁ f')))) := by
    have h0 := congrArg ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.comp_whiskerL₂ h g ((G.hom a b).comp₁ e.to e.inv)).symm))
      (G.comp_whiskerL₃ h g e.εInv)
    rw [← (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_cancel_left, (G.hom a d).id_vcomp] at h0
    exact h0
  have hReassocEps :
      (G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerL₂ g e.inv)))
        ((G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerL₃ g e.εInv)) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f')))) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerL₂ g e.inv))
            (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).comp₁ e.to e.inv))) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))))
        ((G.hom a d).vcomp ((G.hom a d).hcomp ((G.hom a d).hcomp ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerL₂ g e.inv)))
              (G.whiskerL₃ h (G.whiskerL₃ g e.εInv))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))))
          ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerL₂ g e.inv))
            (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).id₁ f'))) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))).symm)) := by
    have h0 := s2_assoc_nat (G.hom a d) ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerL₂ g e.inv)))
      (G.whiskerL₃ h (G.whiskerL₃ g e.εInv)) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f')))
    have h1 := congrArg (fun w => (G.hom a d).vcomp w ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerL₂ g e.inv))
      (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).id₁ f'))) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))).symm)) h0
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a d).vcomp_id] at h1
    exact h1.symm
  rw [hPullEps]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, (G.hom a d).vcomp_assoc]
  rw [hReassocEps]
  have hReassocEta :
      (G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerL₃ g e.ηInv))
        ((G.hom a d).id₂ ((G.hom a d).comp₁ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f)) (G.whiskerL₂ (G.comp₁ h g) e.inv))) =
      (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).id₁ f)))) (G.comp_whiskerL₂ h g e.inv).symm))
        ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).id₁ f))) (G.whiskerL₂ h (G.whiskerL₂ g e.inv)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))))
          ((G.hom a d).vcomp ((G.hom a d).hcomp ((G.hom a d).hcomp (G.whiskerL₃ h (G.whiskerL₃ g e.ηInv))
                ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerL₂ g e.inv)))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))))
            ((G.hom a d).eqToHom₂ ((congrArg ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).comp₁ e.inv e.to)))) (G.comp_whiskerL₂ h g e.inv)).trans
              ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).comp₁ e.inv e.to))) (G.whiskerL₂ h (G.whiskerL₂ g e.inv)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))).symm)))) := by
    have h0 := (G.hom a d).hcomp_eqToHom₂_right_comm (G.whiskerL₃ h (G.whiskerL₃ g e.ηInv)) (G.comp_whiskerL₂ h g e.inv)
    have h0' := congrArg ((G.hom a d).vcomp ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).id₁ f)))) (G.comp_whiskerL₂ h g e.inv).symm))) h0
    rw [← (G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_cancel_left, (G.hom a d).id_vcomp] at h0'
    rw [h0', ← (G.hom a d).hcomp_id (G.whiskerL₂ h (G.whiskerL₂ g e.inv)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))]
    have hA := s2_assoc_nat (G.hom a d) (G.whiskerL₃ h (G.whiskerL₃ g e.ηInv))
      ((G.hom a d).id₂ (G.whiskerL₂ h (G.whiskerL₂ g e.inv))) ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f')))
    have hA1 := congrArg (fun w => (G.hom a d).vcomp w ((G.hom a d).eqToHom₂ ((G.hom a d).assoc₁ (G.whiskerL₂ h (G.whiskerL₂ g ((G.hom a b).comp₁ e.inv e.to))) (G.whiskerL₂ h (G.whiskerL₂ g e.inv)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))).symm)) hA
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a d).vcomp_id] at hA1
    rw [← hA1]
    simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [hReassocEta]
  simp only [(G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hTri := congrArg (fun w => (G.hom a d).hcomp w ((G.hom a d).id₂ ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))))
    ((e.whiskerL_gray g).whiskerL_gray h).triangle_right_inv
  dsimp only [S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, GrayCore.eqToHom₃] at hTri
  rw [(G.hom a d).hcomp_id (G.whiskerL₂ h (G.whiskerL₂ g e.inv)) ((G.hom a d).eqToHom₁ (G.assoc₁ h g f'))] at hTri
  simp only [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq] at hTri
  have hTri' := congrArg (fun w => (G.hom a d).vcomp ((G.hom a d).eqToHom₂ (G.comp_whiskerL₂ h g e.inv).symm) w) hTri
  rw [(G.hom a d).vcomp_id] at hTri'
  repeat erw [s2_eqToHom₂_hcomp_id_right] at hTri'
  repeat erw [(G.hom a d).vcomp_assoc] at hTri'
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc] at hTri'
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq] at hTri'
  repeat erw [s2_eqToHom₂_hcomp_id_left]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
  exact hTri'

/-- Inverse of `G.inter_comp_left`: expresses `interInv (β₂ • β₁) α` via `interInv β₁ α` and `interInv β₂ α`. -/
theorem gray_interInv_comp_left (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₃ : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (β₂ : G.Hom₂ g₂ g₃) (β₁ : G.Hom₂ g₁ g₂) (α : G.Hom₂ f f') :
    G.interInv ((G.hom b c).comp₁ β₂ β₁) α =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_left β₂ β₁ α).symm)
        ((G.hom a c).vcomp ((G.hom a c).whiskerL (G.whiskerR₂ β₂ f') (G.interInv β₁ α))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interMid_comp_left β₂ β₁ α).symm)
            ((G.hom a c).vcomp ((G.hom a c).whiskerR (G.interInv β₂ α) (G.whiskerR₂ β₁ f))
              ((G.hom a c).eqToHom₂ (G.interTgt_comp_left β₂ β₁ α).symm)))) := by
  have h := congrArg (fun w => (G.hom a c).vcomp (G.interInv ((G.hom b c).comp₁ β₂ β₁) α) w)
    (G.inter_comp_left β₂ β₁ α)
  rw [G.inter_inv_comp] at h
  have hR := congrArg (fun w => (G.hom a c).vcomp w
    ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_left β₂ β₁ α).symm)
      ((G.hom a c).vcomp ((G.hom a c).whiskerL (G.whiskerR₂ β₂ f') (G.interInv β₁ α))
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interMid_comp_left β₂ β₁ α).symm)
          ((G.hom a c).vcomp ((G.hom a c).whiskerR (G.interInv β₂ α) (G.whiskerR₂ β₁ f))
            ((G.hom a c).eqToHom₂ (G.interTgt_comp_left β₂ β₁ α).symm)))))) h
  rw [(G.hom a c).id_vcomp] at hR
  simp only [Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, (G.hom a c).vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc, s2_eqToHom₂_self, (G.hom a c).id_vcomp] at hR
  rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β₂ f')) (G.inter β₁ α)),
      (G.hom a c).interchange, (G.hom a c).id_vcomp, G.inter_comp_inv, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp,
      Strict2Cat.vcomp_eqToHom₂_assoc, s2_eqToHom₂_self, (G.hom a c).id_vcomp,
      ← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp (G.inter β₂ α) ((G.hom a c).id₂ (G.whiskerR₂ β₁ f))),
      (G.hom a c).interchange, (G.hom a c).id_vcomp, G.inter_comp_inv, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp,
      Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at hR
  exact hR.symm

/-- Cancel outer `eqToHom₂`s from an identity `eqToHom₂ h₁ ∘ α ∘ eqToHom₂ h₂ = id₂`. -/
private theorem s2_cancel_outer_eqToHom₂ {C : Strict2Cat} {x y : C.Obj}
    {f g f' : C.Hom x y} {h₁ : g = f'} {h₂ : f' = f} {α : C.Hom2 f g}
    (H : C.vcomp (C.eqToHom₂ h₁) (C.vcomp α (C.eqToHom₂ h₂)) = C.id₂ f') :
    α = C.eqToHom₂ (h₂.symm.trans h₁.symm) := by
  cases h₁; cases h₂
  simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at H
  exact H

/-- Cancel outer `eqToHom₂`s from a 3-factor chain `eq₁ ∘ (α ∘ (β ∘ (γ ∘ eq₂))) = eq₃`. -/
private theorem s2_cancel_outer_eqToHom₂_3 {C : Strict2Cat} {x y : C.Obj}
    {f₁ f₂ f₃ f₄ u v : C.Hom x y} {h₁ : f₄ = v} {h₂ : u = f₁} {h₃ : u = v}
    {α : C.Hom2 f₃ f₄} {β : C.Hom2 f₂ f₃} {γ : C.Hom2 f₁ f₂}
    (H : C.vcomp (C.eqToHom₂ h₁) (C.vcomp α (C.vcomp β (C.vcomp γ (C.eqToHom₂ h₂)))) = C.eqToHom₂ h₃) :
    C.vcomp α (C.vcomp β γ) = C.eqToHom₂ (h₂.symm.trans (h₃.trans h₁.symm)) := by
  cases h₁; cases h₂; cases h₃
  simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id] at H
  exact H

/-- Outer-`eqToHom₂`-free form of `S2AdjEquiv.triangle_right_inv`. -/
private theorem s2_triangle_right_inv_core {C : Strict2Cat} {x y : C.Obj}
    (e : S2AdjEquiv C x y) :
    C.vcomp (C.hcomp e.ηInv (C.id₂ e.inv))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ e.inv e.to e.inv).symm)
        (C.hcomp (C.id₂ e.inv) e.εInv)) =
    C.eqToHom₂ ((C.comp₁_id e.inv).trans (C.id_comp₁ e.inv).symm) := by
  have h := e.triangle_right_inv
  rw [← s2_eqToHom₂_self (C := C) (rfl : e.inv = e.inv)] at h
  exact s2_cancel_outer_eqToHom₂_3 h

/-- First step of unmating `G.interInv e₁.to e₂.to`: eliminates `e₁` via `G.inter_comp_left`,
`G.interInv_natural`, and `e₁.triangle_right_inv`, leaving `G.inter e₁.inv e₂.to`. -/
private theorem gray_interInv_unmate_step1 (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (e₁ : S2AdjEquiv (G.hom b c) g g') (e₂ : S2AdjEquiv (G.hom a b) f f') :
    (G.hom a c).vcomp
      ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f')
        ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerL₂ g e₂.to) ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))))
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc]; simp only [G.whiskerR₂_comp, (G.hom a c).assoc₁]))
        ((G.hom a c).vcomp
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f'))
            ((G.hom a c).vcomp
              ((G.hom a c).hcomp (G.interInv e₁.to e₂.to) ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))))
              ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interTgt]; simp only [G.whiskerR₂_comp, (G.hom a c).assoc₁]))
                ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to))
                  ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))))))
          ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc]; simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).assoc₁])))) =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interTgt]; simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).assoc₁]))
      ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))) := by
  -- Rewrite `e₁.inv ▷ f' • interInv e₁.to e₂.to` via `gray_interInv_comp_left e₁.inv e₁.to e₂.to`
  have hCompL :
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f')) (G.interInv e₁.to e₂.to) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_left e₁.inv e₁.to e₂.to))
        ((G.hom a c).vcomp (G.interInv ((G.hom b c).comp₁ e₁.inv e₁.to) e₂.to)
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_comp_left e₁.inv e₁.to e₂.to))
            ((G.hom a c).vcomp ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerR₂ e₁.to f)))
              ((G.hom a c).eqToHom₂ (G.interMid_comp_left e₁.inv e₁.to e₂.to))))) := by
    have h0 := gray_interInv_comp_left G e₁.inv e₁.to e₂.to
    have h1 := congrArg (fun w => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_left e₁.inv e₁.to e₂.to))
      ((G.hom a c).vcomp w ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_comp_left e₁.inv e₁.to e₂.to))
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerR₂ e₁.to f)))
          ((G.hom a c).eqToHom₂ (G.interMid_comp_left e₁.inv e₁.to e₂.to)))))) h0
    simp only [Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, (G.hom a c).vcomp_assoc] at h1
    rw [Strict2Cat.vcomp_eqToHom₂_assoc, s2_eqToHom₂_self, (G.hom a c).id_vcomp] at h1
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interTgt_comp_left e₁.inv e₁.to e₂.to).symm),
        Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).id_vcomp,
        ← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp (G.interInv e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerR₂ e₁.to f))),
        (G.hom a c).interchange, (G.hom a c).id_vcomp, G.inter_inv_comp, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp,
        Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at h1
    exact h1.symm
  -- Naturality of `interInv` with `e₁.ηInv`
  have hNatEta :
      (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to)))
        (G.interInv ((G.hom b c).comp₁ e₁.inv e₁.to) e₂.to) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id]))
        ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to)) (G.whiskerR₃ e₁.ηInv f)) := by
    have h0 := G.interInv_natural e₁.ηInv ((G.hom a b).id₂ e₂.to)
    rw [G.whiskerL₃_id] at h0
    rw [h0, G.interInv_id_left]
  -- Pull `(e₁.inv ▷ f' • interInv e₁.to e₂.to)` together on LHS, apply `hCompL`, then `hNatEta`
  have hLhs1 :
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f'))
        ((G.hom a c).hcomp (G.interInv e₁.to e₂.to) ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f')) (G.interInv e₁.to e₂.to))
            ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) := by
    have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f')) (G.interInv e₁.to e₂.to)
      ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))
    have h1 := congrArg (fun w => (G.hom a c).vcomp w ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at h1
    exact h1.symm
  have hLhs2 :
      (G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f')
        ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerL₂ g e₂.to) ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to)))
            ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) := by
    rw [← (G.hom a c).hcomp_id (G.whiskerL₂ g e₂.to) ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))]
    have h0 := s2_assoc_nat (G.hom a c) (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))
      ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))
    have h1 := congrArg (fun w => (G.hom a c).vcomp w ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at h1
    exact h1.symm
  rw [s2_hcomp_vcomp_right, s2_hcomp_vcomp_right, hLhs1, hCompL, hLhs2]
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a c).id_vcomp]
  rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))) _),
      (G.hom a c).interchange, (G.hom a c).id_vcomp, hNatEta]
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
  -- Now reassociate so `e₁.triangle_right_inv` cancels `e₁.ηInv` and `e₁.εInv`!
  -- Move `G.inter e₁.inv e₂.to` to the bottom via interchange with `e₁.εInv ▷ f`
  have hSwap :
      (G.hom a c).vcomp
        ((G.hom a c).hcomp ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerR₂ e₁.to f)))
          ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))))
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc]; simp only [G.whiskerR₂_comp, (G.hom a c).assoc₁]))
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f'))
            ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to))
              ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interTgt]; simp only [G.whiskerR₂_comp, (G.hom a c).assoc₁]))
        ((G.hom a c).vcomp
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))
            ((G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) (G.whiskerR₃ e₁.εInv f))
              ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interTgt]; simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).assoc₁]))
            ((G.hom a c).vcomp ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
              ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc]; simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).assoc₁]))))) := by
    have hA :
        (G.hom a c).hcomp ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerR₂ e₁.to f)))
          ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.inter e₁.inv e₂.to)
              ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.to f) ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))))
            ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))) := by
      rw [← (G.hom a c).hcomp_id (G.whiskerR₂ e₁.to f) ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))]
      have h0 := s2_assoc_nat (G.hom a c) (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerR₂ e₁.to f))
        ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      exact h1
    have hB :
        (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f'))
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to))
            ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))
          ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.to))
              ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))
            ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))) := by
      rw [← (G.hom a c).hcomp_id (G.whiskerR₂ e₁.inv f') (G.whiskerL₂ g' e₂.to)]
      have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f')) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to))
        ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
      have h1 := congrArg (fun w => (G.hom a c).vcomp w ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at h1
      exact h1.symm
    have hC :
        (G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.to))
          ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))
          ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))
              ((G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) (G.whiskerR₃ e₁.εInv f))
                ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))
            ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))) := by
      rw [← (G.hom a c).hcomp_id (G.whiskerL₂ g e₂.to) (G.whiskerR₂ e₁.inv f)]
      have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to)) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))
        ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      rw [h1]
      have h2 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) (G.whiskerR₃ e₁.εInv f)
        ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))
      have h2' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h2
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h2'
      rw [h2']
      simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
        (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    rw [hA, hB]
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
    have hEqB : (G.hom a c).comp₁ (G.whiskerR₂ e₁.to f) ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)) =
          (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ e₁.to e₁.inv) f) (G.whiskerL₂ g' e₂.inv) := by
      rw [G.whiskerR₂_comp, (G.hom a c).assoc₁]
    have hBridge := (G.hom a c).hcomp_eqToHom₂_right_comm (G.inter e₁.inv e₂.to) hEqB
    have hBridge' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ (G.interTgt e₁.inv e₂.to)) hEqB).symm)) hBridge
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hBridge'
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) _), hBridge']
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self, (G.hom a c).id_vcomp]
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) _), (G.hom a c).interchange, (G.hom a c).vcomp_id, (G.hom a c).id_vcomp]
    have hComm : (G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))) =
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.to)) ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))
          ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g') f) (G.whiskerL₂ g' e₂.inv)))) := by
      rw [(G.hom a c).interchange, (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]
    rw [hComm, hC]
    have hEqS : (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g') f) (G.whiskerL₂ g' e₂.inv) = G.whiskerL₂ g' e₂.inv := by
      rw [G.whiskerR₂_id, (G.hom a c).id_comp₁]
    have hStripId := (G.hom a c).hcomp_eqToHom₂_right_comm (G.inter e₁.inv e₂.to) hEqS
    have hStripId' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ (G.interTgt e₁.inv e₂.to)) hEqS).symm)) hStripId
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hStripId'
    rw [hStripId']
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hSwapW := congrArg (fun w => (G.hom a c).vcomp w ((G.hom a c).eqToHom₂ (show (G.hom a c).comp₁ (G.interSrc e₁.inv e₂.to) (G.whiskerL₂ g' e₂.inv) = (G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f') ((G.hom a c).comp₁ (G.whiskerL₂ g' e₂.to) ((G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ g') f) (G.whiskerL₂ g' e₂.inv))) by dsimp only [GrayCore.interSrc]; simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).assoc₁]))) hSwap
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at hSwapW
  rw [hSwapW]
  simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
  have hEtaReassoc :
      (G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to)) (G.whiskerR₃ e₁.ηInv f))
        ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))
            ((G.hom a c).hcomp ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)))
              ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))
          ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).assoc₁]))) := by
    have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to)) (G.whiskerR₃ e₁.ηInv f)
      ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)))
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    rw [h1]
    rw [← (G.hom a c).hcomp_id (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)]
    have h2 := s2_assoc_nat (G.hom a c) (G.whiskerR₃ e₁.ηInv f) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))
      ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))
    have h2' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h2
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h2'
    rw [h2']
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
      (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [hEtaReassoc]
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
  -- Cancel `e₁.ηInv` with `e₁.εInv` via `(e₁.whiskerR_gray f).triangle_right_inv`
  have hTri0 : (G.hom a c).vcomp
      ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)))
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerR₂_comp, (G.hom a c).assoc₁]))
        ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) (G.whiskerR₃ e₁.εInv f))) =
      (G.hom a c).eqToHom₂ (by simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id]) := by
    have h0 :
        (G.hom a c).vcomp
          ((G.hom a c).hcomp
            ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_id g f))
              ((G.hom a c).vcomp (G.whiskerR₃ e₁.ηInv f)
                ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp e₁.inv e₁.to f).symm)))
            ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerR₂ e₁.inv f) (G.whiskerR₂ e₁.to f) (G.whiskerR₂ e₁.inv f)).symm)
            ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))
              ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerR₂_comp e₁.to e₁.inv f))
                ((G.hom a c).vcomp (G.whiskerR₃ e₁.εInv f)
                  ((G.hom a c).eqToHom₂ (G.whiskerR₂_id g' f).symm))))) =
        (G.hom a c).eqToHom₂ (((G.hom a c).comp₁_id (G.whiskerR₂ e₁.inv f)).trans ((G.hom a c).id_comp₁ (G.whiskerR₂ e₁.inv f)).symm) :=
      s2_triangle_right_inv_core (e₁.whiskerR_gray f)
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc] at h0
    exact s2_cancel_outer_eqToHom₂_3 h0
  have hTri' := congrArg (fun w => (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))
      ((G.hom a c).hcomp w ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))) hTri0
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right] at hTri'
  have hTriW := congrArg (fun w => (G.hom a c).vcomp w
    ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interTgt]; simp only [G.whiskerR₂_id, (G.hom a c).id_comp₁, (G.hom a c).assoc₁]))
      ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))) hTri'
  simp only [(G.hom a c).vcomp_assoc] at hTriW
  rw [hTriW, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Second step of unmating `G.interInv e₁.to e₂.to`: eliminates `e₂` from `G.inter e₁.inv e₂.to`
via `G.inter_comp_right`, `G.inter_natural`, and `e₂.triangle_right_inv`, yielding `G.interInv e₁.inv e₂.inv`. -/
private theorem gray_interInv_unmate_step2 (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (e₁ : S2AdjEquiv (G.hom b c) g g') (e₂ : S2AdjEquiv (G.hom a b) f f') :
    (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv)))
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc, GrayCore.interTgt]; simp only [G.whiskerL₂_comp, (G.hom a c).assoc₁]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv))
            ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc, GrayCore.interTgt]; simp only [G.whiskerL₂_comp, (G.hom a c).assoc₁]))
            ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv)) (G.whiskerL₃ g' e₂.εInv))
              ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interTgt]; simp only [G.whiskerL₂_id, (G.hom a c).comp₁_id])))))) =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerL₂_id, (G.hom a c).id_comp₁]))
      (G.interInv e₁.inv e₂.inv) := by
  -- Express `g ◁ e₂.inv • inter e₁.inv e₂.to` via `G.inter_comp_right e₁.inv e₂.inv e₂.to`
  have hCompR :
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv)) (G.inter e₁.inv e₂.to) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_comp_right e₁.inv e₂.inv e₂.to).symm)
        ((G.hom a c).vcomp (G.inter e₁.inv ((G.hom a b).comp₁ e₂.inv e₂.to))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_right e₁.inv e₂.inv e₂.to).symm)
            ((G.hom a c).vcomp ((G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to)))
              ((G.hom a c).eqToHom₂ (G.interMid_comp_right e₁.inv e₂.inv e₂.to).symm)))) := by
    have h0 := G.inter_comp_right e₁.inv e₂.inv e₂.to
    have h1 := congrArg (fun w => (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_comp_right e₁.inv e₂.inv e₂.to).symm)
      ((G.hom a c).vcomp w ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interSrc_comp_right e₁.inv e₂.inv e₂.to).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to)))
          ((G.hom a c).eqToHom₂ (G.interMid_comp_right e₁.inv e₂.inv e₂.to).symm))))) h0
    simp only [Strict2CatCore.whiskerL, Strict2CatCore.whiskerR, (G.hom a c).vcomp_assoc] at h1
    rw [Strict2Cat.vcomp_eqToHom₂_assoc, s2_eqToHom₂_self, (G.hom a c).id_vcomp] at h1
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).eqToHom₂ (G.interSrc_comp_right e₁.inv e₂.inv e₂.to)),
        Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).id_vcomp,
        ← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp (G.inter e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to))),
        (G.hom a c).interchange, (G.hom a c).id_vcomp, G.inter_comp_inv, (G.hom a c).hcomp_id, (G.hom a c).id_vcomp,
        Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at h1
    exact h1.symm
  -- Naturality of `inter` with `e₂.ηInv`
  have hNatEta :
      (G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)))
        (G.inter e₁.inv ((G.hom a b).comp₁ e₂.inv e₂.to)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerL₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id]))
        ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) (G.whiskerL₃ g' e₂.ηInv)) := by
    have h0 := G.inter_natural ((G.hom b c).id₂ e₁.inv) e₂.ηInv
    rw [G.whiskerR₃_id] at h0
    rw [h0]
    have hIdR : G.inter e₁.inv ((G.hom a b).id₁ f) =
        (G.hom a c).eqToHom₂ ((G.interSrc_id_right e₁.inv f).trans (G.interTgt_id_right e₁.inv f).symm) := by
      have hi := G.inter_id_right e₁.inv f
      have hi' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.interTgt_id_right e₁.inv f).symm)) hi
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp, Strict2Cat.vcomp_eqToHom₂_eq] at hi'
      exact hi'
    rw [hIdR]
  have hLhs1 :
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv))
        ((G.hom a c).hcomp (G.inter e₁.inv e₂.to) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv)) (G.inter e₁.inv e₂.to))
            ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) := by
    have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv)) (G.inter e₁.inv e₂.to)
      ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))
    have h1 := congrArg (fun w => (G.hom a c).vcomp w ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at h1
    exact h1.symm
  have hLhs2 :
      (G.hom a c).hcomp (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).hcomp (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)))
            ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) := by
    dsimp only [GrayCore.interSrc]
    rw [← (G.hom a c).hcomp_id (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)]
    have h0 := s2_assoc_nat (G.hom a c) (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))
      ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))
    have h1 := congrArg (fun w => (G.hom a c).vcomp w ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at h1
    exact h1.symm
  rw [hLhs1, hCompR, hLhs2]
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, (G.hom a c).id_vcomp]
  rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp ((G.hom a c).hcomp (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))) _),
      (G.hom a c).interchange, (G.hom a c).id_vcomp, hNatEta]
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
  -- Reassociate and slide `G.interInv e₁.inv e₂.inv` past `g' ◁ e₂.εInv`, then cancel via `e₂.triangle_right_inv`
  have hSwap :
      (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to))) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerL₂_comp, (G.hom a c).assoc₁]))
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv)) (G.whiskerL₃ g' e₂.εInv))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc]; simp only [G.whiskerL₂_comp, (G.hom a c).assoc₁]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))
            ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)) (G.whiskerL₃ g' e₂.εInv)))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc]; simp only [G.whiskerL₂_id, (G.hom a c).comp₁_id]))
            ((G.hom a c).vcomp (G.interInv e₁.inv e₂.inv)
              ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interTgt]; simp only [G.whiskerL₂_id, (G.hom a c).comp₁_id]))))) := by
    have hA :
        (G.hom a c).hcomp ((G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to))) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerL₂ g' e₂.to) (G.whiskerL₂ g' e₂.inv))))
            ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))) := by
      rw [← (G.hom a c).hcomp_id (G.whiskerL₂ g' e₂.to) (G.whiskerL₂ g' e₂.inv)]
      have h0 := s2_assoc_nat (G.hom a c) (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to)) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      exact h1
    rw [hA]
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
    have hBridge := (G.hom a c).hcomp_eqToHom₂_right_comm (G.interInv e₁.inv e₂.inv)
      (G.whiskerL₂_comp g' e₂.to e₂.inv).symm
    have hBridge' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ (G.interSrc e₁.inv e₂.inv)) (G.whiskerL₂_comp g' e₂.to e₂.inv)))) hBridge
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hBridge'
    rw [← (G.hom a c).vcomp_assoc ((G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) _), hBridge']
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_self, (G.hom a c).id_vcomp]
    rw [(G.hom a c).interchange, (G.hom a c).vcomp_id, (G.hom a c).id_vcomp]
    have hComm : (G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) (G.whiskerL₃ g' e₂.εInv) =
        (G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv)) (G.whiskerL₃ g' e₂.εInv))
          ((G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' ((G.hom a b).id₁ f')))) := by
      rw [(G.hom a c).interchange, (G.hom a c).id_vcomp, (G.hom a c).vcomp_id]
    rw [hComm]
    have hC : (G.hom a c).hcomp ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv)) (G.whiskerL₃ g' e₂.εInv) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))
              ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)) (G.whiskerL₃ g' e₂.εInv)))
            ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))) := by
      dsimp only [GrayCore.interSrc]
      rw [← (G.hom a c).hcomp_id (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv)]
      have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)) (G.whiskerL₃ g' e₂.εInv)
      have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
      exact h1
    have hStrip : (G.hom a c).hcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).id₂ (G.whiskerL₂ g' ((G.hom a b).id₁ f'))) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by rw [G.whiskerL₂_id, (G.hom a c).comp₁_id]))
          ((G.hom a c).vcomp (G.interInv e₁.inv e₂.inv) ((G.hom a c).eqToHom₂ (by rw [G.whiskerL₂_id, (G.hom a c).comp₁_id]))) := by
      have h0 := (G.hom a c).hcomp_eqToHom₂_right_comm (G.interInv e₁.inv e₂.inv) (G.whiskerL₂_id g' f')
      have h0' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ (G.interSrc e₁.inv e₂.inv)) (G.whiskerL₂_id g' f').symm))) h0
      rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h0'
      rw [h0', s2_hcomp_id_right_eq]
      simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    rw [hC, hStrip]
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
  have hSwapW := congrArg (fun w => (G.hom a c).vcomp w ((G.hom a c).eqToHom₂ (show G.interTgt e₁.inv e₂.inv = (G.hom a c).comp₁ (G.interTgt e₁.inv e₂.inv) (G.whiskerL₂ g' ((G.hom a b).id₁ f')) by dsimp only [GrayCore.interTgt]; simp only [G.whiskerL₂_id, (G.hom a c).comp₁_id]))) hSwap
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, (G.hom a c).vcomp_id] at hSwapW
  rw [hSwapW]
  simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
  have hEtaReassoc :
      (G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) (G.whiskerL₃ g' e₂.ηInv)) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))
            ((G.hom a c).hcomp (G.whiskerL₃ g' e₂.ηInv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))) := by
    have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f)) (G.whiskerL₃ g' e₂.ηInv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  rw [hEtaReassoc]
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
  have hTri0 : (G.hom a c).vcomp
      ((G.hom a c).hcomp (G.whiskerL₃ g' e₂.ηInv) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
      ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [G.whiskerL₂_comp, (G.hom a c).assoc₁]))
        ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)) (G.whiskerL₃ g' e₂.εInv))) =
      (G.hom a c).eqToHom₂ (by simp only [G.whiskerL₂_id, (G.hom a c).id_comp₁, (G.hom a c).comp₁_id]) := by
    have h0 :
        (G.hom a c).vcomp
          ((G.hom a c).hcomp
            ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_id g' f))
              ((G.hom a c).vcomp (G.whiskerL₃ g' e₂.ηInv)
                ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g' e₂.inv e₂.to).symm)))
            ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv)))
          ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ (G.whiskerL₂ g' e₂.inv) (G.whiskerL₂ g' e₂.to) (G.whiskerL₂ g' e₂.inv)).symm)
            ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))
              ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (G.whiskerL₂_comp g' e₂.to e₂.inv))
                ((G.hom a c).vcomp (G.whiskerL₃ g' e₂.εInv)
                  ((G.hom a c).eqToHom₂ (G.whiskerL₂_id g' f').symm))))) =
        (G.hom a c).eqToHom₂ (((G.hom a c).comp₁_id (G.whiskerL₂ g' e₂.inv)).trans ((G.hom a c).id_comp₁ (G.whiskerL₂ g' e₂.inv)).symm) :=
      s2_triangle_right_inv_core (e₂.whiskerL_gray g')
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc] at h0
    exact s2_cancel_outer_eqToHom₂_3 h0
  have hTri' := congrArg ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f))) hTri0
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left] at hTri'
  have hTriW := congrArg (fun w => (G.hom a c).vcomp w
    ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by dsimp only [GrayCore.interSrc]; simp only [G.whiskerL₂_id, (G.hom a c).comp₁_id]))
      (G.interInv e₁.inv e₂.inv))) hTri'
  simp only [(G.hom a c).vcomp_assoc] at hTriW
  rw [hTriW, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Unmating the Gray inverse interchanger `G.interInv e₁.to e₂.to` between
`eL = (e₂.whiskerL_gray g').comp (e₁.whiskerR_gray f)` and
`eR = (e₁.whiskerR_gray f').comp (e₂.whiskerL_gray g)` yields `G.interInv e₁.inv e₂.inv`
(conjugated by `id_comp₁`/`comp₁_id` `eqToHom₂`s). -/
theorem s2UnmateNat_interInv_gray (G : GrayCategory) {a b c : G.Obj}
    {g g' : G.Hom₁ b c} {f f' : G.Hom₁ a b}
    (e₁ : S2AdjEquiv (G.hom b c) g g') (e₂ : S2AdjEquiv (G.hom a b) f f') :
    s2UnmateNat
        ((e₂.whiskerL_gray g').comp (e₁.whiskerR_gray f)).toS2Equiv
        ((e₁.whiskerR_gray f').comp (e₂.whiskerL_gray g)).toS2Equiv
        ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id _).symm)
          ((G.hom a c).vcomp (G.interInv e₁.to e₂.to)
            ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ _)))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ _).symm)
        ((G.hom a c).vcomp (G.interInv e₁.inv e₂.inv)
          ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id _))) := by
  unfold s2UnmateNat
  dsimp only [S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray,
    S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  -- Strip `id₁` from `hcomp`s
  have hStripL_id : ∀ {x y : G.Hom₁ a c} {u v : (G.hom a c).Hom x y} (Ψ : (G.hom a c).Hom2 u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ ((G.hom a c).id₁ y)) Ψ =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ v).symm) ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ ((G.hom a c).id_comp₁ u))) :=
    fun Ψ => s2_hcomp_id_left_eq (G.hom a c) Ψ
  have hStripR_id : ∀ {u v : (G.hom a c).Hom (G.comp₁ g f) (G.comp₁ g' f')} (Ψ : (G.hom a c).Hom2 u v),
      (G.hom a c).hcomp Ψ ((G.hom a c).id₂ ((G.hom a c).id₁ (G.comp₁ g f))) =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id v).symm) ((G.hom a c).vcomp Ψ ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id u))) :=
    fun Ψ => s2_hcomp_id_right_eq (G.hom a c) Ψ
  -- Factor `hcomp (id₂ (g ◁ e₂.inv • e₁.inv ▷ f')) _` into nested `hcomp (id₂ (g ◁ e₂.inv)) (hcomp (id₂ (e₁.inv ▷ f')) _)`
  have hFactL : ∀ {u v : (G.hom a c).Hom (G.comp₁ g' f') (G.comp₁ g' f')} (Ψ : (G.hom a c).Hom2 u v),
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv)) Ψ =
        (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)
          ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv)) ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f')) Ψ))
            ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))) := by
    intro u v Ψ
    dsimp only [GrayCore.interTgt]
    rw [← (G.hom a c).hcomp_id (G.whiskerL₂ g e₂.inv) (G.whiskerR₂ e₁.inv f')]
    have h0 := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv)) ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f')) Ψ
    have h1 := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h1
    exact h1
  have hStep1 := congrArg ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv))) (gray_interInv_unmate_step1 G e₁ e₂)
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
    (G.hom a c).vcomp_assoc] at hStep1
  have hStep2 := gray_interInv_unmate_step2 G e₁ e₂
  -- Rewrite the goal to match `hStep1` inside `g ◁ e₂.inv`, then apply `hStep2`
  have hEta1 :
      (G.hom a c).hcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv)) ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))))
        ((G.hom a c).id₂ ((G.hom a c).comp₁ ((G.hom a c).id₁ (G.comp₁ g f)) (G.interSrc e₁.inv e₂.inv))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁, (G.hom a c).assoc₁]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv))
            ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f')
              ((G.hom a c).id₂ ((G.hom a c).comp₁ (G.whiskerL₂ g e₂.to) ((G.hom a c).comp₁ (G.whiskerR₂ e₁.inv f) (G.whiskerL₂ g' e₂.inv))))))
          ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁, (G.hom a c).assoc₁]))) := by
    have h0 := (G.hom a c).hcomp_eqToHom₂_right_comm
      ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv)) ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))))
      ((G.hom a c).id_comp₁ (G.interSrc e₁.inv e₂.inv))
    have h0' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) ((G.hom a c).id_comp₁ (G.interSrc e₁.inv e₂.inv)).symm))) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h0'
    rw [h0']
    have hA := s2_assoc_nat (G.hom a c) ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv))
      ((G.hom a c).hcomp (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to))) ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv))
    have hA' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) hA
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hA'
    rw [hA']
    have hB := s2_assoc_nat (G.hom a c) (G.whiskerR₃ e₁.ηInv f') ((G.hom a c).id₂ (G.whiskerL₂ g e₂.to)) ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv))
    have hB' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)) hB
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at hB'
    rw [hB', (G.hom a c).hcomp_id (G.whiskerL₂ g e₂.to) (G.interSrc e₁.inv e₂.inv)]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
      (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hEta2 :
      (G.hom a c).hcomp (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ ((G.hom a c).comp₁ ((G.hom a c).id₁ (G.comp₁ g f)) (G.interSrc e₁.inv e₂.inv))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv)))
          ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁]))) := by
    have h0 := (G.hom a c).hcomp_eqToHom₂_right_comm (G.whiskerL₃ g e₂.ηInv) ((G.hom a c).id_comp₁ (G.interSrc e₁.inv e₂.inv))
    have h0' := congrArg ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg ((G.hom a c).comp₁ _) ((G.hom a c).id_comp₁ (G.interSrc e₁.inv e₂.inv)).symm))) h0
    rw [← (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_cancel_left, (G.hom a c).id_vcomp] at h0'
    exact h0'
  have hMid :
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv))
        ((G.hom a c).hcomp (G.interInv e₁.to e₂.to) ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _).symm)
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv))
            ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f'))
              ((G.hom a c).hcomp (G.interInv e₁.to e₂.to) ((G.hom a c).id₂ (G.interSrc e₁.inv e₂.inv)))))
          ((G.hom a c).eqToHom₂ ((G.hom a c).assoc₁ _ _ _))) := hFactL _
  have hEps1 :
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv))
        ((G.hom a c).hcomp ((G.hom a c).id₂ ((G.hom a c).id₁ (G.comp₁ g' f')))
          ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to)) ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁, (G.hom a c).assoc₁]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g e₂.inv))
            ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ e₁.inv f'))
              ((G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.to)) ((G.hom a c).hcomp (G.whiskerR₃ e₁.εInv f) ((G.hom a c).id₂ (G.whiskerL₂ g' e₂.inv))))))
          ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁, (G.hom a c).assoc₁]))) := by
    rw [hStripL_id]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left]
    rw [hFactL]
    simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have hEps2 :
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv))
        ((G.hom a c).hcomp ((G.hom a c).id₂ ((G.hom a c).id₁ (G.comp₁ g' f'))) (G.whiskerL₃ g' e₂.εInv)) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁]))
        ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv)) (G.whiskerL₃ g' e₂.εInv))
          ((G.hom a c).eqToHom₂ (by simp only [(G.hom a c).id_comp₁]))) := by
    rw [hStripL_id]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left]
  rw [hEta2, hEta1, hMid, hEps1, hEps2]
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  repeat erw [s2_eqToHom₂_hcomp_id_right]
  repeat erw [s2_eqToHom₂_hcomp_id_left]
  simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
  -- Apply `hStep1` to the middle block
  have hSplit := congrArg (fun w => (G.hom a c).vcomp w
    ((G.hom a c).vcomp ((G.hom a c).eqToHom₂ (show (G.hom a c).comp₁ (G.interTgt e₁.inv e₂.inv) (G.whiskerL₂ g' ((G.hom a b).comp₁ e₂.to e₂.inv)) =
        (G.hom a c).comp₁ (G.whiskerL₂ g e₂.inv) ((G.hom a c).comp₁ (G.interSrc e₁.inv e₂.to) (G.whiskerL₂ g' e₂.inv)) by
        dsimp only [GrayCore.interSrc, GrayCore.interTgt]; simp only [G.whiskerL₂_comp, (G.hom a c).assoc₁]))
      ((G.hom a c).vcomp ((G.hom a c).hcomp ((G.hom a c).id₂ (G.interTgt e₁.inv e₂.inv)) (G.whiskerL₃ g' e₂.εInv))
        ((G.hom a c).eqToHom₂ (show (G.hom a c).comp₁ (G.interTgt e₁.inv e₂.inv) ((G.hom a c).id₁ (G.comp₁ g' f')) =
          (G.hom a c).comp₁ (G.interTgt e₁.inv e₂.inv) (G.whiskerL₂ g' ((G.hom a b).id₁ f')) by
          simp only [G.whiskerL₂_id]))))) hStep1
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc] at hSplit
  dsimp only [GrayCore.interSrc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_assoc]
  rw [hSplit]
  simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
  have hStep2' := congrArg (fun w => (G.hom a c).vcomp ((G.hom a c).eqToHom₂
      (show (G.hom a c).comp₁ (G.whiskerL₂ g ((G.hom a b).id₁ f)) (G.interSrc e₁.inv e₂.inv) =
          (G.hom a c).comp₁ ((G.hom a c).id₁ (G.comp₁ g f)) (G.interSrc e₁.inv e₂.inv) by
        simp only [G.whiskerL₂_id]))
    ((G.hom a c).vcomp w ((G.hom a c).eqToHom₂ ((G.hom a c).comp₁_id _)))) hStep2
  simp only [(G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq] at hStep2'
  dsimp only [GrayCore.interSrc] at hStep2' ⊢
  exact hStep2'

/-- `S2AdjEquiv` for the 3-fold source equivalence `c3 • (c2 • c1)` in `assocCohLHS/RHS`. -/
def grayAssocLLAdjEquiv (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {kh : G.Hom₁ c e} {khg : G.Hom₁ b e} {khgf : G.Hom₁ a e}
    (eKH : S2AdjEquiv (G.hom c e) (G.comp₁ k h) kh)
    (eKHG : S2AdjEquiv (G.hom b e) (G.comp₁ kh g) khg)
    (eKHGF : S2AdjEquiv (G.hom a e) (G.comp₁ khg f) khgf) :
    S2AdjEquiv (G.hom a e) (G.comp₁ (G.comp₁ (G.comp₁ k h) g) f) khgf :=
  (eKHGF.comp ((grayOmegaLAdjEquiv G eKH eKHG).whiskerR_gray f)).rebind
    (by
      change (G.hom a e).comp₁ eKHGF.to
          ((G.hom a e).comp₁ (G.interSrc eKHG.to ((G.hom a b).id₁ f))
            (G.interSrc (G.interSrc eKH.to ((G.hom b c).id₁ g)) ((G.hom a b).id₁ f))) =
        (G.hom a e).comp₁ eKHGF.to
          (G.whiskerR₂ ((G.hom b e).comp₁ eKHG.to (G.interSrc eKH.to ((G.hom b c).id₁ g))) f)
      rw [G.whiskerR₂_comp, G.interSrc_id_right, G.interSrc_id_right])
    rfl

/-- `S2AdjEquiv` for the 3-fold target equivalence `d3 • (d2 • d1)` in `assocCohLHS/RHS`. -/
def grayAssocRRAdjEquiv (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gf : G.Hom₁ a c} {hgf : G.Hom₁ a d} {khgf : G.Hom₁ a e}
    (eGF : S2AdjEquiv (G.hom a c) (G.comp₁ g f) gf)
    (eHGF : S2AdjEquiv (G.hom a d) (G.comp₁ h gf) hgf)
    (eKHGF : S2AdjEquiv (G.hom a e) (G.comp₁ k hgf) khgf) :
    S2AdjEquiv (G.hom a e) (G.comp₁ k (G.comp₁ h (G.comp₁ g f))) khgf :=
  (eKHGF.comp ((grayOmegaRAdjEquiv G eGF eHGF).whiskerL_gray k)).rebind
    (by
      change (G.hom a e).comp₁ eKHGF.to
          ((G.hom a e).comp₁ (G.interSrc ((G.hom d e).id₁ k) eHGF.to)
            (G.interSrc ((G.hom d e).id₁ k) (G.interSrc ((G.hom c d).id₁ h) eGF.to))) =
        (G.hom a e).comp₁ eKHGF.to
          (G.whiskerL₂ k ((G.hom a d).comp₁ eHGF.to (G.interSrc ((G.hom c d).id₁ h) eGF.to)))
      rw [G.whiskerL₂_comp, G.interSrc_id_left, G.interSrc_id_left])
    rfl

/-- `G.toGPSTricategory.comp₃ (id₃ β) Φ` reduces directly to `hcomp (id₂ (whiskerR₂ β f₂)) (whiskerL₃ g₁ Φ)`. -/
theorem gray_comp₃_id₃_left_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (β : G.Hom₂ g₁ g₂)
    {f₁ f₂ : G.Hom₁ a b} {α₁ α₂ : G.Hom₂ f₁ f₂} (Φ : G.Hom₃ α₁ α₂) :
    G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ β) Φ =
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β f₂)) (G.whiskerL₃ g₁ Φ) := by
  dsimp only [GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₃, GPSTricategoryData.id₃,
    Bicategory.ofStrict2Cat]
  rw [G.whiskerR₃_id]

/-- `G.toGPSTricategory.comp₃ Ψ (id₃ α)` reduces directly to `hcomp (whiskerR₃ Ψ f₂) (id₂ (whiskerL₂ g₁ α))`. -/
theorem gray_comp₃_id₃_right_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {β₁ β₂ : G.Hom₂ g₁ g₂} (Ψ : G.Hom₃ β₁ β₂)
    {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    G.toGPSTricategory.comp₃ Ψ (G.toGPSTricategory.id₃ α) =
      (G.hom a c).hcomp (G.whiskerR₃ Ψ f₂) ((G.hom a c).id₂ (G.whiskerL₂ g₁ α)) := by
  dsimp only [GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₃, GPSTricategoryData.id₃,
    Bicategory.ofStrict2Cat]
  rw [G.whiskerL₃_id]

/-- Unmating the identity coherence `id₁ y • e.to = e.to • id₁ x` between `e` and `e`
yields `e.inv • id₁ y = id₁ x • e.inv` via `e.triangle_right_inv`. -/
theorem s2UnmateNat_id_eqToHom₂ {C : Strict2Cat} {x y : C.Obj}
    (e : S2AdjEquiv C x y) :
    s2UnmateNat e.toS2Equiv e.toS2Equiv
        (C.eqToHom₂ ((C.id_comp₁ e.to).trans (C.comp₁_id e.to).symm)) =
      C.eqToHom₂ ((C.comp₁_id e.inv).trans (C.id_comp₁ e.inv).symm) := by
  unfold s2UnmateNat
  have h1 : C.hcomp e.ηInv (C.id₂ (C.comp₁ (C.id₁ x) e.inv)) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x)) (C.id_comp₁ e.inv).symm))
        (C.vcomp (C.hcomp e.ηInv (C.id₂ e.inv))
          (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ e.inv e.to)) (C.id_comp₁ e.inv)))) := by
    have h0 := C.hcomp_eqToHom₂_right_comm e.ηInv (C.id_comp₁ e.inv)
    have h0' := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.id₁ x)) (C.id_comp₁ e.inv).symm))) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h0'
    exact h0'
  have h2 : C.hcomp (C.id₂ (C.id₁ y)) e.εInv =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ (C.comp₁ e.to e.inv)).symm)
        (C.vcomp e.εInv (C.eqToHom₂ (C.id_comp₁ (C.id₁ y)))) :=
    s2_hcomp_id_left_eq C e.εInv
  rw [h1, h2]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
    s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]
  exact s2_triangle_right_inv_core e

/-- Replacing `eR` by `eR'` in `s2UnmateNat` when `to`, `inv`, and `ηInv` agree up to `eqToHom₂`. -/
theorem s2UnmateNat_congr_right {C : Strict2Cat} {x x' y z : C.Obj}
    (eL : S2Equiv C x y) (eR₁ eR₂ : S2Equiv C x' z)
    (hto : eR₁.to = eR₂.to) (hinv : eR₁.inv = eR₂.inv)
    (hηInv : eR₁.ηInv = C.vcomp eR₂.ηInv (C.eqToHom₂ (by rw [hto, hinv])))
    {p : C.Hom x x'} {q : C.Hom y z}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ eR₁.to p)) :
    s2UnmateNat eL eR₁ Φ =
      C.vcomp
        (s2UnmateNat eL eR₂ (C.vcomp (C.eqToHom₂ (congrArg (fun u => C.comp₁ u p) hto)) Φ))
        (C.eqToHom₂ (congrArg (fun u => C.comp₁ u q) hinv)) := by
  cases eR₁ with | mk to₁ inv₁ η₁ ηInv₁ ε₁ εInv₁ _ _ _ _ =>
  cases eR₂ with | mk to₂ inv₂ η₂ ηInv₂ ε₂ εInv₂ _ _ _ _ =>
  dsimp only at hto hinv hηInv
  subst hto; subst hinv
  dsimp only [s2_eqToHom₂_self] at hηInv
  rw [C.vcomp_id] at hηInv
  subst hηInv
  unfold s2UnmateNat
  simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]

/-- Rebinding `eR` on the right argument of `s2UnmateNat`. -/
theorem s2UnmateNat_rebind_right {C : Strict2Cat} {x y x' z' : C.Obj}
    (eL : S2Equiv C x y) (e : S2Equiv C x' z') {to' : C.Hom x' z'} (hto : to' = e.to) (hinv : e.inv = e.inv)
    {p : C.Hom x x'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ (e.rebind hto hinv).to p)) :
    s2UnmateNat eL (e.rebind hto hinv) Φ =
      s2UnmateNat eL e (C.vcomp (C.eqToHom₂ (congrArg (fun u => C.comp₁ u p) hto)) Φ) := by
  have h := s2UnmateNat_congr_right eL (e.rebind hto hinv) e hto rfl (by cases hto; rfl) Φ
  erw [s2_eqToHom₂_self, C.vcomp_id] at h
  exact h

/-- Associativity of `S2Equiv.comp` on the right argument of `s2UnmateNat`. -/
theorem s2UnmateNat_comp_assoc_right {C : Strict2Cat} {x y w' x' y' z' : C.Obj}
    (eL : S2Equiv C x y)
    (e₁ : S2Equiv C w' x') (e₂ : S2Equiv C x' y') (e₃ : S2Equiv C y' z')
    {p : C.Hom x w'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ (e₃.comp (e₂.comp e₁)).to p)) :
    s2UnmateNat eL (e₃.comp (e₂.comp e₁)) Φ =
      C.vcomp
        (s2UnmateNat eL ((e₃.comp e₂).comp e₁)
          (C.vcomp (C.eqToHom₂ (congrArg (fun u => C.comp₁ u p) (C.assoc₁ e₃.to e₂.to e₁.to).symm)) Φ))
        (C.eqToHom₂ (congrArg (fun u => C.comp₁ u q) (C.assoc₁ e₁.inv e₂.inv e₃.inv))) := by
  apply s2UnmateNat_congr_right eL (e₃.comp (e₂.comp e₁)) ((e₃.comp e₂).comp e₁)
    (C.assoc₁ e₃.to e₂.to e₁.to).symm (C.assoc₁ e₁.inv e₂.inv e₃.inv)
  dsimp only [S2Equiv.comp]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have h1 : C.hcomp (C.id₂ (C.comp₁ e₁.inv e₂.inv)) (C.hcomp e₃.ηInv (C.id₂ (C.comp₁ e₂.to e₁.to))) =
      C.vcomp (C.eqToHom₂ (by simp only [C.assoc₁]))
        (C.vcomp (C.hcomp (C.id₂ e₁.inv) (C.hcomp (C.hcomp (C.id₂ e₂.inv) (C.hcomp e₃.ηInv (C.id₂ e₂.to))) (C.id₂ e₁.to)))
          (C.eqToHom₂ (by simp only [C.assoc₁]))) := by
    rw [← C.hcomp_id e₁.inv e₂.inv]
    have hA := s2_assoc_nat C (C.id₂ e₁.inv) (C.id₂ e₂.inv) (C.hcomp e₃.ηInv (C.id₂ (C.comp₁ e₂.to e₁.to)))
    have hA' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ e₁.inv e₂.inv (C.comp₁ (C.id₁ y') (C.comp₁ e₂.to e₁.to))).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA'
    rw [hA']
    have hB : C.hcomp e₃.ηInv (C.id₂ (C.comp₁ e₂.to e₁.to)) =
        C.vcomp (C.eqToHom₂ (C.assoc₁ (C.id₁ y') e₂.to e₁.to))
          (C.vcomp (C.hcomp (C.hcomp e₃.ηInv (C.id₂ e₂.to)) (C.id₂ e₁.to))
            (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv e₃.to) e₂.to e₁.to).symm)) := by
      rw [← C.hcomp_id e₂.to e₁.to]
      have h0 := s2_assoc_nat C e₃.ηInv (C.id₂ e₂.to) (C.id₂ e₁.to)
      have h0' := congrArg (fun u => C.vcomp u (C.eqToHom₂ (C.assoc₁ (C.comp₁ e₃.inv e₃.to) e₂.to e₁.to).symm)) h0
      simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h0'
      exact h0'.symm
    rw [hB]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc]
    have hC := s2_assoc_nat C (C.id₂ e₂.inv) (C.hcomp e₃.ηInv (C.id₂ e₂.to)) (C.id₂ e₁.to)
    have hC' := congrArg (fun u => C.vcomp u (C.eqToHom₂ (C.assoc₁ e₂.inv (C.comp₁ (C.comp₁ e₃.inv e₃.to) e₂.to) e₁.to).symm)) hC
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at hC'
    rw [← hC']
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, C.vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [h1]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  erw [Strict2Cat.vcomp_eqToHom₂_eq]

private theorem s2UnmateNat_comp_congr_left_inner {C : Strict2Cat} {w x y x' z' : C.Obj}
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
  exact s2UnmateNat_congr_left
    (d.comp ⟨to₁, inv₁, η₁, ηInv₁, ε₁, εInv₁, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    (d.comp ⟨to₁, inv₁, η₂, ηInv₂, ε₂, εInv₁, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    eR rfl rfl (C.id_vcomp _).symm Φ

private theorem s2UnmateNat_comp_congr_right_inner {C : Strict2Cat} {x y w' x' z' : C.Obj}
    (eL : S2Equiv C x y)
    (d : S2Equiv C x' z') (e₁ e₂ : S2Equiv C w' x')
    (hto : e₁.to = e₂.to) (hinv : e₁.inv = e₂.inv)
    (hηInv : e₁.ηInv = C.vcomp e₂.ηInv (C.eqToHom₂ (by rw [hto, hinv])))
    {p : C.Hom x w'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ (d.comp e₁).to p)) :
    s2UnmateNat eL (d.comp e₁) Φ =
      C.vcomp
        (s2UnmateNat eL (d.comp e₂)
          (C.vcomp (C.eqToHom₂ (congrArg (fun u => C.comp₁ u p) (congrArg (C.comp₁ d.to) hto))) Φ))
        (C.eqToHom₂ (congrArg (fun u => C.comp₁ u q) (congrArg (fun u => C.comp₁ u d.inv) hinv))) := by
  cases e₁ with | mk to₁ inv₁ η₁ ηInv₁ ε₁ εInv₁ _ _ _ _ =>
  cases e₂ with | mk to₂ inv₂ η₂ ηInv₂ ε₂ εInv₂ _ _ _ _ =>
  dsimp only at hto hinv hηInv
  subst hto; subst hinv
  dsimp only [s2_eqToHom₂_self] at hηInv
  rw [C.vcomp_id] at hηInv
  subst hηInv
  exact s2UnmateNat_congr_right eL
    (d.comp ⟨to₁, inv₁, η₁, ηInv₁, ε₁, εInv₁, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    (d.comp ⟨to₁, inv₁, η₂, ηInv₁, ε₂, εInv₂, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    rfl rfl (C.vcomp_id _).symm Φ

private theorem s2UnmateNat_rebind_left' {C : Strict2Cat} {x y x' z' : C.Obj}
    (e : S2Equiv C x y) {to' : C.Hom x y} (hto : to' = e.to) (hinv : e.inv = e.inv)
    (eR : S2Equiv C x' z') {p : C.Hom x x'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q (e.rebind hto hinv).to) (C.comp₁ eR.to p)) :
    s2UnmateNat (e.rebind hto hinv) eR Φ =
      s2UnmateNat e eR (C.vcomp Φ (C.eqToHom₂ (congrArg (C.comp₁ q) hto.symm))) := by
  have h := s2UnmateNat_congr_left (e.rebind hto hinv) e eR hto rfl (by cases hto; rfl) Φ
  erw [s2_eqToHom₂_self, C.id_vcomp] at h
  exact h

private theorem s2UnmateNat_rebind_comp_left' {C : Strict2Cat} {w x y x' z' : C.Obj}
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

private theorem s2UnmateNat_rebind_comp_right' {C : Strict2Cat} {x y w' x' z' : C.Obj}
    (eL : S2Equiv C x y) (d : S2Equiv C x' z') (e : S2Equiv C w' x')
    {to' : C.Hom x' z'} (hto : to' = d.to) (hinv : d.inv = d.inv)
    {p : C.Hom x w'} {q : C.Hom y z'}
    (Φ : C.Hom2 (C.comp₁ q eL.to) (C.comp₁ ((d.rebind hto hinv).comp e).to p)) :
    s2UnmateNat eL ((d.rebind hto hinv).comp e) Φ =
      s2UnmateNat eL (d.comp e)
        (C.vcomp (C.eqToHom₂ (congrArg (fun u => C.comp₁ u p) (congrArg (fun u => C.comp₁ u e.to) hto))) Φ) := by
  have h := s2UnmateNat_congr_right eL ((d.rebind hto hinv).comp e) (d.comp e)
    (congrArg (fun u => C.comp₁ u e.to) hto) rfl (by
      cases hto; dsimp only [S2Equiv.comp, S2Equiv.rebind]
      simp only [s2_eqToHom₂_self, C.vcomp_id]
      exact (C.vcomp_id _).symm) Φ
  erw [s2_eqToHom₂_self, C.vcomp_id] at h
  exact h

private theorem s2Equiv_whiskerR_comp_εInv' {G : GrayCategory} {a b c : G.Obj}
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

private theorem s2Equiv_whiskerL_comp_εInv' {G : GrayCategory} {a b c : G.Obj}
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

private theorem s2Equiv_whiskerL_comp_ηInv' {G : GrayCategory} {a b c : G.Obj}
    (g : G.Hom₁ b c) {u v w : G.Hom₁ a b} (d : S2Equiv (G.hom a b) v w) (e : S2Equiv (G.hom a b) u v) :
    ((d.comp e).whiskerL_gray g).ηInv =
      (G.hom a c).vcomp ((d.whiskerL_gray g).comp (e.whiskerL_gray g)).ηInv
        ((G.hom a c).eqToHom₂ (by
          dsimp only [S2Equiv.comp, S2Equiv.whiskerL_gray]
          rw [G.whiskerL₂_comp, G.whiskerL₂_comp])) := by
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
    (G.hom a c).vcomp_assoc, (G.hom a c).vcomp_eqToHom₂_assoc, (G.hom a c).vcomp_eqToHom₂_eq]
  erw [(G.hom a c).vcomp_eqToHom₂_eq]

private theorem s2Equiv_whiskerR_rebind_εInv' {G : GrayCategory} {a b c : G.Obj}
    {u v : G.Hom₁ b c} (e : S2Equiv (G.hom b c) u v) {to' : G.Hom₂ u v} (hto : to' = e.to)
    (f : G.Hom₁ a b) :
    ((e.rebind hto rfl).whiskerR_gray f).εInv =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
        dsimp only [S2Equiv.rebind, S2Equiv.whiskerR_gray]
        rw [hto]))
        (e.whiskerR_gray f).εInv := by
  cases hto
  dsimp only [S2Equiv.rebind, S2Equiv.whiskerR_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerR₃_vcomp, s2_eqToHom₂_self, G.whiskerR₃_id, (G.hom a c).id_vcomp]
  erw [(G.hom a c).vcomp_eqToHom₂_assoc]

private theorem s2Equiv_whiskerL_rebind_εInv' {G : GrayCategory} {a b c : G.Obj}
    (g : G.Hom₁ b c) {u v : G.Hom₁ a b} (e : S2Equiv (G.hom a b) u v) {to' : G.Hom₂ u v} (hto : to' = e.to) :
    ((e.rebind hto rfl).whiskerL_gray g).εInv =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (by
        dsimp only [S2Equiv.rebind, S2Equiv.whiskerL_gray]
        rw [hto]))
        (e.whiskerL_gray g).εInv := by
  cases hto
  dsimp only [S2Equiv.rebind, S2Equiv.whiskerL_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_vcomp, s2_eqToHom₂_self, G.whiskerL₃_id, (G.hom a c).id_vcomp]
  erw [(G.hom a c).vcomp_eqToHom₂_assoc]

private theorem s2Equiv_whiskerL_rebind_ηInv' {G : GrayCategory} {a b c : G.Obj}
    (g : G.Hom₁ b c) {u v : G.Hom₁ a b} (e : S2Equiv (G.hom a b) u v) {to' : G.Hom₂ u v} (hto : to' = e.to) :
    ((e.rebind hto rfl).whiskerL_gray g).ηInv =
      (G.hom a c).vcomp (e.whiskerL_gray g).ηInv
        ((G.hom a c).eqToHom₂ (by
          dsimp only [S2Equiv.rebind, S2Equiv.whiskerL_gray]
          rw [hto])) := by
  cases hto
  dsimp only [S2Equiv.rebind, S2Equiv.whiskerL_gray, GrayCore.eqToHom₃]
  simp only [G.whiskerL₃_vcomp, s2_eqToHom₂_self, G.whiskerL₃_id, (G.hom a c).vcomp_id,
    (G.hom a c).vcomp_assoc]
  erw [(G.hom a c).vcomp_eqToHom₂_eq]

/-- Reassociating `grayAssocLLAdjEquiv` on the left of `s2UnmateNat` to `eOmL.comp ((eKH ▷ g) ▷ f)`. -/
theorem s2UnmateNat_grayAssocLL_to_omegaL (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {kh : G.Hom₁ c e} {khg : G.Hom₁ b e} {khgf : G.Hom₁ a e}
    (eKH : S2AdjEquiv (G.hom c e) (G.comp₁ k h) kh)
    (eKHG : S2AdjEquiv (G.hom b e) (G.comp₁ kh g) khg)
    (eKHGF : S2AdjEquiv (G.hom a e) (G.comp₁ khg f) khgf)
    {x' z' : G.Hom₁ a e} (eR : S2Equiv (G.hom a e) x' z')
    {p : G.Hom₂ (G.comp₁ (G.comp₁ (G.comp₁ k h) g) f) x'} {q : G.Hom₂ khgf z'}
    (Φ : G.Hom₃ ((G.hom a e).comp₁ q (grayAssocLLAdjEquiv G eKH eKHG eKHGF).to) ((G.hom a e).comp₁ eR.to p)) :
    s2UnmateNat (grayAssocLLAdjEquiv G eKH eKHG eKHGF).toS2Equiv eR Φ =
      (G.hom a e).vcomp ((G.hom a e).eqToHom₂ (by
          dsimp only [grayAssocLLAdjEquiv, grayOmegaLAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
          rw [G.whiskerR₂_comp, (G.hom a e).assoc₁]))
        (s2UnmateNat ((grayOmegaLAdjEquiv G eKHG eKHGF).comp ((eKH.whiskerR_gray g).whiskerR_gray f)).toS2Equiv eR
          ((G.hom a e).vcomp Φ ((G.hom a e).eqToHom₂ (by
            dsimp only [grayAssocLLAdjEquiv, grayOmegaLAdjEquiv,
              S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
              S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
            simp only [G.interSrc_id_right, (G.hom a e).assoc₁])))) := by
  dsimp only [grayAssocLLAdjEquiv, grayOmegaLAdjEquiv,
    S2AdjEquiv.rebind, S2AdjEquiv.comp, S2AdjEquiv.whiskerR_gray]
  refine Eq.trans (s2UnmateNat_rebind_left' _ _ _ eR _) ?_
  refine Eq.trans (s2UnmateNat_comp_congr_left_inner eKHGF.toS2Equiv
    (((eKHG.toS2Equiv.comp (eKH.toS2Equiv.whiskerR_gray g)).rebind _ rfl).whiskerR_gray f)
    ((eKHG.toS2Equiv.comp (eKH.toS2Equiv.whiskerR_gray g)).whiskerR_gray f)
    (by dsimp only [S2Equiv.whiskerR_gray, S2Equiv.rebind, S2Equiv.comp]; rw [G.interSrc_id_right]) rfl
    (s2Equiv_whiskerR_rebind_εInv' _ _ f) eR _) ?_
  erw [s2_eqToHom₂_self, (G.hom a e).id_vcomp]
  refine Eq.trans (s2UnmateNat_comp_congr_left_inner eKHGF.toS2Equiv
    ((eKHG.toS2Equiv.comp (eKH.toS2Equiv.whiskerR_gray g)).whiskerR_gray f)
    ((eKHG.toS2Equiv.whiskerR_gray f).comp ((eKH.toS2Equiv.whiskerR_gray g).whiskerR_gray f))
    (G.whiskerR₂_comp eKHG.to (G.whiskerR₂ eKH.to g) f)
    (G.whiskerR₂_comp (G.whiskerR₂ eKH.inv g) eKHG.inv f)
    (s2Equiv_whiskerR_comp_εInv' eKHG.toS2Equiv (eKH.toS2Equiv.whiskerR_gray g) f) eR _) ?_
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_comp_assoc_left ((eKH.toS2Equiv.whiskerR_gray g).whiskerR_gray f)
      (eKHG.toS2Equiv.whiskerR_gray f) eKHGF.toS2Equiv eR _)) ?_
  symm
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_rebind_comp_left' (eKHGF.toS2Equiv.comp (eKHG.toS2Equiv.whiskerR_gray f))
      ((eKH.toS2Equiv.whiskerR_gray g).whiskerR_gray f) _ _ eR _)) ?_
  refine Eq.trans ?_ (Strict2Cat.vcomp_eqToHom₂_assoc (G.hom a e) _ _ _).symm
  refine congrArg ((G.hom a e).vcomp _) (congrArg (s2UnmateNat _ eR) ?_)
  repeat erw [(G.hom a e).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-- Reassociating `grayAssocRRAdjEquiv` on the right of `s2UnmateNat` to `eOmR.comp ((eGF ◁ h) ◁ k)`. -/
theorem s2UnmateNat_grayAssocRR_to_omegaR (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gf : G.Hom₁ a c} {hgf : G.Hom₁ a d} {khgf : G.Hom₁ a e}
    (eGF : S2AdjEquiv (G.hom a c) (G.comp₁ g f) gf)
    (eHGF : S2AdjEquiv (G.hom a d) (G.comp₁ h gf) hgf)
    (eKHGF : S2AdjEquiv (G.hom a e) (G.comp₁ k hgf) khgf)
    {x y : G.Hom₁ a e} (eL : S2Equiv (G.hom a e) x y)
    {p : G.Hom₂ x (G.comp₁ k (G.comp₁ h (G.comp₁ g f)))} {q : G.Hom₂ y khgf}
    (Φ : G.Hom₃ ((G.hom a e).comp₁ q eL.to) ((G.hom a e).comp₁ (grayAssocRRAdjEquiv G eGF eHGF eKHGF).to p)) :
    s2UnmateNat eL (grayAssocRRAdjEquiv G eGF eHGF eKHGF).toS2Equiv Φ =
      (G.hom a e).vcomp
        (s2UnmateNat eL ((grayOmegaRAdjEquiv G eHGF eKHGF).comp ((eGF.whiskerL_gray h).whiskerL_gray k)).toS2Equiv
          ((G.hom a e).vcomp ((G.hom a e).eqToHom₂ (by
            dsimp only [grayAssocRRAdjEquiv, grayOmegaRAdjEquiv,
              S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
              S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            simp only [G.interSrc_id_left, (G.hom a e).assoc₁])) Φ))
        ((G.hom a e).eqToHom₂ (by
          dsimp only [grayAssocRRAdjEquiv, grayOmegaRAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          simp only [G.whiskerL₂_comp, (G.hom a e).assoc₁])) := by
  dsimp only [grayAssocRRAdjEquiv, grayOmegaRAdjEquiv,
    S2AdjEquiv.rebind, S2AdjEquiv.comp, S2AdjEquiv.whiskerL_gray]
  refine Eq.trans (s2UnmateNat_rebind_right eL _ _ _ _) ?_
  refine Eq.trans (s2UnmateNat_comp_congr_right_inner eL eKHGF.toS2Equiv
    (((eHGF.toS2Equiv.comp (eGF.toS2Equiv.whiskerL_gray h)).rebind _ rfl).whiskerL_gray k)
    ((eHGF.toS2Equiv.comp (eGF.toS2Equiv.whiskerL_gray h)).whiskerL_gray k)
    (by dsimp only [S2Equiv.whiskerL_gray, S2Equiv.rebind, S2Equiv.comp]; rw [G.interSrc_id_left]) rfl
    (s2Equiv_whiskerL_rebind_ηInv' k _ _) _) ?_
  erw [s2_eqToHom₂_self, (G.hom a e).vcomp_id]
  refine Eq.trans (s2UnmateNat_comp_congr_right_inner eL eKHGF.toS2Equiv
    ((eHGF.toS2Equiv.comp (eGF.toS2Equiv.whiskerL_gray h)).whiskerL_gray k)
    ((eHGF.toS2Equiv.whiskerL_gray k).comp ((eGF.toS2Equiv.whiskerL_gray h).whiskerL_gray k))
    (G.whiskerL₂_comp k eHGF.to (G.whiskerL₂ h eGF.to))
    (G.whiskerL₂_comp k (G.whiskerL₂ h eGF.inv) eHGF.inv)
    (s2Equiv_whiskerL_comp_ηInv' k eHGF.toS2Equiv (eGF.toS2Equiv.whiskerL_gray h)) _) ?_
  refine Eq.trans (congrArg (fun w => (G.hom a e).vcomp w _)
    (s2UnmateNat_comp_assoc_right eL ((eGF.toS2Equiv.whiskerL_gray h).whiskerL_gray k)
      (eHGF.toS2Equiv.whiskerL_gray k) eKHGF.toS2Equiv _)) ?_
  symm
  refine Eq.trans (congrArg (fun w => (G.hom a e).vcomp w _)
    (s2UnmateNat_rebind_comp_right' eL (eKHGF.toS2Equiv.comp (eHGF.toS2Equiv.whiskerL_gray k))
      ((eGF.toS2Equiv.whiskerL_gray h).whiskerL_gray k) _ _ _)) ?_
  refine Eq.trans ?_ ((G.hom a e).vcomp_assoc _ _ _).symm
  refine congr (congrArg (G.hom a e).vcomp (congrArg (s2UnmateNat eL _) ?_))
    (Strict2Cat.vcomp_eqToHom₂_eq (G.hom a e) _ _).symm
  repeat erw [← (G.hom a e).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]
  rfl

/-- Reassociating `eOmR.comp (eKH ▷ (g⊗f))` on the left of `s2UnmateNat` to `eLR.comp ((eGF ◁ kh) • (eKH ▷ (g⊗f)))`. -/
theorem s2UnmateNat_grayAssocL_m1 (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {kh : G.Hom₁ c e} {gf : G.Hom₁ a c} {khgf : G.Hom₁ a e}
    (eKH : S2AdjEquiv (G.hom c e) (G.comp₁ k h) kh)
    (eGF : S2AdjEquiv (G.hom a c) (G.comp₁ g f) gf)
    (eLR : S2AdjEquiv (G.hom a e) (G.comp₁ kh gf) khgf)
    {x' z' : G.Hom₁ a e} (eR : S2Equiv (G.hom a e) x' z')
    {p : G.Hom₂ (G.comp₁ (G.comp₁ k h) (G.comp₁ g f)) x'} {q : G.Hom₂ khgf z'}
    (Φ : G.Hom₃ ((G.hom a e).comp₁ q
        ((grayOmegaRAdjEquiv G eGF eLR).comp (eKH.whiskerR_gray (G.comp₁ g f))).to)
      ((G.hom a e).comp₁ eR.to p)) :
    s2UnmateNat ((grayOmegaRAdjEquiv G eGF eLR).comp (eKH.whiskerR_gray (G.comp₁ g f))).toS2Equiv eR Φ =
      (G.hom a e).vcomp ((G.hom a e).eqToHom₂ (by
          dsimp only [grayOmegaRAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
            S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          exact congrArg ((G.hom a e).comp₁ p) ((G.hom a e).assoc₁ _ _ _)))
        (s2UnmateNat (eLR.comp ((eGF.whiskerL_gray kh).comp (eKH.whiskerR_gray (G.comp₁ g f)))).toS2Equiv eR
          ((G.hom a e).vcomp Φ ((G.hom a e).eqToHom₂ (by
            dsimp only [grayOmegaRAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
              S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
              S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            rw [G.interSrc_id_left, (G.hom a e).assoc₁])))) := by
  dsimp only [grayOmegaRAdjEquiv, S2AdjEquiv.rebind, S2AdjEquiv.comp,
    S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray]
  refine Eq.trans (s2UnmateNat_rebind_comp_left' (eLR.toS2Equiv.comp (eGF.toS2Equiv.whiskerL_gray kh))
    (eKH.toS2Equiv.whiskerR_gray (G.comp₁ g f)) _ _ eR _) ?_
  symm
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_comp_assoc_left (eKH.toS2Equiv.whiskerR_gray (G.comp₁ g f))
      (eGF.toS2Equiv.whiskerL_gray kh) eLR.toS2Equiv eR _)) ?_
  refine (Strict2Cat.vcomp_eqToHom₂_assoc (G.hom a e) _ _ _).trans ?_
  erw [s2_eqToHom₂_self, (G.hom a e).id_vcomp]
  refine congrArg (s2UnmateNat _ eR) ?_
  repeat erw [(G.hom a e).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-- Reassociating `eLR.comp ((eKH ▷ gf) • (eGF ◁ (k⊗h)))` on the left of `s2UnmateNat`
to `(grayOmegaLAdjEquiv G eKH eLR).comp (eGF ◁ (k⊗h))`. -/
theorem s2UnmateNat_grayAssocL_m2 (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {kh : G.Hom₁ c e} {gf : G.Hom₁ a c} {khgf : G.Hom₁ a e}
    (eKH : S2AdjEquiv (G.hom c e) (G.comp₁ k h) kh)
    (eGF : S2AdjEquiv (G.hom a c) (G.comp₁ g f) gf)
    (eLR : S2AdjEquiv (G.hom a e) (G.comp₁ kh gf) khgf)
    {x' z' : G.Hom₁ a e} (eR : S2Equiv (G.hom a e) x' z')
    {p : G.Hom₂ (G.comp₁ (G.comp₁ k h) (G.comp₁ g f)) x'} {q : G.Hom₂ khgf z'}
    (Φ : G.Hom₃ ((G.hom a e).comp₁ q
        (eLR.comp ((eKH.whiskerR_gray gf).comp (eGF.whiskerL_gray (G.comp₁ k h)))).to)
      ((G.hom a e).comp₁ eR.to p)) :
    s2UnmateNat (eLR.comp ((eKH.whiskerR_gray gf).comp (eGF.whiskerL_gray (G.comp₁ k h)))).toS2Equiv eR Φ =
      (G.hom a e).vcomp ((G.hom a e).eqToHom₂ (by
          dsimp only [grayOmegaLAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
            S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          exact congrArg ((G.hom a e).comp₁ p) ((G.hom a e).assoc₁ _ _ _).symm))
        (s2UnmateNat ((grayOmegaLAdjEquiv G eKH eLR).comp (eGF.whiskerL_gray (G.comp₁ k h))).toS2Equiv eR
          ((G.hom a e).vcomp Φ ((G.hom a e).eqToHom₂ (by
            dsimp only [grayOmegaLAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
              S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
              S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            rw [G.interSrc_id_right, (G.hom a e).assoc₁])))) := by
  dsimp only [grayOmegaLAdjEquiv, S2AdjEquiv.rebind, S2AdjEquiv.comp,
    S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray]
  refine Eq.trans (s2UnmateNat_comp_assoc_left (eGF.toS2Equiv.whiskerL_gray (G.comp₁ k h))
    (eKH.toS2Equiv.whiskerR_gray gf) eLR.toS2Equiv eR Φ) ?_
  symm
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_rebind_comp_left' (eLR.toS2Equiv.comp (eKH.toS2Equiv.whiskerR_gray gf))
      (eGF.toS2Equiv.whiskerL_gray (G.comp₁ k h)) _ _ eR _)) ?_
  refine congrArg ((G.hom a e).vcomp _) (congrArg (s2UnmateNat _ eR) ?_)
  repeat erw [(G.hom a e).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-- Reassociating `eML.comp ((grayOmegaRAdjEquiv G eHG eKHG_R) ▷ f)` on the left of `s2UnmateNat`
to `(grayOmegaLAdjEquiv G eKHG_R eML).comp ((eHG ◁ k) ▷ f)`. -/
theorem s2UnmateNat_grayAssocR_m1 (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {hg : G.Hom₁ b d} {khg : G.Hom₁ b e} {khgf : G.Hom₁ a e}
    (eHG : S2AdjEquiv (G.hom b d) (G.comp₁ h g) hg)
    (eKHG : S2AdjEquiv (G.hom b e) (G.comp₁ k hg) khg)
    (eML : S2AdjEquiv (G.hom a e) (G.comp₁ khg f) khgf)
    {x' z' : G.Hom₁ a e} (eR : S2Equiv (G.hom a e) x' z')
    {p : G.Hom₂ (G.comp₁ (G.comp₁ k (G.comp₁ h g)) f) x'} {q : G.Hom₂ khgf z'}
    (Φ : G.Hom₃ ((G.hom a e).comp₁ q (eML.comp ((grayOmegaRAdjEquiv G eHG eKHG).whiskerR_gray f)).to)
      ((G.hom a e).comp₁ eR.to p)) :
    s2UnmateNat (eML.comp ((grayOmegaRAdjEquiv G eHG eKHG).whiskerR_gray f)).toS2Equiv eR Φ =
      (G.hom a e).vcomp ((G.hom a e).eqToHom₂ (by
          dsimp only [grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          rw [G.whiskerR₂_comp, (G.hom a e).assoc₁]))
        (s2UnmateNat ((grayOmegaLAdjEquiv G eKHG eML).comp ((eHG.whiskerL_gray k).whiskerR_gray f)).toS2Equiv eR
          ((G.hom a e).vcomp Φ ((G.hom a e).eqToHom₂ (by
            dsimp only [grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
              S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
              S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
              S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            simp only [G.interSrc_id_right, G.interSrc_id_left, G.whiskerR₂_comp, (G.hom a e).assoc₁])))) := by
  dsimp only [grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
    S2AdjEquiv.rebind, S2AdjEquiv.comp, S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray]
  refine Eq.trans (s2UnmateNat_comp_congr_left_inner eML.toS2Equiv
    (((eKHG.toS2Equiv.comp (eHG.toS2Equiv.whiskerL_gray k)).rebind _ rfl).whiskerR_gray f)
    ((eKHG.toS2Equiv.comp (eHG.toS2Equiv.whiskerL_gray k)).whiskerR_gray f)
    (by dsimp only [S2Equiv.whiskerR_gray, S2Equiv.rebind, S2Equiv.comp]; rw [G.interSrc_id_left]; rfl) rfl
    (s2Equiv_whiskerR_rebind_εInv' _ _ f) eR _) ?_
  erw [s2_eqToHom₂_self, (G.hom a e).id_vcomp]
  refine Eq.trans (s2UnmateNat_comp_congr_left_inner eML.toS2Equiv
    ((eKHG.toS2Equiv.comp (eHG.toS2Equiv.whiskerL_gray k)).whiskerR_gray f)
    ((eKHG.toS2Equiv.whiskerR_gray f).comp ((eHG.toS2Equiv.whiskerL_gray k).whiskerR_gray f))
    (G.whiskerR₂_comp eKHG.to (G.whiskerL₂ k eHG.to) f)
    (G.whiskerR₂_comp (G.whiskerL₂ k eHG.inv) eKHG.inv f)
    (s2Equiv_whiskerR_comp_εInv' eKHG.toS2Equiv (eHG.toS2Equiv.whiskerL_gray k) f) eR _) ?_
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_comp_assoc_left ((eHG.toS2Equiv.whiskerL_gray k).whiskerR_gray f)
      (eKHG.toS2Equiv.whiskerR_gray f) eML.toS2Equiv eR _)) ?_
  symm
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_rebind_comp_left' (eML.toS2Equiv.comp (eKHG.toS2Equiv.whiskerR_gray f))
      ((eHG.toS2Equiv.whiskerL_gray k).whiskerR_gray f) _ _ eR _)) ?_
  refine Eq.trans ?_ (Strict2Cat.vcomp_eqToHom₂_assoc (G.hom a e) _ _ _).symm
  refine congrArg ((G.hom a e).vcomp _) (congrArg (s2UnmateNat _ eR) ?_)
  repeat erw [(G.hom a e).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]

/-- Reassociating `(grayOmegaRAdjEquiv G eHGF_L eMR).comp ((eHG ▷ f) ◁ k)` on the left of `s2UnmateNat`
to `eMR.comp ((grayOmegaLAdjEquiv G eHG eHGF_L) ◁ k)`. -/
theorem s2UnmateNat_grayAssocR_m2 (G : GrayCategory) {a b c d e : G.Obj}
    {k : G.Hom₁ d e} {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {hg : G.Hom₁ b d} {hgf : G.Hom₁ a d} {khgf : G.Hom₁ a e}
    (eHG : S2AdjEquiv (G.hom b d) (G.comp₁ h g) hg)
    (eHGF : S2AdjEquiv (G.hom a d) (G.comp₁ hg f) hgf)
    (eMR : S2AdjEquiv (G.hom a e) (G.comp₁ k hgf) khgf)
    {x' z' : G.Hom₁ a e} (eR : S2Equiv (G.hom a e) x' z')
    {p : G.Hom₂ (G.comp₁ k (G.comp₁ (G.comp₁ h g) f)) x'} {q : G.Hom₂ khgf z'}
    (Φ : G.Hom₃ ((G.hom a e).comp₁ q
        ((grayOmegaRAdjEquiv G eHGF eMR).comp ((eHG.whiskerR_gray f).whiskerL_gray k)).to)
      ((G.hom a e).comp₁ eR.to p)) :
    s2UnmateNat ((grayOmegaRAdjEquiv G eHGF eMR).comp ((eHG.whiskerR_gray f).whiskerL_gray k)).toS2Equiv eR Φ =
      (G.hom a e).vcomp ((G.hom a e).eqToHom₂ (by
          dsimp only [grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
            S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
            S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
            S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
          rw [G.whiskerL₂_comp, (G.hom a e).assoc₁]))
        (s2UnmateNat (eMR.comp ((grayOmegaLAdjEquiv G eHG eHGF).whiskerL_gray k)).toS2Equiv eR
          ((G.hom a e).vcomp Φ ((G.hom a e).eqToHom₂ (by
            dsimp only [grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
              S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
              S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
              S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
            simp only [G.interSrc_id_left, G.interSrc_id_right, G.whiskerL₂_comp, (G.hom a e).assoc₁])))) := by
  dsimp only [grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
    S2AdjEquiv.rebind, S2AdjEquiv.comp, S2AdjEquiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray]
  refine Eq.trans (s2UnmateNat_rebind_comp_left' (eMR.toS2Equiv.comp (eHGF.toS2Equiv.whiskerL_gray k))
    ((eHG.toS2Equiv.whiskerR_gray f).whiskerL_gray k) _ _ eR _) ?_
  symm
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_comp_congr_left_inner eMR.toS2Equiv
      (((eHGF.toS2Equiv.comp (eHG.toS2Equiv.whiskerR_gray f)).rebind _ rfl).whiskerL_gray k)
      ((eHGF.toS2Equiv.comp (eHG.toS2Equiv.whiskerR_gray f)).whiskerL_gray k)
      (by dsimp only [S2Equiv.whiskerL_gray, S2Equiv.rebind, S2Equiv.comp]; rw [G.interSrc_id_right]; rfl) rfl
      (s2Equiv_whiskerL_rebind_εInv' k _ _) eR _)) ?_
  erw [s2_eqToHom₂_self, (G.hom a e).id_vcomp]
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (s2UnmateNat_comp_congr_left_inner eMR.toS2Equiv
      ((eHGF.toS2Equiv.comp (eHG.toS2Equiv.whiskerR_gray f)).whiskerL_gray k)
      ((eHGF.toS2Equiv.whiskerL_gray k).comp ((eHG.toS2Equiv.whiskerR_gray f).whiskerL_gray k))
      (G.whiskerL₂_comp k eHGF.to (G.whiskerR₂ eHG.to f))
      (G.whiskerL₂_comp k (G.whiskerR₂ eHG.inv f) eHGF.inv)
      (s2Equiv_whiskerL_comp_εInv' k eHGF.toS2Equiv (eHG.toS2Equiv.whiskerR_gray f)) eR _)) ?_
  refine Eq.trans (congrArg ((G.hom a e).vcomp _)
    (congrArg ((G.hom a e).vcomp _)
      (s2UnmateNat_comp_assoc_left ((eHG.toS2Equiv.whiskerR_gray f).whiskerL_gray k)
        (eHGF.toS2Equiv.whiskerL_gray k) eMR.toS2Equiv eR _))) ?_
  refine Eq.trans (congrArg ((G.hom a e).vcomp _) (Strict2Cat.vcomp_eqToHom₂_assoc (G.hom a e) _ _ _)) ?_
  refine (Strict2Cat.vcomp_eqToHom₂_assoc (G.hom a e) _ _ _).trans ?_
  erw [s2_eqToHom₂_self, (G.hom a e).id_vcomp]
  refine congrArg (s2UnmateNat _ eR) ?_
  repeat erw [(G.hom a e).vcomp_assoc]
  repeat erw [Strict2Cat.vcomp_eqToHom₂_eq]


end GrayAssocHelpers

/-! ## Section 2: Unmating `F.assocCohLHS k h g f` -/

section AssocCohLHS

private theorem s2_eqToHom₁_comp_symm_a (C : Strict2Cat) {x y : C.Obj} (h : x = y) :
    C.comp₁ (C.eqToHom₁ h) (C.eqToHom₁ h.symm) = C.id₁ y := by
  cases h; exact C.id_comp₁ _

private theorem trihomChiAdjEquiv_to_a {S : GPSTricategory} {G : GrayCategory}
    (F : TrihomomorphismData S G.toGPSTricategory) {a b c : S.Obj}
    (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    (trihomChiAdjEquiv F g f).to = F.χ₂ g f := rfl

private theorem gray_vcomp₃_eq_a (G : GrayCategory) {a b : G.toGPSTricategoryData.Obj}
    {f g : G.toGPSTricategoryData.Hom₁ a b}
    {α β γ : G.toGPSTricategoryData.Hom₂ f g}
    (Ψ : G.toGPSTricategoryData.Hom₃ β γ) (Φ : G.toGPSTricategoryData.Hom₃ α β) :
    G.toGPSTricategoryData.vcomp₃ Ψ Φ = (G.hom a b).vcomp Ψ Φ := rfl

private theorem gray_hcomp₃_eq_a (G : GrayCategory) {a b : G.toGPSTricategoryData.Obj}
    {f g h : G.toGPSTricategoryData.Hom₁ a b}
    {β₁ β₂ : G.toGPSTricategoryData.Hom₂ g h} {α₁ α₂ : G.toGPSTricategoryData.Hom₂ f g}
    (Ψ : G.toGPSTricategoryData.Hom₃ β₁ β₂) (Φ : G.toGPSTricategoryData.Hom₃ α₁ α₂) :
    G.toGPSTricategoryData.hcomp₃ Ψ Φ = (G.hom a b).hcomp Ψ Φ := rfl

private theorem gray_id₃_eq_a (G : GrayCategory) {a b : G.toGPSTricategoryData.Obj}
    {f g : G.toGPSTricategoryData.Hom₁ a b}
    (α : G.toGPSTricategoryData.Hom₂ f g) :
    G.toGPSTricategoryData.id₃ α = (G.hom a b).id₂ α := rfl

private theorem gray_assocHom_eq_a (G : GrayCategory) {a b : G.toGPSTricategory.Obj}
    {f g h k : G.toGPSTricategory.Hom₁ a b}
    (γ : G.toGPSTricategory.Hom₂ h k) (β : G.toGPSTricategory.Hom₂ g h) (α : G.toGPSTricategory.Hom₂ f g) :
    (G.toGPSTricategory.hom a b).assocHom γ β α = (G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ γ β α) := rfl

private theorem gray_assocInv_eq_a (G : GrayCategory) {a b : G.toGPSTricategory.Obj}
    {f g h k : G.toGPSTricategory.Hom₁ a b}
    (γ : G.toGPSTricategory.Hom₂ h k) (β : G.toGPSTricategory.Hom₂ g h) (α : G.toGPSTricategory.Hom₂ f g) :
    (G.toGPSTricategory.hom a b).assocInv γ β α = (G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ γ β α).symm := rfl

private theorem gray_assocEquiv_natHom_eq_a (G : GrayCategory) {a b c d : G.toGPSTricategory.Obj}
    {h₁ h₂ : G.toGPSTricategory.Hom₁ c d} {g₁ g₂ : G.toGPSTricategory.Hom₁ b c} {f₁ f₂ : G.toGPSTricategory.Hom₁ a b}
    (γ : G.toGPSTricategory.Hom₂ h₁ h₂) (β : G.toGPSTricategory.Hom₂ g₁ g₂) (α : G.toGPSTricategory.Hom₂ f₁ f₂) :
    (G.toGPSTricategory.assoc a b c d).toFun.natHom
      (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α) =
      (G.hom a d).eqToHom₂ (G.assoc_homEq γ β α) := rfl

private theorem s2_hcomp_id_right_comp_a {C : Strict2Cat} {w x y z : C.Obj}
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

private theorem s2_hcomp_assoc_mid_a {C : Strict2Cat} {w x y z : C.Obj}
    (α : C.Hom y z) {g₁ g₂ : C.Hom x y} (Ψ : C.Hom2 g₁ g₂) (β : C.Hom w x) :
    C.hcomp (C.hcomp (C.id₂ α) Ψ) (C.id₂ β) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ α g₂ β).symm)
        (C.vcomp (C.hcomp (C.id₂ α) (C.hcomp Ψ (C.id₂ β)))
          (C.eqToHom₂ (C.assoc₁ α g₁ β))) := by
  have h := s2_assoc_nat C (C.id₂ α) Ψ (C.id₂ β)
  have h' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ α g₂ β).symm)) h
  rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h'
  exact h'

private theorem s2_hcomp_id_left_comp_a {C : Strict2Cat} {w x y z : C.Obj}
    (α : C.Hom y z) (β : C.Hom x y) {g₁ g₂ : C.Hom w x} (Ψ : C.Hom2 g₁ g₂) :
    C.hcomp (C.id₂ α) (C.hcomp (C.id₂ β) Ψ) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ α β g₂))
        (C.vcomp (C.hcomp (C.id₂ (C.comp₁ α β)) Ψ)
          (C.eqToHom₂ (C.assoc₁ α β g₁).symm)) := by
  rw [← C.hcomp_id α β]
  have h := s2_assoc_nat C (C.id₂ α) (C.id₂ β) Ψ
  have h' := congrArg (fun t => C.vcomp t (C.eqToHom₂ (C.assoc₁ α β g₁).symm)) h
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id] at h'
  exact h'.symm

private theorem s2_hcomp_id_right_eq_a {C : Strict2Cat} {x y z : C.Obj}
    {g₁ g₂ : C.Hom y z} (Ψ : C.Hom2 g₁ g₂) {f₁ f₂ : C.Hom x y} (h : f₁ = f₂) :
    C.hcomp Ψ (C.id₂ f₁) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ g₂) h.symm))
        (C.vcomp (C.hcomp Ψ (C.id₂ f₂))
          (C.eqToHom₂ (congrArg (C.comp₁ g₁) h))) := by
  cases h; simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]

private theorem s2_hcomp_id_left_eq_a {C : Strict2Cat} {x y z : C.Obj}
    {g₁ g₂ : C.Hom y z} (h : g₁ = g₂) {f₁ f₂ : C.Hom x y} (Ψ : C.Hom2 f₁ f₂) :
    C.hcomp (C.id₂ g₁) Ψ =
      C.vcomp (C.eqToHom₂ (congrArg (fun u => C.comp₁ u f₂) h.symm))
        (C.vcomp (C.hcomp (C.id₂ g₂) Ψ)
          (C.eqToHom₂ (congrArg (fun u => C.comp₁ u f₁) h))) := by
  cases h; simp only [s2_eqToHom₂_self, C.id_vcomp, C.vcomp_id]

/-- In `G.toGPSTricategory`, `comp₃ (id₃ β) (mapIdInv (g, f))` is an `eqToHom₂`. -/
private theorem gray_comp₃_id_mapIdInv_isEqToHom₂ (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} (β : G.Hom₂ h₁ h₂) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    ∃ hEq, G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ β)
        ((G.toGPSTricategory.comp a b c).mapIdInv (g, f)) =
      (G.hom a d).eqToHom₂ hEq := by
  rw [gray_compMapIdInv_eq, gray_comp₃_id₃_left_eq, G.whiskerL₃_eqToHom₂, s2_eqToHom₂_hcomp_id_left]
  exact ⟨_, rfl⟩

/-- In `G.toGPSTricategory`, `comp₃ (mapIdHom (h, g)) (id₃ α)` is an `eqToHom₂`. -/
private theorem gray_comp₃_mapIdHom_id_isEqToHom₂ (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂) :
    ∃ hEq, G.toGPSTricategory.comp₃ ((G.toGPSTricategory.comp b c d).mapIdHom (h, g))
        (G.toGPSTricategory.id₃ α) =
      (G.hom a d).eqToHom₂ hEq := by
  rw [gray_compMapIdHom_eq, gray_comp₃_id₃_right_eq, G.whiskerR₃_eqToHom₂, s2_eqToHom₂_hcomp_id_right]
  exact ⟨_, rfl⟩

private theorem gray_assoc₂_eq_a (G : GrayCategory) {a b c d : G.Obj}
    (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    G.toGPSTricategory.assoc₂ h g f = (G.hom a d).eqToHom₁ (G.assoc₁ h g f) := rfl

/-- Target reassociation equality for `F.assocCohTgt k h g f` in a Gray category. -/
theorem gray_assocCohTgt_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    F.assocCohTgt k h g f =
      (G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayAssocRRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).to
        ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f))))
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))) := by
  dsimp only [TrihomomorphismPre.assocCohTgt, grayAssocRRAdjEquiv,
    S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.toS2Equiv, GPSTricategoryData.pentTgt]
  rw [gray_assoc₂_eq_a, gray_assoc₂_eq_a]
  dsimp only [GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₁, GPSTricategoryData.vcomp₂,
    GPSTricategoryData.comp₂, GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
  simp only [trihomChiAdjEquiv_to_a, G.interSrc_id_left, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]

/-- Abstract `Strict2Cat` paste-matching lemma for `F.assocCohLHS`:
given 3-cells `ω₁`, `ψInt`, `ω₂` sandwiched by `eqToHom₂`s, matches the raw 3-step chain
against the nested `s2VPaste` form. -/
private theorem s2_assocCohLHS_paste_match {C : Strict2Cat}
    {x₀ x₁ x₂ x₃ x₃' x₄ x₆ : C.Obj}
    {a₁ : C.Hom x₀ x₁} {q₂ : C.Hom x₄ x₆} {eLR : C.Hom x₃ x₄}
    {c₁ : C.Hom x₀ x₂} {gL : C.Hom x₁ x₃'}
    {ω₁_s ω₁_t : C.Hom x₂ x₄} (ω₁ : C.Hom2 ω₁_s ω₁_t)
    {int_s int_t : C.Hom x₁ x₃} (ψInt : C.Hom2 int_s int_t)
    {ω₂_s ω₂_t : C.Hom x₃' x₆} (ω₂ : C.Hom2 ω₂_s ω₂_t)
    {u₀ u₁₁ : C.Hom x₀ x₆}
    (h1 : C.comp₁ ω₂_t (C.comp₁ gL a₁) = u₁₁)
    (h2 : C.comp₁ q₂ (C.comp₁ eLR (C.comp₁ int_t a₁)) = C.comp₁ ω₂_s (C.comp₁ gL a₁))
    (h3 : C.comp₁ q₂ (C.comp₁ ω₁_t c₁) = C.comp₁ q₂ (C.comp₁ eLR (C.comp₁ int_s a₁)))
    (h4 : u₀ = C.comp₁ q₂ (C.comp₁ ω₁_s c₁))
    (hA1 : C.comp₁ (C.comp₁ (C.comp₁ ω₂_t gL) (C.id₁ x₁)) a₁ = u₁₁)
    (hA2 : C.comp₁ (C.comp₁ q₂ (C.comp₁ eLR int_t)) a₁ = C.comp₁ (C.comp₁ (C.comp₁ ω₂_s gL) (C.id₁ x₁)) a₁)
    (hA3 : C.comp₁ q₂ (C.comp₁ ω₁_t c₁) = C.comp₁ (C.comp₁ q₂ (C.comp₁ eLR int_s)) a₁)
    (hA4 : u₀ = C.comp₁ q₂ (C.comp₁ ω₁_s c₁)) :
    C.vcomp (C.eqToHom₂ h1)
      (C.vcomp (C.hcomp ω₂ (C.id₂ (C.comp₁ gL a₁)))
        (C.vcomp (C.eqToHom₂ h2)
          (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp (C.id₂ eLR) (C.hcomp ψInt (C.id₂ a₁))))
            (C.vcomp (C.eqToHom₂ h3)
              (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp ω₁ (C.id₂ c₁)))
                (C.eqToHom₂ h4)))))) =
    C.vcomp (C.eqToHom₂ hA1)
      (C.vcomp (C.hcomp (C.hcomp (C.hcomp ω₂ (C.id₂ gL)) (C.id₂ (C.id₁ x₁))) (C.id₂ a₁))
        (C.vcomp (C.eqToHom₂ hA2)
          (C.vcomp (C.hcomp (C.hcomp (C.id₂ q₂) (C.hcomp (C.id₂ eLR) ψInt)) (C.id₂ a₁))
            (C.vcomp (C.eqToHom₂ hA3)
              (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp ω₁ (C.id₂ c₁)))
                (C.eqToHom₂ hA4)))))) := by
  simp only [s2_hcomp_id_right_comp_a, s2_hcomp_assoc_mid_a,
    s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [s2_hcomp_id_right_eq_a (C := C) ω₂ (congrArg (fun u => C.comp₁ u a₁) (C.comp₁_id gL)).symm]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

private theorem s2_eq_eqToHom₂_exists {C : Strict2Cat} {X Y : C.Obj} {f g : C.Hom X Y}
    {α : C.Hom2 f g} {h : f = g} (hα : α = C.eqToHom₂ h) : ∃ h', α = C.eqToHom₂ h' := ⟨h, hα⟩

private theorem s2_vcomp_sandwich_eqToHom₂ {C : Strict2Cat} {X Y : C.Obj}
    {f g h c₁ c₂ : C.Hom X Y} (core : C.Hom2 c₁ c₂)
    (h1 : c₂ = h) (h2 : g = c₁) (h3 : f = g) :
    C.vcomp (C.vcomp (C.eqToHom₂ h1) (C.vcomp core (C.eqToHom₂ h2))) (C.eqToHom₂ h3) =
      C.vcomp (C.eqToHom₂ h1) (C.vcomp core (C.eqToHom₂ (h3.trans h2))) := by
  rw [C.vcomp_assoc, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

private theorem s2HPaste_eqToHom₂_left {C : Strict2Cat} {x y z x' y' z' : C.Obj}
    (e₁ : S2Equiv C x y) (e₂ : S2Equiv C y z)
    (d₁ : S2Equiv C x' y') (d₂ : S2Equiv C y' z')
    {p : C.Hom x x'} {m : C.Hom y y'} {q : C.Hom z z'}
    {cTgt : C.Hom y z'} (core : C.Hom2 (C.comp₁ q e₂.to) cTgt)
    {h₁ : C.comp₁ m e₁.to = C.comp₁ d₁.to p}
    {hA : cTgt = C.comp₁ d₂.to m} :
    ∃ h1 h2,
      s2HPaste e₁ e₂ d₁ d₂ (C.eqToHom₂ h₁) (C.vcomp (C.eqToHom₂ hA) core) =
        C.vcomp (C.eqToHom₂ h1) (C.vcomp (C.hcomp core (C.id₂ e₁.to)) (C.eqToHom₂ h2)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [S2Equiv.comp]; rw [hA, C.assoc₁, h₁, ← C.assoc₁]
  · dsimp only [S2Equiv.comp]; exact (C.assoc₁ q e₂.to e₁.to).symm
  · dsimp only [s2HPaste, S2Equiv.comp]
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

private theorem s2HPaste_eqToHom₂_right {C : Strict2Cat} {x y z x' y' z' : C.Obj}
    (e₁ : S2Equiv C x y) (e₂ : S2Equiv C y z)
    (d₁ : S2Equiv C x' y') (d₂ : S2Equiv C y' z')
    {p : C.Hom x x'} {m : C.Hom y y'} {q : C.Hom z z'}
    {cSrc cTgt : C.Hom x y'} (core : C.Hom2 cSrc cTgt)
    {hA : cTgt = C.comp₁ d₁.to p} {hB : C.comp₁ m e₁.to = cSrc}
    {h₂ : C.comp₁ q e₂.to = C.comp₁ d₂.to m} :
    ∃ h1 h2,
      s2HPaste e₁ e₂ d₁ d₂ (C.vcomp (C.eqToHom₂ hA) (C.vcomp core (C.eqToHom₂ hB))) (C.eqToHom₂ h₂) =
        C.vcomp (C.eqToHom₂ h1) (C.vcomp (C.hcomp (C.id₂ d₂.to) core) (C.eqToHom₂ h2)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [S2Equiv.comp]; rw [hA, C.assoc₁]
  · dsimp only [S2Equiv.comp]; rw [← C.assoc₁, h₂, C.assoc₁, hB]
  · dsimp only [s2HPaste, S2Equiv.comp]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Layer `p5` of `F.assocCohLHS` is an `eqToHom₂` in a Gray category. -/
private theorem gray_assocCohLHS_p5_isEqToHom₂ (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    ∃ hEq,
      G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
        (G.toGPSTricategory.vcomp₃
          (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
            (G.toGPSTricategory.vcomp₃
              ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
                (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f)))
                (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f)))
                (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
              (G.toGPSTricategory.vcomp₃
                (G.toGPSTricategory.hcomp₃
                  (G.toGPSTricategory.vcomp₃
                    ((G.toGPSTricategory.assoc (F.mapObj a) (F.mapObj c) (F.mapObj d) (F.mapObj e)).toFun.natHom
                      (a := ((F.F₁ k, F.F₁ h), G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f)))
                      (b := ((F.F₁ k, F.F₁ h), F.F₁ (S.comp₁ g f)))
                      ((G.toGPSTricategory.id₂ (F.F₁ k), G.toGPSTricategory.id₂ (F.F₁ h)), F.χ₂ g f))
                    (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
                      (G.toGPSTricategory.comp₃ ((G.toGPSTricategory.comp (F.mapObj c) (F.mapObj d) (F.mapObj e)).mapIdHom (F.F₁ k, F.F₁ h))
                        (G.toGPSTricategory.id₃ (F.χ₂ g f)))))
                  (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
                ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv
                  (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
                  (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
                  (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))))
          ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
            (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
            (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
            (G.toGPSTricategory.vcomp₂
              (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
              (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))) =
      (G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂ hEq := by
  obtain ⟨_, hIdHom⟩ := gray_comp₃_mapIdHom_id_isEqToHom₂ G (F.F₁ k) (F.F₁ h) (F.χ₂ g f)
  have hNatR := gray_assocEquiv_natHom_eq_a G (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f)
  rw [hIdHom, hNatR]
  simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a]
  erw [s2_eqToHom₂_hcomp_id_left, gray_vcomp₃_eq_a, Strict2Cat.vcomp_eqToHom₂_eq]
  rw [s2_eqToHom₂_hcomp_id_right, Strict2Cat.vcomp_eqToHom₂_eq, Strict2Cat.vcomp_eqToHom₂_eq,
      s2_eqToHom₂_hcomp_id_left, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_hcomp_id_left]
  exact s2_eq_eqToHom₂_exists rfl

/-- Layer `p4` of `F.assocCohLHS` reduces to `hcomp (F.ωHom k h (S.comp₁ g f)) (id₂ (comp₁ eGF_L.to a₁))`
conjugated by `eqToHom₂`s. -/
private theorem gray_assocCohLHS_p4_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eGF_L := eGF.whiskerL_gray (G.comp₁ (F.F₁ k) (F.F₁ h))
    let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
    ∃ h1 h2,
      G.toGPSTricategory.vcomp₃
        ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom (F.χ₂ k (S.comp₁ h (S.comp₁ g f)))
          (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
            (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
          (G.toGPSTricategory.vcomp₂
            (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
            (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
        (G.toGPSTricategory.hcomp₃ (F.ωHom k h (S.comp₁ g f))
          (G.toGPSTricategory.id₃ (G.toGPSTricategory.vcomp₂
            (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
            (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (F.ωHom k h (S.comp₁ g f)) (C.id₂ (C.comp₁ eGF_L.to a₁)))
          (C.eqToHom₂ h2)) := by
  intro C eGF eGF_L a₁
  have hGF_L_eq : G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f) = eGF_L.to := by
    dsimp only [eGF_L, eGF, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₂, GPSTricategoryData.id₂,
      Bicategory.ofStrict2Cat]
    rw [trihomChiAdjEquiv_to_a, G.interSrc_id_left]
  have hGF_L_a1 : G.toGPSTricategory.vcomp₂
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
      (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)) =
      C.comp₁ eGF_L.to a₁ :=
    congr (congrArg C.comp₁ hGF_L_eq) (gray_assoc₂_eq_a G (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
  simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a]
  rw [s2_hcomp_id_right_eq_a (C := G.hom (F.mapObj a) (F.mapObj e)) (F.ωHom k h (S.comp₁ g f)) hGF_L_a1]
  simp only [Strict2Cat.vcomp_eqToHom₂_assoc]
  refine ⟨?_, ?_, rfl⟩
  · dsimp only [TrihomomorphismData.ωTgt]
    rw [hGF_L_a1, C.assoc₁]
  · exact congrArg (C.comp₁ _) hGF_L_a1

/-- Layer `p3` of `F.assocCohLHS` reduces to `hcomp (id₂ q₂) (hcomp (id₂ eLR) (hcomp (G.interInv eKH.to eGF.to) (id₂ a₁)))`
conjugated by `eqToHom₂`s. -/
private theorem gray_assocCohLHS_p3_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
    let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
    let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
    ∃ h1 h2,
      G.toGPSTricategory.vcomp₃
        ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv q₂
          (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))
            (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f)))))
          (G.toGPSTricategory.vcomp₂
            (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
            (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
        (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ q₂)
          (G.toGPSTricategory.vcomp₃
            ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))
              (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f))))
              (G.toGPSTricategory.vcomp₂
                (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
                (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
            (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ (S.comp₁ k h) (S.comp₁ g f)))
              (G.toGPSTricategory.vcomp₃
                ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
                  (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f))))
                  (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
                  (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
                (G.toGPSTricategory.vcomp₃
                  (G.toGPSTricategory.hcomp₃
                    (G.toGPSTricategory.comp2NatL (F.χ₂ g f) (F.χ₂ g f) (F.χ₂ k h)
                      (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f)))
                      (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f)))
                      (G.toGPSTricategory.vcomp₃
                        ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj c)).leftUnitorInv (F.χ₂ g f))
                        ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj c)).rightUnitorHom (F.χ₂ g f))))
                    (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
                  (G.toGPSTricategory.vcomp₃
                    ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv
                      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
                      (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f))))
                      (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
                    (G.toGPSTricategory.vcomp₃
                      (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f)))
                        (G.toGPSTricategory.vcomp₃
                          (G.toGPSTricategory.hcomp₃
                            (G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ (F.χ₂ k h))
                              ((G.toGPSTricategory.comp (F.mapObj a) (F.mapObj b) (F.mapObj c)).mapIdInv (F.F₁ g, F.F₁ f)))
                            (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
                          ((G.toGPSTricategory.assoc (F.mapObj a) (F.mapObj b) (F.mapObj c) (F.mapObj e)).toFun.natHom
                            (a := ((G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h), F.F₁ g), F.F₁ f))
                            (b := ((F.F₁ (S.comp₁ k h), F.F₁ g), F.F₁ f))
                            ((F.χ₂ k h, G.toGPSTricategory.id₂ (F.F₁ g)), G.toGPSTricategory.id₂ (F.F₁ f)))))
                      ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
                        (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
                        (G.toGPSTricategory.assoc₂ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f))
                        (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))))))))))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp (C.id₂ eLR.to) (C.hcomp (G.interInv eKH.to eGF.to) (C.id₂ a₁))))
          (C.eqToHom₂ h2)) := by
  intro C eKH eGF eLR a₁ q₂
  obtain ⟨_, hIdInv⟩ := gray_comp₃_id_mapIdInv_isEqToHom₂ G (F.χ₂ k h) (F.F₁ g) (F.F₁ f)
  have hNatL := gray_assocEquiv_natHom_eq_a G (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f))
  have hComp2Nat := gray_comp2NatL_interInv_eq G (F.χ₂ k h) (F.χ₂ g f)
  rw [hIdInv, hNatL, hComp2Nat]
  simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a]
  erw [gray_vcomp₃_eq_a, s2_eqToHom₂_hcomp_id_right, Strict2Cat.vcomp_eqToHom₂_eq]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  refine ⟨?_, ?_, rfl⟩
  · rw [gray_assoc₂_eq_a]
    dsimp only [C, eKH, eGF, eLR, a₁, q₂, GrayCore.interSrc,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GPSTricategoryData.vcomp₂,
      GPSTricategoryData.comp₂, GPSTricategoryData.id₂,
      Bicategory.ofStrict2Cat]
    simp only [trihomChiAdjEquiv_to_a, G.interSrc_id_left, G.interSrc_id_right,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  · rw [gray_assoc₂_eq_a]
    dsimp only [C, eKH, eGF, eLR, a₁, q₂, GrayCore.interTgt,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GPSTricategoryData.vcomp₂,
      GPSTricategoryData.comp₂, GPSTricategoryData.id₂,
      Bicategory.ofStrict2Cat]
    simp only [trihomChiAdjEquiv_to_a, G.interSrc_id_left, G.interSrc_id_right,
      G.whiskerR_comp₂, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]

/-- Layer `p2` of `F.assocCohLHS` reduces to `hcomp (id₂ q₂) (hcomp (F.ωHom (S.comp₁ k h) g f) (id₂ eKH_RR.to))`
conjugated by `eqToHom₂`s. -/
private theorem gray_assocCohLHS_p2_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKH_RR := (eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f)
    let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
    let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
    ∃ h1 h2,
      G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ q₂)
        (G.toGPSTricategory.vcomp₃
          ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))
            (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
              (G.toGPSTricategory.assoc₂ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f)))
            (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))))
          (G.toGPSTricategory.vcomp₃
            (G.toGPSTricategory.hcomp₃ (F.ωHom (S.comp₁ k h) g f)
              (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f)))))
            (G.toGPSTricategory.vcomp₃
              ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv q₁
                (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ (S.comp₁ k h) g) f)
                  (G.toGPSTricategory.comp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.id₂ (F.F₁ f))))
                (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))))
              (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ q₁)
                ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv
                  (F.χ₂ (S.comp₁ (S.comp₁ k h) g) f)
                  (G.toGPSTricategory.comp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.id₂ (F.F₁ f)))
                  (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f)))))))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp (F.ωHom (S.comp₁ k h) g f) (C.id₂ eKH_RR.to)))
          (C.eqToHom₂ h2)) := by
  intro C eKH eKH_RR q₁ q₂
  have hKH_RR_eq : G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f)) = eKH_RR.to := by
    dsimp only [eKH_RR, eKH, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GPSTricategoryData.comp₂, GPSTricategoryData.id₂,
      Bicategory.ofStrict2Cat]
    rw [trihomChiAdjEquiv_to_a, G.interSrc_id_right, G.interSrc_id_right]
  simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a]
  rw [s2_hcomp_id_right_eq_a (C := G.hom (F.mapObj a) (F.mapObj e)) (F.ωHom (S.comp₁ k h) g f) hKH_RR_eq]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
    (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  refine ⟨?_, ?_, rfl⟩
  · dsimp only [TrihomomorphismData.ωTgt]
    rw [gray_assoc₂_eq_a]
    dsimp only [C, eKH, eKH_RR, q₁, q₂, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GPSTricategoryData.vcomp₂,
      GPSTricategoryData.comp₂, GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
    simp only [trihomChiAdjEquiv_to_a, G.interSrc_id_right,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  · dsimp only [C, eKH, eKH_RR, q₁, q₂, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      TrihomomorphismData.ωSrc,
      GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
      GrayCategory.toGPSTricategoryPre, GPSTricategoryData.vcomp₂,
      GPSTricategoryData.comp₂, GPSTricategoryData.id₂, Bicategory.ofStrict2Cat]
    simp only [trihomChiAdjEquiv_to_a, G.interSrc_id_right,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]

/-- The raw `p5 • p4 • p3 • p2 • p1_assoc` body of `F.assocCohLHS` after peeling `p1_core`. -/
private def grayAssocLHS_body (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :=
    let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
    let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
    let B := G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)
    let c1 := G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c2 := G.toGPSTricategory.comp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
    let p1_assoc := B.assocHom q₂ q₁ (G.toGPSTricategory.vcomp₂ c3 (G.toGPSTricategory.vcomp₂ c2 c1))
    let p2 := G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ q₂)
      (G.toGPSTricategory.vcomp₃
        (B.assocHom (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))
          (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
            (G.toGPSTricategory.assoc₂ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f))) c1)
        (G.toGPSTricategory.vcomp₃
          (G.toGPSTricategory.hcomp₃ (F.ωHom (S.comp₁ k h) g f) (G.toGPSTricategory.id₃ c1))
          (G.toGPSTricategory.vcomp₃
            (B.assocInv q₁ (G.toGPSTricategory.vcomp₂ c3 c2) c1)
            (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ q₁) (B.assocInv c3 c2 c1)))))
    let slide1 := G.toGPSTricategory.vcomp₃
      (B.assocInv (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
        (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f))))
        (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
      (G.toGPSTricategory.vcomp₃
        (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f)))
          (G.toGPSTricategory.vcomp₃
            (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ (F.χ₂ k h)) ((G.toGPSTricategory.comp _ _ _).mapIdInv (F.F₁ g, F.F₁ f)))
              (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
            ((G.toGPSTricategory.assoc (F.mapObj a) (F.mapObj b) (F.mapObj c) (F.mapObj e)).toFun.natHom
              (a := ((G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h), F.F₁ g), F.F₁ f))
              (b := ((F.F₁ (S.comp₁ k h), F.F₁ g), F.F₁ f))
              ((F.χ₂ k h, G.toGPSTricategory.id₂ (F.F₁ g)), G.toGPSTricategory.id₂ (F.F₁ f)))))
        (B.assocHom (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ k h))) (F.χ₂ g f))
          (G.toGPSTricategory.assoc₂ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f)) c1))
    let slide2 := G.toGPSTricategory.vcomp₃
      (B.assocHom (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f))))
        (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
        (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
      (G.toGPSTricategory.vcomp₃
        (G.toGPSTricategory.hcomp₃
          (G.toGPSTricategory.comp2NatL (F.χ₂ g f) (F.χ₂ g f) (F.χ₂ k h)
            (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f))) (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f)))
            (G.toGPSTricategory.vcomp₃ ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj c)).leftUnitorInv (F.χ₂ g f))
              ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj c)).rightUnitorHom (F.χ₂ g f))))
          (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
        slide1)
    let p3 := G.toGPSTricategory.vcomp₃
      (B.assocInv q₂
        (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ k h) (S.comp₁ g f)) (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f)))))
        (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
          (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
      (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ q₂)
        (G.toGPSTricategory.vcomp₃
          (B.assocInv (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))
            (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ (S.comp₁ g f))))
            (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
              (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
          (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ (S.comp₁ k h) (S.comp₁ g f))) slide2)))
    let p4 := G.toGPSTricategory.vcomp₃
      (B.assocHom (F.χ₂ k (S.comp₁ h (S.comp₁ g f)))
        (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
          (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
          (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
      (G.toGPSTricategory.hcomp₃ (F.ωHom k h (S.comp₁ g f))
        (G.toGPSTricategory.id₃ (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
          (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))))
    let natR_fwd := G.toGPSTricategory.vcomp₃
      ((G.toGPSTricategory.assoc (F.mapObj a) (F.mapObj c) (F.mapObj d) (F.mapObj e)).toFun.natHom
        (a := ((F.F₁ k, F.F₁ h), G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f)))
        (b := ((F.F₁ k, F.F₁ h), F.F₁ (S.comp₁ g f)))
        ((G.toGPSTricategory.id₂ (F.F₁ k), G.toGPSTricategory.id₂ (F.F₁ h)), F.χ₂ g f))
      (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (G.toGPSTricategory.comp₃ ((G.toGPSTricategory.comp _ _ _).mapIdHom (F.F₁ k, F.F₁ h)) (G.toGPSTricategory.id₃ (F.χ₂ g f))))
    let p5 := G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
      (G.toGPSTricategory.vcomp₃
        (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
          (G.toGPSTricategory.vcomp₃
            (B.assocHom (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f)))
              (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (G.toGPSTricategory.comp₁ (F.F₁ g) (F.F₁ f)))
              (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))
            (G.toGPSTricategory.vcomp₃
              (G.toGPSTricategory.hcomp₃ natR_fwd (G.toGPSTricategory.id₃ (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))
              (B.assocInv (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
                (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
                (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))))))
        (B.assocHom (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
          (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
          (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h))) (F.χ₂ g f))
            (G.toGPSTricategory.assoc₂ (G.toGPSTricategory.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f)))))
    G.toGPSTricategory.vcomp₃ p5 (G.toGPSTricategory.vcomp₃ p4 (G.toGPSTricategory.vcomp₃ p3 (G.toGPSTricategory.vcomp₃ p2 p1_assoc)))

/-- Factored normal form for `grayAssocLHS_body`. -/
private theorem gray_assocCohLHS_raw_nf (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eKH_RR := (eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f)
    let eGF_L := eGF.whiskerL_gray (G.comp₁ (F.F₁ k) (F.F₁ h))
    let eGF_LL := (eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k)
    let eL' := (grayOmegaLAdjEquiv G eKHG eKHGF).comp eKH_RR
    let eR' := (grayOmegaRAdjEquiv G eHGF eKHGF_R).comp eGF_LL
    let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
    let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
    let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
    let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
    let c1 := G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c2 := G.toGPSTricategory.comp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
    ∀ (hTop : F.assocCohTgt k h g f = C.comp₁ eR'.to (C.comp₁ a₂ a₁))
      (hBot : C.comp₁ (C.comp₁ q₂ q₁) eL'.to =
        G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.vcomp₂ q₂ q₁) (G.toGPSTricategory.vcomp₂ c3 (G.toGPSTricategory.vcomp₂ c2 c1))),
    ∃ h1 h2 h3 h4,
      C.vcomp (C.eqToHom₂ hTop)
        (C.vcomp (grayAssocLHS_body S G F k h g f) (C.eqToHom₂ hBot)) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (F.ωHom k h (S.comp₁ g f)) (C.id₂ (C.comp₁ eGF_L.to a₁)))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp (C.id₂ eLR.to) (C.hcomp (G.interInv eKH.to eGF.to) (C.id₂ a₁))))
              (C.vcomp (C.eqToHom₂ h3)
                (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp (F.ωHom (S.comp₁ k h) g f) (C.id₂ eKH_RR.to)))
                  (C.eqToHom₂ h4)))))) := by
  intro C eKH eKHG eKHGF eGF eLR eHGF eKHGF_R eKH_RR eGF_L eGF_LL eL' eR' a₁ a₂ q₁ q₂ c1 c2 c3 hTop hBot
  obtain ⟨w5, hP5⟩ := gray_assocCohLHS_p5_isEqToHom₂ S G F k h g f
  obtain ⟨w4a, w4b, hP4⟩ := gray_assocCohLHS_p4_eq S G F k h g f
  obtain ⟨w3a, w3b, hP3⟩ := gray_assocCohLHS_p3_eq S G F k h g f
  obtain ⟨w2a, w2b, hP2⟩ := gray_assocCohLHS_p2_eq S G F k h g f
  refine ⟨w4a.trans (w5.trans hTop), w3a.trans w4b, w2a.trans w3b, (hBot.trans (C.assoc₁ _ _ _)).trans w2b, ?_⟩
  dsimp only [grayAssocLHS_body, q₁, q₂]
  rw [hP5, hP4, hP3, hP2]
  dsimp only [C]
  simp only [gray_vcomp₃_eq_a]
  simp only [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  rfl

/-- The 3-layer `s2VPaste` normal form for `F.assocCohLHS` after peeling `p1_core`. -/
private def grayAssocLHS_Φ_all (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL' := (grayOmegaLAdjEquiv G eKHG eKHGF).comp ((eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f))
    let eR' := (grayOmegaRAdjEquiv G eHGF eKHGF_R).comp ((eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k))
    let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
    let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
    let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
    let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
    C.Hom2 (C.comp₁ (C.comp₁ q₂ q₁) eL'.to) (C.comp₁ eR'.to (C.comp₁ a₂ a₁)) :=
  let C := G.hom (F.mapObj a) (F.mapObj e)
  let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
  let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
  let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
  let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
  let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
  let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
  let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
  let eKH_RR := (eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f)
  let eKH_R := eKH.whiskerR_gray (G.comp₁ (F.F₁ g) (F.F₁ f))
  let eOmL1 := grayOmegaLAdjEquiv G eKHG eKHGF
  let eOmR1 := grayOmegaRAdjEquiv G eGF eLR
  let eM1 := eOmR1.comp eKH_R
  let eM1' := eLR.comp ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R)
  let eGF_L := eGF.whiskerL_gray (G.comp₁ (F.F₁ k) (F.F₁ h))
  let eGF_LL := (eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k)
  let eM2' := eLR.comp ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L)
  let eOmL2 := grayOmegaLAdjEquiv G eKH eLR
  let eOmR2 := grayOmegaRAdjEquiv G eHGF eKHGF_R
  let eM2 := eOmL2.comp eGF_L
  let eL' := eOmL1.comp eKH_RR
  let eR' := eOmR2.comp eGF_LL
  let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
  let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
  let a1_mid := C.eqToHom₁ (G.assoc₁ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f))
  let a2_mid := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
  let idM := C.id₁ (G.comp₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (G.comp₁ (F.F₁ g) (F.F₁ f)))
  let idM_tgt := C.id₁ (G.comp₁ (F.F₁ (S.comp₁ k h)) (F.F₁ (S.comp₁ g f)))
  let idLR := C.id₁ (F.F₁ (S.comp₁ (S.comp₁ k h) (S.comp₁ g f)))
  let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
  let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
  let Φ_1a : C.Hom2 (C.comp₁ a1_mid eKH_RR.to) (C.comp₁ eKH_R.to a₁) :=
    C.eqToHom₂ (G.whiskerR_comp₂ eKH.to (F.F₁ g) (F.F₁ f))
  let Φ_1b : C.Hom2 (C.comp₁ q₁ eOmL1.to) (C.comp₁ eOmR1.to a1_mid) :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom (S.comp₁ k h) g f)
  let Φ_L1 : C.Hom2 (C.comp₁ q₁ eL'.to) (C.comp₁ eM1.to a₁) :=
    s2HPaste eKH_RR.toS2Equiv eOmL1.toS2Equiv eKH_R.toS2Equiv eOmR1.toS2Equiv Φ_1a Φ_1b
  let Φ_2a : C.Hom2 (C.comp₁ idM_tgt ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R).to)
      (C.comp₁ ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L).to idM) :=
    C.vcomp (C.eqToHom₂ (C.comp₁_id (G.interSrc eKH.to eGF.to)).symm)
      (C.vcomp (G.interInv eKH.to eGF.to) (C.eqToHom₂ (C.id_comp₁ (G.interTgt eKH.to eGF.to))))
  let Φ_2b : C.Hom2 (C.comp₁ idLR eLR.to) (C.comp₁ eLR.to idM_tgt) :=
    C.eqToHom₂ ((C.id_comp₁ eLR.to).trans (C.comp₁_id eLR.to).symm)
  let Φ_L2_raw : C.Hom2 (C.comp₁ idLR eM1'.to) (C.comp₁ eM2'.to idM) :=
    s2HPaste ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R).toS2Equiv eLR.toS2Equiv
      ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L).toS2Equiv eLR.toS2Equiv Φ_2a Φ_2b
  have hM1_eq : eM1.to = eM1'.to := by
    dsimp only [eM1, eM1', eOmR1, eKH_R, grayOmegaRAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    rw [G.interSrc_id_left, C.assoc₁]
  have hM2_eq : eM2'.to = eM2.to := by
    dsimp only [eM2', eM2, eOmL2, eGF_L, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    rw [G.interSrc_id_right, C.assoc₁]
  let Φ_L2 : C.Hom2 (C.comp₁ idLR eM1.to) (C.comp₁ eM2'.to idM) :=
    C.vcomp Φ_L2_raw (C.eqToHom₂ (congrArg (C.comp₁ idLR) hM1_eq))
  let Φ_3a : C.Hom2 (C.comp₁ a2_mid eGF_L.to) (C.comp₁ eGF_LL.to a₂) :=
    C.eqToHom₂ (G.comp_whiskerL₂ (F.F₁ k) (F.F₁ h) eGF.to)
  let Φ_3b : C.Hom2 (C.comp₁ q₂ eOmL2.to) (C.comp₁ eOmR2.to a2_mid) :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k h (S.comp₁ g f))
  let Φ_L3_raw : C.Hom2 (C.comp₁ q₂ eM2.to) (C.comp₁ eR'.to a₂) :=
    s2HPaste eGF_L.toS2Equiv eOmL2.toS2Equiv eGF_LL.toS2Equiv eOmR2.toS2Equiv Φ_3a Φ_3b
  let Φ_L3 : C.Hom2 (C.comp₁ q₂ eM2'.to) (C.comp₁ eR'.to a₂) :=
    C.vcomp Φ_L3_raw (C.eqToHom₂ (congrArg (C.comp₁ q₂) hM2_eq))
  let Φ_23 : C.Hom2 (C.comp₁ q₂ eM1.to) (C.comp₁ eR'.to a₂) :=
    C.vcomp (C.hcomp (C.id₂ eR'.to) (C.eqToHom₂ (C.comp₁_id a₂)))
      (C.vcomp (s2VPaste eM1.toS2Equiv eM2'.toS2Equiv eR'.toS2Equiv Φ_L3 Φ_L2)
        (C.hcomp (C.eqToHom₂ (C.comp₁_id q₂).symm) (C.id₂ eM1.to)))
  s2VPaste eL'.toS2Equiv eM1.toS2Equiv eR'.toS2Equiv Φ_23 Φ_L1

/-- Unmating `grayAssocLHS_Φ_all` into the 3-factor chain of `ωInv1`, `G.interInv eKH.inv eGF.inv`, `ωInv2`. -/
private theorem gray_assocCohLHS_unmate_Φ_all (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (ωInv1 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv
        (F.F₂ (S.assoc₂ (S.comp₁ k h) g f)))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).inv))
    (hω1 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom (S.comp₁ k h) g f)) = ωInv1)
    (ωInv2 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).inv
        (F.F₂ (S.assoc₂ k h (S.comp₁ g f))))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv))
    (hω2 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k h (S.comp₁ g f))) = ωInv2) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL' := (grayOmegaLAdjEquiv G eKHG eKHGF).comp ((eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f))
    let eR' := (grayOmegaRAdjEquiv G eHGF eKHGF_R).comp ((eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k))
    let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
    ∃ h1 h2 h3 h4,
      s2UnmateNat eL'.toS2Equiv eR'.toS2Equiv (grayAssocLHS_Φ_all S G F k h g f) =
        C.vcomp (C.eqToHom₂ h1)
          (C.vcomp (C.hcomp (C.id₂ a₂)
              (C.hcomp (C.id₂ (G.whiskerR₂ eKH.inv (G.comp₁ (F.F₁ g) (F.F₁ f)))) ωInv1))
            (C.vcomp (C.eqToHom₂ h2)
              (C.vcomp (C.hcomp
                  (C.hcomp (C.id₂ a₂) (C.hcomp (G.interInv eKH.inv eGF.inv) (C.id₂ eLR.inv)))
                  (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
                (C.vcomp (C.eqToHom₂ h3)
                  (C.vcomp (C.hcomp
                      (C.hcomp (C.id₂ (G.whiskerL₂ (F.F₁ k) (G.whiskerL₂ (F.F₁ h) eGF.inv))) ωInv2)
                      (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
                    (C.eqToHom₂ h4)))))) := by
  intro C eKH eKHG eKHGF eGF eLR eHGF eKHGF_R eL' eR' a₂
  let eKH_RR := (eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f)
  let eKH_R := eKH.whiskerR_gray (G.comp₁ (F.F₁ g) (F.F₁ f))
  let eOmL1 := grayOmegaLAdjEquiv G eKHG eKHGF
  let eOmR1 := grayOmegaRAdjEquiv G eGF eLR
  let eM1 := eOmR1.comp eKH_R
  let eM1' := eLR.comp ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R)
  let eGF_L := eGF.whiskerL_gray (G.comp₁ (F.F₁ k) (F.F₁ h))
  let eGF_LL := (eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k)
  let eM2' := eLR.comp ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L)
  let eOmL2 := grayOmegaLAdjEquiv G eKH eLR
  let eOmR2 := grayOmegaRAdjEquiv G eHGF eKHGF_R
  let eM2 := eOmL2.comp eGF_L
  let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
  let a1_mid := C.eqToHom₁ (G.assoc₁ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f))
  let a2_mid := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f)))
  let idM := C.id₁ (G.comp₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (G.comp₁ (F.F₁ g) (F.F₁ f)))
  let idM_tgt := C.id₁ (G.comp₁ (F.F₁ (S.comp₁ k h)) (F.F₁ (S.comp₁ g f)))
  let idLR := C.id₁ (F.F₁ (S.comp₁ (S.comp₁ k h) (S.comp₁ g f)))
  let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
  let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
  let Φ_1a : C.Hom2 (C.comp₁ a1_mid eKH_RR.to) (C.comp₁ eKH_R.to a₁) :=
    C.eqToHom₂ (G.whiskerR_comp₂ eKH.to (F.F₁ g) (F.F₁ f))
  let Φ_1b : C.Hom2 (C.comp₁ q₁ eOmL1.to) (C.comp₁ eOmR1.to a1_mid) :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom (S.comp₁ k h) g f)
  let Φ_L1 : C.Hom2 (C.comp₁ q₁ eL'.to) (C.comp₁ eM1.to a₁) :=
    s2HPaste eKH_RR.toS2Equiv eOmL1.toS2Equiv eKH_R.toS2Equiv eOmR1.toS2Equiv Φ_1a Φ_1b
  let Φ_2a : C.Hom2 (C.comp₁ idM_tgt ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R).to)
      (C.comp₁ ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L).to idM) :=
    C.vcomp (C.eqToHom₂ (C.comp₁_id (G.interSrc eKH.to eGF.to)).symm)
      (C.vcomp (G.interInv eKH.to eGF.to) (C.eqToHom₂ (C.id_comp₁ (G.interTgt eKH.to eGF.to))))
  let Φ_2b : C.Hom2 (C.comp₁ idLR eLR.to) (C.comp₁ eLR.to idM_tgt) :=
    C.eqToHom₂ ((C.id_comp₁ eLR.to).trans (C.comp₁_id eLR.to).symm)
  let Φ_L2_raw : C.Hom2 (C.comp₁ idLR eM1'.to) (C.comp₁ eM2'.to idM) :=
    s2HPaste ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R).toS2Equiv eLR.toS2Equiv
      ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L).toS2Equiv eLR.toS2Equiv Φ_2a Φ_2b
  have hM1_eq : eM1.to = eM1'.to := by
    dsimp only [eM1, eM1', eOmR1, eKH_R, grayOmegaRAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    rw [G.interSrc_id_left, C.assoc₁]
  have hM2_eq : eM2'.to = eM2.to := by
    dsimp only [eM2', eM2, eOmL2, eGF_L, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    rw [G.interSrc_id_right, C.assoc₁]
  let Φ_L2 : C.Hom2 (C.comp₁ idLR eM1.to) (C.comp₁ eM2'.to idM) :=
    C.vcomp Φ_L2_raw (C.eqToHom₂ (congrArg (C.comp₁ idLR) hM1_eq))
  let Φ_3a : C.Hom2 (C.comp₁ a2_mid eGF_L.to) (C.comp₁ eGF_LL.to a₂) :=
    C.eqToHom₂ (G.comp_whiskerL₂ (F.F₁ k) (F.F₁ h) eGF.to)
  let Φ_3b : C.Hom2 (C.comp₁ q₂ eOmL2.to) (C.comp₁ eOmR2.to a2_mid) :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k h (S.comp₁ g f))
  let Φ_L3_raw : C.Hom2 (C.comp₁ q₂ eM2.to) (C.comp₁ eR'.to a₂) :=
    s2HPaste eGF_L.toS2Equiv eOmL2.toS2Equiv eGF_LL.toS2Equiv eOmR2.toS2Equiv Φ_3a Φ_3b
  let Φ_L3 : C.Hom2 (C.comp₁ q₂ eM2'.to) (C.comp₁ eR'.to a₂) :=
    C.vcomp Φ_L3_raw (C.eqToHom₂ (congrArg (C.comp₁ q₂) hM2_eq))
  let Φ_23 : C.Hom2 (C.comp₁ q₂ eM1.to) (C.comp₁ eR'.to a₂) :=
    C.vcomp (C.hcomp (C.id₂ eR'.to) (C.eqToHom₂ (C.comp₁_id a₂)))
      (C.vcomp (s2VPaste eM1.toS2Equiv eM2'.toS2Equiv eR'.toS2Equiv Φ_L3 Φ_L2)
        (C.hcomp (C.eqToHom₂ (C.comp₁_id q₂).symm) (C.id₂ eM1.to)))
  have hUnmL1 : ∃ h1 h2, s2UnmateNat eL'.toS2Equiv eM1.toS2Equiv Φ_L1 =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ eKH_R.inv) ωInv1)
          (C.eqToHom₂ h2)) := by
    refine ⟨by
        dsimp only [C, eKH_R, eL', eKH_RR, a₁, a1_mid, S2AdjEquiv.comp, S2Equiv.comp,
          S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
        rw [← (G.hom (F.mapObj a) (F.mapObj e)).assoc₁,
            ← G.whiskerR_comp₂ eKH.inv (F.F₁ g) (F.F₁ f),
            (G.hom (F.mapObj a) (F.mapObj e)).assoc₁],
      by
        dsimp only [C, eM1, S2AdjEquiv.comp, S2Equiv.comp]
        exact (G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _, ?_⟩
    dsimp only [Φ_L1, eL', eM1, S2AdjEquiv.comp]
    rw [s2UnmateNat_hpaste,
        s2UnmateNat_eqToHom₂_whiskerRR_gray G eKH (F.F₁ g) (F.F₁ f),
        show s2UnmateNat eOmL1.toS2Equiv eOmR1.toS2Equiv Φ_1b = ωInv1 from hω1]
    dsimp only [C]
    erw [s2_eqToHom₂_hcomp_id_right, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
    rfl
  have hUnmL2 : ∃ h1 h2, s2UnmateNat eM1.toS2Equiv eM2'.toS2Equiv Φ_L2 =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (G.interInv eKH.inv eGF.inv) (C.id₂ eLR.inv))
          (C.eqToHom₂ h2)) := by
    dsimp only [Φ_L2]
    refine ⟨by
        dsimp only [C, idM, eM1, eOmR1, eKH_R, grayOmegaRAdjEquiv, GrayCore.interSrc,
          S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
          S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
        rw [(G.hom (F.mapObj a) (F.mapObj e)).id_comp₁, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁],
      by
        dsimp only [C, idLR, eM2', eGF_L, GrayCore.interTgt, S2AdjEquiv.comp, S2Equiv.comp,
          S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
        exact (G.hom (F.mapObj a) (F.mapObj e)).comp₁_id _, ?_⟩
    refine Eq.trans (s2UnmateNat_grayAssocL_m1 G eKH eGF eLR eM2'.toS2Equiv _) ?_
    refine Eq.trans (congrArg (C.vcomp _) (congrArg (s2UnmateNat eM1'.toS2Equiv eM2'.toS2Equiv)
      (a₂ := Φ_L2_raw) (by
        rw [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id]))) ?_
    dsimp only [Φ_L2_raw, eM1', eM2', S2AdjEquiv.comp]
    erw [s2UnmateNat_hpaste,
        s2UnmateNat_interInv_gray G eKH eGF,
        s2UnmateNat_id_eqToHom₂ eLR]
    dsimp only [C]
    erw [s2_hcomp_vcomp_left, s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_right]
    simp only [s2_eqToHom₂_hcomp_id_left,
      (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    erw [Strict2Cat.vcomp_eqToHom₂_assoc]
    rfl
  have hUnmL3 : ∃ h1 h2, s2UnmateNat eM2'.toS2Equiv eR'.toS2Equiv Φ_L3 =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ eGF_LL.inv) ωInv2)
          (C.eqToHom₂ h2)) := by
    dsimp only [Φ_L3]
    refine ⟨by
        dsimp only [C, eGF_LL, eGF_L, eM2', eOmL2, a₂, a2_mid, grayOmegaLAdjEquiv,
          S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
          S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
        rw [← (G.hom (F.mapObj a) (F.mapObj e)).assoc₁, ← G.comp_whiskerL₂ (F.F₁ k) (F.F₁ h) eGF.inv,
            (G.hom (F.mapObj a) (F.mapObj e)).assoc₁, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁],
      by
        dsimp only [C, eR', S2AdjEquiv.comp, S2Equiv.comp]
        exact (G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _, ?_⟩
    refine Eq.trans (s2UnmateNat_grayAssocL_m2 G eKH eGF eLR eR'.toS2Equiv _) ?_
    refine Eq.trans (congrArg (C.vcomp _) (congrArg (s2UnmateNat eM2.toS2Equiv eR'.toS2Equiv)
      (a₂ := Φ_L3_raw) (by
        rw [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.vcomp_id]))) ?_
    dsimp only [Φ_L3_raw, eM2, eR', S2AdjEquiv.comp]
    rw [s2UnmateNat_hpaste,
        s2UnmateNat_eqToHom₂_whiskerLL_gray G (F.F₁ k) (F.F₁ h) eGF,
        show s2UnmateNat eOmL2.toS2Equiv eOmR2.toS2Equiv Φ_3b = ωInv2 from hω2]
    dsimp only [C, eGF_L, eGF_LL, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, a₂, a2_mid]
    erw [s2_eqToHom₂_hcomp_id_right, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_assoc,
         Strict2Cat.vcomp_eqToHom₂_assoc]
    rfl
  have hUnm23 : ∃ h1 h2 h3, s2UnmateNat eM1.toS2Equiv eR'.toS2Equiv Φ_23 =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ a₂) (C.hcomp (G.interInv eKH.inv eGF.inv) (C.id₂ eLR.inv)))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp (C.id₂ eGF_LL.inv) ωInv2)
              (C.eqToHom₂ h3)))) := by
    obtain ⟨h2a, _, h2⟩ := hUnmL2
    obtain ⟨h3a, h3b, h3⟩ := hUnmL3
    refine ⟨by
        dsimp only [C, idM] at h2a ⊢
        rw [(G.hom (F.mapObj a) (F.mapObj e)).id_comp₁] at h2a
        exact congrArg (C.comp₁ a₂) h2a,
      by
        dsimp only [C, eM2', eGF_L, GrayCore.interTgt, S2AdjEquiv.comp, S2Equiv.comp,
          S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray] at h3a ⊢
        exact h3a,
      by
        exact h3b, ?_⟩
    dsimp only [Φ_23]
    rw [s2UnmateNat_vcomp_right eM1.toS2Equiv eR'.toS2Equiv,
        s2UnmateNat_vcomp_left eM1.toS2Equiv eR'.toS2Equiv,
        s2UnmateNat_vpaste eM1.toS2Equiv eM2' eR'.toS2Equiv Φ_L3 Φ_L2,
        h2, h3]
    dsimp only [C]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    rw [s2_hcomp_id_right_eq (G.hom (F.mapObj a) (F.mapObj e))
      ((G.hom (F.mapObj a) (F.mapObj e)).hcomp ((G.hom (F.mapObj a) (F.mapObj e)).id₂ eGF_LL.inv) ωInv2)]
    simp only [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  obtain ⟨h1a, h1b, h1⟩ := hUnmL1
  obtain ⟨h23a, h23b, h23c, h23⟩ := hUnm23
  refine ⟨by
      dsimp only [C, eKH_R, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray] at h1a ⊢
      rw [h1a, C.assoc₁],
    by
      dsimp only [C, eKH_R, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray] at h1b h23a ⊢
      rw [h23a, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁, h1b],
    by
      dsimp only [C, eGF_LL, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray] at h23b ⊢
      exact congrArg (fun w => C.comp₁ w q₁) h23b,
    by
      dsimp only [C, eGF_LL, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray] at h23c ⊢
      exact (C.assoc₁ _ _ _).symm.trans (congrArg (fun w => C.comp₁ w q₁) h23c), ?_⟩
  have hΦ_def : grayAssocLHS_Φ_all S G F k h g f =
      s2VPaste eL'.toS2Equiv eM1.toS2Equiv eR'.toS2Equiv Φ_23 Φ_L1 := rfl
  rw [hΦ_def, s2UnmateNat_vpaste eL'.toS2Equiv eM1 eR'.toS2Equiv Φ_23 Φ_L1, h1, h23]
  dsimp only [C, eKH_R, eGF_LL, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
    S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, q₁]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right]
  erw [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_left,
       s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_right]
  simp only [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Abstract `Strict2Cat` lemma expanding the 3-layer `s2VPaste` in `grayAssocLHS_Φ_all`
into the RHS of `s2_assocCohLHS_paste_match` when each layer is a single 2-cell sandwiched
by `eqToHom₂`s. -/
private theorem s2_assocCohLHS_vpaste_eval {C : Strict2Cat}
    {x₀ x₁ x₂ x₃ x₃' x₄' x₄ x₅ x₆ : C.Obj}
    (eL' : S2Equiv C x₀ x₄') (eM1 eM2' : S2Equiv C x₁ x₄) (eR' : S2Equiv C x₅ x₆)
    {a₁ : C.Hom x₀ x₁} {a₂ : C.Hom x₁ x₅} {q₁ : C.Hom x₄' x₄} {q₂ : C.Hom x₄ x₆}
    {eLR : C.Hom x₃ x₄} {c₁ : C.Hom x₀ x₂} {gL : C.Hom x₁ x₃'}
    {ω₁_s ω₁_t : C.Hom x₂ x₄} (ω₁ : C.Hom2 ω₁_s ω₁_t)
    {int_s int_t : C.Hom x₁ x₃} (ψInt : C.Hom2 int_s int_t)
    {ω₂_s ω₂_t : C.Hom x₃' x₆} (ω₂ : C.Hom2 ω₂_s ω₂_t)
    {Φ_L1 : C.Hom2 (C.comp₁ q₁ eL'.to) (C.comp₁ eM1.to a₁)}
    {Φ_L2 : C.Hom2 (C.comp₁ (C.id₁ x₄) eM1.to) (C.comp₁ eM2'.to (C.id₁ x₁))}
    {Φ_L3 : C.Hom2 (C.comp₁ q₂ eM2'.to) (C.comp₁ eR'.to a₂)}
    {w1a : C.comp₁ ω₁_t c₁ = C.comp₁ eM1.to a₁}
    {w1b : C.comp₁ q₁ eL'.to = C.comp₁ ω₁_s c₁}
    {w2a : C.comp₁ eLR int_t = C.comp₁ eM2'.to (C.id₁ x₁)}
    {w2b : C.comp₁ (C.id₁ x₄) eM1.to = C.comp₁ eLR int_s}
    {w3a : C.comp₁ ω₂_t gL = C.comp₁ eR'.to a₂}
    {w3b : C.comp₁ q₂ eM2'.to = C.comp₁ ω₂_s gL}
    (h1 : Φ_L1 = C.vcomp (C.eqToHom₂ w1a) (C.vcomp (C.hcomp ω₁ (C.id₂ c₁)) (C.eqToHom₂ w1b)))
    (h2 : Φ_L2 = C.vcomp (C.eqToHom₂ w2a) (C.vcomp (C.hcomp (C.id₂ eLR) ψInt) (C.eqToHom₂ w2b)))
    (h3 : Φ_L3 = C.vcomp (C.eqToHom₂ w3a) (C.vcomp (C.hcomp ω₂ (C.id₂ gL)) (C.eqToHom₂ w3b))) :
    ∃ hA1 hA2 hA3 hA4,
      s2VPaste eL' eM1 eR'
        (C.vcomp (C.hcomp (C.id₂ eR'.to) (C.eqToHom₂ (C.comp₁_id a₂)))
          (C.vcomp (s2VPaste eM1 eM2' eR' Φ_L3 Φ_L2)
            (C.hcomp (C.eqToHom₂ (C.comp₁_id q₂).symm) (C.id₂ eM1.to))))
        Φ_L1 =
      C.vcomp (C.eqToHom₂ hA1)
        (C.vcomp (C.hcomp (C.hcomp (C.hcomp ω₂ (C.id₂ gL)) (C.id₂ (C.id₁ x₁))) (C.id₂ a₁))
          (C.vcomp (C.eqToHom₂ hA2)
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ q₂) (C.hcomp (C.id₂ eLR) ψInt)) (C.id₂ a₁))
              (C.vcomp (C.eqToHom₂ hA3)
                (C.vcomp (C.hcomp (C.id₂ q₂) (C.hcomp ω₁ (C.id₂ c₁)))
                  (C.eqToHom₂ hA4)))))) := by
  subst h1; subst h2; subst h3
  refine ⟨by rw [w3a, C.assoc₁, C.id_comp₁, C.assoc₁],
    by rw [w2a, ← C.assoc₁, ← w3b],
    by rw [w1a, ← C.id_comp₁ eM1.to, w2b, C.assoc₁, C.assoc₁, ← C.assoc₁ eLR int_s a₁],
    by rw [C.assoc₁, w1b], ?_⟩
  dsimp only [s2VPaste]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Identifying `grayAssocLHS_body` (sandwiched by `eqToHom₂`) with `grayAssocLHS_Φ_all`. -/
private theorem gray_assocCohLHS_body_eq_Φ_all (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eKH_RR := (eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f)
    let eGF_LL := (eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k)
    let eL' := (grayOmegaLAdjEquiv G eKHG eKHGF).comp eKH_RR
    let eR' := (grayOmegaRAdjEquiv G eHGF eKHGF_R).comp eGF_LL
    let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
    let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
    let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
    let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
    let c1 := G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c2 := G.toGPSTricategory.comp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
    ∀ {hTop : F.assocCohTgt k h g f = C.comp₁ eR'.to (C.comp₁ a₂ a₁)}
      {hBot : C.comp₁ (C.comp₁ q₂ q₁) eL'.to =
        G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.vcomp₂ q₂ q₁) (G.toGPSTricategory.vcomp₂ c3 (G.toGPSTricategory.vcomp₂ c2 c1))},
      C.vcomp (C.eqToHom₂ hTop)
        (C.vcomp (grayAssocLHS_body S G F k h g f) (C.eqToHom₂ hBot)) =
      grayAssocLHS_Φ_all S G F k h g f := by
  intro C eKH eKHG eKHGF eGF eHGF eKHGF_R eKH_RR eGF_LL eL' eR' a₁ a₂ q₁ q₂ c1 c2 c3 hTop hBot
  let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
  let eKH_R := eKH.whiskerR_gray (G.comp₁ (F.F₁ g) (F.F₁ f))
  let eOmL1 := grayOmegaLAdjEquiv G eKHG eKHGF
  let eOmR1 := grayOmegaRAdjEquiv G eGF eLR
  let eM1 := eOmR1.comp eKH_R
  let eM1' := eLR.comp ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R)
  let eGF_L := eGF.whiskerL_gray (G.comp₁ (F.F₁ k) (F.F₁ h))
  let eM2' := eLR.comp ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L)
  let eOmL2 := grayOmegaLAdjEquiv G eKH eLR
  let eOmR2 := grayOmegaRAdjEquiv G eHGF eKHGF_R
  let eM2 := eOmL2.comp eGF_L
  let idLR := C.id₁ (F.F₁ (S.comp₁ (S.comp₁ k h) (S.comp₁ g f)))
  let hM1_eq : eM1.to = eM1'.to := by
    dsimp only [eM1, eM1', eOmR1, grayOmegaRAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
      S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    rw [G.interSrc_id_left]
    exact C.assoc₁ _ _ _
  let hM2_eq : eM2'.to = eM2.to := by
    dsimp only [eM2', eM2, eOmL2, grayOmegaLAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
      S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
    rw [G.interSrc_id_right]
    exact (C.assoc₁ _ _ _).symm
  obtain ⟨_, _, _, _, hRaw⟩ := gray_assocCohLHS_raw_nf S G F k h g f hTop hBot
  rw [hRaw]
  have hL1 : ∃ h1 h2, s2HPaste eKH_RR.toS2Equiv eOmL1.toS2Equiv eKH_R.toS2Equiv eOmR1.toS2Equiv
      (C.eqToHom₂ (G.whiskerR_comp₂ eKH.to (F.F₁ g) (F.F₁ f)))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom (S.comp₁ k h) g f)) =
    C.vcomp (C.eqToHom₂ h1) (C.vcomp (C.hcomp (F.ωHom (S.comp₁ k h) g f) (C.id₂ eKH_RR.to)) (C.eqToHom₂ h2)) :=
    s2HPaste_eqToHom₂_left eKH_RR.toS2Equiv eOmL1.toS2Equiv eKH_R.toS2Equiv eOmR1.toS2Equiv (F.ωHom (S.comp₁ k h) g f)
  have hL2 : ∃ h1 h2, s2HPaste ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R).toS2Equiv eLR.toS2Equiv
      ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L).toS2Equiv eLR.toS2Equiv
      (C.vcomp (C.eqToHom₂ (C.comp₁_id (G.interSrc eKH.to eGF.to)).symm)
        (C.vcomp (G.interInv eKH.to eGF.to) (C.eqToHom₂ (C.id_comp₁ (G.interTgt eKH.to eGF.to)))))
      (C.eqToHom₂ ((C.id_comp₁ eLR.to).trans (C.comp₁_id eLR.to).symm)) =
    C.vcomp (C.eqToHom₂ h1) (C.vcomp (C.hcomp (C.id₂ eLR.to) (G.interInv eKH.to eGF.to)) (C.eqToHom₂ h2)) :=
    s2HPaste_eqToHom₂_right (C := C) ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R).toS2Equiv eLR.toS2Equiv
      ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L).toS2Equiv eLR.toS2Equiv (G.interInv eKH.to eGF.to)
      (hA := (C.comp₁_id (G.interSrc eKH.to eGF.to)).symm)
      (hB := C.id_comp₁ (G.interTgt eKH.to eGF.to))
      (h₂ := (C.id_comp₁ eLR.to).trans (C.comp₁_id eLR.to).symm)
  have hL3 : ∃ h1 h2, s2HPaste eGF_L.toS2Equiv eOmL2.toS2Equiv eGF_LL.toS2Equiv eOmR2.toS2Equiv
      (C.eqToHom₂ (G.comp_whiskerL₂ (F.F₁ k) (F.F₁ h) eGF.to))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k h (S.comp₁ g f))) =
    C.vcomp (C.eqToHom₂ h1) (C.vcomp (C.hcomp (F.ωHom k h (S.comp₁ g f)) (C.id₂ eGF_L.to)) (C.eqToHom₂ h2)) :=
    s2HPaste_eqToHom₂_left (C := C) eGF_L.toS2Equiv eOmL2.toS2Equiv eGF_LL.toS2Equiv eOmR2.toS2Equiv (F.ωHom k h (S.comp₁ g f))
      (h₁ := G.comp_whiskerL₂ (F.F₁ k) (F.F₁ h) eGF.to)
      (hA := (C.assoc₁ _ _ _).symm)
  obtain ⟨w1a, w1b, h1⟩ := hL1
  obtain ⟨w2a, w2b, h2⟩ := hL2
  obtain ⟨w3a, w3b, h3⟩ := hL3
  have h2' : C.vcomp
      (s2HPaste ((eGF.whiskerL_gray (F.F₁ (S.comp₁ k h))).comp eKH_R).toS2Equiv eLR.toS2Equiv
        ((eKH.whiskerR_gray (F.F₁ (S.comp₁ g f))).comp eGF_L).toS2Equiv eLR.toS2Equiv
        (C.vcomp (C.eqToHom₂ (C.comp₁_id (G.interSrc eKH.to eGF.to)).symm)
          (C.vcomp (G.interInv eKH.to eGF.to) (C.eqToHom₂ (C.id_comp₁ (G.interTgt eKH.to eGF.to)))))
        (C.eqToHom₂ ((C.id_comp₁ eLR.to).trans (C.comp₁_id eLR.to).symm)))
      (C.eqToHom₂ (congrArg (C.comp₁ idLR) hM1_eq)) =
      C.vcomp (C.eqToHom₂ w2a)
        (C.vcomp (C.hcomp (C.id₂ eLR.to) (G.interInv eKH.to eGF.to))
          (C.eqToHom₂ ((congrArg (C.comp₁ idLR) hM1_eq).trans w2b))) := by
    rw [h2, C.vcomp_assoc, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have h3' : C.vcomp
      (s2HPaste eGF_L.toS2Equiv eOmL2.toS2Equiv eGF_LL.toS2Equiv eOmR2.toS2Equiv
        (C.eqToHom₂ (G.comp_whiskerL₂ (F.F₁ k) (F.F₁ h) eGF.to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k h (S.comp₁ g f))))
      (C.eqToHom₂ (congrArg (C.comp₁ q₂) hM2_eq)) =
      C.vcomp (C.eqToHom₂ w3a)
        (C.vcomp (C.hcomp (F.ωHom k h (S.comp₁ g f)) (C.id₂ eGF_L.to))
          (C.eqToHom₂ ((congrArg (C.comp₁ q₂) hM2_eq).trans w3b))) := by
    rw [h3, C.vcomp_assoc, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  obtain ⟨_, _, _, _, hEval⟩ := s2_assocCohLHS_vpaste_eval (C := C)
    eL'.toS2Equiv eM1.toS2Equiv eM2'.toS2Equiv eR'.toS2Equiv
    (F.ωHom (S.comp₁ k h) g f) (G.interInv eKH.to eGF.to) (F.ωHom k h (S.comp₁ g f))
    h1 h2' h3'
  exact (s2_assocCohLHS_paste_match (C := C)
    (F.ωHom (S.comp₁ k h) g f) (G.interInv eKH.to eGF.to) (F.ωHom k h (S.comp₁ g f))
    _ _ _ _ _ _ _ _).trans hEval.symm

/-- Peeling `p0 = p1_core ⋆ id₂ eL.to` off the right of `F.assocCohLHS k h g f`. -/
private theorem gray_assocCohLHS_peel (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let p1_core := C.vcomp
      ((F.mapHom (a := a) (b := e)).mapCompInv (S.assoc₂ k h (S.comp₁ g f)) (S.assoc₂ (S.comp₁ k h) g f))
      (F.F₃ (S.pentHom k h g f))
    C.vcomp (C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)) (F.assocCohLHS k h g f) =
      C.vcomp (C.vcomp (C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)) (grayAssocLHS_body S G F k h g f))
        (C.hcomp p1_core (C.id₂ eL.to)) := by
  intro C eKH eKHG eKHGF eL p1_core
  have hAssocPull : ∀ {x y : C.Obj} {u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ : C.Hom x y}
      (f₁ : C.Hom2 u₇ u₈) (f₂ : C.Hom2 u₆ u₇) (f₃ : C.Hom2 u₅ u₆)
      (f₄ : C.Hom2 u₄ u₅) (f₅ : C.Hom2 u₃ u₄) (f₆ : C.Hom2 u₂ u₃) (f₇ : C.Hom2 u₁ u₂),
      C.vcomp f₁ (G.toGPSTricategory.vcomp₃ f₂ (G.toGPSTricategory.vcomp₃ f₃
        (G.toGPSTricategory.vcomp₃ f₄ (G.toGPSTricategory.vcomp₃ f₅ (G.toGPSTricategory.vcomp₃ f₆ f₇))))) =
      C.vcomp (C.vcomp f₁ (G.toGPSTricategory.vcomp₃ f₂ (G.toGPSTricategory.vcomp₃ f₃
        (G.toGPSTricategory.vcomp₃ f₄ (G.toGPSTricategory.vcomp₃ f₅ f₆))))) f₇ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    dsimp only [C]
    simp only [gray_vcomp₃_eq_a, (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc]
  dsimp only [TrihomomorphismPre.assocCohLHS, grayAssocLHS_body]
  exact hAssocPull _ _ _ _ _ _ (C.hcomp p1_core (C.id₂ eL.to))

/-- Abstract `Strict2Cat` 4-factor vertical reassociation helper (avoids kernel `isDefEq`
overhead on `S2AdjEquiv` / `GrayCategory` terms). -/
private theorem s2_vcomp_4factor_reassoc {C : Strict2Cat} {X Y : C.Obj}
    {u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ : C.Hom X Y}
    (hL : u₉ = u₁₀) (h1 : u₈ = u₉) (f1 : C.Hom2 u₇ u₈) (h2 : u₆ = u₇) (f2 : C.Hom2 u₅ u₆)
    (h3 : u₄ = u₅) (f3 : C.Hom2 u₃ u₄) (h4 : u₂ = u₃) (hR : u₁ = u₂) (f4 : C.Hom2 u₀ u₁) :
    C.vcomp (C.vcomp (C.eqToHom₂ hL)
      (C.vcomp (C.vcomp (C.eqToHom₂ h1)
        (C.vcomp f1 (C.vcomp (C.eqToHom₂ h2) (C.vcomp f2 (C.vcomp (C.eqToHom₂ h3) (C.vcomp f3 (C.eqToHom₂ h4)))))))
        (C.eqToHom₂ hR))) f4 =
    C.vcomp (C.eqToHom₂ (h1.trans hL))
      (C.vcomp f1 (C.vcomp (C.eqToHom₂ h2) (C.vcomp f2 (C.vcomp (C.eqToHom₂ h3) (C.vcomp f3 (C.vcomp (C.eqToHom₂ (hR.trans h4)) f4)))))) := by
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Core unmating step for `gray_assocCohLHS_unmate`, abstracting `Φ_raw` so the kernel
never unfolds `grayAssocLHS_body` during `s2UnmateNat` rewriting. -/
private theorem gray_assocCohLHS_unmate_from_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (ωInv1 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv
        (F.F₂ (S.assoc₂ (S.comp₁ k h) g f)))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).inv))
    (hω1 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom (S.comp₁ k h) g f)) = ωInv1)
    (ωInv2 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).inv
        (F.F₂ (S.assoc₂ k h (S.comp₁ g f))))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv))
    (hω2 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k h (S.comp₁ g f))) = ωInv2)
    (Φ_raw : (G.hom (F.mapObj a) (F.mapObj e)).Hom2
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
          (F.F₂ (S.assoc₂ k h (S.comp₁ g f)))
          (F.F₂ (S.assoc₂ (S.comp₁ k h) g f)))
        (grayAssocLLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).to)
      (F.assocCohTgt k h g f))
    (hBodyEq :
      let C := G.hom (F.mapObj a) (F.mapObj e)
      let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
      let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
      let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
      let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
      let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
      let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
      let eL' := (grayOmegaLAdjEquiv G eKHG eKHGF).comp ((eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f))
      let eR' := (grayOmegaRAdjEquiv G eHGF eKHGF_R).comp ((eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k))
      let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ (F.F₁ k) (F.F₁ h)) (F.F₁ g) (F.F₁ f))
      let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
      let q₁ := F.F₂ (S.assoc₂ (S.comp₁ k h) g f)
      let q₂ := F.F₂ (S.assoc₂ k h (S.comp₁ g f))
      let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
      ∀ {hTop : F.assocCohTgt k h g f = C.comp₁ eR'.to (C.comp₁ a₂ a₁)}
        {hBot : C.comp₁ (C.comp₁ q₂ q₁) eL'.to = C.comp₁ (C.comp₁ q₂ q₁) eL.to},
        C.vcomp (C.eqToHom₂ hTop) (C.vcomp Φ_raw (C.eqToHom₂ hBot)) =
        grayAssocLHS_Φ_all S G F k h g f) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let eR := grayAssocRRAdjEquiv G eGF eHGF eKHGF_R
    let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
    let p1_core := C.vcomp
      ((F.mapHom (a := a) (b := e)).mapCompInv (S.assoc₂ k h (S.comp₁ g f)) (S.assoc₂ (S.comp₁ k h) g f))
      (F.F₃ (S.pentHom k h g f))
    ∃ h1 h2 h3 h4,
      s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp (C.vcomp (C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)) Φ_raw)
          (C.hcomp p1_core (C.id₂ eL.to))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ a₂)
            (C.hcomp (C.id₂ (G.whiskerR₂ eKH.inv (G.comp₁ (F.F₁ g) (F.F₁ f)))) ωInv1))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp
                (C.hcomp (C.id₂ a₂) (C.hcomp (G.interInv eKH.inv eGF.inv) (C.id₂ eLR.inv)))
                (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
              (C.vcomp (C.eqToHom₂ h3)
                (C.vcomp (C.hcomp
                    (C.hcomp (C.id₂ (G.whiskerL₂ (F.F₁ k) (G.whiskerL₂ (F.F₁ h) eGF.inv))) ωInv2)
                    (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
                  (C.vcomp (C.eqToHom₂ h4)
                    (C.hcomp (C.id₂ eR.inv) p1_core))))))) := by
  intro C eKH eKHG eKHGF eGF eLR eHGF eKHGF_R eL eR a₂ p1_core
  let eKH_RR := (eKH.whiskerR_gray (F.F₁ g)).whiskerR_gray (F.F₁ f)
  let eOmL1 := grayOmegaLAdjEquiv G eKHG eKHGF
  let eGF_LL := (eGF.whiskerL_gray (F.F₁ h)).whiskerL_gray (F.F₁ k)
  let eOmR2 := grayOmegaRAdjEquiv G eHGF eKHGF_R
  let eL' := eOmL1.comp eKH_RR
  let eR' := eOmR2.comp eGF_LL
  let Φ_body := C.vcomp (C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)) Φ_raw
  obtain ⟨h1, h2, h3, h4, hUnm⟩ := gray_assocCohLHS_unmate_Φ_all S G F k h g f ωInv1 hω1 ωInv2 hω2
  have hStep1 := s2UnmateNat_vcomp_left eL.toS2Equiv eR.toS2Equiv Φ_body p1_core
  have hStep2 := s2UnmateNat_grayAssocLL_to_omegaL G eKH eKHG eKHGF eR.toS2Equiv Φ_body
  have hInner : ∀ {hA hB},
      C.vcomp (C.eqToHom₂ hA) (C.vcomp Φ_body (C.eqToHom₂ hB)) =
      grayAssocLHS_Φ_all S G F k h g f := by
    intro hA hB
    dsimp only [Φ_body]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
    exact hBodyEq
  have hChain :=
    hStep1.trans <|
    (congrArg (fun z => C.vcomp z _) hStep2).trans <|
    (congrArg (fun z => C.vcomp (C.vcomp _ z) _)
      (s2UnmateNat_grayAssocRR_to_omegaR G eGF eHGF eKHGF_R eL'.toS2Equiv _)).trans <|
    (congrArg (fun z => C.vcomp (C.vcomp _ (C.vcomp z _)) _)
      (congrArg (s2UnmateNat eL'.toS2Equiv eR'.toS2Equiv) hInner)).trans <|
    (congrArg (fun z => C.vcomp (C.vcomp _ (C.vcomp z _)) _) hUnm).trans <|
    s2_vcomp_4factor_reassoc (C := C) _ _ _ _ _ _ _ _ _ _
  exact ⟨_, h2, h3, _, hChain⟩

/-- Unmating `F.assocCohLHS k h g f` (conjugated by `gray_assocCohTgt_eq`) between
`grayAssocLLAdjEquiv` and `grayAssocRRAdjEquiv` expresses it as a pure `GrayCategory` 4-factor
chain in terms of `ωInv1`, `G.interInv eKH.inv eGF.inv`, `ωInv2`, and `mapCompInv • F₃ (S.pentHom)`. -/
theorem gray_assocCohLHS_unmate (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (ωInv1 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv
        (F.F₂ (S.assoc₂ (S.comp₁ k h) g f)))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).inv))
    (hω1 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom (S.comp₁ k h) g f)) = ωInv1)
    (ωInv2 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).inv
        (F.F₂ (S.assoc₂ k h (S.comp₁ g f))))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv))
    (hω2 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k h (S.comp₁ g f))) = ωInv2) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let eR := grayAssocRRAdjEquiv G eGF eHGF eKHGF_R
    let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
    ∃ h1 h2 h3 h4,
      s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp (C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)) (F.assocCohLHS k h g f)) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ a₂)
            (C.hcomp (C.id₂ (G.whiskerR₂ eKH.inv (G.comp₁ (F.F₁ g) (F.F₁ f)))) ωInv1))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp
                (C.hcomp (C.id₂ a₂) (C.hcomp (G.interInv eKH.inv eGF.inv) (C.id₂ eLR.inv)))
                (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
              (C.vcomp (C.eqToHom₂ h3)
                (C.vcomp (C.hcomp
                    (C.hcomp (C.id₂ (G.whiskerL₂ (F.F₁ k) (G.whiskerL₂ (F.F₁ h) eGF.inv))) ωInv2)
                    (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
                  (C.vcomp (C.eqToHom₂ h4)
                    (C.hcomp (C.id₂ eR.inv)
                      (C.vcomp ((F.mapHom (a := a) (b := e)).mapCompInv (S.assoc₂ k h (S.comp₁ g f)) (S.assoc₂ (S.comp₁ k h) g f))
                        (F.F₃ (S.pentHom k h g f)))))))))) := by
  intro C eKH eKHG eKHGF eGF eLR eHGF eKHGF_R eL eR a₂
  obtain ⟨h1, h2, h3, h4, hEq⟩ := gray_assocCohLHS_unmate_from_eq S G F k h g f ωInv1 hω1 ωInv2 hω2
    (grayAssocLHS_body S G F k h g f) (gray_assocCohLHS_body_eq_Φ_all S G F k h g f)
  exact ⟨h1, h2, h3, h4,
    (congrArg (s2UnmateNat eL.toS2Equiv eR.toS2Equiv) (gray_assocCohLHS_peel S G F k h g f)).trans hEq⟩

end AssocCohLHS

/-! ## Section 3: Associativity Coherence RHS (`gray_assocCohRHS_unmate`) -/

section AssocCohRHS

/-- Layer `r5` of `F.assocCohRHS` (`id₃ eR.to ⋆ T.pentHom`) is a pure `eqToHom₂` in `G`. -/
private theorem gray_assocCohRHS_r5_isEqToHom₂ (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    ∃ hEq,
      G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
        (G.toGPSTricategory.hcomp₃
          (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
          (G.toGPSTricategory.hcomp₃
            (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k))
              (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f))))
            (G.toGPSTricategory.pentHom (F.F₁ k) (F.F₁ h) (F.F₁ g) (F.F₁ f)))) =
      (G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂ hEq := by
  simp only [gray_hcomp₃_eq_a, gray_id₃_eq_a]
  erw [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_left]
  exact s2_eq_eqToHom₂_exists rfl

/-- Layer `r4` of `F.assocCohRHS` reduces to
`hcomp (id₂ eKHGF_R.to) (hcomp (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)) (id₂ (comp₁ b₂ b₁)))`
conjugated by `eqToHom₂`s. -/
private theorem gray_assocCohRHS_r4_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let tail2 := G.toGPSTricategory.vcomp₂
      (G.toGPSTricategory.assoc₂ (F.F₁ k) (G.toGPSTricategory.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
    let ω2_L := G.toGPSTricategory.vcomp₃
      (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
        (G.toGPSTricategory.comp2L_split (F.F₁ k) (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f))
          (G.toGPSTricategory.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))))
      (G.toGPSTricategory.vcomp₃
        (G.toGPSTricategory.comp2L_split (F.F₁ k) (F.χ₂ h (S.comp₁ g f))
          (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f))
            (G.toGPSTricategory.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))))
        (G.toGPSTricategory.vcomp₃ (G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.id₂ (F.F₁ k))) (F.ωHom h g f))
          (G.toGPSTricategory.vcomp₃
            (G.toGPSTricategory.comp2L_merge (F.F₁ k) (F.F₂ (S.assoc₂ h g f))
              (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ h g) f) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f)))))
            (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f))))
              (G.toGPSTricategory.comp2L_merge (F.F₁ k) (F.χ₂ (S.comp₁ h g) f)
                (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f))))))))
    ∃ h1 h2,
      G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
        (G.toGPSTricategory.vcomp₃
          (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
            ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
              (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f)))
              (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))) tail2))
          (G.toGPSTricategory.vcomp₃
            ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
              (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f)))
              (G.toGPSTricategory.vcomp₂
                (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f)))
                (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f)))) tail2)
            (G.toGPSTricategory.vcomp₃
              (G.toGPSTricategory.hcomp₃ ω2_L (G.toGPSTricategory.id₃ tail2))
              (G.toGPSTricategory.vcomp₃
                ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv
                  (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f)))
                  (G.toGPSTricategory.vcomp₂
                    (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                    (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f))))) tail2)
                (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f))))
                  ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv
                    (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                    (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f)))) tail2)))))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ eKHGF_R.to) (C.hcomp (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)) (C.id₂ (C.comp₁ b₂ b₁))))
          (C.eqToHom₂ h2)) := by
  intro C eKHGF_R b₁ b₂ tail2 ω2_L
  have hTail2 : tail2 = C.comp₁ b₂ b₁ := by
    dsimp only [tail2, b₁, b₂]
    have h1 := gray_assoc₂_eq_a G (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f)
    have h2 : G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)) =
        G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f) := by
      rw [gray_assoc₂_eq_a]
      exact G.interSrc_id_right _ (F.F₁ f)
    exact congr (congrArg C.comp₁ h1) h2
  have hω2 : ∃ hA hB, ω2_L = C.vcomp (C.eqToHom₂ hA) (C.vcomp (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)) (C.eqToHom₂ hB)) := by
    dsimp only [ω2_L]
    obtain ⟨_, hS1⟩ := gray_comp2L_split_isEqToHom₂ G (F.F₁ k)
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f))
      (G.toGPSTricategory.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f))
    obtain ⟨_, hS2⟩ := gray_comp2L_split_isEqToHom₂ G (F.F₁ k) (F.χ₂ h (S.comp₁ g f))
      (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ h)) (F.χ₂ g f))
        (G.toGPSTricategory.assoc₂ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
    obtain ⟨_, hM1⟩ := gray_comp2L_merge_isEqToHom₂ G (F.F₁ k) (F.F₂ (S.assoc₂ h g f))
      (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ h g) f) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f))))
    obtain ⟨_, hM2⟩ := gray_comp2L_merge_isEqToHom₂ G (F.F₁ k) (F.χ₂ (S.comp₁ h g) f)
      (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f)))
    have hWL := gray_comp₃_id_left_eq G (F.F₁ k) (F.ωHom h g f)
    refine ⟨?h1, ?h2, ?eq⟩
    case eq =>
      rw [hS1, hS2, hM1, hM2, hWL]
      simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a,
        s2_eqToHom₂_hcomp_id_left, (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
        Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
      rfl
  obtain ⟨hA, hB, hω2_eq⟩ := hω2
  dsimp only [C] at hω2_eq
  refine ⟨?h1', ?h2', ?eq'⟩
  case eq' =>
    rw [hω2_eq]
    simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a,
      s2_hcomp_vcomp_left, s2_hcomp_vcomp_right]
    rw [s2_hcomp_id_right_eq_a (C := G.hom (F.mapObj a) (F.mapObj e)) (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)) hTail2]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    rfl

/-- Layer `r3` of `F.assocCohRHS` reduces to `χNatL_gray ⋆ id₂ (eOmL_hgf_L.to • (b₂ • b₁))`
conjugated by `eqToHom₂`s (since `natM_fwd` is a pure `eqToHom₂` in `G`). -/
private theorem gray_assocCohRHS_r3_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
    let eHG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eOmL_hgf := grayOmegaLAdjEquiv G eHG eHG_F
    let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let tail1 := G.toGPSTricategory.vcomp₂
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
    let tail2 := G.toGPSTricategory.vcomp₂
      (G.toGPSTricategory.assoc₂ (F.F₁ k) (G.toGPSTricategory.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
    let χNatL_inv := G.toGPSTricategory.vcomp₃
      (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
        (G.toGPSTricategory.comp₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (G.toGPSTricategory.id₃ (F.F₂ (S.assoc₂ h g f)))))
      ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
    let χNatL_gray := C.vcomp
      (C.hcomp (C.id₂ eKHGF_R.to)
        (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
          (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))))))
      ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
    let natM_fwd := (G.toGPSTricategory.assoc (F.mapObj a) (F.mapObj b) (F.mapObj d) (F.mapObj e)).toFun.natHom
      (a := ((F.F₁ k, G.toGPSTricategory.comp₁ (F.F₁ h) (F.F₁ g)), F.F₁ f))
      (b := ((F.F₁ k, F.F₁ (S.comp₁ h g)), F.F₁ f))
      ((G.toGPSTricategory.id₂ (F.F₁ k), F.χ₂ h g), G.toGPSTricategory.id₂ (F.F₁ f))
    ∃ h1 h2,
      G.toGPSTricategory.vcomp₃
        ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom (F.χ₂ k (S.comp₁ h (S.comp₁ g f)))
          (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.F₂ (S.assoc₂ h g f)))
          (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
            (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f)))) tail2)))
        (G.toGPSTricategory.vcomp₃
          (G.toGPSTricategory.hcomp₃ χNatL_inv
            (G.toGPSTricategory.id₃ (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
              (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f)))) tail2))))
          (G.toGPSTricategory.vcomp₃
            ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv
              (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))) (F.χ₂ k (S.comp₁ (S.comp₁ h g) f))
              (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f)))) tail2)))
            (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))))
              (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ k (S.comp₁ (S.comp₁ h g) f)))
                (G.toGPSTricategory.vcomp₃
                  (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f)))
                    (G.toGPSTricategory.vcomp₃
                      ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
                        (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f))))
                        (G.toGPSTricategory.assoc₂ (F.F₁ k) (G.toGPSTricategory.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
                        (G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f))))
                      (G.toGPSTricategory.vcomp₃
                        (G.toGPSTricategory.hcomp₃ natM_fwd
                          (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)))))
                        ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv
                          (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f))
                          (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
                          (G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)))))))
                  ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom
                    (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
                    (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f)) tail1)))))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp χNatL_gray (C.id₂ (C.comp₁ (eOmL_hgf.whiskerL_gray (F.F₁ k)).to (C.comp₁ b₂ b₁))))
          (C.eqToHom₂ h2)) := by
  intro C eHG eHG_F eKHGF_R eOmL_hgf b₁ b₂ tail1 tail2 χNatL_inv χNatL_gray natM_fwd
  have hNatM : ∃ hEq, natM_fwd = C.eqToHom₂ hEq :=
    ⟨_, gray_assocEquiv_natHom_eq_a G (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f))⟩
  have hχ : χNatL_inv = χNatL_gray := by
    dsimp only [χNatL_inv, χNatL_gray]
    rw [gray_comp₃_id₃_right_eq G ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₂ (S.assoc₂ h g f))]
    rfl
  have hRight :
      G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
        (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f)))) tail2) =
      C.comp₁ (eOmL_hgf.whiskerL_gray (F.F₁ k)).to (C.comp₁ b₂ b₁) := by
    have hTail2 : tail2 = C.comp₁ b₂ b₁ := by
      dsimp only [tail2, b₁, b₂]
      have h1 := gray_assoc₂_eq_a G (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f)
      have h2 : G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)) =
          G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f) := by
        rw [gray_assoc₂_eq_a]
        exact G.interSrc_id_right _ (F.F₁ f)
      exact congr (congrArg C.comp₁ h1) h2
    have hL1 : G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f) =
        G.whiskerL₂ (F.F₁ k) eHG_F.to := G.interSrc_id_left (F.F₁ k) _
    have hL2 : G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k))
        (G.toGPSTricategory.comp₂ (F.χ₂ h g) (G.toGPSTricategory.id₂ (F.F₁ f))) =
        G.whiskerL₂ (F.F₁ k) (G.whiskerR₂ eHG.to (F.F₁ f)) := by
      change G.interSrc ((G.hom (F.mapObj d) (F.mapObj e)).id₁ (F.F₁ k))
        (G.interSrc (F.χ₂ h g) ((G.hom (F.mapObj a) (F.mapObj b)).id₁ (F.F₁ f))) = _
      rw [G.interSrc_id_left, G.interSrc_id_right]; rfl
    change C.comp₁ _ (C.comp₁ _ tail2) = _
    rw [hL1, hL2, hTail2, ← C.assoc₁]
    refine congrArg (fun z => C.comp₁ z (C.comp₁ b₂ b₁)) ?_
    dsimp only [eOmL_hgf, grayOmegaLAdjEquiv, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
    rw [G.whiskerL₂_comp, G.interSrc_id_right]
  obtain ⟨_, hNatM_eq⟩ := hNatM
  dsimp only [C] at χNatL_gray hNatM_eq hRight
  refine ⟨?h1, ?h2, ?eq⟩
  case eq =>
    simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a]
    rw [hNatM_eq, hχ]
    erw [s2_hcomp_id_right_eq_a (C := G.hom (F.mapObj a) (F.mapObj e)) χNatL_gray hRight]
    simp only [s2_eqToHom₂_hcomp_id_right]
    erw [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc]
    simp only [Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    repeat first
      | erw [s2_hcomp_vcomp_right]
      | erw [s2_eqToHom₂_hcomp_id_left]
      | erw [Strict2Cat.vcomp_eqToHom₂_assoc]
      | erw [Strict2Cat.vcomp_eqToHom₂_eq]
      | erw [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc]
    all_goals rfl

/-- Layer `r2` of `F.assocCohRHS` reduces to
`hcomp (id₂ s₃) (hcomp (F.ωHom k (S.comp₁ h g) f) (id₂ (comp₁ eHG_LR.to b₁)))`
conjugated by `eqToHom₂`s. -/
private theorem gray_assocCohRHS_r2_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
    let tail1 := G.toGPSTricategory.vcomp₂
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)))
    ∃ h1 h2,
      G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ s₃)
        (G.toGPSTricategory.vcomp₃
          ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom (F.χ₂ k (S.comp₁ (S.comp₁ h g) f))
            (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ (S.comp₁ h g) f))
              (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f))) tail1)
          (G.toGPSTricategory.vcomp₃
            (G.toGPSTricategory.hcomp₃ (F.ωHom k (S.comp₁ h g) f) (G.toGPSTricategory.id₃ tail1))
            (G.toGPSTricategory.vcomp₃
              ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv (F.F₂ (S.assoc₂ k (S.comp₁ h g) f))
                (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)
                  (G.toGPSTricategory.comp₂ (F.χ₂ k (S.comp₁ h g)) (G.toGPSTricategory.id₂ (F.F₁ f)))) tail1)
              (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.F₂ (S.assoc₂ k (S.comp₁ h g) f)))
                ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)
                  (G.toGPSTricategory.comp₂ (F.χ₂ k (S.comp₁ h g)) (G.toGPSTricategory.id₂ (F.F₁ f))) tail1))))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ s₃)
            (C.hcomp (F.ωHom k (S.comp₁ h g) f)
              (C.id₂ (C.comp₁ ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to b₁))))
          (C.eqToHom₂ h2)) := by
  intro C eHG s₃ b₁ tail1
  have hTail1 : tail1 = C.comp₁ ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to b₁ := by
    dsimp only [tail1, b₁]
    have h1 : G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g)) (G.toGPSTricategory.id₂ (F.F₁ f)) =
        ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to := by
      dsimp only [S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
      change G.interSrc (G.interSrc ((G.hom (F.mapObj d) (F.mapObj e)).id₁ (F.F₁ k)) (F.χ₂ h g))
        ((G.hom (F.mapObj a) (F.mapObj b)).id₁ (F.F₁ f)) = _
      rw [G.interSrc_id_right, G.interSrc_id_left]; rfl
    have h2 : G.toGPSTricategory.comp₂ (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (G.toGPSTricategory.id₂ (F.F₁ f)) =
        G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f) := by
      rw [gray_assoc₂_eq_a]
      exact G.interSrc_id_right _ (F.F₁ f)
    exact congr (congrArg C.comp₁ h1) h2
  refine ⟨?h1, ?h2, ?eq⟩
  case eq =>
    simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a]
    rw [s2_hcomp_id_right_eq_a (C := G.hom (F.mapObj a) (F.mapObj e)) (F.ωHom k (S.comp₁ h g) f) hTail1]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
      (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    rfl

/-- Layer `r1` of `F.assocCohRHS` reduces to the 2-factor vertical chain of
`id₂ s₃ ⋆ id₂ s₂ ⋆ id₂ eK_HG_F.to ⋆ G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)` over
`id₂ s₃ ⋆ id₂ s₂ ⋆ χNatR_gray ⋆ id₂ (eOmL_khg.whiskerR_gray (F.F₁ f)).to`,
conjugated by `eqToHom₂`s. -/
private theorem gray_assocCohRHS_r1_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eK_HG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f
    let eOmL_khg := grayOmegaLAdjEquiv G eKH eKHG
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let c1 := G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c2 := G.toGPSTricategory.comp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
    let χNatR_inv := G.toGPSTricategory.vcomp₃
      (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f))
        (G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ (F.F₂ (S.assoc₂ k h g))) ((F.mapHom (a := a) (b := b)).mapIdInv f)))
      ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
    let χNatR_gray := C.vcomp
      (C.hcomp (C.id₂ eK_HG_F.to)
        (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
          (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f))))
      ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
    let ω1_R := G.toGPSTricategory.vcomp₃
      (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (F.χ₂ k (S.comp₁ h g)) (G.toGPSTricategory.id₂ (F.F₁ f))))
        (G.toGPSTricategory.comp2R_split (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g))
          (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (F.F₁ f)))
      (G.toGPSTricategory.vcomp₃
        (G.toGPSTricategory.comp2R_split (F.χ₂ k (S.comp₁ h g))
          (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g))
            (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f))
        (G.toGPSTricategory.vcomp₃ (G.toGPSTricategory.comp₃ (F.ωHom k h g) (G.toGPSTricategory.id₃ (G.toGPSTricategory.id₂ (F.F₁ f))))
          (G.toGPSTricategory.vcomp₃
            (G.toGPSTricategory.comp2R_merge (F.F₂ (S.assoc₂ k h g))
              (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g)))) (F.F₁ f))
            (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (G.toGPSTricategory.comp₂ (F.F₂ (S.assoc₂ k h g)) (G.toGPSTricategory.id₂ (F.F₁ f))))
              (G.toGPSTricategory.comp2R_merge (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (F.F₁ f))))))
    ∃ h1 h2 h3,
      G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ s₃)
        (G.toGPSTricategory.vcomp₃
          (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ s₂)
            (G.toGPSTricategory.vcomp₃
              (G.toGPSTricategory.hcomp₃ (G.toGPSTricategory.id₃ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)) ω1_R)
              (G.toGPSTricategory.vcomp₃
                ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f)
                  (G.toGPSTricategory.comp₂ (F.F₂ (S.assoc₂ k h g)) (G.toGPSTricategory.id₂ (F.F₁ f))) (G.toGPSTricategory.vcomp₂ c2 c1))
                (G.toGPSTricategory.vcomp₃
                  (G.toGPSTricategory.hcomp₃ χNatR_inv (G.toGPSTricategory.id₃ (G.toGPSTricategory.vcomp₂ c2 c1)))
                  ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocInv (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))) c3
                    (G.toGPSTricategory.vcomp₂ c2 c1))))))
          ((G.toGPSTricategory.hom (F.mapObj a) (F.mapObj e)).assocHom s₂
            (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))) (G.toGPSTricategory.vcomp₂ c3 (G.toGPSTricategory.vcomp₂ c2 c1)))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) (C.hcomp (C.id₂ eK_HG_F.to) (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)))))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) (C.hcomp χNatR_gray (C.id₂ (eOmL_khg.whiskerR_gray (F.F₁ f)).to))))
              (C.eqToHom₂ h3)))) := by
  intro C eKH eKHG eK_HG_F eOmL_khg s₂ s₃ c1 c2 c3 χNatR_inv χNatR_gray ω1_R
  have hχ : χNatR_inv = χNatR_gray := by
    dsimp only [χNatR_inv, χNatR_gray]
    rw [gray_comp₃_id₃_left_eq G (F.F₂ (S.assoc₂ k h g)) ((F.mapHom (a := a) (b := b)).mapIdInv f)]
    rfl
  have hc21 : G.toGPSTricategory.vcomp₂ c2 c1 = (eOmL_khg.whiskerR_gray (F.F₁ f)).to := by
    dsimp only [c1, c2, eOmL_khg, grayOmegaLAdjEquiv, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp]
    change C.comp₁ (G.interSrc eKHG.to ((G.hom (F.mapObj a) (F.mapObj b)).id₁ (F.F₁ f)))
      (G.interSrc (G.interSrc eKH.to ((G.hom (F.mapObj b) (F.mapObj c)).id₁ (F.F₁ g)))
        ((G.hom (F.mapObj a) (F.mapObj b)).id₁ (F.F₁ f))) = _
    rw [G.whiskerR₂_comp, G.interSrc_id_right, G.interSrc_id_right, G.interSrc_id_right]
  have hω1 : ∃ hA hB, ω1_R = C.vcomp (C.eqToHom₂ hA) (C.vcomp (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)) (C.eqToHom₂ hB)) := by
    dsimp only [ω1_R]
    obtain ⟨_, hS1⟩ := gray_comp2R_split_isEqToHom₂ G
      (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g))
      (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (F.F₁ f)
    obtain ⟨_, hS2⟩ := gray_comp2R_split_isEqToHom₂ G (F.χ₂ k (S.comp₁ h g))
      (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.comp₂ (G.toGPSTricategory.id₂ (F.F₁ k)) (F.χ₂ h g))
        (G.toGPSTricategory.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
    obtain ⟨_, hM1⟩ := gray_comp2R_merge_isEqToHom₂ G (F.F₂ (S.assoc₂ k h g))
      (G.toGPSTricategory.vcomp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g)))) (F.F₁ f)
    obtain ⟨_, hM2⟩ := gray_comp2R_merge_isEqToHom₂ G (F.χ₂ (S.comp₁ k h) g)
      (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (F.F₁ f)
    have hWR := gray_comp₃_id_right_eq G (F.ωHom k h g) (F.F₁ f)
    refine ⟨?h1, ?h2, ?eq⟩
    case eq =>
      rw [hS1, hS2, hM1, hM2, hWR]
      simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a,
        s2_eqToHom₂_hcomp_id_left, (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
        Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
      rfl
  obtain ⟨hA, hB, hω1_eq⟩ := hω1
  dsimp only [C] at hω1_eq χNatR_gray hc21
  refine ⟨?h1', ?h2', ?h3', ?eq'⟩
  case eq' =>
    simp only [gray_vcomp₃_eq_a, gray_hcomp₃_eq_a, gray_id₃_eq_a]
    rw [hω1_eq, hχ]
    erw [s2_hcomp_id_right_eq_a (C := G.hom (F.mapObj a) (F.mapObj e)) χNatR_gray hc21]
    erw [s2_hcomp_vcomp_right, s2_hcomp_vcomp_right, s2_hcomp_vcomp_right, s2_hcomp_vcomp_right]
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
      (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
      Strict2Cat.vcomp_eqToHom₂_assoc]
    repeat first
      | erw [s2_hcomp_vcomp_right]
      | erw [s2_eqToHom₂_hcomp_id_left]
      | erw [Strict2Cat.vcomp_eqToHom₂_assoc]
      | erw [Strict2Cat.vcomp_eqToHom₂_eq]
      | erw [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc]
    all_goals rfl

/-- The 5-step body `r5 • r4 • r3 • r2 • r1` of `F.assocCohRHS k h g f` (before peeling `r0`). -/
def grayAssocRHS_body (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :=
  let T := G.toGPSTricategory
  let B := T.hom (F.mapObj a) (F.mapObj e)
  let c1 := T.comp₂ (T.comp₂ (F.χ₂ k h) (T.id₂ (F.F₁ g))) (T.id₂ (F.F₁ f))
  let c2 := T.comp₂ (F.χ₂ (S.comp₁ k h) g) (T.id₂ (F.F₁ f))
  let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
  let χNatR_inv := T.vcomp₃
    (T.hcomp₃ (T.id₃ (F.χ₂ (S.comp₁ k (S.comp₁ h g)) f))
      (T.comp₃ (T.id₃ (F.F₂ (S.assoc₂ k h g))) (F.mapHom.mapIdInv f)))
    ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
  let ω1_R := T.vcomp₃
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
  let r1 := T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))))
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
  let tail1 := T.vcomp₂ (T.comp₂ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h g)) (T.id₂ (F.F₁ f)))
    (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f)))
  let r2 := T.hcomp₃ (T.id₃ (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))))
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
  let χNatL_inv := T.vcomp₃
    (T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
      (T.comp₃ (F.mapHom.mapIdInv k) (T.id₃ (F.F₂ (S.assoc₂ h g f)))))
    ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
  let natM_fwd := (T.assoc (F.mapObj a) (F.mapObj b) (F.mapObj d) (F.mapObj e)).toFun.natHom
    (a := ((F.F₁ k, T.comp₁ (F.F₁ h) (F.F₁ g)), F.F₁ f))
    (b := ((F.F₁ k, F.F₁ (S.comp₁ h g)), F.F₁ f))
    ((T.id₂ (F.F₁ k), F.χ₂ h g), T.id₂ (F.F₁ f))
  let tail2 := T.vcomp₂ (T.assoc₂ (F.F₁ k) (T.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    (T.comp₂ (T.assoc₂ (F.F₁ k) (F.F₁ h) (F.F₁ g)) (T.id₂ (F.F₁ f)))
  let r3 := T.vcomp₃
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
  let ω2_L := T.vcomp₃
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
  let r4 := T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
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
  let r5 := T.hcomp₃ (T.id₃ (F.χ₂ k (S.comp₁ h (S.comp₁ g f))))
    (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (F.χ₂ h (S.comp₁ g f))))
      (T.hcomp₃ (T.id₃ (T.comp₂ (T.id₂ (F.F₁ k)) (T.comp₂ (T.id₂ (F.F₁ h)) (F.χ₂ g f))))
        (T.pentHom (F.F₁ k) (F.F₁ h) (F.F₁ g) (F.F₁ f))))
  T.vcomp₃ r5 (T.vcomp₃ r4 (T.vcomp₃ r3 (T.vcomp₃ r2 r1)))

/-- Normal form of `grayAssocRHS_body` as a 5-factor vertical chain of pure `GrayCategory`
3-cells separated by `eqToHom₂`s. -/
theorem gray_assocCohRHS_raw_nf (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
    let eK_HG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f
    let eHG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eOmL_khg := grayOmegaLAdjEquiv G eKH eKHG
    let eOmL_hgf := grayOmegaLAdjEquiv G eHG eHG_F
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let χNatR_gray := C.vcomp
      (C.hcomp (C.id₂ eK_HG_F.to)
        (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
          (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f))))
      ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
    let χNatL_gray := C.vcomp
      (C.hcomp (C.id₂ eKHGF_R.to)
        (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
          (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))))))
      ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
    ∃ h1 h2 h3 h4 h5 h6,
      grayAssocRHS_body S G F k h g f =
        C.vcomp (C.eqToHom₂ h1)
          (C.vcomp (C.hcomp (C.id₂ eKHGF_R.to) (C.hcomp (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)) (C.id₂ (C.comp₁ b₂ b₁))))
            (C.vcomp (C.eqToHom₂ h2)
              (C.vcomp (C.hcomp χNatL_gray (C.id₂ (C.comp₁ (eOmL_hgf.whiskerL_gray (F.F₁ k)).to (C.comp₁ b₂ b₁))))
                (C.vcomp (C.eqToHom₂ h3)
                  (C.vcomp (C.hcomp (C.id₂ s₃)
                      (C.hcomp (F.ωHom k (S.comp₁ h g) f)
                        (C.id₂ (C.comp₁ ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to b₁))))
                    (C.vcomp (C.eqToHom₂ h4)
                      (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) (C.hcomp (C.id₂ eK_HG_F.to) (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)))))
                        (C.vcomp (C.eqToHom₂ h5)
                          (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) (C.hcomp χNatR_gray (C.id₂ (eOmL_khg.whiskerR_gray (F.F₁ f)).to))))
                            (C.eqToHom₂ h6)))))))))) := by
  intro C eKH eKHG eHG eK_HG_F eHG_F eKHGF_R eOmL_khg eOmL_hgf s₂ s₃ b₁ b₂ χNatR_gray χNatL_gray
  dsimp only [grayAssocRHS_body]
  obtain ⟨w5, hr5⟩ := gray_assocCohRHS_r5_isEqToHom₂ S G F k h g f
  obtain ⟨w4a, w4b, hr4⟩ := gray_assocCohRHS_r4_eq S G F k h g f
  obtain ⟨w3a, w3b, hr3⟩ := gray_assocCohRHS_r3_eq S G F k h g f
  obtain ⟨w2a, w2b, hr2⟩ := gray_assocCohRHS_r2_eq S G F k h g f
  obtain ⟨w1a, w1b, w1c, hr1⟩ := gray_assocCohRHS_r1_eq S G F k h g f
  refine ⟨w4a.trans w5, w3a.trans w4b, w2a.trans w3b, w1a.trans w2b, w1b, w1c, ?_⟩
  rw [hr5, hr4, hr3, hr2, hr1]
  simp only [gray_vcomp₃_eq_a, (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc]
  rfl

/-- In any `GrayCategory`, the 3-step pentagon associator `b₃ • (b₂ • b₁)` equals `a₂ • a₁`. -/
private theorem gray_b3_b2_b1_eq_a2_a1 (G : GrayCategory) {a b c d e : G.Obj}
    (k : G.Hom₁ d e) (h : G.Hom₁ c d) (g : G.Hom₁ b c) (f : G.Hom₁ a b) :
    let C := G.hom a e
    let a₁ := C.eqToHom₁ (G.assoc₁ (G.comp₁ k h) g f)
    let a₂ := C.eqToHom₁ (G.assoc₁ k h (G.comp₁ g f))
    let b₁ := G.whiskerR₂ ((G.hom b e).eqToHom₁ (G.assoc₁ k h g)) f
    let b₂ := C.eqToHom₁ (G.assoc₁ k (G.comp₁ h g) f)
    let b₃ := G.whiskerL₂ k ((G.hom a d).eqToHom₁ (G.assoc₁ h g f))
    C.comp₁ b₃ (C.comp₁ b₂ b₁) = C.comp₁ a₂ a₁ := by
  intro C a₁ a₂ b₁ b₂ b₃
  have hWR : ∀ {x y : G.Hom₁ b e} (p : x = y),
      G.whiskerR₂ ((G.hom b e).eqToHom₁ p) f = C.eqToHom₁ (congrArg (fun u => G.comp₁ u f) p) := by
    intro _ _ p; cases p; exact G.whiskerR₂_id _ f
  have hWL : ∀ {x y : G.Hom₁ a d} (p : x = y),
      G.whiskerL₂ k ((G.hom a d).eqToHom₁ p) = C.eqToHom₁ (congrArg (G.comp₁ k) p) := by
    intro _ _ p; cases p; exact G.whiskerL₂_id k _
  have hComp : ∀ {x y z : C.Obj} (p : y = z) (q : x = y),
      C.comp₁ (C.eqToHom₁ p) (C.eqToHom₁ q) = C.eqToHom₁ (q.trans p) := by
    intro _ _ _ p q; cases p; cases q; exact C.id_comp₁ _
  dsimp only [a₁, a₂, b₁, b₂, b₃]
  rw [hWR, hWL, hComp, hComp, hComp]

/-- Abstract `Strict2Cat` helper: expanding a 2-factor `s2HPaste` where both factors are
sandwiched by `eqToHom₂`s. -/
private theorem s2HPaste_sandwich {C : Strict2Cat} {x y z x' y' z' : C.Obj}
    (e₁ : S2Equiv C x y) (e₂ : S2Equiv C y z)
    (d₁ : S2Equiv C x' y') (d₂ : S2Equiv C y' z')
    {p : C.Hom x x'} {m : C.Hom y y'} {q : C.Hom z z'}
    {s₁ t₁ : C.Hom x y'} (c₁ : C.Hom2 s₁ t₁)
    {s₂ t₂ : C.Hom y z'} (c₂ : C.Hom2 s₂ t₂)
    {w1a : t₁ = C.comp₁ d₁.to p} {w1b : C.comp₁ m e₁.to = s₁}
    {w2a : t₂ = C.comp₁ d₂.to m} {w2b : C.comp₁ q e₂.to = s₂} :
    ∃ h1 h2 h3,
      s2HPaste e₁ e₂ d₁ d₂
        (C.vcomp (C.eqToHom₂ w1a) (C.vcomp c₁ (C.eqToHom₂ w1b)))
        (C.vcomp (C.eqToHom₂ w2a) (C.vcomp c₂ (C.eqToHom₂ w2b))) =
      C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ d₂.to) c₁)
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp c₂ (C.id₂ e₁.to))
              (C.eqToHom₂ h3)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [S2Equiv.comp]; rw [w1a, C.assoc₁]
  · rw [w2a, C.assoc₁, w1b]
  · dsimp only [S2Equiv.comp]; rw [← C.assoc₁, w2b]
  · dsimp only [s2HPaste, S2Equiv.comp]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
      s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Abstract `Strict2Cat` lemma expanding the 3-layer `s2VPaste` in `grayAssocRHS_Φ_all`
into a 5-factor vertical chain matching `gray_assocCohRHS_raw_nf`. -/
private theorem s2_assocCohRHS_vpaste_eval {C : Strict2Cat}
    {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : C.Obj}
    (eL : S2Equiv C x₀ y₀) (eM1 : S2Equiv C x₁ y₁) (eM2 : S2Equiv C x₂ y₂) (eR : S2Equiv C x₃ y₃)
    {b₁ : C.Hom x₀ x₁} {b₂ : C.Hom x₁ x₂} {b₃ : C.Hom x₂ x₃}
    {s₁ : C.Hom y₀ y₁} {s₂ : C.Hom y₁ y₂} {s₃ : C.Hom y₂ y₃}
    {u5s u5t u4s u4t : C.Hom x₂ y₃} (f5 : C.Hom2 u5s u5t) (f4 : C.Hom2 u4s u4t)
    {u3s u3t : C.Hom x₁ y₂} (f3 : C.Hom2 u3s u3t)
    {u2s u2t u1s u1t : C.Hom x₀ y₁} (f2 : C.Hom2 u2s u2t) (f1 : C.Hom2 u1s u1t)
    {Φ1 : C.Hom2 (C.comp₁ s₁ eL.to) (C.comp₁ eM1.to b₁)}
    {Φ2 : C.Hom2 (C.comp₁ s₂ eM1.to) (C.comp₁ eM2.to b₂)}
    {Φ3 : C.Hom2 (C.comp₁ s₃ eM2.to) (C.comp₁ eR.to b₃)}
    {w3a : u5t = C.comp₁ eR.to b₃} {w3b : u4t = u5s} {w3c : C.comp₁ s₃ eM2.to = u4s}
    {w2a : u3t = C.comp₁ eM2.to b₂} {w2b : C.comp₁ s₂ eM1.to = u3s}
    {w1a : u2t = C.comp₁ eM1.to b₁} {w1b : u1t = u2s} {w1c : C.comp₁ s₁ eL.to = u1s}
    (h1 : Φ1 = C.vcomp (C.eqToHom₂ w1a) (C.vcomp f2 (C.vcomp (C.eqToHom₂ w1b) (C.vcomp f1 (C.eqToHom₂ w1c)))))
    (h2 : Φ2 = C.vcomp (C.eqToHom₂ w2a) (C.vcomp f3 (C.eqToHom₂ w2b)))
    (h3 : Φ3 = C.vcomp (C.eqToHom₂ w3a) (C.vcomp f5 (C.vcomp (C.eqToHom₂ w3b) (C.vcomp f4 (C.eqToHom₂ w3c))))) :
    ∃ hA1 hA2 hA3 hA4 hA5 hA6,
      s2VPaste eL eM2 eR Φ3 (s2VPaste eL eM1 eM2 Φ2 Φ1) =
      C.vcomp (C.eqToHom₂ hA1)
        (C.vcomp (C.hcomp f5 (C.id₂ (C.comp₁ b₂ b₁)))
          (C.vcomp (C.eqToHom₂ hA2)
            (C.vcomp (C.hcomp f4 (C.id₂ (C.comp₁ b₂ b₁)))
              (C.vcomp (C.eqToHom₂ hA3)
                (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp f3 (C.id₂ b₁)))
                  (C.vcomp (C.eqToHom₂ hA4)
                    (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) f2))
                      (C.vcomp (C.eqToHom₂ hA5)
                        (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) f1))
                          (C.eqToHom₂ hA6)))))))))) := by
  subst h1; subst h2; subst h3
  refine ⟨by rw [w3a, C.assoc₁],
    by rw [w3b],
    by rw [w2a, ← w3c, C.assoc₁, C.assoc₁],
    by rw [w1a, ← w2b, C.assoc₁],
    by rw [w1b],
    by rw [C.assoc₁, C.assoc₁, w1c], ?_⟩
  dsimp only [s2VPaste]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Abstract `Strict2Cat` paste-match lemma for `grayAssocRHS_body`: matches the 5-factor
normal form from `gray_assocCohRHS_raw_nf` with the 5-factor expansion of `s2VPaste`. -/
private theorem s2_assocCohRHS_paste_match {C : Strict2Cat}
    {x₀ x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ : C.Obj}
    {b₁ : C.Hom x₀ x₁} {b₂ : C.Hom x₁ x₂}
    {s₂ : C.Hom y₁ y₂} {s₃ : C.Hom y₂ y₃}
    {eR0 : C.Hom x₅ y₃} {eOmL_hgf : C.Hom x₂ x₄} {eHG_LR : C.Hom x₁ x₃}
    {ω3_s ω3_t : C.Hom x₂ x₅} (ω3 : C.Hom2 ω3_s ω3_t)
    {χL_s χL_t : C.Hom x₄ y₃} (χL : C.Hom2 χL_s χL_t)
    {ω2_s ω2_t : C.Hom x₃ y₂} (ω2 : C.Hom2 ω2_s ω2_t)
    {f2_s f2_t : C.Hom x₀ y₁} (f2 : C.Hom2 f2_s f2_t)
    {f1_s f1_t : C.Hom x₀ y₁} (f1 : C.Hom2 f1_s f1_t)
    {u₀ u₆ : C.Hom x₀ y₃}
    (h1 : C.comp₁ eR0 (C.comp₁ ω3_t (C.comp₁ b₂ b₁)) = u₆)
    (h2 : C.comp₁ χL_t (C.comp₁ eOmL_hgf (C.comp₁ b₂ b₁)) = C.comp₁ eR0 (C.comp₁ ω3_s (C.comp₁ b₂ b₁)))
    (h3 : C.comp₁ s₃ (C.comp₁ ω2_t (C.comp₁ eHG_LR b₁)) = C.comp₁ χL_s (C.comp₁ eOmL_hgf (C.comp₁ b₂ b₁)))
    (h4 : C.comp₁ s₃ (C.comp₁ s₂ f2_t) = C.comp₁ s₃ (C.comp₁ ω2_s (C.comp₁ eHG_LR b₁)))
    (h5 : C.comp₁ s₃ (C.comp₁ s₂ f1_t) = C.comp₁ s₃ (C.comp₁ s₂ f2_s))
    (h6 : u₀ = C.comp₁ s₃ (C.comp₁ s₂ f1_s))
    (hA1 : C.comp₁ (C.comp₁ eR0 ω3_t) (C.comp₁ b₂ b₁) = u₆)
    (hA2 : C.comp₁ (C.comp₁ χL_t eOmL_hgf) (C.comp₁ b₂ b₁) = C.comp₁ (C.comp₁ eR0 ω3_s) (C.comp₁ b₂ b₁))
    (hA3 : C.comp₁ s₃ (C.comp₁ (C.comp₁ ω2_t eHG_LR) b₁) = C.comp₁ (C.comp₁ χL_s eOmL_hgf) (C.comp₁ b₂ b₁))
    (hA4 : C.comp₁ s₃ (C.comp₁ s₂ f2_t) = C.comp₁ s₃ (C.comp₁ (C.comp₁ ω2_s eHG_LR) b₁))
    (hA5 : C.comp₁ s₃ (C.comp₁ s₂ f1_t) = C.comp₁ s₃ (C.comp₁ s₂ f2_s))
    (hA6 : u₀ = C.comp₁ s₃ (C.comp₁ s₂ f1_s)) :
    C.vcomp (C.eqToHom₂ h1)
      (C.vcomp (C.hcomp (C.id₂ eR0) (C.hcomp ω3 (C.id₂ (C.comp₁ b₂ b₁))))
        (C.vcomp (C.eqToHom₂ h2)
          (C.vcomp (C.hcomp χL (C.id₂ (C.comp₁ eOmL_hgf (C.comp₁ b₂ b₁))))
            (C.vcomp (C.eqToHom₂ h3)
              (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp ω2 (C.id₂ (C.comp₁ eHG_LR b₁))))
                (C.vcomp (C.eqToHom₂ h4)
                  (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) f2))
                    (C.vcomp (C.eqToHom₂ h5)
                      (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) f1))
                        (C.eqToHom₂ h6)))))))))) =
    C.vcomp (C.eqToHom₂ hA1)
      (C.vcomp (C.hcomp (C.hcomp (C.id₂ eR0) ω3) (C.id₂ (C.comp₁ b₂ b₁)))
        (C.vcomp (C.eqToHom₂ hA2)
          (C.vcomp (C.hcomp (C.hcomp χL (C.id₂ eOmL_hgf)) (C.id₂ (C.comp₁ b₂ b₁)))
            (C.vcomp (C.eqToHom₂ hA3)
              (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.hcomp ω2 (C.id₂ eHG_LR)) (C.id₂ b₁)))
                (C.vcomp (C.eqToHom₂ hA4)
                  (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) f2))
                    (C.vcomp (C.eqToHom₂ hA5)
                      (C.vcomp (C.hcomp (C.id₂ s₃) (C.hcomp (C.id₂ s₂) f1))
                        (C.eqToHom₂ hA6)))))))))) := by
  simp only [s2_hcomp_id_right_comp_a, s2_hcomp_assoc_mid_a,
    s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left,
    C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- The 3-layer `s2VPaste` normal form for `grayAssocRHS_body`. -/
private def grayAssocRHS_Φ_all (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL_r := eKHGF.comp ((grayOmegaLAdjEquiv G eKH eKHG).whiskerR_gray (F.F₁ f))
    let eR_r := eKHGF_R.comp ((grayOmegaRAdjEquiv G eGF eHGF).whiskerL_gray (F.F₁ k))
    let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let b₃ := G.whiskerL₂ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    C.Hom2 (C.comp₁ (C.comp₁ s₃ (C.comp₁ s₂ s₁)) eL_r.to) (C.comp₁ eR_r.to (C.comp₁ b₃ (C.comp₁ b₂ b₁))) :=
  let C := G.hom (F.mapObj a) (F.mapObj e)
  let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
  let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
  let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
  let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
  let eK_HG := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g)
  let eK_HG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f
  let eHG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f
  let eK_HGF_L := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f)
  let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
  let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
  let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
  let eOmL_khg := grayOmegaLAdjEquiv G eKH eKHG
  let eOmR_khg := grayOmegaRAdjEquiv G eHG eK_HG
  let eOmL_khgf := grayOmegaLAdjEquiv G eK_HG eK_HG_F
  let eOmR_khgf := grayOmegaRAdjEquiv G eHG_F eK_HGF_L
  let eOmL_hgf := grayOmegaLAdjEquiv G eHG eHG_F
  let eOmR_hgf := grayOmegaRAdjEquiv G eGF eHGF
  let eL_r := eKHGF.comp (eOmL_khg.whiskerR_gray (F.F₁ f))
  let eM1 := eK_HG_F.comp (eOmR_khg.whiskerR_gray (F.F₁ f))
  let eM1' := eOmL_khgf.comp ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f))
  let eM2 := eOmR_khgf.comp ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k))
  let eM2' := eK_HGF_L.comp (eOmL_hgf.whiskerL_gray (F.F₁ k))
  let eR_r := eKHGF_R.comp (eOmR_hgf.whiskerL_gray (F.F₁ k))
  let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
  let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
  let b2_mid := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f))
  let b₃ := G.whiskerL₂ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
  let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
  let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
  let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
  let hIdR : C.comp₁ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f))
      (G.whiskerL₂ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((G.hom (F.mapObj a) (F.mapObj b)).id₁ (F.F₁ f))) =
      G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f) := by
    rw [G.whiskerL₂_id, C.comp₁_id]
  let ψR := C.vcomp (C.eqToHom₂ hIdR)
    (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
      (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f)))
  let Φ_1a : C.Hom2 (C.comp₁ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)) (eOmL_khg.whiskerR_gray (F.F₁ f)).to)
      (C.comp₁ (eOmR_khg.whiskerR_gray (F.F₁ f)).to b₁) :=
    C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp eOmR_khg.to ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)))
      (C.vcomp (G.whiskerR₃ ((G.hom (F.mapObj b) (F.mapObj e)).vcomp ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂ ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm) (F.ωHom k h g)) (F.F₁ f))
        (C.eqToHom₂ (G.whiskerR₂_comp (F.F₂ (S.assoc₂ k h g)) eOmL_khg.to (F.F₁ f)).symm))
  let Φ_1b : C.Hom2 (C.comp₁ s₁ eKHGF.to) (C.comp₁ eK_HG_F.to (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f))) :=
    C.vcomp (C.hcomp (C.id₂ eK_HG_F.to) ψR)
      ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
  let Φ_R1 : C.Hom2 (C.comp₁ s₁ eL_r.to) (C.comp₁ eM1.to b₁) :=
    s2HPaste (eOmL_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eKHGF.toS2Equiv
      (eOmR_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eK_HG_F.toS2Equiv Φ_1a Φ_1b
  have hM1_eq : eM1.to = eM1'.to := by
    dsimp only [C, eM1, eM1', eOmR_khg, eOmL_khgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    simp only [G.interSrc_id_right, G.interSrc_id_left, G.whiskerR₂_comp,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  let Φ_2a : C.Hom2 (C.comp₁ b2_mid ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to)
      (C.comp₁ ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).to b₂) :=
    C.eqToHom₂ (G.whisker_mid₂ (F.F₁ k) eHG.to (F.F₁ f))
  let Φ_2b : C.Hom2 (C.comp₁ s₂ eOmL_khgf.to) (C.comp₁ eOmR_khgf.to b2_mid) :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k (S.comp₁ h g) f)
  let Φ_R2_raw : C.Hom2 (C.comp₁ s₂ eM1'.to) (C.comp₁ eM2.to b₂) :=
    s2HPaste ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).toS2Equiv eOmL_khgf.toS2Equiv
      ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).toS2Equiv eOmR_khgf.toS2Equiv Φ_2a Φ_2b
  let Φ_R2 : C.Hom2 (C.comp₁ s₂ eM1.to) (C.comp₁ eM2.to b₂) :=
    C.vcomp Φ_R2_raw (C.eqToHom₂ (congrArg (C.comp₁ s₂) hM1_eq))
  have hM2_eq : eM2.to = eM2'.to := by
    dsimp only [C, eM2, eM2', eOmR_khgf, eOmL_hgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    simp only [G.interSrc_id_left, G.interSrc_id_right, G.whiskerL₂_comp,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  let hIdL : C.comp₁ (G.whiskerR₂ ((G.hom (F.mapObj d) (F.mapObj e)).id₁ (F.F₁ k)) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
      (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))) =
      G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) := by
    rw [G.whiskerR₂_id, C.id_comp₁]
  let ψL := C.vcomp (C.eqToHom₂ hIdL)
    (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
      (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)))))
  let Φ_3a : C.Hom2 (C.comp₁ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))) (eOmL_hgf.whiskerL_gray (F.F₁ k)).to)
      (C.comp₁ (eOmR_hgf.whiskerL_gray (F.F₁ k)).to b₃) :=
    C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) eOmR_hgf.to ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))))
      (C.vcomp (G.whiskerL₃ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).vcomp ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂ ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm) (F.ωHom h g f)))
        (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) eOmL_hgf.to).symm))
  let Φ_3b : C.Hom2 (C.comp₁ s₃ eK_HGF_L.to) (C.comp₁ eKHGF_R.to (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)))) :=
    C.vcomp (C.hcomp (C.id₂ eKHGF_R.to) ψL)
      ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
  let Φ_R3_raw : C.Hom2 (C.comp₁ s₃ eM2'.to) (C.comp₁ eR_r.to b₃) :=
    s2HPaste (eOmL_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eK_HGF_L.toS2Equiv
      (eOmR_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eKHGF_R.toS2Equiv Φ_3a Φ_3b
  let Φ_R3 : C.Hom2 (C.comp₁ s₃ eM2.to) (C.comp₁ eR_r.to b₃) :=
    C.vcomp Φ_R3_raw (C.eqToHom₂ (congrArg (C.comp₁ s₃) hM2_eq))
  s2VPaste eL_r.toS2Equiv eM2.toS2Equiv eR_r.toS2Equiv Φ_R3
    (s2VPaste eL_r.toS2Equiv eM1.toS2Equiv eM2.toS2Equiv Φ_R2 Φ_R1)

/-- Identifying `grayAssocRHS_body` (sandwiched by `eqToHom₂`) with `grayAssocRHS_Φ_all`. -/
private theorem gray_assocCohRHS_body_eq_Φ_all (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL_r := eKHGF.comp ((grayOmegaLAdjEquiv G eKH eKHG).whiskerR_gray (F.F₁ f))
    let eR_r := eKHGF_R.comp ((grayOmegaRAdjEquiv G eGF eHGF).whiskerL_gray (F.F₁ k))
    let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let b₃ := G.whiskerL₂ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let c1 := G.toGPSTricategory.comp₂ (G.toGPSTricategory.comp₂ (F.χ₂ k h) (G.toGPSTricategory.id₂ (F.F₁ g))) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c2 := G.toGPSTricategory.comp₂ (F.χ₂ (S.comp₁ k h) g) (G.toGPSTricategory.id₂ (F.F₁ f))
    let c3 := F.χ₂ (S.comp₁ (S.comp₁ k h) g) f
    ∀ {hTop : F.assocCohTgt k h g f = C.comp₁ eR_r.to (C.comp₁ b₃ (C.comp₁ b₂ b₁))}
      {hBot : C.comp₁ (C.comp₁ s₃ (C.comp₁ s₂ s₁)) eL_r.to =
        G.toGPSTricategory.vcomp₂ s₃ (G.toGPSTricategory.vcomp₂ (G.toGPSTricategory.vcomp₂ s₂ s₁)
          (G.toGPSTricategory.vcomp₂ c3 (G.toGPSTricategory.vcomp₂ c2 c1)))},
      C.vcomp (C.eqToHom₂ hTop)
        (C.vcomp (grayAssocRHS_body S G F k h g f) (C.eqToHom₂ hBot)) =
      grayAssocRHS_Φ_all S G F k h g f := by
  intro C eKH eKHG eKHGF eGF eHGF eKHGF_R eL_r eR_r b₁ b₂ b₃ s₁ s₂ s₃ c1 c2 c3 hTop hBot
  let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
  let eK_HG := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g)
  let eK_HG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f
  let eHG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f
  let eK_HGF_L := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f)
  let eOmL_khg := grayOmegaLAdjEquiv G eKH eKHG
  let eOmR_khg := grayOmegaRAdjEquiv G eHG eK_HG
  let eOmL_khgf := grayOmegaLAdjEquiv G eK_HG eK_HG_F
  let eOmR_khgf := grayOmegaRAdjEquiv G eHG_F eK_HGF_L
  let eOmL_hgf := grayOmegaLAdjEquiv G eHG eHG_F
  let eOmR_hgf := grayOmegaRAdjEquiv G eGF eHGF
  let eM1 := eK_HG_F.comp (eOmR_khg.whiskerR_gray (F.F₁ f))
  let eM1' := eOmL_khgf.comp ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f))
  let eM2 := eOmR_khgf.comp ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k))
  let eM2' := eK_HGF_L.comp (eOmL_hgf.whiskerL_gray (F.F₁ k))
  let χNatR_gray := C.vcomp
    (C.hcomp (C.id₂ eK_HG_F.to)
      (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
        (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f))))
    ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
  let χNatL_gray := C.vcomp
    (C.hcomp (C.id₂ eKHGF_R.to)
      (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
        (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))))))
    ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
  obtain ⟨_, _, _, _, _, _, hRaw⟩ := gray_assocCohRHS_raw_nf S G F k h g f
  rw [hRaw]
  dsimp only [C]
  simp only [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  -- Expand each of the 3 `s2HPaste` layers of `grayAssocRHS_Φ_all`
  have hIdR : C.comp₁ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f))
      (G.whiskerL₂ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((G.hom (F.mapObj a) (F.mapObj b)).id₁ (F.F₁ f))) =
      G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f) := by
    rw [G.whiskerL₂_id, C.comp₁_id]
  have hIdL : C.comp₁ (G.whiskerR₂ ((G.hom (F.mapObj d) (F.mapObj e)).id₁ (F.F₁ k)) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
      (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))) =
      G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) := by
    rw [G.whiskerR₂_id, C.id_comp₁]
  have h1a :
      C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp eOmR_khg.to ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)))
        (C.vcomp (G.whiskerR₃ ((G.hom (F.mapObj b) (F.mapObj e)).vcomp ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂ ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm) (F.ωHom k h g)) (F.F₁ f))
          (C.eqToHom₂ (G.whiskerR₂_comp (F.F₂ (S.assoc₂ k h g)) eOmL_khg.to (F.F₁ f)).symm)) =
      C.vcomp (C.eqToHom₂ ((congrArg (fun z => G.whiskerR₂ z (F.F₁ f)) ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm).trans
            (G.whiskerR₂_comp eOmR_khg.to ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f))))
        (C.vcomp (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f))
          (C.eqToHom₂ (G.whiskerR₂_comp (F.F₂ (S.assoc₂ k h g)) eOmL_khg.to (F.F₁ f)).symm)) := by
    dsimp only [C]
    rw [G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂]
    erw [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
    rfl
  have h1b :
      C.vcomp (C.hcomp (C.id₂ eK_HG_F.to)
        (C.vcomp (C.eqToHom₂ hIdR)
          (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
            (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f)))))
        ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f)) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ eK_HG_F.to) hIdR))
        (C.vcomp χNatR_gray (C.eqToHom₂ rfl)) := by
    dsimp only [C, χNatR_gray]
    rw [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_self,
        (G.hom (F.mapObj a) (F.mapObj e)).vcomp_id]
    exact (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc _ _ _
  have hR1 : ∃ w1a w1b w1c,
      s2HPaste (eOmL_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eKHGF.toS2Equiv
        (eOmR_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eK_HG_F.toS2Equiv
        (C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp eOmR_khg.to ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)))
          (C.vcomp (G.whiskerR₃ ((G.hom (F.mapObj b) (F.mapObj e)).vcomp ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂ ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm) (F.ωHom k h g)) (F.F₁ f))
            (C.eqToHom₂ (G.whiskerR₂_comp (F.F₂ (S.assoc₂ k h g)) eOmL_khg.to (F.F₁ f)).symm)))
        (C.vcomp (C.hcomp (C.id₂ eK_HG_F.to)
          (C.vcomp (C.eqToHom₂ hIdR)
            (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
              (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f)))))
          ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))) =
      C.vcomp (C.eqToHom₂ w1a)
        (C.vcomp (C.hcomp (C.id₂ eK_HG_F.to) (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)))
          (C.vcomp (C.eqToHom₂ w1b)
            (C.vcomp (C.hcomp χNatR_gray (C.id₂ (eOmL_khg.whiskerR_gray (F.F₁ f)).to))
              (C.eqToHom₂ w1c)))) := by
    erw [h1a, h1b]
    exact s2HPaste_sandwich (eOmL_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eKHGF.toS2Equiv
      (eOmR_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eK_HG_F.toS2Equiv
      (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)) χNatR_gray
  have hR2_raw : ∃ w2a w2b,
      s2HPaste ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).toS2Equiv eOmL_khgf.toS2Equiv
        ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).toS2Equiv eOmR_khgf.toS2Equiv
        (C.eqToHom₂ (G.whisker_mid₂ (F.F₁ k) eHG.to (F.F₁ f)))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k (S.comp₁ h g) f)) =
      C.vcomp (C.eqToHom₂ w2a)
        (C.vcomp (C.hcomp (F.ωHom k (S.comp₁ h g) f) (C.id₂ ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to))
          (C.eqToHom₂ w2b)) :=
    s2HPaste_eqToHom₂_left (C := C)
      ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).toS2Equiv eOmL_khgf.toS2Equiv
      ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).toS2Equiv eOmR_khgf.toS2Equiv
      (F.ωHom k (S.comp₁ h g) f)
      (h₁ := G.whisker_mid₂ (F.F₁ k) eHG.to (F.F₁ f))
      (hA := (C.assoc₁ _ _ _).symm)
  have h3a :
      C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) eOmR_hgf.to ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))))
        (C.vcomp (G.whiskerL₃ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).vcomp ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂ ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm) (F.ωHom h g f)))
          (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) eOmL_hgf.to).symm)) =
      C.vcomp (C.eqToHom₂ ((congrArg (G.whiskerL₂ (F.F₁ k)) ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm).trans
            (G.whiskerL₂_comp (F.F₁ k) eOmR_hgf.to ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f))))))
        (C.vcomp (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f))
          (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) eOmL_hgf.to).symm)) := by
    dsimp only [C]
    erw [G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂,
      (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
  have h3b :
      C.vcomp (C.hcomp (C.id₂ eKHGF_R.to)
        (C.vcomp (C.eqToHom₂ hIdL)
          (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
            (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)))))))
        ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f)) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ eKHGF_R.to) hIdL))
        (C.vcomp χNatL_gray (C.eqToHom₂ rfl)) := by
    dsimp only [C, χNatL_gray]
    rw [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_self,
        (G.hom (F.mapObj a) (F.mapObj e)).vcomp_id]
    exact (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc _ _ _
  have hR3_raw : ∃ w3a w3b w3c,
      s2HPaste (eOmL_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eK_HGF_L.toS2Equiv
        (eOmR_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eKHGF_R.toS2Equiv
        (C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) eOmR_hgf.to ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))))
          (C.vcomp (G.whiskerL₃ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).vcomp ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂ ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm) (F.ωHom h g f)))
            (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) eOmL_hgf.to).symm)))
        (C.vcomp (C.hcomp (C.id₂ eKHGF_R.to)
          (C.vcomp (C.eqToHom₂ hIdL)
            (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
              (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)))))))
          ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))) =
      C.vcomp (C.eqToHom₂ w3a)
        (C.vcomp (C.hcomp (C.id₂ eKHGF_R.to) (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)))
          (C.vcomp (C.eqToHom₂ w3b)
            (C.vcomp (C.hcomp χNatL_gray (C.id₂ (eOmL_hgf.whiskerL_gray (F.F₁ k)).to))
              (C.eqToHom₂ w3c)))) := by
    erw [h3a, h3b]
    exact s2HPaste_sandwich (eOmL_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eK_HGF_L.toS2Equiv
      (eOmR_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eKHGF_R.toS2Equiv
      (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)) χNatL_gray
  obtain ⟨w1a, w1b, w1c, h1⟩ := hR1
  obtain ⟨w2a, w2b, h2⟩ := hR2_raw
  obtain ⟨w3a, w3b, w3c, h3⟩ := hR3_raw
  have hM1_eq : eM1.to = eM1'.to := by
    dsimp only [C, eM1, eM1', eOmR_khg, eOmL_khgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    simp only [G.interSrc_id_right, G.interSrc_id_left, G.whiskerR₂_comp,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  have hM2_eq : eM2.to = eM2'.to := by
    dsimp only [C, eM2, eM2', eOmR_khgf, eOmL_hgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    simp only [G.interSrc_id_left, G.interSrc_id_right, G.whiskerL₂_comp,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  have h2' : C.vcomp
      (s2HPaste ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).toS2Equiv eOmL_khgf.toS2Equiv
        ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).toS2Equiv eOmR_khgf.toS2Equiv
        (C.eqToHom₂ (G.whisker_mid₂ (F.F₁ k) eHG.to (F.F₁ f)))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k (S.comp₁ h g) f)))
      (C.eqToHom₂ (congrArg (C.comp₁ s₂) hM1_eq)) =
      C.vcomp (C.eqToHom₂ w2a)
        (C.vcomp (C.hcomp (F.ωHom k (S.comp₁ h g) f) (C.id₂ ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to))
          (C.eqToHom₂ ((congrArg (C.comp₁ s₂) hM1_eq).trans w2b))) := by
    rw [h2, C.vcomp_assoc, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  have h3' : C.vcomp
      (s2HPaste (eOmL_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eK_HGF_L.toS2Equiv
        (eOmR_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eKHGF_R.toS2Equiv
        (C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) eOmR_hgf.to ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))))
          (C.vcomp (G.whiskerL₃ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).vcomp ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂ ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm) (F.ωHom h g f)))
            (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) eOmL_hgf.to).symm)))
        (C.vcomp (C.hcomp (C.id₂ eKHGF_R.to)
          (C.vcomp (C.eqToHom₂ hIdL)
            (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
              (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)))))))
          ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))))
      (C.eqToHom₂ (congrArg (C.comp₁ s₃) hM2_eq)) =
      C.vcomp (C.eqToHom₂ w3a)
        (C.vcomp (C.hcomp (C.id₂ eKHGF_R.to) (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)))
          (C.vcomp (C.eqToHom₂ w3b)
            (C.vcomp (C.hcomp χNatL_gray (C.id₂ (eOmL_hgf.whiskerL_gray (F.F₁ k)).to))
              (C.eqToHom₂ ((congrArg (C.comp₁ s₃) hM2_eq).trans w3c))))) := by
    rw [h3, C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
  obtain ⟨_, _, _, _, _, _, hEval⟩ := s2_assocCohRHS_vpaste_eval (C := C)
    eL_r.toS2Equiv eM1.toS2Equiv eM2.toS2Equiv eR_r.toS2Equiv
    (C.hcomp (C.id₂ eKHGF_R.to) (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)))
    (C.hcomp χNatL_gray (C.id₂ (eOmL_hgf.whiskerL_gray (F.F₁ k)).to))
    (C.hcomp (F.ωHom k (S.comp₁ h g) f) (C.id₂ ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to))
    (C.hcomp (C.id₂ eK_HG_F.to) (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)))
    (C.hcomp χNatR_gray (C.id₂ (eOmL_khg.whiskerR_gray (F.F₁ f)).to))
    h1 h2' h3'
  exact (s2_assocCohRHS_paste_match (C := C)
    (G.whiskerL₃ (F.F₁ k) (F.ωHom h g f)) χNatL_gray (F.ωHom k (S.comp₁ h g) f)
    (C.hcomp (C.id₂ eK_HG_F.to) (G.whiskerR₃ (F.ωHom k h g) (F.F₁ f)))
    (C.hcomp χNatR_gray (C.id₂ (eOmL_khg.whiskerR_gray (F.F₁ f)).to))
    _ _ _ _ _ _ _ _ _ _ _ _).trans hEval.symm

/-- Unmating `grayAssocRHS_Φ_all` into the 5-factor pure `GrayCategory` chain. -/
private theorem gray_assocCohRHS_unmate_Φ_all (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (ωInv_khg : G.Hom₃
      ((G.hom (F.mapObj b) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))).inv
        (F.F₂ (S.assoc₂ k h g)))
      ((G.hom (F.mapObj b) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)).inv))
    (hω_khg : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))).toS2Equiv
        ((G.hom (F.mapObj b) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k h g)) = ωInv_khg)
    (ωInv_khgf : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f))).inv
        (F.F₂ (S.assoc₂ k (S.comp₁ h g) f)))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f)).inv))
    (hω_khgf : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k (S.comp₁ h g) f)) = ωInv_khgf)
    (ωInv_hgf : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj d)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))).inv
        (F.F₂ (S.assoc₂ h g f)))
      ((G.hom (F.mapObj a) (F.mapObj d)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)).inv))
    (hω_hgf : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj d)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm)
          (F.ωHom h g f)) = ωInv_hgf) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
    let eK_HG := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g)
    let eK_HGF_L := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f)
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eOmR_khg := grayOmegaRAdjEquiv G eHG eK_HG
    let eOmR_hgf := grayOmegaRAdjEquiv G eGF eHGF
    let eL_r := eKHGF.comp ((grayOmegaLAdjEquiv G eKH eKHG).whiskerR_gray (F.F₁ f))
    let eR_r := eKHGF_R.comp (eOmR_hgf.whiskerL_gray (F.F₁ k))
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let b₃ := G.whiskerL₂ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let χInvR_gray :=
      C.vcomp
        (C.hcomp
          (C.vcomp (C.eqToHom₂ (by rw [G.whiskerL₂_id, C.comp₁_id]))
            (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
              (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f))))
          (C.id₂ eKHGF.inv))
        ((F.χ a b e).invFun.natHom (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
    let χInvL_gray :=
      C.vcomp
        (C.hcomp
          (C.vcomp (C.eqToHom₂ (by rw [G.whiskerR₂_id, C.id_comp₁]))
            (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
              (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))))))
          (C.id₂ eK_HGF_L.inv))
        ((F.χ a d e).invFun.natHom (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
    ∃ h1 h2 h3 h4 h5 h6,
      s2UnmateNat eL_r.toS2Equiv eR_r.toS2Equiv (grayAssocRHS_Φ_all S G F k h g f) =
        C.vcomp (C.eqToHom₂ h1)
          (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.id₂ b₂) (C.hcomp (G.whiskerR₃ ωInv_khg (F.F₁ f)) (C.id₂ eKHGF.inv))))
            (C.vcomp (C.eqToHom₂ h2)
              (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.id₂ b₂) (C.hcomp (C.id₂ (eOmR_khg.whiskerR_gray (F.F₁ f)).inv) χInvR_gray)))
                (C.vcomp (C.eqToHom₂ h3)
                  (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.hcomp (C.id₂ ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).inv) ωInv_khgf) (C.id₂ s₁)))
                    (C.vcomp (C.eqToHom₂ h4)
                      (C.vcomp (C.hcomp (C.hcomp (G.whiskerL₃ (F.F₁ k) ωInv_hgf) (C.id₂ eK_HGF_L.inv)) (C.id₂ (C.comp₁ s₂ s₁)))
                        (C.vcomp (C.eqToHom₂ h5)
                          (C.vcomp (C.hcomp (C.hcomp (C.id₂ (eOmR_hgf.whiskerL_gray (F.F₁ k)).inv) χInvL_gray) (C.id₂ (C.comp₁ s₂ s₁)))
                            (C.eqToHom₂ h6)))))))))) := by
  intro C eKH eKHG eKHGF eHG eK_HG eK_HGF_L eGF eHGF eKHGF_R eOmR_khg eOmR_hgf eL_r eR_r b₂ b₃ s₁ s₂ χInvR_gray χInvL_gray
  let eK_HG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f
  let eHG_F := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f
  let eOmL_khg := grayOmegaLAdjEquiv G eKH eKHG
  let eOmL_khgf := grayOmegaLAdjEquiv G eK_HG eK_HG_F
  let eOmR_khgf := grayOmegaRAdjEquiv G eHG_F eK_HGF_L
  let eOmL_hgf := grayOmegaLAdjEquiv G eHG eHG_F
  let eM1 := eK_HG_F.comp (eOmR_khg.whiskerR_gray (F.F₁ f))
  let eM1' := eOmL_khgf.comp ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f))
  let eM2 := eOmR_khgf.comp ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k))
  let eM2' := eK_HGF_L.comp (eOmL_hgf.whiskerL_gray (F.F₁ k))
  let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
  let b2_mid := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f))
  let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
  let hIdR : C.comp₁ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f))
      (G.whiskerL₂ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((G.hom (F.mapObj a) (F.mapObj b)).id₁ (F.F₁ f))) =
      G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f) := by
    rw [G.whiskerL₂_id, C.comp₁_id]
  let ψR := C.vcomp (C.eqToHom₂ hIdR)
    (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
      (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f)))
  let Φ_1a : C.Hom2 (C.comp₁ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)) (eOmL_khg.whiskerR_gray (F.F₁ f)).to)
      (C.comp₁ (eOmR_khg.whiskerR_gray (F.F₁ f)).to b₁) :=
    C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp eOmR_khg.to ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)))
      (C.vcomp (G.whiskerR₃ ((G.hom (F.mapObj b) (F.mapObj e)).vcomp ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂ ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm) (F.ωHom k h g)) (F.F₁ f))
        (C.eqToHom₂ (G.whiskerR₂_comp (F.F₂ (S.assoc₂ k h g)) eOmL_khg.to (F.F₁ f)).symm))
  let Φ_1b : C.Hom2 (C.comp₁ s₁ eKHGF.to) (C.comp₁ eK_HG_F.to (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f))) :=
    C.vcomp (C.hcomp (C.id₂ eK_HG_F.to) ψR)
      ((F.χ a b e).toFun.natInv (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
  let Φ_R1 : C.Hom2 (C.comp₁ s₁ eL_r.to) (C.comp₁ eM1.to b₁) :=
    s2HPaste (eOmL_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eKHGF.toS2Equiv
      (eOmR_khg.whiskerR_gray (F.F₁ f)).toS2Equiv eK_HG_F.toS2Equiv Φ_1a Φ_1b
  have hM1_eq : eM1.to = eM1'.to := by
    dsimp only [C, eM1, eM1', eOmR_khg, eOmL_khgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    simp only [G.interSrc_id_right, G.interSrc_id_left, G.whiskerR₂_comp,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  let Φ_2a : C.Hom2 (C.comp₁ b2_mid ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).to)
      (C.comp₁ ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).to b₂) :=
    C.eqToHom₂ (G.whisker_mid₂ (F.F₁ k) eHG.to (F.F₁ f))
  let Φ_2b : C.Hom2 (C.comp₁ s₂ eOmL_khgf.to) (C.comp₁ eOmR_khgf.to b2_mid) :=
    C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (F.ωHom k (S.comp₁ h g) f)
  let Φ_R2_raw : C.Hom2 (C.comp₁ s₂ eM1'.to) (C.comp₁ eM2.to b₂) :=
    s2HPaste ((eHG.whiskerL_gray (F.F₁ k)).whiskerR_gray (F.F₁ f)).toS2Equiv eOmL_khgf.toS2Equiv
      ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).toS2Equiv eOmR_khgf.toS2Equiv Φ_2a Φ_2b
  let Φ_R2 : C.Hom2 (C.comp₁ s₂ eM1.to) (C.comp₁ eM2.to b₂) :=
    C.vcomp Φ_R2_raw (C.eqToHom₂ (congrArg (C.comp₁ s₂) hM1_eq))
  have hM2_eq : eM2.to = eM2'.to := by
    dsimp only [C, eM2, eM2', eOmR_khgf, eOmL_hgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
      S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
      S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    simp only [G.interSrc_id_left, G.interSrc_id_right, G.whiskerL₂_comp,
      (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
  let hIdL : C.comp₁ (G.whiskerR₂ ((G.hom (F.mapObj d) (F.mapObj e)).id₁ (F.F₁ k)) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
      (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))) =
      G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) := by
    rw [G.whiskerR₂_id, C.id_comp₁]
  let ψL := C.vcomp (C.eqToHom₂ hIdL)
    (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
      (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)))))
  let Φ_3a : C.Hom2 (C.comp₁ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))) (eOmL_hgf.whiskerL_gray (F.F₁ k)).to)
      (C.comp₁ (eOmR_hgf.whiskerL_gray (F.F₁ k)).to b₃) :=
    C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) eOmR_hgf.to ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))))
      (C.vcomp (G.whiskerL₃ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).vcomp ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂ ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm) (F.ωHom h g f)))
        (C.eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) (F.F₂ (S.assoc₂ h g f)) eOmL_hgf.to).symm))
  let Φ_3b : C.Hom2 (C.comp₁ s₃ eK_HGF_L.to) (C.comp₁ eKHGF_R.to (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f)))) :=
    C.vcomp (C.hcomp (C.id₂ eKHGF_R.to) ψL)
      ((F.χ a d e).toFun.natInv (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
  let Φ_R3_raw : C.Hom2 (C.comp₁ s₃ eM2'.to) (C.comp₁ eR_r.to b₃) :=
    s2HPaste (eOmL_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eK_HGF_L.toS2Equiv
      (eOmR_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv eKHGF_R.toS2Equiv Φ_3a Φ_3b
  let Φ_R3 : C.Hom2 (C.comp₁ s₃ eM2.to) (C.comp₁ eR_r.to b₃) :=
    C.vcomp Φ_R3_raw (C.eqToHom₂ (congrArg (C.comp₁ s₃) hM2_eq))
  -- Unmate layer 1
  have hUnmR1 : ∃ w1 w2 w3, s2UnmateNat eL_r.toS2Equiv eM1.toS2Equiv Φ_R1 =
      C.vcomp (C.eqToHom₂ w1)
        (C.vcomp (C.hcomp (G.whiskerR₃ ωInv_khg (F.F₁ f)) (C.id₂ eKHGF.inv))
          (C.vcomp (C.eqToHom₂ w2)
            (C.vcomp (C.hcomp (C.id₂ (eOmR_khg.whiskerR_gray (F.F₁ f)).inv) χInvR_gray)
              (C.eqToHom₂ w3)))) := by
    have hU1a : s2UnmateNat (eOmL_khg.whiskerR_gray (F.F₁ f)).toS2Equiv (eOmR_khg.whiskerR_gray (F.F₁ f)).toS2Equiv Φ_1a =
        (G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂ (G.whiskerR₂_comp ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) eOmL_khg.inv (F.F₁ f)))
          ((G.hom (F.mapObj a) (F.mapObj e)).vcomp (G.whiskerR₃ ωInv_khg (F.F₁ f))
            ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂ (G.whiskerR₂_comp eOmR_khg.inv (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)).symm)) := by
      dsimp only [Φ_1a, S2AdjEquiv.whiskerR_gray]
      exact (s2UnmateNat_whiskerR_gray eOmL_khg.toS2Equiv eOmR_khg.toS2Equiv
        ((G.hom (F.mapObj b) (F.mapObj e)).vcomp ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂ ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm) (F.ωHom k h g))
        (F.F₁ f)).trans (congrArg (fun z => (G.hom (F.mapObj a) (F.mapObj e)).vcomp _ ((G.hom (F.mapObj a) (F.mapObj e)).vcomp (G.whiskerR₃ z (F.F₁ f)) _)) hω_khg)
    have hU1b : s2UnmateNat eKHGF.toS2Equiv eK_HG_F.toS2Equiv Φ_1b = χInvR_gray := by
      dsimp only [C, Φ_1b, χInvR_gray]
      exact (s2UnmateNat_vcomp_right eKHGF.toS2Equiv eK_HG_F.toS2Equiv ψR _).trans
        (congrArg ((G.hom (F.mapObj a) (F.mapObj e)).vcomp _)
          (s2UnmateNat_psNatInv (F.χ a b e)
            (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [C, eL_r, S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
      rw [G.whiskerR₂_comp, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
    · dsimp only [C, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
      rw [G.whiskerR₂_comp, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
    · dsimp only [C, eM1, S2AdjEquiv.comp, S2Equiv.comp]
      exact (G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _
    · dsimp only [C, Φ_R1, eL_r, eM1, S2AdjEquiv.comp]
      rw [s2UnmateNat_hpaste, hU1a, hU1b]
      erw [s2_hcomp_vcomp_left, s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_right]
      simp only [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
      rfl
  -- Unmate layer 2
  have hUnmR2 : ∃ w1 w2, s2UnmateNat eM1.toS2Equiv eM2.toS2Equiv Φ_R2 =
      C.vcomp (C.eqToHom₂ w1)
        (C.vcomp (C.hcomp (C.id₂ ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).inv) ωInv_khgf)
          (C.eqToHom₂ w2)) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [C, eM1, eM1', eOmR_khg, eOmL_khgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
        S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
        S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
      rw [G.whiskerR₂_comp, ← (G.hom (F.mapObj a) (F.mapObj e)).assoc₁,
          ← G.whisker_mid₂ (F.F₁ k) eHG.inv (F.F₁ f), (G.hom (F.mapObj a) (F.mapObj e)).assoc₁,
          (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
    · dsimp only [C, eM2, S2AdjEquiv.comp, S2Equiv.comp]
      exact (G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _
    · dsimp only [C, Φ_R2]
      rw [s2UnmateNat_grayAssocR_m1 G eHG eK_HG eK_HG_F eM2.toS2Equiv]
      rw [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
          s2_eqToHom₂_self, (G.hom (F.mapObj a) (F.mapObj e)).vcomp_id]
      dsimp only [Φ_R2_raw, eM2, S2AdjEquiv.comp]
      erw [s2UnmateNat_hpaste,
          s2UnmateNat_eqToHom₂_whiskerLR_gray G (F.F₁ k) eHG (F.F₁ f),
          show s2UnmateNat eOmL_khgf.toS2Equiv eOmR_khgf.toS2Equiv Φ_2b = ωInv_khgf from hω_khgf]
      erw [s2_eqToHom₂_hcomp_id_right, Strict2Cat.vcomp_eqToHom₂_assoc,
        Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
      rfl
  -- Unmate layer 3
  have hUnmR3 : ∃ w1 w2 w3, s2UnmateNat eM2.toS2Equiv eR_r.toS2Equiv Φ_R3 =
      C.vcomp (C.eqToHom₂ w1)
        (C.vcomp (C.hcomp (G.whiskerL₃ (F.F₁ k) ωInv_hgf) (C.id₂ eK_HGF_L.inv))
          (C.vcomp (C.eqToHom₂ w2)
            (C.vcomp (C.hcomp (C.id₂ (eOmR_hgf.whiskerL_gray (F.F₁ k)).inv) χInvL_gray)
              (C.eqToHom₂ w3)))) := by
    have hU3a : s2UnmateNat (eOmL_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv (eOmR_hgf.whiskerL_gray (F.F₁ k)).toS2Equiv Φ_3a =
        (G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f))) eOmL_hgf.inv))
          ((G.hom (F.mapObj a) (F.mapObj e)).vcomp (G.whiskerL₃ (F.F₁ k) ωInv_hgf)
            ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂ (G.whiskerL₂_comp (F.F₁ k) eOmR_hgf.inv (F.F₂ (S.assoc₂ h g f))).symm)) := by
      dsimp only [Φ_3a, S2AdjEquiv.whiskerL_gray]
      exact (s2UnmateNat_whiskerL_gray (F.F₁ k) eOmL_hgf.toS2Equiv eOmR_hgf.toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj d)).vcomp ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂ ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm) (F.ωHom h g f))).trans
        (congrArg (fun z => (G.hom (F.mapObj a) (F.mapObj e)).vcomp _ ((G.hom (F.mapObj a) (F.mapObj e)).vcomp (G.whiskerL₃ (F.F₁ k) z) _)) hω_hgf)
    have hU3b : s2UnmateNat eK_HGF_L.toS2Equiv eKHGF_R.toS2Equiv Φ_3b = χInvL_gray := by
      dsimp only [C, Φ_3b, χInvL_gray]
      exact (s2UnmateNat_vcomp_right eK_HGF_L.toS2Equiv eKHGF_R.toS2Equiv ψL _).trans
        (congrArg ((G.hom (F.mapObj a) (F.mapObj e)).vcomp _)
          (s2UnmateNat_psNatInv (F.χ a d e)
            (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [C, eM2, eM2', eOmR_khgf, eOmL_hgf, grayOmegaRAdjEquiv, grayOmegaLAdjEquiv,
        S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
        S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
      rw [G.whiskerL₂_comp, G.whiskerL₂_comp, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁,
          (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
    · dsimp only [C, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
      rw [G.whiskerL₂_comp, (G.hom (F.mapObj a) (F.mapObj e)).assoc₁]
    · dsimp only [C, eR_r, S2AdjEquiv.comp, S2Equiv.comp]
      exact (G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _
    · dsimp only [C, Φ_R3]
      rw [s2UnmateNat_grayAssocR_m2 G eHG eHG_F eK_HGF_L eR_r.toS2Equiv]
      rw [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq,
          s2_eqToHom₂_self, (G.hom (F.mapObj a) (F.mapObj e)).vcomp_id]
      dsimp only [Φ_R3_raw, eR_r, S2AdjEquiv.comp]
      erw [s2UnmateNat_hpaste, hU3a, hU3b]
      erw [s2_hcomp_vcomp_left, s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_hcomp_id_right]
      simp only [(G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
      erw [Strict2Cat.vcomp_eqToHom₂_assoc]
      rfl
  -- Combine all 3 layers via `s2UnmateNat_vpaste`
  obtain ⟨u1a, u1b, u1c, hU1⟩ := hUnmR1
  obtain ⟨u2a, u2b, hU2⟩ := hUnmR2
  obtain ⟨u3a, u3b, u3c, hU3⟩ := hUnmR3
  have hΦ_def : grayAssocRHS_Φ_all S G F k h g f =
      s2VPaste eL_r.toS2Equiv eM2.toS2Equiv eR_r.toS2Equiv Φ_R3
        (s2VPaste eL_r.toS2Equiv eM1.toS2Equiv eM2.toS2Equiv Φ_R2 Φ_R1) := rfl
  refine ⟨
    by dsimp only [C] at u1a ⊢; rw [u1a]; simp only [(G.hom (F.mapObj a) (F.mapObj e)).assoc₁]; rfl,
    by dsimp only [C] at u1b ⊢; rw [u1b],
    by dsimp only [C] at u1c u2a ⊢; rw [u2a, ← (G.hom (F.mapObj a) (F.mapObj e)).assoc₁, ← u1c]; simp only [(G.hom (F.mapObj a) (F.mapObj e)).assoc₁],
    by dsimp only [C] at u2b u3a ⊢; rw [u3a, ← u2b]; simp only [(G.hom (F.mapObj a) (F.mapObj e)).assoc₁],
    by dsimp only [C] at u3b ⊢; rw [u3b],
    by dsimp only [C] at u3c ⊢; rw [← (G.hom (F.mapObj a) (F.mapObj e)).assoc₁, u3c],
    ?_⟩
  dsimp only [C] at hU1 hU2 hU3 ⊢
  rw [hΦ_def,
      s2UnmateNat_vpaste eL_r.toS2Equiv eM2 eR_r.toS2Equiv Φ_R3 _,
      s2UnmateNat_vpaste eL_r.toS2Equiv eM1 eM2.toS2Equiv Φ_R2 Φ_R1,
      hU1, hU2, hU3]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    (G.hom (F.mapObj a) (F.mapObj e)).vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Abstract `Strict2Cat` 5-factor vertical reassociation helper. -/
private theorem s2_vcomp_5factor_reassoc {C : Strict2Cat} {X Y : C.Obj}
    {u₀' u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ : C.Hom X Y}
    (hL : u₁₁ = u₁₂) (h1 : u₁₀ = u₁₁) (f1 : C.Hom2 u₉ u₁₀)
    (h2 : u₈ = u₉) (f2 : C.Hom2 u₇ u₈)
    (h3 : u₆ = u₇) (f3 : C.Hom2 u₅ u₆)
    (h4 : u₄ = u₅) (f4 : C.Hom2 u₃ u₄)
    (h5 : u₂ = u₃) (f5 : C.Hom2 u₁ u₂)
    (h6 : u₀ = u₁) (hR : u₀' = u₀) :
    C.vcomp (C.eqToHom₂ hL)
      (C.vcomp
        (C.vcomp (C.eqToHom₂ h1)
          (C.vcomp f1 (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp f2 (C.vcomp (C.eqToHom₂ h3)
              (C.vcomp f3 (C.vcomp (C.eqToHom₂ h4)
                (C.vcomp f4 (C.vcomp (C.eqToHom₂ h5)
                  (C.vcomp f5 (C.eqToHom₂ h6)))))))))))
        (C.eqToHom₂ hR)) =
    C.vcomp (C.eqToHom₂ (h1.trans hL))
      (C.vcomp f1 (C.vcomp (C.eqToHom₂ h2)
        (C.vcomp f2 (C.vcomp (C.eqToHom₂ h3)
          (C.vcomp f3 (C.vcomp (C.eqToHom₂ h4)
            (C.vcomp f4 (C.vcomp (C.eqToHom₂ h5)
              (C.vcomp f5 (C.eqToHom₂ (hR.trans h6))))))))))) := by
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]

/-- Core unmating step for `gray_assocCohRHS_body_unmate`, abstracting `Φ_raw` so the kernel
never unfolds `grayAssocRHS_body` during `s2UnmateNat` rewriting. -/
private theorem gray_assocCohRHS_body_unmate_from_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (ωInv_khg : G.Hom₃
      ((G.hom (F.mapObj b) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))).inv
        (F.F₂ (S.assoc₂ k h g)))
      ((G.hom (F.mapObj b) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)).inv))
    (hω_khg : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))).toS2Equiv
        ((G.hom (F.mapObj b) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k h g)) = ωInv_khg)
    (ωInv_khgf : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f))).inv
        (F.F₂ (S.assoc₂ k (S.comp₁ h g) f)))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f)).inv))
    (hω_khgf : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k (S.comp₁ h g) f)) = ωInv_khgf)
    (ωInv_hgf : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj d)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))).inv
        (F.F₂ (S.assoc₂ h g f)))
      ((G.hom (F.mapObj a) (F.mapObj d)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)).inv))
    (hω_hgf : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj d)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm)
          (F.ωHom h g f)) = ωInv_hgf)
    (Φ_raw : (G.hom (F.mapObj a) (F.mapObj e)).Hom2
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f)))
        ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
          ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
            (F.F₂ (S.assoc₂ k (S.comp₁ h g) f))
            (F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))))
          (grayAssocLLAdjEquiv G
            (trihomChiAdjEquiv F.toTrihomomorphismData k h)
            (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
            (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).to))
      (F.assocCohTgt k h g f))
    (hBodyEq :
      let C := G.hom (F.mapObj a) (F.mapObj e)
      let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
      let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
      let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
      let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
      let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
      let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
      let eL_r := eKHGF.comp ((grayOmegaLAdjEquiv G eKH eKHG).whiskerR_gray (F.F₁ f))
      let eR_r := eKHGF_R.comp ((grayOmegaRAdjEquiv G eGF eHGF).whiskerL_gray (F.F₁ k))
      let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
      let b₁ := G.whiskerR₂ ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g))) (F.F₁ f)
      let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
      let b₃ := G.whiskerL₂ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
      let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
      let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
      let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
      ∀ {hTop : F.assocCohTgt k h g f = C.comp₁ eR_r.to (C.comp₁ b₃ (C.comp₁ b₂ b₁))}
        {hBot : C.comp₁ (C.comp₁ s₃ (C.comp₁ s₂ s₁)) eL_r.to =
          C.comp₁ s₃ (C.comp₁ (C.comp₁ s₂ s₁) eL.to)},
        C.vcomp (C.eqToHom₂ hTop) (C.vcomp Φ_raw (C.eqToHom₂ hBot)) =
        grayAssocRHS_Φ_all S G F k h g f) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
    let eK_HG := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g)
    let eK_HGF_L := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f)
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eOmR_khg := grayOmegaRAdjEquiv G eHG eK_HG
    let eOmR_hgf := grayOmegaRAdjEquiv G eGF eHGF
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let eR := grayAssocRRAdjEquiv G eGF eHGF eKHGF_R
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let b₃ := G.whiskerL₂ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let t := C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)
    let u := C.eqToHom₂ (C.assoc₁ s₃ (C.comp₁ s₂ s₁) eL.to)
    let χInvR_gray :=
      C.vcomp
        (C.hcomp
          (C.vcomp (C.eqToHom₂ (by rw [G.whiskerL₂_id, C.comp₁_id]))
            (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
              (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f))))
          (C.id₂ eKHGF.inv))
        ((F.χ a b e).invFun.natHom (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
    let χInvL_gray :=
      C.vcomp
        (C.hcomp
          (C.vcomp (C.eqToHom₂ (by rw [G.whiskerR₂_id, C.id_comp₁]))
            (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
              (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))))))
          (C.id₂ eK_HGF_L.inv))
        ((F.χ a d e).invFun.natHom (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
    ∃ h1 h2 h3 h4 h5 h6,
      s2UnmateNat eL.toS2Equiv eR.toS2Equiv (C.vcomp t (C.vcomp Φ_raw u)) =
        C.vcomp (C.eqToHom₂ h1)
          (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.id₂ b₂) (C.hcomp (G.whiskerR₃ ωInv_khg (F.F₁ f)) (C.id₂ eKHGF.inv))))
            (C.vcomp (C.eqToHom₂ h2)
              (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.id₂ b₂) (C.hcomp (C.id₂ (eOmR_khg.whiskerR_gray (F.F₁ f)).inv) χInvR_gray)))
                (C.vcomp (C.eqToHom₂ h3)
                  (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.hcomp (C.id₂ ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).inv) ωInv_khgf) (C.id₂ s₁)))
                    (C.vcomp (C.eqToHom₂ h4)
                      (C.vcomp (C.hcomp (C.hcomp (G.whiskerL₃ (F.F₁ k) ωInv_hgf) (C.id₂ eK_HGF_L.inv)) (C.id₂ (C.comp₁ s₂ s₁)))
                        (C.vcomp (C.eqToHom₂ h5)
                          (C.vcomp (C.hcomp (C.hcomp (C.id₂ (eOmR_hgf.whiskerL_gray (F.F₁ k)).inv) χInvL_gray) (C.id₂ (C.comp₁ s₂ s₁)))
                            (C.eqToHom₂ h6)))))))))) := by
  intro C eKH eKHG eKHGF eHG eK_HG eK_HGF_L eGF eHGF eKHGF_R eOmR_khg eOmR_hgf eL eR b₂ b₃ s₁ s₂ s₃ t u χInvR_gray χInvL_gray
  let eL_r := eKHGF.comp ((grayOmegaLAdjEquiv G eKH eKHG).whiskerR_gray (F.F₁ f))
  let eR_r := eKHGF_R.comp (eOmR_hgf.whiskerL_gray (F.F₁ k))
  let Φ_body := C.vcomp t (C.vcomp Φ_raw u)
  obtain ⟨h1, h2, h3, h4, h5, h6, hUnm⟩ :=
    gray_assocCohRHS_unmate_Φ_all S G F k h g f ωInv_khg hω_khg ωInv_khgf hω_khgf ωInv_hgf hω_hgf
  have hLto : eL.to = eL_r.to := by
    dsimp only [C, eL, eL_r, grayAssocLLAdjEquiv, grayOmegaLAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
      S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray]
    simp only [G.whiskerR₂_comp, G.interSrc_id_right]
  have hRto : eR.to = eR_r.to := by
    dsimp only [C, eR, eR_r, eOmR_hgf, grayAssocRRAdjEquiv, grayOmegaRAdjEquiv, S2AdjEquiv.rebind, S2Equiv.rebind,
      S2AdjEquiv.comp, S2Equiv.comp, S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray]
    simp only [G.whiskerL₂_comp, G.interSrc_id_left]
  have hReL := s2UnmateNat_rebind_left' eL_r.toS2Equiv hLto rfl eR.toS2Equiv Φ_body
  have hReR := s2UnmateNat_rebind_right eL_r.toS2Equiv eR_r.toS2Equiv hRto rfl
    (C.vcomp Φ_body (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ s₃ (C.comp₁ s₂ s₁))) hLto.symm)))
  have hP := gray_b3_b2_b1_eq_a2_a1 G (F.F₁ k) (F.F₁ h) (F.F₁ g) (F.F₁ f)
  have hInner :
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ eR_r.to) hP.symm))
        (C.vcomp (C.eqToHom₂ (congrArg (fun z => C.comp₁ z _) hRto))
          (C.vcomp Φ_body (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ s₃ (C.comp₁ s₂ s₁))) hLto.symm)))) =
      grayAssocRHS_Φ_all S G F k h g f := by
    dsimp only [Φ_body, t, u]
    simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc, Strict2Cat.vcomp_eqToHom₂_eq]
    exact hBodyEq
  have hChain : s2UnmateNat eL.toS2Equiv eR.toS2Equiv Φ_body =
      C.vcomp (C.eqToHom₂ (congrArg (fun z => C.comp₁ z eL_r.inv) hP))
        (C.vcomp (s2UnmateNat eL_r.toS2Equiv eR_r.toS2Equiv (grayAssocRHS_Φ_all S G F k h g f))
          (C.eqToHom₂ rfl)) := by
    have h0 := hReL.trans hReR
    have h1' : s2UnmateNat eL_r.toS2Equiv eR_r.toS2Equiv
          (C.vcomp (C.eqToHom₂ (congrArg (fun z => C.comp₁ z _) hRto))
            (C.vcomp Φ_body (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ s₃ (C.comp₁ s₂ s₁))) hLto.symm)))) =
        C.vcomp (C.eqToHom₂ (congrArg (fun z => C.comp₁ z eL_r.inv) hP))
          (s2UnmateNat eL_r.toS2Equiv eR_r.toS2Equiv (grayAssocRHS_Φ_all S G F k h g f)) := by
      have hB := s2UnmateNat_vcomp_right eL_r.toS2Equiv eR_r.toS2Equiv (C.eqToHom₂ hP) (grayAssocRHS_Φ_all S G F k h g f)
      rw [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right] at hB
      have hLHS : C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ eR_r.to) hP)) (grayAssocRHS_Φ_all S G F k h g f) =
          C.vcomp (C.eqToHom₂ (congrArg (fun z => C.comp₁ z _) hRto))
            (C.vcomp Φ_body (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ s₃ (C.comp₁ s₂ s₁))) hLto.symm))) := by
        rw [← hInner, ← C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_eq, s2_eqToHom₂_self, C.id_vcomp]
      rw [hLHS] at hB
      exact hB
    exact (h0.trans h1').trans (congrArg (C.vcomp _) (C.vcomp_id _).symm)
  exact ⟨_, h2, h3, h4, h5, _,
    hChain.trans <|
    (congrArg (fun z => C.vcomp _ (C.vcomp z _)) hUnm).trans <|
    s2_vcomp_5factor_reassoc (C := C) _ _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- Full polymorphic unmating of `grayAssocRHS_body` into a pure 5-factor `GrayCategory` chain,
with zero `G.toGPSTricategory.*` terms. -/
theorem gray_assocCohRHS_body_unmate (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (ωInv_khg : G.Hom₃
      ((G.hom (F.mapObj b) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))).inv
        (F.F₂ (S.assoc₂ k h g)))
      ((G.hom (F.mapObj b) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ g)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)).inv))
    (hω_khg : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))).toS2Equiv
        ((G.hom (F.mapObj b) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj b) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj b) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k h g)) = ωInv_khg)
    (ωInv_khgf : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f))).inv
        (F.F₂ (S.assoc₂ k (S.comp₁ h g) f)))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ (S.comp₁ h g)) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f)).inv))
    (hω_khgf : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g))
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k (S.comp₁ h g)) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k (S.comp₁ h g) f)) = ωInv_khgf)
    (ωInv_hgf : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj d)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))).inv
        (F.F₂ (S.assoc₂ h g f)))
      ((G.hom (F.mapObj a) (F.mapObj d)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)).inv))
    (hω_hgf : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ h g) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj d)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj d)).assoc₁ _ _ _).symm)
          (F.ωHom h g f)) = ωInv_hgf) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eHG := trihomChiAdjEquiv F.toTrihomomorphismData h g
    let eK_HG := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h g)
    let eK_HGF_L := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ (S.comp₁ h g) f)
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eOmR_khg := grayOmegaRAdjEquiv G eHG eK_HG
    let eOmR_hgf := grayOmegaRAdjEquiv G eGF eHGF
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let eR := grayAssocRRAdjEquiv G eGF eHGF eKHGF_R
    let b₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (G.comp₁ (F.F₁ h) (F.F₁ g)) (F.F₁ f))
    let b₃ := G.whiskerL₂ (F.F₁ k) ((G.hom (F.mapObj a) (F.mapObj d)).eqToHom₁ (G.assoc₁ (F.F₁ h) (F.F₁ g) (F.F₁ f)))
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let t := C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)
    let u := C.eqToHom₂ (C.assoc₁ s₃ (C.comp₁ s₂ s₁) eL.to)
    let χInvR_gray :=
      C.vcomp
        (C.hcomp
          (C.vcomp (C.eqToHom₂ (by rw [G.whiskerL₂_id, C.comp₁_id]))
            (C.hcomp (C.id₂ (G.whiskerR₂ (F.F₂ (S.assoc₂ k h g)) (F.F₁ f)))
              (G.whiskerL₃ (F.F₁ (S.comp₁ (S.comp₁ k h) g)) ((F.mapHom (a := a) (b := b)).mapIdInv f))))
          (C.id₂ eKHGF.inv))
        ((F.χ a b e).invFun.natHom (a := (S.comp₁ (S.comp₁ k h) g, f)) (b := (S.comp₁ k (S.comp₁ h g), f)) (S.assoc₂ k h g, S.id₂ f))
    let χInvL_gray :=
      C.vcomp
        (C.hcomp
          (C.vcomp (C.eqToHom₂ (by rw [G.whiskerR₂_id, C.id_comp₁]))
            (C.hcomp (G.whiskerR₃ ((F.mapHom (a := d) (b := e)).mapIdInv k) (F.F₁ (S.comp₁ h (S.comp₁ g f))))
              (C.id₂ (G.whiskerL₂ (F.F₁ k) (F.F₂ (S.assoc₂ h g f))))))
          (C.id₂ eK_HGF_L.inv))
        ((F.χ a d e).invFun.natHom (a := (k, S.comp₁ (S.comp₁ h g) f)) (b := (k, S.comp₁ h (S.comp₁ g f))) (S.id₂ k, S.assoc₂ h g f))
    ∃ h1 h2 h3 h4 h5 h6,
      s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp t (C.vcomp (grayAssocRHS_body S G F k h g f) u)) =
        C.vcomp (C.eqToHom₂ h1)
          (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.id₂ b₂) (C.hcomp (G.whiskerR₃ ωInv_khg (F.F₁ f)) (C.id₂ eKHGF.inv))))
            (C.vcomp (C.eqToHom₂ h2)
              (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.id₂ b₂) (C.hcomp (C.id₂ (eOmR_khg.whiskerR_gray (F.F₁ f)).inv) χInvR_gray)))
                (C.vcomp (C.eqToHom₂ h3)
                  (C.vcomp (C.hcomp (C.id₂ b₃) (C.hcomp (C.hcomp (C.id₂ ((eHG.whiskerR_gray (F.F₁ f)).whiskerL_gray (F.F₁ k)).inv) ωInv_khgf) (C.id₂ s₁)))
                    (C.vcomp (C.eqToHom₂ h4)
                      (C.vcomp (C.hcomp (C.hcomp (G.whiskerL₃ (F.F₁ k) ωInv_hgf) (C.id₂ eK_HGF_L.inv)) (C.id₂ (C.comp₁ s₂ s₁)))
                        (C.vcomp (C.eqToHom₂ h5)
                          (C.vcomp (C.hcomp (C.hcomp (C.id₂ (eOmR_hgf.whiskerL_gray (F.F₁ k)).inv) χInvL_gray) (C.id₂ (C.comp₁ s₂ s₁)))
                            (C.eqToHom₂ h6)))))))))) :=
  gray_assocCohRHS_body_unmate_from_eq S G F k h g f
    ωInv_khg hω_khg ωInv_khgf hω_khgf ωInv_hgf hω_hgf
    (grayAssocRHS_body S G F k h g f) (gray_assocCohRHS_body_eq_Φ_all S G F k h g f)

end AssocCohRHS



/-- Expand the image of the three edges of the source pentagon. -/
def grayAssocSplitPent (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :=
  let C := G.hom (F.mapObj a) (F.mapObj e)
  let M := F.mapHom (a := a) (b := e)
  let u := S.comp₂ (S.assoc₂ k h g) (S.id₂ f)
  let v := S.assoc₂ k (S.comp₁ h g) f
  let w := S.comp₂ (S.id₂ k) (S.assoc₂ h g f)
  C.vcomp (C.hcomp (C.id₂ (F.F₂ w)) (M.mapCompInv v u))
    (M.mapCompInv w (S.vcomp₂ v u))

private theorem assocPullSix {C : Strict2Cat} {x y : C.Obj}
    {a b c d e f g h : C.Hom x y}
    (t : C.Hom2 g h) (u : C.Hom2 f g) (v : C.Hom2 e f) (w : C.Hom2 d e)
    (r : C.Hom2 c d) (s : C.Hom2 b c) (p : C.Hom2 a b) :
    C.vcomp t (C.vcomp u (C.vcomp v (C.vcomp w (C.vcomp r (C.vcomp s p))))) =
      C.vcomp (C.vcomp (C.vcomp t (C.vcomp u (C.vcomp v (C.vcomp w r)))) s) p := by
  simp only [C.vcomp_assoc]

theorem gray_assocCohRHS_peel (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    F.assocCohRHS k h g f =
      C.vcomp (C.vcomp (grayAssocRHS_body S G F k h g f)
        (C.eqToHom₂ (C.assoc₁ s₃ (C.comp₁ s₂ s₁) eL.to)))
        (C.hcomp (grayAssocSplitPent S G F k h g f) (C.id₂ eL.to)) := by
  intro C eKH eKHG eKHGF eL s₁ s₂ s₃
  dsimp only [TrihomomorphismPre.assocCohRHS, grayAssocRHS_body]
  exact assocPullSix (C := C) _ _ _ _ _ _ (C.hcomp (grayAssocSplitPent S G F k h g f) (C.id₂ eL.to))

/-- Unmate after separating the two pseudofunctor comparison maps from r1–r5. -/
theorem gray_assocCohRHS_unmate (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let eR := grayAssocRRAdjEquiv G eGF eHGF eKHGF_R
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let t := C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)
    let u := C.eqToHom₂ (C.assoc₁ s₃ (C.comp₁ s₂ s₁) eL.to)
    s2UnmateNat eL.toS2Equiv eR.toS2Equiv (C.vcomp t (F.assocCohRHS k h g f)) =
      C.vcomp (s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp t (C.vcomp (grayAssocRHS_body S G F k h g f) u)))
        (C.hcomp (C.id₂ eR.inv) (grayAssocSplitPent S G F k h g f)) := by
  intro C eKH eKHG eKHGF eGF eHGF eKHGF_R eL eR s₁ s₂ s₃ t u
  refine Eq.trans (congrArg (fun z => s2UnmateNat eL.toS2Equiv eR.toS2Equiv (C.vcomp t z))
    (gray_assocCohRHS_peel S G F k h g f)) ?_
  refine Eq.trans (congrArg (s2UnmateNat eL.toS2Equiv eR.toS2Equiv)
    (C.vcomp_assoc t (C.vcomp (grayAssocRHS_body S G F k h g f) u) _).symm) ?_
  exact s2UnmateNat_vcomp_left eL.toS2Equiv eR.toS2Equiv _ (grayAssocSplitPent S G F k h g f)

private theorem assocTargetCancel {C : Strict2Cat} {x y : C.Obj}
    {p q r : C.Hom x y} (h : q = r) {u v : C.Hom2 p q}
    (he : C.vcomp (C.eqToHom₂ h) u = C.vcomp (C.eqToHom₂ h) v) : u = v := by
  subst r
  change C.vcomp (C.id₂ q) u = C.vcomp (C.id₂ q) v at he
  simpa only [C.id_vcomp] using he

/-- Recompose the three image edges of the source pentagon. -/
def grayAssocMergePent (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b) :=
  let C := G.hom (F.mapObj a) (F.mapObj e)
  let M := F.mapHom (a := a) (b := e)
  let u := S.comp₂ (S.assoc₂ k h g) (S.id₂ f)
  let v := S.assoc₂ k (S.comp₁ h g) f
  let w := S.comp₂ (S.id₂ k) (S.assoc₂ h g f)
  C.vcomp (M.mapCompHom w (S.vcomp₂ v u))
    (C.hcomp (C.id₂ (F.F₂ w)) (M.mapCompHom v u))

private theorem assocSplitCancel {C : Strict2Cat} {x y z r : C.Obj}
    {a b : C.Hom x y} (v : C.Hom y z) {w : C.Hom x z}
    (i : C.Hom2 a b) (j : C.Hom2 b a) (hi : C.vcomp j i = C.id₂ a)
    (m : C.Hom2 w (C.comp₁ v a)) (n : C.Hom2 (C.comp₁ v a) w)
    (hm : C.vcomp n m = C.id₂ w)
    (e : C.Hom z r) {t : C.Hom x r}
    (l : C.Hom2 (C.comp₁ e w) t) (p : C.Hom2 (C.comp₁ e (C.comp₁ v b)) t)
    (h : C.vcomp l (C.hcomp (C.id₂ e) (C.vcomp n (C.hcomp (C.id₂ v) j))) = p) :
    l = C.vcomp p (C.hcomp (C.id₂ e) (C.vcomp (C.hcomp (C.id₂ v) i) m)) := by
  have hk : C.vcomp (C.vcomp n (C.hcomp (C.id₂ v) j)) (C.vcomp (C.hcomp (C.id₂ v) i) m) = C.id₂ w := by
    rw [C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp _ j), C.interchange, C.id_vcomp,
      hi, C.hcomp_id, C.id_vcomp, hm]
  rw [← h, C.vcomp_assoc, C.interchange, C.id_vcomp, hk, C.hcomp_id, C.vcomp_id]

/-! ## Section 4: Associativity via injectivity of mates -/

/-- Compare the four factors of the unmated left side with the right
pasting after splitting the image of the source pentagon. -/
theorem gray_assoc_coh (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismPre S G.toGPSTricategory)
    {a b c d e : S.Obj}
    (k : S.Hom₁ d e) (h : S.Hom₁ c d) (g : S.Hom₁ b c) (f : S.Hom₁ a b)
    (ωInv1 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv
        (F.F₂ (S.assoc₂ (S.comp₁ k h) g f)))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ (S.comp₁ k h)) (F.F₁ g) (F.F₁ f)))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).inv))
    (hω1 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f)).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData g f)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom (S.comp₁ k h) g f)) = ωInv1)
    (ωInv2 : G.Hom₃
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).inv
        (F.F₂ (S.assoc₂ k h (S.comp₁ g f))))
      ((G.hom (F.mapObj a) (F.mapObj e)).comp₁
        ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (F.F₁ (S.comp₁ g f))))
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).inv))
    (hω2 : s2UnmateNat
        (grayOmegaLAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData k h)
          (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f))).toS2Equiv
        (grayOmegaRAdjEquiv G
          (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
          (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f)))).toS2Equiv
        ((G.hom (F.mapObj a) (F.mapObj e)).vcomp
          ((G.hom (F.mapObj a) (F.mapObj e)).eqToHom₂
            ((G.hom (F.mapObj a) (F.mapObj e)).assoc₁ _ _ _).symm)
          (F.ωHom k h (S.comp₁ g f))) = ωInv2)
    (hUnmated :
    let C := G.hom (F.mapObj a) (F.mapObj e)
    let eKH := trihomChiAdjEquiv F.toTrihomomorphismData k h
    let eKHG := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g
    let eKHGF := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f
    let eGF := trihomChiAdjEquiv F.toTrihomomorphismData g f
    let eLR := trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) (S.comp₁ g f)
    let eHGF := trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f)
    let eKHGF_R := trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))
    let eL := grayAssocLLAdjEquiv G eKH eKHG eKHGF
    let eR := grayAssocRRAdjEquiv G eGF eHGF eKHGF_R
    let a₂ := C.eqToHom₁ (G.assoc₁ (F.F₁ k) (F.F₁ h) (G.comp₁ (F.F₁ g) (F.F₁ f)))
    let s₁ := F.F₂ (S.comp₂ (S.assoc₂ k h g) (S.id₂ f))
    let s₂ := F.F₂ (S.assoc₂ k (S.comp₁ h g) f)
    let s₃ := F.F₂ (S.comp₂ (S.id₂ k) (S.assoc₂ h g f))
    let t := C.eqToHom₂ (gray_assocCohTgt_eq S G F k h g f)
    let u := C.eqToHom₂ (C.assoc₁ s₃ (C.comp₁ s₂ s₁) eL.to)
    ∀ h1 h2 h3 h4,
      C.vcomp (C.vcomp (C.eqToHom₂ h1)
        (C.vcomp (C.hcomp (C.id₂ a₂)
            (C.hcomp (C.id₂ (G.whiskerR₂ eKH.inv (G.comp₁ (F.F₁ g) (F.F₁ f)))) ωInv1))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp
                (C.hcomp (C.id₂ a₂) (C.hcomp (G.interInv eKH.inv eGF.inv) (C.id₂ eLR.inv)))
                (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
              (C.vcomp (C.eqToHom₂ h3)
                (C.vcomp (C.hcomp
                    (C.hcomp (C.id₂ (G.whiskerL₂ (F.F₁ k) (G.whiskerL₂ (F.F₁ h) eGF.inv))) ωInv2)
                    (C.id₂ (F.F₂ (S.assoc₂ (S.comp₁ k h) g f))))
                  (C.vcomp (C.eqToHom₂ h4)
                    (C.hcomp (C.id₂ eR.inv)
                      (C.vcomp ((F.mapHom (a := a) (b := e)).mapCompInv (S.assoc₂ k h (S.comp₁ g f)) (S.assoc₂ (S.comp₁ k h) g f))
                        (F.F₃ (S.pentHom k h g f)))))))))))
        (C.hcomp (C.id₂ eR.inv) (grayAssocMergePent S G F k h g f)) =
      s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp t (C.vcomp (grayAssocRHS_body S G F k h g f) u))) :
    F.assocCohLHS k h g f = F.assocCohRHS k h g f := by
  obtain ⟨h1, h2, h3, h4, hl⟩ := gray_assocCohLHS_unmate S G F k h g f ωInv1 hω1 ωInv2 hω2
  have hr := gray_assocCohRHS_unmate S G F k h g f
  let C := G.hom (F.mapObj a) (F.mapObj e)
  let M := F.mapHom (a := a) (b := e)
  let u := S.comp₂ (S.assoc₂ k h g) (S.id₂ f)
  let v := S.assoc₂ k (S.comp₁ h g) f
  let w := S.comp₂ (S.id₂ k) (S.assoc₂ h g f)
  have he := assocSplitCancel (C := C) (F.F₂ w)
    (M.mapCompInv v u) (M.mapCompHom v u) (M.mapComp_hom_inv v u)
    (M.mapCompInv w (S.vcomp₂ v u)) (M.mapCompHom w (S.vcomp₂ v u))
    (M.mapComp_hom_inv w (S.vcomp₂ v u)) _ _ _ (hUnmated h1 h2 h3 h4)
  apply assocTargetCancel (C := G.hom (F.mapObj a) (F.mapObj e)) (gray_assocCohTgt_eq S G F k h g f)
  exact s2UnmateNat_inj
    (grayAssocLLAdjEquiv G
      (trihomChiAdjEquiv F.toTrihomomorphismData k h)
      (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ k h) g)
      (trihomChiAdjEquiv F.toTrihomomorphismData (S.comp₁ (S.comp₁ k h) g) f))
    (grayAssocRRAdjEquiv G
      (trihomChiAdjEquiv F.toTrihomomorphismData g f)
      (trihomChiAdjEquiv F.toTrihomomorphismData h (S.comp₁ g f))
      (trihomChiAdjEquiv F.toTrihomomorphismData k (S.comp₁ h (S.comp₁ g f))))
    (hl.trans (he.trans hr.symm))

end TriDHTT
