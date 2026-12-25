import TriDHTT.Coherence.GPSCoherenceCoh

set_option autoImplicit false

namespace TriDHTT

/-!
# GPS Coherence: `yonedaTrihomPre` via Pure Gray-Category Mate Transport

Lifts the invertible forward modifications `(γFwd, δFwd, ωFwd)` and their
naturality `(γFwd_nat, δFwd_nat, ωFwd_nat)` along the adjoint equivalences
`yonedaCompAdj` (`χ`) and `yonedaUnitAdj` (`ι`) into `(yonedaγ*, yonedaδ*,
yonedaω*)` without unfolding `(stBinComp T f g).inv` or `(stLeftUnit T a).inv`,
and assembles `yonedaTrihomPre`.
-/

section MateInversion

/-- Invert a naturality square of invertible 2-cells in a `Strict2Cat`. -/
theorem s2_nat_of_inv_pre {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    {u₁ v₁ : C.Hom x₁ y₁} {u₂ v₂ : C.Hom x₂ y₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂}
    (φ₁ : C.Hom2 u₁ v₁) (φ₁Inv : C.Hom2 v₁ u₁)
    (h₁_hi : C.vcomp φ₁Inv φ₁ = C.id₂ u₁)
    (φ₂ : C.Hom2 u₂ v₂) (φ₂Inv : C.Hom2 v₂ u₂)
    (h₂_ih : C.vcomp φ₂ φ₂Inv = C.id₂ v₂)
    (natU : C.Hom2 (C.comp₁ u₂ m) (C.comp₁ n u₁))
    (natV : C.Hom2 (C.comp₁ v₂ m) (C.comp₁ n v₁))
    (hnat : C.vcomp (C.hcomp (C.id₂ n) φ₁) natU = C.vcomp natV (C.hcomp φ₂ (C.id₂ m))) :
    C.vcomp (C.hcomp (C.id₂ n) φ₁Inv) natV = C.vcomp natU (C.hcomp φ₂Inv (C.id₂ m)) := by
  calc
    C.vcomp (C.hcomp (C.id₂ n) φ₁Inv) natV
      = C.vcomp (C.vcomp (C.hcomp (C.id₂ n) φ₁Inv) natV) (C.id₂ (C.comp₁ v₂ m)) := by
          rw [C.vcomp_id]
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ n) φ₁Inv) natV) (C.hcomp (C.id₂ v₂) (C.id₂ m)) := by
          rw [C.hcomp_id]
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ n) φ₁Inv) natV)
          (C.hcomp (C.vcomp φ₂ φ₂Inv) (C.vcomp (C.id₂ m) (C.id₂ m))) := by
          rw [h₂_ih, C.id_vcomp]
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ n) φ₁Inv) natV)
          (C.vcomp (C.hcomp φ₂ (C.id₂ m)) (C.hcomp φ₂Inv (C.id₂ m))) := by
          rw [C.interchange]
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ n) φ₁Inv)
          (C.vcomp natV (C.hcomp φ₂ (C.id₂ m)))) (C.hcomp φ₂Inv (C.id₂ m)) := by
          simp only [C.vcomp_assoc]
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ n) φ₁Inv)
          (C.vcomp (C.hcomp (C.id₂ n) φ₁) natU)) (C.hcomp φ₂Inv (C.id₂ m)) := by
          rw [← hnat]
    _ = C.vcomp (C.vcomp (C.vcomp (C.hcomp (C.id₂ n) φ₁Inv) (C.hcomp (C.id₂ n) φ₁)) natU)
          (C.hcomp φ₂Inv (C.id₂ m)) := by
          simp only [C.vcomp_assoc]
    _ = C.vcomp (C.vcomp (C.hcomp (C.vcomp (C.id₂ n) (C.id₂ n)) (C.vcomp φ₁Inv φ₁)) natU)
          (C.hcomp φ₂Inv (C.id₂ m)) := by
          rw [← C.interchange]
    _ = C.vcomp (C.vcomp (C.hcomp (C.id₂ n) (C.id₂ u₁)) natU)
          (C.hcomp φ₂Inv (C.id₂ m)) := by
          rw [C.id_vcomp, h₁_hi]
    _ = C.vcomp (C.vcomp (C.id₂ (C.comp₁ n u₁)) natU)
          (C.hcomp φ₂Inv (C.id₂ m)) := by
          rw [C.hcomp_id]
    _ = C.vcomp natU (C.hcomp φ₂Inv (C.id₂ m)) := by
          rw [C.id_vcomp]

end MateInversion

/-! ## Section 1: `S2EquivNat.isoN` and Gray-to-GPS Naturality Bridges -/

section GrayGPSBridges

/-- Adjust the target 1-cell `n` of an `S2EquivNat` along an invertible 2-cell `ψ : n ⇛ n'`. -/
def S2EquivNat.isoN {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m : C.Hom x₁ x₂} {n n' : C.Hom y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n)
    (ψ : C.Hom2 n n') (ψInv : C.Hom2 n' n)
    (hψ_ih : C.vcomp ψInv ψ = C.id₂ n)
    (hψ_hi : C.vcomp ψ ψInv = C.id₂ n') :
    S2EquivNat e₁ e₂ m n' where
  natTo := C.vcomp (C.hcomp ψ (C.id₂ e₁.to)) N.natTo
  natInv := C.vcomp N.natInv (C.hcomp (C.id₂ e₂.inv) ψInv)
  ηInv_nat := by
    rw [N.ηInv_nat]
    simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
    congr 1; congr 1; congr 1; congr 1
    have hmid :
        C.vcomp (C.hcomp (C.hcomp (C.id₂ e₂.inv) ψInv) (C.id₂ e₁.to))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv n' e₁.to).symm)
            (C.hcomp (C.id₂ e₂.inv) (C.hcomp ψ (C.id₂ e₁.to)))) =
        C.eqToHom₂ (C.assoc₁ e₂.inv n e₁.to).symm := by
      rw [← C.vcomp_assoc, ← s2_assoc_symm_nat C (C.id₂ e₂.inv) ψInv (C.id₂ e₁.to),
          C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, hψ_ih, C.id_vcomp,
          C.hcomp_id, C.hcomp_id, C.vcomp_id]
    calc
      C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv n e₁.to).symm) (C.hcomp (C.id₂ e₂.inv) N.natTo)
        = C.vcomp
            (C.vcomp (C.hcomp (C.hcomp (C.id₂ e₂.inv) ψInv) (C.id₂ e₁.to))
              (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.inv n' e₁.to).symm)
                (C.hcomp (C.id₂ e₂.inv) (C.hcomp ψ (C.id₂ e₁.to)))))
            (C.hcomp (C.id₂ e₂.inv) N.natTo) := by rw [hmid]
      _ = _ := by simp only [C.vcomp_assoc]
  εInv_nat := by
    have hL :
        C.vcomp (C.eqToHom₂ (C.assoc₁ n' e₁.to e₁.inv))
          (C.vcomp (C.hcomp (C.vcomp (C.hcomp ψ (C.id₂ e₁.to)) N.natTo) (C.id₂ e₁.inv))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to m e₁.inv).symm)
              (C.vcomp (C.hcomp (C.id₂ e₂.to) (C.vcomp N.natInv (C.hcomp (C.id₂ e₂.inv) ψInv)))
                (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv n'))
                  (C.vcomp (C.hcomp e₂.εInv (C.id₂ n'))
                    (C.eqToHom₂ (C.id_comp₁ n').symm)))))) =
        C.vcomp (C.hcomp ψ (C.id₂ (C.comp₁ e₁.to e₁.inv)))
          (C.vcomp
            (C.vcomp (C.eqToHom₂ (C.assoc₁ n e₁.to e₁.inv))
              (C.vcomp (C.hcomp N.natTo (C.id₂ e₁.inv))
                (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to m e₁.inv).symm)
                  (C.vcomp (C.hcomp (C.id₂ e₂.to) N.natInv)
                    (C.vcomp (C.eqToHom₂ (C.assoc₁ e₂.to e₂.inv n))
                      (C.vcomp (C.hcomp e₂.εInv (C.id₂ n))
                        (C.eqToHom₂ (C.id_comp₁ n).symm)))))))
            ψInv) := by
      simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ n' e₁.to e₁.inv)),
          s2_assoc_nat C ψ (C.id₂ e₁.to) (C.id₂ e₁.inv), C.hcomp_id e₁.to e₁.inv]
      simp only [C.vcomp_assoc]
      congr 1; congr 1; congr 1; congr 1; congr 1
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ e₂.to) (C.hcomp (C.id₂ e₂.inv) ψInv)),
          ← s2_assoc_nat C (C.id₂ e₂.to) (C.id₂ e₂.inv) ψInv, C.hcomp_id e₂.to e₂.inv]
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ e₂.to e₂.inv)) ψInv),
          ← s2_interchange_LR C e₂.εInv ψInv, C.vcomp_assoc,
          ← s2_id_comp_symm_nat C ψInv]
    rw [hL, N.εInv_nat]
    simp only [C.vcomp_assoc]
    rw [s2_comp_id_symm_nat C ψInv, ← C.vcomp_assoc (C.hcomp (C.id₂ n) e₁.εInv),
        C.interchange, C.id_vcomp, C.vcomp_id, ← C.vcomp_assoc (C.hcomp ψ _),
        C.interchange, hψ_hi, C.id_vcomp]

/-- Exact expansion of `(G.toGPSTricategory).comp2NatR` in terms of `G.whiskerR₃ nat f₂`
and `G.inter θ₁ α`, matching `S2EquivNat.whiskerR_gray.natTo` up to `interSrc_id_right`. -/
theorem gray_comp2NatR_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ g₁' g₂' : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (θ₁ : G.Hom₂ g₁ g₁') (θ₂ : G.Hom₂ g₂ g₂')
    (β : G.Hom₂ g₁ g₂) (β' : G.Hom₂ g₁' g₂') (α : G.Hom₂ f₁ f₂)
    (nat : G.Hom₃ ((G.hom b c).comp₁ θ₂ β) ((G.hom b c).comp₁ β' θ₁)) :
    let K := G.hom a c
    let T' := G.toGPSTricategory
    have hSrc : K.comp₁ (G.interSrc θ₂ ((G.hom a b).id₁ f₂)) (G.interSrc β α) =
        K.comp₁ (K.comp₁ (G.whiskerR₂ θ₂ f₂) (G.whiskerR₂ β f₂)) (G.whiskerL₂ g₁ α) := by
      rw [G.interSrc_id_right θ₂ f₂]
      unfold GrayCore.interSrc
      rw [← K.assoc₁]
    have hMid : K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β' θ₁) f₂) (G.whiskerL₂ g₁ α) =
        K.comp₁ (G.whiskerR₂ β' f₂) (G.interSrc θ₁ α) := by
      unfold GrayCore.interSrc
      rw [G.whiskerR₂_comp, K.assoc₁]
    have hTgt : K.comp₁ (G.whiskerR₂ β' f₂) (G.interTgt θ₁ α) =
        K.comp₁ (G.interSrc β' α) (G.interSrc θ₁ ((G.hom a b).id₁ f₁)) := by
      rw [G.interSrc_id_right θ₁ f₁]
      unfold GrayCore.interSrc GrayCore.interTgt
      rw [K.assoc₁]
    T'.comp2NatR θ₁ θ₂ β β' α nat =
      K.vcomp (K.eqToHom₂ hTgt)
        (K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ β' f₂)) (G.inter θ₁ α))
          (K.vcomp (K.eqToHom₂ hMid)
            (K.vcomp (K.hcomp (G.whiskerR₃ nat f₂) (K.id₂ (G.whiskerL₂ g₁ α)))
              (K.vcomp (K.hcomp (K.eqToHom₂ (G.whiskerR₂_comp θ₂ β f₂).symm) (K.id₂ (G.whiskerL₂ g₁ α)))
                (K.eqToHom₂ hSrc))))) := by
  intro K T' hSrc hMid hTgt
  change K.vcomp (G.compMapCompInv β' θ₁ α ((G.hom a b).id₁ f₁))
      (K.vcomp (K.hcomp (G.whiskerR₃ nat f₂)
          (G.whiskerL₃ g₁ ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((G.hom a b).comp₁_id α).symm)
            ((G.hom a b).eqToHom₂ ((G.hom a b).id_comp₁ α)))))
        (G.compMapCompHom θ₂ β ((G.hom a b).id₁ f₂) α)) = _
  unfold GrayCategory.compMapCompInv GrayCategory.compMapCompHom
  rw [G.interInv_id_right β f₂]
  have hWL : G.whiskerL₃ g₁ ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((G.hom a b).comp₁_id α).symm)
      ((G.hom a b).eqToHom₂ ((G.hom a b).id_comp₁ α))) =
      K.eqToHom₂ (congrArg (G.whiskerL₂ g₁) (((G.hom a b).id_comp₁ α).trans ((G.hom a b).comp₁_id α).symm)) := by
    rw [s2_eqToHom₂_vcomp, G.whiskerL₃_eqToHom₂]
  rw [hWL]
  have h1 : K.hcomp (G.whiskerR₃ nat f₂) (K.eqToHom₂ (congrArg (G.whiskerL₂ g₁) (((G.hom a b).id_comp₁ α).trans ((G.hom a b).comp₁_id α).symm))) =
      K.vcomp
        (K.eqToHom₂ (congrArg (K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ β' θ₁) f₂))
          (congrArg (G.whiskerL₂ g₁) ((G.hom a b).comp₁_id α).symm)))
        (K.vcomp (K.hcomp (G.whiskerR₃ nat f₂) (K.id₂ (G.whiskerL₂ g₁ α)))
          (K.eqToHom₂ (congrArg (K.comp₁ (G.whiskerR₂ ((G.hom b c).comp₁ θ₂ β) f₂))
            (congrArg (G.whiskerL₂ g₁) ((G.hom a b).id_comp₁ α))))) := by
    have ha := (G.hom a b).id_comp₁ α
    have hb := (G.hom a b).comp₁_id α
    have hL := K.hcomp_eqToHom₂_right_comm (G.whiskerR₃ nat f₂) (congrArg (G.whiskerL₂ g₁) ha)
    have hR := K.hcomp_eqToHom₂_right_comm (G.whiskerR₃ nat f₂) (congrArg (G.whiskerL₂ g₁) hb).symm
    -- Directly: `eqToHom₂ (ha.trans hb.symm) = vcomp (eqToHom₂ hb.symm) (eqToHom₂ ha)`
    have hsplit : K.eqToHom₂ (congrArg (G.whiskerL₂ g₁) (ha.trans hb.symm)) =
        K.vcomp (K.eqToHom₂ (congrArg (G.whiskerL₂ g₁) hb.symm))
          (K.eqToHom₂ (congrArg (G.whiskerL₂ g₁) ha)) := by
      simp only [s2_eqToHom₂_vcomp]
    rw [hsplit, ← K.id_vcomp (G.whiskerR₃ nat f₂), ← K.interchange,
        s2_eqToHom₂_hcomp_id_left, ← K.vcomp_id (G.whiskerR₃ nat f₂),
        ← K.id_vcomp (K.eqToHom₂ (congrArg (G.whiskerL₂ g₁) ha)), ← K.interchange,
        s2_eqToHom₂_hcomp_id_left, K.vcomp_id, K.id_vcomp]
  -- Also simplify `K.hcomp (G.inter θ₁ α) (K.id₂ (G.whiskerL₂ g₁ (id₁ f₁)))`
  have h2 : K.hcomp (G.inter θ₁ α) (K.id₂ (G.whiskerL₂ g₁ ((G.hom a b).id₁ f₁))) =
      K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ (G.interTgt θ₁ α)) (G.whiskerL₂_id g₁ f₁)).trans (K.comp₁_id _)).symm)
        (K.vcomp (G.inter θ₁ α)
          (K.eqToHom₂ ((congrArg (K.comp₁ (G.interSrc θ₁ α)) (G.whiskerL₂_id g₁ f₁)).trans (K.comp₁_id _)))) := by
    have hA := K.hcomp_eqToHom₂_right_comm (G.inter θ₁ α) (G.whiskerL₂_id g₁ f₁)
    have hB := K.hcomp_id_right (G.inter θ₁ α)
    have hC := congrArg (fun x => K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ (G.interTgt θ₁ α)) (G.whiskerL₂_id g₁ f₁)).trans (K.comp₁_id _)).symm)
      (K.vcomp x (K.eqToHom₂ (congrArg (K.comp₁ (G.interSrc θ₁ α)) (G.whiskerL₂_id g₁ f₁))))) hB
    rw [K.vcomp_assoc, ← hA] at hC
    simp only [K.vcomp_assoc, s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc] at hC
    rw [K.eqToHom₂_rfl, K.id_vcomp] at hC
    exact hC
  rw [h1, h2]
  dsimp only [K]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      s2_eqToHom₂_vcomp, (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Exact expansion of `(G.toGPSTricategory).comp2NatL` in terms of `G.interInv β θ₂`
and `G.whiskerL₃ g₁ nat`, matching `S2EquivNat.whiskerL_gray.natTo` up to `interSrc_id_left`. -/
theorem gray_comp2NatL_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ f₁' f₂' : G.Hom₁ a b}
    (θ₁ : G.Hom₂ f₁ f₁') (θ₂ : G.Hom₂ f₂ f₂')
    (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ f₁' f₂')
    (nat : G.Hom₃ ((G.hom a b).comp₁ θ₂ α) ((G.hom a b).comp₁ α' θ₁)) :
    let K := G.hom a c
    let T' := G.toGPSTricategory
    have hSrc : K.comp₁ (G.interSrc ((G.hom b c).id₁ g₂) θ₂) (G.interSrc β α) =
        K.comp₁ (G.interTgt β θ₂) (G.whiskerL₂ g₁ α) := by
      rw [G.interSrc_id_left g₂ θ₂]
      unfold GrayCore.interSrc GrayCore.interTgt
      rw [← K.assoc₁]
    have hMid : K.comp₁ (G.interSrc β θ₂) (G.whiskerL₂ g₁ α) =
        K.comp₁ (G.whiskerR₂ β f₂') (G.whiskerL₂ g₁ ((G.hom a b).comp₁ θ₂ α)) := by
      unfold GrayCore.interSrc
      rw [G.whiskerL₂_comp, K.assoc₁]
    have hTgt : K.comp₁ (G.whiskerR₂ β f₂') (G.whiskerL₂ g₁ ((G.hom a b).comp₁ α' θ₁)) =
        K.comp₁ (G.interSrc β α') (G.interSrc ((G.hom b c).id₁ g₁) θ₁) := by
      rw [G.interSrc_id_left g₁ θ₁]
      unfold GrayCore.interSrc
      rw [G.whiskerL₂_comp, K.assoc₁]
    T'.comp2NatL θ₁ θ₂ β α α' nat =
      K.vcomp (K.eqToHom₂ hTgt)
        (K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ β f₂')) (G.whiskerL₃ g₁ nat))
          (K.vcomp (K.eqToHom₂ hMid)
            (K.vcomp (K.hcomp (G.interInv β θ₂) (K.id₂ (G.whiskerL₂ g₁ α)))
              (K.eqToHom₂ hSrc)))) := by
  intro K T' hSrc hMid hTgt
  change K.vcomp (G.compMapCompInv β ((G.hom b c).id₁ g₁) α' θ₁)
      (K.vcomp (K.hcomp
          (G.whiskerR₃ ((G.hom b c).vcomp ((G.hom b c).eqToHom₂ ((G.hom b c).comp₁_id β).symm)
            ((G.hom b c).eqToHom₂ ((G.hom b c).id_comp₁ β))) f₂')
          (G.whiskerL₃ g₁ nat))
        (G.compMapCompHom ((G.hom b c).id₁ g₂) β θ₂ α)) = _
  unfold GrayCategory.compMapCompInv GrayCategory.compMapCompHom
  have hidL := G.inter_id_left g₁ α'
  have hidL' : G.inter ((G.hom b c).id₁ g₁) α' =
      K.eqToHom₂ ((G.interSrc_id_left g₁ α').trans (G.interTgt_id_left g₁ α').symm) := by
    have h := congrArg (K.vcomp (K.eqToHom₂ (G.interTgt_id_left g₁ α').symm)) hidL
    dsimp only [K] at h
    rw [← (G.hom a c).vcomp_assoc, s2_eqToHom₂_vcomp, (G.hom a c).eqToHom₂_rfl,
        (G.hom a c).id_vcomp, s2_eqToHom₂_vcomp] at h
    exact h
  rw [hidL']
  have hWR : G.whiskerR₃ ((G.hom b c).vcomp ((G.hom b c).eqToHom₂ ((G.hom b c).comp₁_id β).symm)
      ((G.hom b c).eqToHom₂ ((G.hom b c).id_comp₁ β))) f₂' =
      K.eqToHom₂ (congrArg (fun u => G.whiskerR₂ u f₂') (((G.hom b c).id_comp₁ β).trans ((G.hom b c).comp₁_id β).symm)) := by
    rw [s2_eqToHom₂_vcomp, G.whiskerR₃_eqToHom₂]
  rw [hWR]
  have h1 : K.hcomp (K.eqToHom₂ (congrArg (fun u => G.whiskerR₂ u f₂') (((G.hom b c).id_comp₁ β).trans ((G.hom b c).comp₁_id β).symm)))
        (G.whiskerL₃ g₁ nat) =
      K.vcomp
        (K.eqToHom₂ (congrArg (fun u => K.comp₁ u (G.whiskerL₂ g₁ ((G.hom a b).comp₁ α' θ₁)))
          (congrArg (fun u => G.whiskerR₂ u f₂') ((G.hom b c).comp₁_id β).symm)))
        (K.vcomp (K.hcomp (K.id₂ (G.whiskerR₂ β f₂')) (G.whiskerL₃ g₁ nat))
          (K.eqToHom₂ (congrArg (fun u => K.comp₁ u (G.whiskerL₂ g₁ ((G.hom a b).comp₁ θ₂ α)))
            (congrArg (fun u => G.whiskerR₂ u f₂') ((G.hom b c).id_comp₁ β))))) := by
    have ha := (G.hom b c).id_comp₁ β
    have hb := (G.hom b c).comp₁_id β
    have hsplit : K.eqToHom₂ (congrArg (fun u => G.whiskerR₂ u f₂') (ha.trans hb.symm)) =
        K.vcomp (K.eqToHom₂ (congrArg (fun u => G.whiskerR₂ u f₂') hb.symm))
          (K.eqToHom₂ (congrArg (fun u => G.whiskerR₂ u f₂') ha)) := by
      simp only [s2_eqToHom₂_vcomp]
    rw [hsplit, ← K.id_vcomp (G.whiskerL₃ g₁ nat), ← K.interchange,
        s2_eqToHom₂_hcomp_id_right, ← K.vcomp_id (G.whiskerL₃ g₁ nat),
        ← K.id_vcomp (K.eqToHom₂ (congrArg (fun u => G.whiskerR₂ u f₂') ha)), ← K.interchange,
        s2_eqToHom₂_hcomp_id_right, K.vcomp_id, K.id_vcomp]
  have h2 : K.hcomp (K.id₂ (G.whiskerR₂ ((G.hom b c).id₁ g₂) f₂'))
        (K.hcomp (G.interInv β θ₂) (K.id₂ (G.whiskerL₂ g₁ α))) =
      K.vcomp (K.eqToHom₂ ((congrArg (fun u => K.comp₁ u (K.comp₁ (G.interSrc β θ₂) (G.whiskerL₂ g₁ α))) (G.whiskerR₂_id g₂ f₂')).trans (K.id_comp₁ _)).symm)
        (K.vcomp (K.hcomp (G.interInv β θ₂) (K.id₂ (G.whiskerL₂ g₁ α)))
          (K.eqToHom₂ ((congrArg (fun u => K.comp₁ u (K.comp₁ (G.interTgt β θ₂) (G.whiskerL₂ g₁ α))) (G.whiskerR₂_id g₂ f₂')).trans (K.id_comp₁ _)))) := by
    have hA := K.hcomp_eqToHom₂_left_comm (G.whiskerR₂_id g₂ f₂') (K.hcomp (G.interInv β θ₂) (K.id₂ (G.whiskerL₂ g₁ α)))
    have hB := K.id_hcomp (K.hcomp (G.interInv β θ₂) (K.id₂ (G.whiskerL₂ g₁ α)))
    have hC := congrArg (fun x => K.vcomp (K.eqToHom₂ ((congrArg (fun u => K.comp₁ u (K.comp₁ (G.interSrc β θ₂) (G.whiskerL₂ g₁ α))) (G.whiskerR₂_id g₂ f₂')).trans (K.id_comp₁ _)).symm)
      (K.vcomp x (K.eqToHom₂ (congrArg (fun u => K.comp₁ u (K.comp₁ (G.interTgt β θ₂) (G.whiskerL₂ g₁ α))) (G.whiskerR₂_id g₂ f₂'))))) hB
    rw [K.vcomp_assoc, ← hA] at hC
    simp only [K.vcomp_assoc, s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc] at hC
    rw [K.eqToHom₂_rfl, K.id_vcomp] at hC
    exact hC
  rw [h1, h2]
  dsimp only [K]
  simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
      s2_eqToHom₂_vcomp, (G.hom a c).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

end GrayGPSBridges

/-! ## Section 2: Left Unitor Modification `γ`, Right Unitor `δ`, Associator `ω` (Data & Inverses) -/

section YonedaModsData

/-- Polymorphic `GrayCategory` composite equivalence for `γ_f`. -/
def grayGammaEquiv (G : GrayCategory) {a b : G.Obj} {iB : G.Hom₁ b b} {f g : G.Hom₁ a b}
    (eU : S2Equiv (G.hom b b) (G.id₁ b) iB)
    (eB : S2Equiv (G.hom a b) (G.comp₁ iB f) g) :
    S2Equiv (G.hom a b) (G.comp₁ (G.id₁ b) f) g :=
  (eB.comp (eU.whiskerR_gray f)).rebind
    (to' := (G.hom a b).comp₁ eB.to (G.interSrc eU.to ((G.hom a b).id₁ f)))
    (inv' := (G.hom a b).comp₁ (G.whiskerR₂ eU.inv f) eB.inv)
    (congrArg ((G.hom a b).comp₁ eB.to) (G.interSrc_id_right eU.to f)) rfl

/-- Composite equivalence for `γ_f`: `eγ.to = χ₂(I_b, f) • (ι₂ b ⊗ id_{F f})`, `eγ.inv = γFwdSrc T f`. -/
def yonedaγEquiv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    S2Equiv ((st T).hom a b) ((st T).comp₁ ((st T).id₁ b) (.cons f .nil))
      (.cons (T.comp₁ (T.id₁ b) f) .nil) :=
  grayGammaEquiv (st T)
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).ι b) ())
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a b b) (T.id₁ b, f))

/-- Left unit modification `γHom` for `yonedaTrihomPre`. -/
def yonedaγHom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).Hom₃
      ((yonedaTrihomData T).γSrc f) ((yonedaTrihomData T).γTgt f) :=
  s2MateR (yonedaγEquiv T f) (γFwdInv T f)

/-- Inverse left unit modification `γInv` for `yonedaTrihomPre`. -/
def yonedaγInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).Hom₃
      ((yonedaTrihomData T).γTgt f) ((yonedaTrihomData T).γSrc f) :=
  s2MateRInv (yonedaγEquiv T f) (γFwd T f)

theorem yonedaγ_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).vcomp₃ (yonedaγInv T f) (yonedaγHom T f) =
      (GrayCategory.toGPSTricategory (st T)).id₃ ((yonedaTrihomData T).γSrc f) := by
  dsimp only [yonedaγInv, yonedaγHom, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  exact s2MateR_inv_hom (yonedaγEquiv T f) (γFwd T f) (γFwdInv T f) (γFwd_hom_inv T f)

theorem yonedaγ_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).vcomp₃ (yonedaγHom T f) (yonedaγInv T f) =
      (GrayCategory.toGPSTricategory (st T)).id₃ ((yonedaTrihomData T).γTgt f) := by
  dsimp only [yonedaγInv, yonedaγHom, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  exact s2MateR_hom_inv (yonedaγEquiv T f) (γFwd T f) (γFwdInv T f) (γFwd_inv_hom T f)

/-- Polymorphic `GrayCategory` composite equivalence for `δ_f`. -/
def grayDeltaEquiv (G : GrayCategory) {a b : G.Obj} {iA : G.Hom₁ a a} {f g : G.Hom₁ a b}
    (eU : S2Equiv (G.hom a a) (G.id₁ a) iA)
    (eB : S2Equiv (G.hom a b) (G.comp₁ f iA) g) :
    S2Equiv (G.hom a b) (G.comp₁ f (G.id₁ a)) g :=
  (eB.comp (eU.whiskerL_gray f)).rebind
    (to' := (G.hom a b).comp₁ eB.to (G.interSrc ((G.hom a b).id₁ f) eU.to))
    (inv' := (G.hom a b).comp₁ (G.whiskerL₂ f eU.inv) eB.inv)
    (congrArg ((G.hom a b).comp₁ eB.to) (G.interSrc_id_left f eU.to)) rfl

/-- Composite equivalence for `δ_f`: `eδ.to = χ₂(f, I_a) • (id_{F f} ⊗ ι₂ a)`, `eδ.inv = δFwdSrc T f`. -/
def yonedaδEquiv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    S2Equiv ((st T).hom a b) ((st T).comp₁ (.cons f .nil) ((st T).id₁ a))
      (.cons (T.comp₁ f (T.id₁ a)) .nil) :=
  grayDeltaEquiv (st T)
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).ι a) ())
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a a b) (f, T.id₁ a))

/-- Right unit modification `δHom` for `yonedaTrihomPre`. -/
def yonedaδHom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).Hom₃
      ((yonedaTrihomData T).δSrc f) ((yonedaTrihomData T).δTgt f) :=
  s2MateR (yonedaδEquiv T f) (δFwdInv T f)

/-- Inverse right unit modification `δInv` for `yonedaTrihomPre`. -/
def yonedaδInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).Hom₃
      ((yonedaTrihomData T).δTgt f) ((yonedaTrihomData T).δSrc f) :=
  s2MateRInv (yonedaδEquiv T f) (δFwd T f)

theorem yonedaδ_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).vcomp₃ (yonedaδInv T f) (yonedaδHom T f) =
      (GrayCategory.toGPSTricategory (st T)).id₃ ((yonedaTrihomData T).δSrc f) := by
  dsimp only [yonedaδInv, yonedaδHom, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  exact s2MateR_inv_hom (yonedaδEquiv T f) (δFwd T f) (δFwdInv T f) (δFwd_hom_inv T f)

theorem yonedaδ_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).vcomp₃ (yonedaδHom T f) (yonedaδInv T f) =
      (GrayCategory.toGPSTricategory (st T)).id₃ ((yonedaTrihomData T).δTgt f) := by
  dsimp only [yonedaδInv, yonedaδHom, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  exact s2MateR_hom_inv (yonedaδEquiv T f) (δFwd T f) (δFwdInv T f) (δFwd_inv_hom T f)

/-- Polymorphic `GrayCategory` left composite equivalence for `ω_{h,g,f}`. -/
def grayOmegaLEquiv (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {hg : G.Hom₁ b d} {hgf : G.Hom₁ a d}
    (eHG : S2Equiv (G.hom b d) (G.comp₁ h g) hg)
    (eHGF : S2Equiv (G.hom a d) (G.comp₁ hg f) hgf) :
    S2Equiv (G.hom a d) (G.comp₁ (G.comp₁ h g) f) hgf :=
  (eHGF.comp (eHG.whiskerR_gray f)).rebind
    (to' := (G.hom a d).comp₁ eHGF.to (G.interSrc eHG.to ((G.hom a b).id₁ f)))
    (inv' := (G.hom a d).comp₁ (G.whiskerR₂ eHG.inv f) eHGF.inv)
    (congrArg ((G.hom a d).comp₁ eHGF.to) (G.interSrc_id_right eHG.to f)) rfl

/-- Left composite equivalence for `ω_{h,g,f}`: `to = χ₂(h⊗g, f) • (χ₂(h,g) ⊗ id)`, `inv = ωFwdSrc`. -/
def yonedaωLEquiv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    S2Equiv ((st T).hom a d)
      ((st T).comp₁ ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil))
      (.cons (T.comp₁ (T.comp₁ h g) f) .nil) :=
  grayOmegaLEquiv (st T)
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ b c d) (h, g))
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a b d) (T.comp₁ h g, f))

/-- Polymorphic `GrayCategory` right composite equivalence for `ω_{h,g,f}`,
at `G.comp₁ h (G.comp₁ g f)` (definitionally equal to `G.comp₁ (G.comp₁ h g) f` in `st T`). -/
def grayOmegaREquiv (G : GrayCategory) {a b c d : G.Obj}
    {h : G.Hom₁ c d} {g : G.Hom₁ b c} {f : G.Hom₁ a b}
    {gf : G.Hom₁ a c} {hgf : G.Hom₁ a d}
    (eGF : S2Equiv (G.hom a c) (G.comp₁ g f) gf)
    (eHGF : S2Equiv (G.hom a d) (G.comp₁ h gf) hgf) :
    S2Equiv (G.hom a d) (G.comp₁ h (G.comp₁ g f)) hgf :=
  let C := G.hom a d
  (eHGF.comp (S2Equiv.whiskerL_gray (G := G) h eGF)).rebind
    (to' := C.comp₁ eHGF.to (C.comp₁ (G.interSrc ((G.hom c d).id₁ h) eGF.to) (C.id₁ (G.comp₁ h (G.comp₁ g f)))))
    (inv' := C.comp₁ (G.whiskerL₂ h eGF.inv) eHGF.inv)
    (congrArg (C.comp₁ eHGF.to)
      ((C.comp₁_id (G.interSrc ((G.hom c d).id₁ h) eGF.to)).trans
        (G.interSrc_id_left h eGF.to))) rfl

/-- Right composite equivalence for `ω_{h,g,f}`: `to = F.ωTgt h g f`,
`inv = (h ◁ stBinCompTo' g f) • stBinCompTo' h (g⊗f)`. -/
def yonedaωREquiv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    S2Equiv ((st T).hom a d)
      ((st T).comp₁ (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil)))
      (.cons (T.comp₁ h (T.comp₁ g f)) .nil) :=
  grayOmegaREquiv (st T)
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a b c) (g, f))
    (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a c d) (h, T.comp₁ g f))

/-- Associativity modification `ωHom` for `yonedaTrihomPre`. -/
def yonedaωHom (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).Hom₃
      ((yonedaTrihomData T).ωSrc h g f) ((yonedaTrihomData T).ωTgt h g f) :=
  let C := (st T).hom a d
  s2MateLR (yonedaωLEquiv T h g f) (yonedaωREquiv T h g f) (y₂_st T (T.assoc₂ h g f))
    (C.vcomp (ωFwdInv T h g f) (C.eqToHom₂ (C.assoc₁ _ _ _)))

/-- Inverse associativity modification `ωInv` for `yonedaTrihomPre`. -/
def yonedaωInv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).Hom₃
      ((yonedaTrihomData T).ωTgt h g f) ((yonedaTrihomData T).ωSrc h g f) :=
  let C := (st T).hom a d
  s2MateLRInv (yonedaωLEquiv T h g f) (yonedaωREquiv T h g f) (y₂_st T (T.assoc₂ h g f))
    (C.vcomp (C.eqToHom₂ (C.assoc₁ _ _ _).symm) (ωFwd T h g f))

theorem yonedaω_inv_hom (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).vcomp₃ (yonedaωInv T h g f) (yonedaωHom T h g f) =
      (GrayCategory.toGPSTricategory (st T)).id₃ ((yonedaTrihomData T).ωSrc h g f) := by
  dsimp only [yonedaωInv, yonedaωHom, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  refine s2MateLR_inv_hom (yonedaωLEquiv T h g f) (yonedaωREquiv T h g f)
    (y₂_st T (T.assoc₂ h g f)) _ _ ?_
  have hAux : ∀ {C : Strict2Cat} {x y : C.Obj} {p q q' : C.Hom x y}
      (hq : q = q') (φ : C.Hom2 p q) (φInv : C.Hom2 q p) (hφ : C.vcomp φ φInv = C.id₂ q),
      C.vcomp (C.vcomp (C.eqToHom₂ hq) φ) (C.vcomp φInv (C.eqToHom₂ hq.symm)) = C.id₂ q' := by
    intro C x y p q q' hq φ φInv hφ
    cases hq
    rw [C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id, hφ]
  exact hAux (C := (st T).hom a d) _ (ωFwd T h g f) (ωFwdInv T h g f) (ωFwd_hom_inv T h g f)

theorem yonedaω_hom_inv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (GrayCategory.toGPSTricategory (st T)).vcomp₃ (yonedaωHom T h g f) (yonedaωInv T h g f) =
      (GrayCategory.toGPSTricategory (st T)).id₃ ((yonedaTrihomData T).ωTgt h g f) := by
  dsimp only [yonedaωInv, yonedaωHom, GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  refine s2MateLR_hom_inv (yonedaωLEquiv T h g f) (yonedaωREquiv T h g f)
    (y₂_st T (T.assoc₂ h g f)) _ _ ?_
  have hAux : ∀ {C : Strict2Cat} {x y : C.Obj} {p q q' : C.Hom x y}
      (hq : q = q') (φ : C.Hom2 p q) (φInv : C.Hom2 q p) (hφ : C.vcomp φInv φ = C.id₂ p),
      C.vcomp (C.vcomp φInv (C.eqToHom₂ hq.symm)) (C.vcomp (C.eqToHom₂ hq) φ) = C.id₂ p := by
    intro C x y p q q' hq φ φInv hφ
    cases hq
    rw [C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id, hφ]
  exact hAux (C := (st T).hom a d) _ (ωFwd T h g f) (ωFwdInv T h g f) (ωFwd_inv_hom T h g f)

end YonedaModsData

/-! ## Section 3: Modification Naturality (`yonedaγ_nat`, `yonedaδ_nat`, `yonedaω_nat`) & `yonedaTrihomPre` -/

section YonedaModsNat

/-- Polymorphic `Strict2Cat` wrapper around `s2MateR_nat` that directly yields the
`TrihomomorphismPre.γ_nat` / `δ_nat` equation for a `GrayCategory.toGPSTricategory` target. -/
theorem s2MateR_nat_gps {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m m' : C.Hom x₁ x₂} (hm : m' = m) {n : C.Hom y₁ y₂}
    (N : S2EquivNat e₁ e₂ m' n)
    {u₁ : C.Hom y₁ x₁} {u₂ : C.Hom y₂ x₂}
    (φ₁Inv : C.Hom2 u₁ e₁.inv) (φ₂Inv : C.Hom2 u₂ e₂.inv)
    (natU : C.Hom2 (C.comp₁ u₂ n) (C.comp₁ m' u₁))
    (hφ_nat : C.vcomp (C.hcomp (C.id₂ m') φ₁Inv) natU =
              C.vcomp N.natInv (C.hcomp φ₂Inv (C.id₂ n)))
    (hTgtNat : C.comp₁ (C.id₁ x₂) m = C.comp₁ m' (C.id₁ x₁)) :
    C.vcomp (C.hcomp (C.id₂ m') (s2MateR e₁ φ₁Inv))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ m' u₁ e₁.to))
        (C.vcomp (C.hcomp natU (C.id₂ e₁.to))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ u₂ n e₁.to).symm)
            (C.vcomp (C.hcomp (C.id₂ u₂) N.natTo)
              (C.vcomp (C.eqToHom₂ (C.assoc₁ u₂ e₂.to m'))
                (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ u₂ e₂.to)) hm.symm))))))) =
    C.vcomp (C.eqToHom₂ hTgtNat)
      (C.hcomp (s2MateR e₂ φ₂Inv) (C.id₂ m)) := by
  cases hm
  have h := s2MateR_nat N φ₁Inv φ₂Inv natU hφ_nat
  have h' := congrArg (fun z =>
    C.vcomp (C.eqToHom₂ (C.comp₁_id m).symm)
      (C.vcomp z (C.eqToHom₂ (C.assoc₁ u₂ e₂.to m)))) h
  simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc,
    C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id] at h'
  rw [C.eqToHom₂_rfl, C.vcomp_id]
  exact h'.symm

private theorem s2_vcomp_id_hcomp {C : Strict2Cat} {x y : C.Obj}
    {f : C.Hom x x} {g₁ g₂ : C.Hom y y} {h : C.Hom x y}
    (Ψ : C.Hom2 g₁ g₂) (Φ : C.Hom2 (C.comp₁ h f) (C.comp₁ g₁ h)) :
    C.vcomp (C.hcomp Ψ (C.id₂ h)) Φ =
      C.vcomp (C.hcomp Ψ (C.id₂ h)) (C.vcomp Φ (C.hcomp (C.id₂ h) (C.id₂ f))) := by
  rw [C.hcomp_id, C.vcomp_id]

private theorem s2_unit_natInv_cancel {C : Strict2Cat} {y z : C.Obj}
    (u : C.Hom y z) {a b c : C.Hom y y}
    (α : C.Hom2 b c) (β : C.Hom2 a b) (βInv : C.Hom2 b a)
    (hβ : C.vcomp β βInv = C.id₂ b)
    (p1 : C.comp₁ (C.id₁ z) u = u) (p2 : C.comp₁ u (C.id₁ y) = u)
    (hc : c = C.id₁ y) :
    C.vcomp
      (C.vcomp (C.eqToHom₂ p1.symm)
        (C.vcomp (C.eqToHom₂ (hc ▸ p2))
          (C.hcomp (C.id₂ u) (C.vcomp α β))))
      (C.hcomp (C.id₂ u) βInv) =
    C.vcomp (C.eqToHom₂ p1.symm)
      (C.vcomp (C.eqToHom₂ (hc ▸ p2))
        (C.hcomp (C.id₂ u) α)) := by
  subst hc
  simp only [C.vcomp_assoc]
  rw [← s2_hcomp_vcomp_right, C.vcomp_assoc, hβ, C.vcomp_id]

/-- `yonedaCompNatHom` and `yonedaCompNatHom'` are equal (differing only in `Prop` proofs). -/
theorem yonedaCompNatHom_eq_prime (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    (S2EquivNat.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a b c)
      (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)).natInv = yonedaCompNatHom' T β α := by
  dsimp only [S2EquivNat.ofPsNatAdjEquiv, yonedaTrihomData, yonedaCompAdj,
    PseudonaturalAdjointEquiv.symm, yonedaCompAdjFwd, psNatAdjointEquivOfPointwise, yonedaCompInv]
  rfl

/-- `S2EquivNat` for the unit equivalence `F.ι a` normalized along `(T.unit a).mapIdInv ()`,
so `natTo = F.ιNat a` and `natInv` uses `stMapIdInv T (T.id₁ a)`. -/
def yonedaUnitEquivNat (T : GPSTricategory) (a : T.Obj) :
    S2EquivNat
      (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).ι a) ())
      (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).ι a) ())
      (((st T).hom a a).id₁ ((st T).id₁ a))
      (y₂_st T (T.id₂ (T.id₁ a))) :=
  let F := yonedaTrihomData T
  let N0 := S2EquivNat.ofPsNatAdjEquiv (F.ι a) (a := ()) (b := ()) ()
  N0.isoN
    ((stToFun T a a).mapHom2 ((T.unit a).mapIdInv ()))
    ((stToFun T a a).mapHom2 ((T.unit a).mapIdHom ()))
    (((stToFun T a a).map_vcomp _ _).symm.trans
      ((congrArg (stToFun T a a).mapHom2 ((T.unit a).mapId_hom_inv ())).trans
        ((stToFun T a a).map_id₂ _)))
    (((stToFun T a a).map_vcomp _ _).symm.trans
      ((congrArg (stToFun T a a).mapHom2 ((T.unit a).mapId_inv_hom ())).trans
        ((stToFun T a a).map_id₂ _)))

theorem yonedaUnitEquivNat_natTo (T : GPSTricategory) (a : T.Obj) :
    (yonedaUnitEquivNat T a).natTo = (yonedaTrihomData T).ιNat a := by
  let C := (st T).hom a a
  let F := yonedaTrihomData T
  exact s2_vcomp_id_hcomp (C := C) (F.F₃ ((T.unit a).mapIdInv ()))
    ((F.ι a).toFun.natHom (a := ()) (b := ()) ())

theorem yonedaUnitEquivNat_natInv (T : GPSTricategory) (a : T.Obj) :
    let C := (st T).hom a a
    let u := stLeftUnitTo' T a
    (yonedaUnitEquivNat T a).natInv =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ u).symm)
        (C.vcomp (C.eqToHom₂ (C.comp₁_id u))
          (C.hcomp (C.id₂ u) (stMapIdInv T (T.id₁ a)))) :=
  s2_unit_natInv_cancel (C := (st T).hom a a) (stLeftUnitTo' T a)
    (stMapIdInv T (T.id₁ a))
    ((stToFun T a a).mapHom2 ((T.unit a).mapIdInv ()))
    ((stToFun T a a).mapHom2 ((T.unit a).mapIdHom ()))
    (((stToFun T a a).map_vcomp _ _).symm.trans
      ((congrArg (stToFun T a a).mapHom2 ((T.unit a).mapId_inv_hom ())).trans
        ((stToFun T a a).map_id₂ _)))
    (((st T).hom a a).id_comp₁ (stLeftUnitTo' T a))
    (((st T).hom a a).comp₁_id (stLeftUnitTo' T a))
    rfl

/-- Polymorphic `Strict2Cat` reassociation for 4-fold `hcomp` with an active 2-cell in slot 2. -/
theorem s2_reassoc_4_mid2 {C : Strict2Cat} {a b c d e : C.Obj}
    (w : C.Hom d e) {u₁ u₂ : C.Hom c d} (Φ : C.Hom2 u₁ u₂)
    (l : C.Hom b c) (k : C.Hom a b) :
    C.hcomp (C.hcomp (C.hcomp (C.id₂ w) Φ) (C.id₂ l)) (C.id₂ k) =
      C.vcomp
        (C.eqToHom₂ ((congrArg (fun x => C.comp₁ x k) (C.assoc₁ w u₂ l)).trans
          (C.assoc₁ w (C.comp₁ u₂ l) k)).symm)
        (C.vcomp
          (C.hcomp (C.id₂ w) (C.hcomp (C.hcomp Φ (C.id₂ l)) (C.id₂ k)))
          (C.eqToHom₂ ((congrArg (fun x => C.comp₁ x k) (C.assoc₁ w u₁ l)).trans
            (C.assoc₁ w (C.comp₁ u₁ l) k)))) := by
  have h1 := s2_assoc_nat C (C.id₂ w) Φ (C.id₂ l)
  have h1' := congrArg (fun z => C.hcomp z (C.id₂ k)) h1
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right] at h1'
  have h2 := s2_assoc_nat C (C.id₂ w) (C.hcomp Φ (C.id₂ l)) (C.id₂ k)
  have h3 := congrArg (fun z =>
    C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x k) (C.assoc₁ w u₂ l)).symm)
      (C.vcomp (C.eqToHom₂ (C.assoc₁ w (C.comp₁ u₂ l) k).symm)
        (C.vcomp z (C.eqToHom₂ (congrArg (fun x => C.comp₁ x k) (C.assoc₁ w u₁ l)))))) h2
  simp only [C.vcomp_assoc] at h3
  rw [← C.vcomp_assoc (C.eqToHom₂ (C.assoc₁ w (C.comp₁ u₂ l) k).symm)
        (C.eqToHom₂ (C.assoc₁ w (C.comp₁ u₂ l) k)),
      C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h3
  rw [← h1'] at h3
  rw [← C.vcomp_assoc (C.eqToHom₂ (congrArg (fun x => C.comp₁ x k) (C.assoc₁ w u₂ l)).symm)
        (C.eqToHom₂ (congrArg (fun x => C.comp₁ x k) (C.assoc₁ w u₂ l))),
      C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h3
  simp only [s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc] at h3
  exact h3

/-- Polymorphic `GrayCategory` identity matching `yonedaγEquivNat.natInv` to `γFwdSrcNat`. -/
theorem gray_gamma_natInv_eq (G : GrayCategory) {a b : G.Obj}
    {iB : G.Hom₁ b b} {f₁ f₂ : G.Hom₁ a b} {g₁ g₂ : G.Hom₁ a b}
    (u : G.Hom₂ iB (G.id₁ b))
    (b₁ : G.Hom₂ g₁ (G.comp₁ iB f₁)) (b₂ : G.Hom₂ g₂ (G.comp₁ iB f₂))
    (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ (G.comp₁ (G.id₁ b) f₁) (G.comp₁ (G.id₁ b) f₂))
    (idI : G.Hom₂ iB iB) (compα : G.Hom₂ g₁ g₂)
    (Φ_id : G.Hom₃ idI ((G.hom b b).id₁ iB))
    (natU_arg : (G.hom b b).Hom2 ((G.hom b b).comp₁ u idI) ((G.hom b b).comp₁ ((G.hom b b).id₁ (G.id₁ b)) u))
    (hNatU : natU_arg =
      (G.hom b b).vcomp ((G.hom b b).eqToHom₂ ((G.hom b b).id_comp₁ u).symm)
        ((G.hom b b).vcomp ((G.hom b b).eqToHom₂ ((G.hom b b).comp₁_id u))
          ((G.hom b b).hcomp ((G.hom b b).id₂ u) Φ_id)))
    (Φ_bin_arg Φ_bin : G.Hom₃ ((G.hom a b).comp₁ b₂ compα) ((G.hom a b).comp₁ (G.interSrc idI α) b₁))
    (hBin : Φ_bin_arg = Φ_bin)
    (h1 : (G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerR₂ u f₂) b₂) compα =
          (G.hom a b).comp₁ (G.whiskerR₂ u f₂) ((G.hom a b).comp₁ b₂ compα))
    (h2 : (G.hom a b).comp₁ (G.whiskerR₂ u f₂)
            ((G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerR₂ ((G.hom b b).id₁ iB) f₂) (G.whiskerL₂ iB α)) b₁) =
          (G.hom a b).comp₁ (G.interSrc u α) b₁)
    (h3 : (G.hom a b).comp₁ (G.interTgt u α) b₁ =
          (G.hom a b).comp₁ α' ((G.hom a b).comp₁ (G.whiskerR₂ u f₁) b₁))
    (hm : α' = G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α) :
    let C := G.hom a b
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) f₂) (G.whiskerL₂ (G.id₁ b) α) (G.whiskerR₂ u f₁)).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) f₂)) (G.inter u α))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) f₂) (G.whiskerR₂ u f₂) (G.whiskerL₂ iB α)))
            (C.vcomp (C.hcomp (C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp ((G.hom b b).id₁ (G.id₁ b)) u f₂))
                (C.vcomp (G.whiskerR₃ natU_arg f₂) (C.eqToHom₂ (G.whiskerR₂_comp u idI f₂).symm)))
                (C.id₂ (G.whiskerL₂ iB α)))
              (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ u f₂) (G.whiskerR₂ idI f₂) (G.whiskerL₂ iB α)).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α) (G.whiskerR₂ u f₁) b₁))
        (C.vcomp (C.hcomp natW (C.id₂ b₁))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ u f₂) (G.interSrc idI α) b₁).symm)
            (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ u f₂)) Φ_bin_arg)
              (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ u f₂) b₂ compα)))))
    C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (C.comp₁ (G.whiskerR₂ u f₁) b₁)) hm).symm)
      (C.vcomp natC (C.eqToHom₂ rfl)) =
      C.vcomp (C.eqToHom₂ h3)
        (C.vcomp (C.hcomp (G.inter u α) (C.id₂ b₁))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ u f₂))
                (C.hcomp (C.hcomp (G.whiskerR₃ Φ_id f₂) (C.id₂ (G.whiskerL₂ iB α))) (C.id₂ b₁)))
              (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ u f₂)) Φ_bin)
                (C.eqToHom₂ h1))))) := by
  subst hNatU; subst hBin
  intro C natW natC
  dsimp only [natC, natW]
  have hWRh : G.whiskerR₃ ((G.hom b b).hcomp ((G.hom b b).id₂ u) Φ_id) f₂ =
      C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp u ((G.hom b b).id₁ iB) f₂).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ u f₂)) (G.whiskerR₃ Φ_id f₂))
          (C.eqToHom₂ (G.whiskerR₂_comp u idI f₂))) := by
    have h0 := G.whiskerR₃_hcomp ((G.hom b b).id₂ u) Φ_id f₂
    rw [G.whiskerR₃_id] at h0
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp u ((G.hom b b).id₁ iB) f₂).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  rw [G.whiskerR₃_vcomp, G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, G.whiskerR₃_eqToHom₂, hWRh]
  dsimp only [C]
  simp only [s2_hcomp_vcomp_left, (G.hom a b).vcomp_assoc]
  rw [s2_reassoc_4_mid2 (C := G.hom a b) (G.whiskerR₂ u f₂) (G.whiskerR₃ Φ_id f₂) (G.whiskerL₂ iB α) b₁]
  have hInter :
      (G.hom a b).hcomp ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) f₂)) (G.inter u α)) ((G.hom a b).id₂ b₁) =
      (G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((congrArg (fun x => (G.hom a b).comp₁ x b₁)
          ((congrArg (fun x => (G.hom a b).comp₁ x (G.interTgt u α)) (G.whiskerR₂_id (G.id₁ b) f₂)).trans ((G.hom a b).id_comp₁ _)))).symm)
        ((G.hom a b).vcomp ((G.hom a b).hcomp (G.inter u α) ((G.hom a b).id₂ b₁))
          ((G.hom a b).eqToHom₂ (congrArg (fun x => (G.hom a b).comp₁ x b₁)
            ((congrArg (fun x => (G.hom a b).comp₁ x (G.interSrc u α)) (G.whiskerR₂_id (G.id₁ b) f₂)).trans ((G.hom a b).id_comp₁ _))))) := by
    have hA := (G.hom a b).hcomp_eqToHom₂_left_comm (G.whiskerR₂_id (G.id₁ b) f₂) (G.inter u α)
    have hB := (G.hom a b).id_hcomp (G.inter u α)
    have hC := congrArg (fun z =>
      (G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((congrArg (fun x => (G.hom a b).comp₁ x (G.interTgt u α)) (G.whiskerR₂_id (G.id₁ b) f₂)).trans ((G.hom a b).id_comp₁ _)).symm)
        ((G.hom a b).vcomp z ((G.hom a b).eqToHom₂ (congrArg (fun x => (G.hom a b).comp₁ x (G.interSrc u α)) (G.whiskerR₂_id (G.id₁ b) f₂))))) hB
    rw [(G.hom a b).vcomp_assoc, ← hA] at hC
    simp only [(G.hom a b).vcomp_assoc, s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc] at hC
    rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).id_vcomp] at hC
    have hD := congrArg (fun z => (G.hom a b).hcomp z ((G.hom a b).id₂ b₁)) hC
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right] at hD
    exact hD
  rw [hInter]
  simp only [s2_eqToHom₂_hcomp_id_right, (G.hom a b).vcomp_assoc,
    Strict2Cat.vcomp_eqToHom₂_assoc, (G.hom a b).eqToHom₂_rfl,
    (G.hom a b).id_vcomp, (G.hom a b).vcomp_id]

/-- Polymorphic `GrayCategory` identity matching the `γSrcNat` factor from `s2MateR_nat_gps`
to `TrihomomorphismData.γSrcNat`. -/
theorem gray_gamma_natTo_eq (G : GrayCategory) {a b : G.Obj}
    {iB : G.Hom₁ b b} {f₁ f₂ g₁ g₂ : G.Hom₁ a b}
    (ι₂ : G.Hom₂ (G.id₁ b) iB)
    (χ₁ : G.Hom₂ (G.comp₁ iB f₁) g₁) (χ₂ : G.Hom₂ (G.comp₁ iB f₂) g₂)
    (l₁ : G.Hom₂ g₁ (G.comp₁ (G.id₁ b) f₁)) (l₂ : G.Hom₂ g₂ (G.comp₁ (G.id₁ b) f₂))
    (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ (G.comp₁ (G.id₁ b) f₁) (G.comp₁ (G.id₁ b) f₂))
    (idI : G.Hom₂ iB iB) (compα : G.Hom₂ g₁ g₂)
    (natU_arg natU : (G.hom b b).Hom2 ((G.hom b b).comp₁ ι₂ ((G.hom b b).id₁ (G.id₁ b))) ((G.hom b b).comp₁ idI ι₂))
    (hNatU : natU_arg = natU)
    (χNat : G.Hom₃ ((G.hom a b).comp₁ χ₂ (G.interSrc idI α)) ((G.hom a b).comp₁ compα χ₁))
    (lNat_arg lNat : G.Hom₃ ((G.hom a b).comp₁ l₂ compα) ((G.hom a b).comp₁ α' l₁))
    (hLNat : lNat_arg = lNat)
    (hm : α' = G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α) :
    let C := G.hom a b
    let T' := G.toGPSTricategory
    let B := T'.hom a b
    let e₁_to := C.comp₁ χ₁ (G.interSrc ι₂ ((G.hom a b).id₁ f₁))
    let e₂_to := C.comp₁ χ₂ (G.interSrc ι₂ ((G.hom a b).id₁ f₂))
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ idI f₂) (G.whiskerL₂ iB α) (G.whiskerR₂ ι₂ f₁)).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ idI f₂)) (G.inter ι₂ α))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ idI f₂) (G.whiskerR₂ ι₂ f₂) (G.whiskerL₂ (G.id₁ b) α)))
            (C.vcomp (C.hcomp (C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp idI ι₂ f₂))
                (C.vcomp (G.whiskerR₃ natU_arg f₂) (C.eqToHom₂ (G.whiskerR₂_comp ι₂ ((G.hom b b).id₁ (G.id₁ b)) f₂).symm)))
                (C.id₂ (G.whiskerL₂ (G.id₁ b) α)))
              (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ ι₂ f₂) (G.whiskerR₂ ((G.hom b b).id₁ (G.id₁ b)) f₂) (G.whiskerL₂ (G.id₁ b) α)).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ compα χ₁ (G.whiskerR₂ ι₂ f₁)))
        (C.vcomp (C.hcomp χNat (C.id₂ (G.whiskerR₂ ι₂ f₁)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ χ₂ (G.interSrc idI α) (G.whiskerR₂ ι₂ f₁)).symm)
            (C.vcomp (C.hcomp (C.id₂ χ₂) natW)
              (C.eqToHom₂ (C.assoc₁ χ₂ (G.whiskerR₂ ι₂ f₂) (G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α))))))
    let N_natTo :=
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ compα) (congrArg (C.comp₁ χ₁) (G.interSrc_id_right ι₂ f₁))).symm)
        (C.vcomp natC
          (C.eqToHom₂ (congr (congrArg C.comp₁ (congrArg (C.comp₁ χ₂) (G.interSrc_id_right ι₂ f₂))) hm)))
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ l₂)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ χ₂)
            (T'.comp2NatR ι₂ ι₂ ((G.hom b b).id₁ (G.id₁ b)) idI α natU))
          (B.assocHom χ₂ (T'.comp₂ ι₂ (T'.id₂ f₂)) (T'.comp₂ (T'.id₂ (T'.id₁ b)) α))))
      (B.assocHom l₂ e₂_to (T'.comp₂ (T'.id₂ (T'.id₁ b)) α))
    let s2 := T'.vcomp₃
      (B.assocInv l₂ compα e₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ l₂)
          (T'.vcomp₃
            (B.assocHom compα χ₁ (T'.comp₂ ι₂ (T'.id₂ f₁)))
            (T'.vcomp₃
              (T'.hcomp₃ χNat (T'.id₃ (T'.comp₂ ι₂ (T'.id₂ f₁))))
              (B.assocInv χ₂ (T'.comp₂ idI α) (T'.comp₂ ι₂ (T'.id₂ f₁))))))
        s1)
    let γSrcNat_expr := T'.vcomp₃
      (B.assocHom α' l₁ e₁_to)
      (T'.vcomp₃ (T'.hcomp₃ lNat (T'.id₃ e₁_to)) s2)
    C.vcomp (C.eqToHom₂ (C.assoc₁ α' l₁ e₁_to))
      (C.vcomp (C.hcomp lNat_arg (C.id₂ e₁_to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ l₂ compα e₁_to).symm)
          (C.vcomp (C.hcomp (C.id₂ l₂) N_natTo)
            (C.vcomp (C.eqToHom₂ (C.assoc₁ l₂ e₂_to α'))
              (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ l₂ e₂_to)) hm.symm)))))) =
      γSrcNat_expr := by
  subst hNatU; subst hLNat
  intro C T' B e₁_to e₂_to natW natC N_natTo s1 s2 γSrcNat_expr
  dsimp only [γSrcNat_expr, s2, s1, N_natTo, natC, natW, B, T', GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃,
    GPSTricategoryData.comp₂, GPSTricategoryData.id₂, GPSTricategoryData.id₁,
    Bicategory.ofStrict2Cat]
  rw [gray_comp2NatR_eq G ι₂ ι₂ ((G.hom b b).id₁ (G.id₁ b)) idI α natU_arg]
  dsimp only [C]
  simp only [s2_hcomp_vcomp_right, (G.hom a b).vcomp_assoc]
  have hχ :
      (G.hom a b).hcomp χNat ((G.hom a b).id₂ (G.whiskerR₂ ι₂ f₁)) =
      (G.hom a b).vcomp
        ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ ((G.hom a b).comp₁ compα χ₁)) (G.interSrc_id_right ι₂ f₁)))
        ((G.hom a b).vcomp
          ((G.hom a b).hcomp χNat ((G.hom a b).id₂ (G.interSrc ι₂ ((G.hom a b).id₁ f₁))))
          ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ ((G.hom a b).comp₁ χ₂ (G.interSrc idI α))) (G.interSrc_id_right ι₂ f₁)).symm)) := by
    have h0 := (G.hom a b).hcomp_eqToHom₂_right_comm χNat (G.interSrc_id_right ι₂ f₁)
    have h1 := congrArg (fun z => (G.hom a b).vcomp z
      ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ ((G.hom a b).comp₁ χ₂ (G.interSrc idI α))) (G.interSrc_id_right ι₂ f₁)).symm)) h0
    simp only [(G.hom a b).vcomp_assoc, (G.hom a b).vcomp_eqToHom₂_cancel_right, (G.hom a b).vcomp_id] at h1
    exact h1.symm
  rw [hχ]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    s2_eqToHom₂_vcomp, (G.hom a b).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Polymorphic `GrayCategory` `leftUnitorNat` is `eqToHom₂` (avoids unfolding `st T`). -/
theorem gray_leftUnitorNat_eq (G : GrayCategory) {a b : G.Obj}
    {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂)
    (h : (G.hom a b).comp₁ ((G.hom a b).eqToHom₁ (G.id_comp₁ f₂))
           (G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α) =
         (G.hom a b).comp₁ α ((G.hom a b).eqToHom₁ (G.id_comp₁ f₁))) :
    (G.toGPSTricategory).leftUnitorNat α = (G.hom a b).eqToHom₂ h := by
  let K := G.hom a b
  change K.vcomp (K.eqToHom₂ _)
    (K.hcomp (K.id₂ _)
      (K.hcomp (G.whiskerR₃ ((G.hom b b).id₂ ((G.hom b b).id₁ (G.id₁ b))) f₂)
        (G.whiskerL₃ (G.id₁ b) (K.id₂ α)))) = _
  rw [G.whiskerR₃_id, G.whiskerL₃_id, K.hcomp_id, K.hcomp_id, K.vcomp_id]; rfl

/-- Polymorphic `GrayCategory` `rightUnitorNat` is `eqToHom₂` (avoids unfolding `st T`). -/
theorem gray_rightUnitorNat_eq (G : GrayCategory) {a b : G.Obj}
    {f₁ f₂ : G.Hom₁ a b} (α : G.Hom₂ f₁ f₂)
    (h : (G.hom a b).comp₁ ((G.hom a b).eqToHom₁ (G.comp₁_id f₂))
           (G.interSrc α ((G.hom a a).id₁ (G.id₁ a))) =
         (G.hom a b).comp₁ α ((G.hom a b).eqToHom₁ (G.comp₁_id f₁))) :
    (G.toGPSTricategory).rightUnitorNat α = (G.hom a b).eqToHom₂ h := by
  let K := G.hom a b
  change K.vcomp (K.eqToHom₂ _)
    (K.hcomp (K.id₂ _)
      (K.hcomp (G.whiskerR₃ (K.id₂ α) (G.id₁ a))
        (G.whiskerL₃ f₁ ((G.hom a a).id₂ ((G.hom a a).id₁ (G.id₁ a)))))) = _
  rw [G.whiskerR₃_id, G.whiskerL₃_id, K.hcomp_id, K.hcomp_id, K.vcomp_id]; rfl

/-- Polymorphic unfolding of `TrihomomorphismData.γSrcNat` over free `S, G, F`,
so instantiating at `st T` never unfolds `F.γSrcNat` in the kernel. -/
theorem gray_trihom_γSrcNat_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismData S G.toGPSTricategory)
    {a b : S.Obj} {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂) :
    let T' := G.toGPSTricategory
    let B := T'.hom (F.mapObj a) (F.mapObj b)
    let e₁_to := T'.vcomp₂ (F.χ₂ (S.id₁ b) f₁) (T'.comp₂ (F.ι₂ b) (T'.id₂ (F.F₁ f₁)))
    let e₂_to := T'.vcomp₂ (F.χ₂ (S.id₁ b) f₂) (T'.comp₂ (F.ι₂ b) (T'.id₂ (F.F₁ f₂)))
    let lNat : T'.Hom₃ (T'.vcomp₂ (F.F₂ (S.leftUnitor₂ f₂)) (F.F₂ (S.comp₂ (S.id₂ (S.id₁ b)) α)))
                       (T'.vcomp₂ (F.F₂ α) (F.F₂ (S.leftUnitor₂ f₁))) :=
      T'.vcomp₃ (F.mapHom.mapCompInv α (S.leftUnitor₂ f₁))
        (T'.vcomp₃ (F.F₃ (S.leftUnitorNat α))
          (F.mapHom.mapCompHom (S.leftUnitor₂ f₂) (S.comp₂ (S.id₂ (S.id₁ b)) α)))
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ (F.F₂ (S.leftUnitor₂ f₂)))
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ (F.χ₂ (S.id₁ b) f₂))
            (T'.comp2NatR (F.ι₂ b) (F.ι₂ b) (T'.id₂ (T'.id₁ (F.mapObj b))) (F.F₂ (S.id₂ (S.id₁ b))) (F.F₂ α) (F.ιNat b)))
          (B.assocHom (F.χ₂ (S.id₁ b) f₂) (T'.comp₂ (F.ι₂ b) (T'.id₂ (F.F₁ f₂)))
            (T'.comp₂ (T'.id₂ (T'.id₁ (F.mapObj b))) (F.F₂ α)))))
      (B.assocHom (F.F₂ (S.leftUnitor₂ f₂)) e₂_to (T'.comp₂ (T'.id₂ (T'.id₁ (F.mapObj b))) (F.F₂ α)))
    let s2 := T'.vcomp₃
      (B.assocInv (F.F₂ (S.leftUnitor₂ f₂)) (F.F₂ (S.comp₂ (S.id₂ (S.id₁ b)) α)) e₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ (F.F₂ (S.leftUnitor₂ f₂)))
          (T'.vcomp₃
            (B.assocHom (F.F₂ (S.comp₂ (S.id₂ (S.id₁ b)) α)) (F.χ₂ (S.id₁ b) f₁) (T'.comp₂ (F.ι₂ b) (T'.id₂ (F.F₁ f₁))))
            (T'.vcomp₃
              (T'.hcomp₃ (F.χNat (S.id₂ (S.id₁ b)) α) (T'.id₃ (T'.comp₂ (F.ι₂ b) (T'.id₂ (F.F₁ f₁)))))
              (B.assocInv (F.χ₂ (S.id₁ b) f₂) (T'.comp₂ (F.F₂ (S.id₂ (S.id₁ b))) (F.F₂ α)) (T'.comp₂ (F.ι₂ b) (T'.id₂ (F.F₁ f₁)))))))
        s1)
    F.γSrcNat α = T'.vcomp₃ (B.assocHom (F.F₂ α) (F.F₂ (S.leftUnitor₂ f₁)) e₁_to)
      (T'.vcomp₃ (T'.hcomp₃ lNat (T'.id₃ e₁_to)) s2) := rfl

/-- Full polymorphic `GrayCategory` proof of `γ_nat`: keeps all `S2Equiv`/`S2EquivNat`
algebra completely polymorphic so `yonedaγ_nat` checks in milliseconds without unfolding `st T`. -/
theorem gray_gamma_nat (G : GrayCategory) {a b : G.Obj}
    {iB : G.Hom₁ b b} {f₁ f₂ g₁ g₂ : G.Hom₁ a b}
    (eU : S2Equiv (G.hom b b) (G.id₁ b) iB)
    (eB₁ : S2Equiv (G.hom a b) (G.comp₁ iB f₁) g₁)
    (eB₂ : S2Equiv (G.hom a b) (G.comp₁ iB f₂) g₂)
    (l₁ : G.Hom₂ g₁ (G.comp₁ (G.id₁ b) f₁)) (l₂ : G.Hom₂ g₂ (G.comp₁ (G.id₁ b) f₂))
    (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ (G.comp₁ (G.id₁ b) f₁) (G.comp₁ (G.id₁ b) f₂))
    (idI : G.Hom₂ iB iB) (compα : G.Hom₂ g₁ g₂)
    (NU : S2EquivNat eU eU ((G.hom b b).id₁ (G.id₁ b)) idI)
    (NB : S2EquivNat eB₁ eB₂ (G.interSrc idI α) compα)
    (natU : (G.hom b b).Hom2 ((G.hom b b).comp₁ eU.to ((G.hom b b).id₁ (G.id₁ b))) ((G.hom b b).comp₁ idI eU.to))
    (hNatU_to : NU.natTo = natU)
    (Φ_id : G.Hom₃ idI ((G.hom b b).id₁ iB))
    (hNatU_inv : NU.natInv =
      (G.hom b b).vcomp ((G.hom b b).eqToHom₂ ((G.hom b b).id_comp₁ eU.inv).symm)
        ((G.hom b b).vcomp ((G.hom b b).eqToHom₂ ((G.hom b b).comp₁_id eU.inv))
          ((G.hom b b).hcomp ((G.hom b b).id₂ eU.inv) Φ_id)))
    (Φ_bin : G.Hom₃ ((G.hom a b).comp₁ eB₂.inv compα) ((G.hom a b).comp₁ (G.interSrc idI α) eB₁.inv))
    (hBin : NB.natInv = Φ_bin)
    (lNat_arg lNat : G.Hom₃ ((G.hom a b).comp₁ l₂ compα) ((G.hom a b).comp₁ α' l₁))
    (hLNat : lNat_arg = lNat)
    (hm : α' = G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α)
    (h1 : (G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerR₂ eU.inv f₂) eB₂.inv) compα =
          (G.hom a b).comp₁ (G.whiskerR₂ eU.inv f₂) ((G.hom a b).comp₁ eB₂.inv compα))
    (h2 : (G.hom a b).comp₁ (G.whiskerR₂ eU.inv f₂)
            ((G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerR₂ ((G.hom b b).id₁ iB) f₂) (G.whiskerL₂ iB α)) eB₁.inv) =
          (G.hom a b).comp₁ (G.interSrc eU.inv α) eB₁.inv)
    (h3 : (G.hom a b).comp₁ (G.interTgt eU.inv α) eB₁.inv =
          (G.hom a b).comp₁ α' ((G.hom a b).comp₁ (G.whiskerR₂ eU.inv f₁) eB₁.inv))
    (φ₁Inv : G.Hom₃ l₁ (grayGammaEquiv G eU eB₁).inv)
    (φ₂Inv : G.Hom₃ l₂ (grayGammaEquiv G eU eB₂).inv)
    (hFwdInv :
      let C := G.hom a b
      let srcNat :=
        C.vcomp (C.eqToHom₂ h3)
          (C.vcomp (C.hcomp (G.inter eU.inv α) (C.id₂ eB₁.inv))
            (C.vcomp (C.eqToHom₂ h2)
              (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ eU.inv f₂))
                  (C.hcomp (C.hcomp (G.whiskerR₃ Φ_id f₂) (C.id₂ (G.whiskerL₂ iB α))) (C.id₂ eB₁.inv)))
                (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ eU.inv f₂)) Φ_bin)
                  (C.eqToHom₂ h1)))))
      C.vcomp (C.hcomp (C.id₂ α') φ₁Inv) lNat_arg =
        C.vcomp srcNat (C.hcomp φ₂Inv (C.id₂ compα)))
    (hTgtEq : (G.hom a b).comp₁ ((G.hom a b).id₁ (G.comp₁ (G.id₁ b) f₂)) (G.interSrc ((G.hom b b).id₁ (G.id₁ b)) α) =
      (G.hom a b).comp₁ α' ((G.hom a b).id₁ (G.comp₁ (G.id₁ b) f₁))) :
    let C := G.hom a b
    let T' := G.toGPSTricategory
    let B := T'.hom a b
    let e₁ := grayGammaEquiv G eU eB₁
    let e₂ := grayGammaEquiv G eU eB₂
    let e₁_to := T'.vcomp₂ eB₁.to (T'.comp₂ eU.to (T'.id₂ f₁))
    let e₂_to := T'.vcomp₂ eB₂.to (T'.comp₂ eU.to (T'.id₂ f₂))
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ l₂)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ eB₂.to)
            (T'.comp2NatR eU.to eU.to (T'.id₂ (T'.id₁ b)) idI α natU))
          (B.assocHom eB₂.to (T'.comp₂ eU.to (T'.id₂ f₂)) (T'.comp₂ (T'.id₂ (T'.id₁ b)) α))))
      (B.assocHom l₂ e₂_to (T'.comp₂ (T'.id₂ (T'.id₁ b)) α))
    let s2 := T'.vcomp₃
      (B.assocInv l₂ compα e₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ l₂)
          (T'.vcomp₃
            (B.assocHom compα eB₁.to (T'.comp₂ eU.to (T'.id₂ f₁)))
            (T'.vcomp₃
              (T'.hcomp₃ NB.natTo (T'.id₃ (T'.comp₂ eU.to (T'.id₂ f₁))))
              (B.assocInv eB₂.to (T'.comp₂ idI α) (T'.comp₂ eU.to (T'.id₂ f₁))))))
        s1)
    T'.vcomp₃ (T'.hcomp₃ (T'.id₃ α') (s2MateR e₁ φ₁Inv))
        (T'.vcomp₃ (B.assocHom α' l₁ e₁_to) (T'.vcomp₃ (T'.hcomp₃ lNat (T'.id₃ e₁_to)) s2)) =
      T'.vcomp₃ (C.eqToHom₂ hTgtEq)
        (T'.hcomp₃ (s2MateR e₂ φ₂Inv)
          (T'.id₃ (T'.comp₂ (T'.id₂ (T'.id₁ b)) α))) := by
  intro C T' B e₁ e₂ e₁_to e₂_to s1 s2
  let N : S2EquivNat e₁ e₂ α' compα :=
    (NB.comp (NU.whiskerR_gray α)).rebind
      (congrArg (C.comp₁ eB₁.to) (G.interSrc_id_right eU.to f₁)) rfl
      (congrArg (C.comp₁ eB₂.to) (G.interSrc_id_right eU.to f₂)) rfl
      hm rfl
  have hN_inv : N.natInv =
      C.vcomp (C.eqToHom₂ h3)
        (C.vcomp (C.hcomp (G.inter eU.inv α) (C.id₂ eB₁.inv))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ eU.inv f₂))
                (C.hcomp (C.hcomp (G.whiskerR₃ Φ_id f₂) (C.id₂ (G.whiskerL₂ iB α))) (C.id₂ eB₁.inv)))
              (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ eU.inv f₂)) Φ_bin)
                (C.eqToHom₂ h1))))) :=
    gray_gamma_natInv_eq G eU.inv eB₁.inv eB₂.inv α α' idI compα Φ_id NU.natInv hNatU_inv NB.natInv Φ_bin hBin h1 h2 h3 hm
  have hMate := s2MateR_nat_gps (C := C) hm N φ₁Inv φ₂Inv lNat_arg
    (hFwdInv.trans (congrArg (fun z => C.vcomp z _) hN_inv.symm)) hTgtEq
  have hSrc := gray_gamma_natTo_eq G eU.to eB₁.to eB₂.to l₁ l₂ α α' idI compα NU.natTo natU hNatU_to NB.natTo lNat_arg lNat hLNat hm
  dsimp only [T', GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  exact (congrArg (C.vcomp (C.hcomp (C.id₂ α') (s2MateR e₁ φ₁Inv))) hSrc.symm).trans hMate

theorem yonedaγ_nat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b}
    (α : T.Hom₂ f₁ f₂) :
    let T' := GrayCategory.toGPSTricategory (st T)
    let F := yonedaTrihomData T
    T'.vcomp₃ (T'.hcomp₃ (T'.id₃ (F.F₂ α)) (yonedaγHom T f₁)) (F.γSrcNat α) =
      T'.vcomp₃ (F.γTgtNat α)
        (T'.hcomp₃ (yonedaγHom T f₂)
          (T'.id₃ (T'.comp₂ (T'.id₂ (T'.id₁ (F.mapObj b))) (F.F₂ α)))) := by
  let G := st T; let C := G.hom a b; let F := yonedaTrihomData T; let T' := G.toGPSTricategory
  have hFwdInv : C.vcomp (C.hcomp (C.id₂ (y₂_st T α)) (γFwdInv T f₁)) (γFwdTgtNat T α) =
      C.vcomp (γFwdSrcNat T α) (C.hcomp (γFwdInv T f₂) (C.id₂ (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α)))) :=
    s2_nat_of_inv_pre (γFwd T f₁) (γFwdInv T f₁) (γFwd_inv_hom T f₁)
      (γFwd T f₂) (γFwdInv T f₂) (γFwd_hom_inv T f₂)
      (γFwdSrcNat T α) (γFwdTgtNat T α) (γFwd_nat T α)
  have hm : y₂_st T α = G.interSrc ((G.hom b b).id₁ (G.id₁ b)) (y₂_st T α) :=
    ((st_id_whiskerL₂ T (y₂_st T α)).symm).trans (G.interSrc_id_left (G.id₁ b) (y₂_st T α)).symm
  have hTgtEq : C.comp₁ (C.id₁ (.cons f₂ .nil)) (G.interSrc ((G.hom b b).id₁ (G.id₁ b)) (y₂_st T α)) =
      C.comp₁ (y₂_st T α) (C.id₁ (.cons f₁ .nil)) :=
    (C.id_comp₁ _).trans (hm.symm.trans (C.comp₁_id (y₂_st T α)).symm)
  let lNat : T'.Hom₃ (T'.vcomp₂ (F.F₂ (T.leftUnitor₂ f₂)) (F.F₂ (T.comp₂ (T.id₂ (T.id₁ b)) α)))
                     (T'.vcomp₂ (F.F₂ α) (F.F₂ (T.leftUnitor₂ f₁))) :=
    T'.vcomp₃ (F.mapHom.mapCompInv α (T.leftUnitor₂ f₁))
      (T'.vcomp₃ (F.F₃ (T.leftUnitorNat α))
        (F.mapHom.mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)))
  have hMain := gray_gamma_nat G
    (iB := F.F₁ (T.id₁ b)) (f₁ := F.F₁ f₁) (f₂ := F.F₁ f₂)
    (g₁ := F.F₁ (T.comp₁ (T.id₁ b) f₁)) (g₂ := F.F₁ (T.comp₁ (T.id₁ b) f₂))
    (S2Equiv.ofPsNatAdjEquiv (F.ι b) ())
    (S2Equiv.ofPsNatAdjEquiv (F.χ a b b) (T.id₁ b, f₁))
    (S2Equiv.ofPsNatAdjEquiv (F.χ a b b) (T.id₁ b, f₂))
    (F.F₂ (T.leftUnitor₂ f₁)) (F.F₂ (T.leftUnitor₂ f₂))
    (F.F₂ α) (F.F₂ α) (F.F₂ (T.id₂ (T.id₁ b))) (F.F₂ (T.comp₂ (T.id₂ (T.id₁ b)) α))
    (yonedaUnitEquivNat T b)
    (S2EquivNat.ofPsNatAdjEquiv (F.χ a b b) (a := (T.id₁ b, f₁)) (b := (T.id₁ b, f₂)) (T.id₂ (T.id₁ b), α))
    (F.ιNat b) (yonedaUnitEquivNat_natTo T b)
    (stMapIdInv T (T.id₁ b)) (yonedaUnitEquivNat_natInv T b)
    (yonedaCompNatHom' T (T.id₂ (T.id₁ b)) α)
    (yonedaCompNatHom_eq_prime T (T.id₂ (T.id₁ b)) α)
    (γFwdTgtNat T α) lNat rfl hm _ _ _ (γFwdInv T f₁) (γFwdInv T f₂) hFwdInv hTgtEq
  exact ((congrArg (T'.vcomp₃ (T'.hcomp₃ (T'.id₃ (F.F₂ α)) (yonedaγHom T f₁))) (gray_trihom_γSrcNat_eq T G F α)).trans hMain).trans
    (congrArg (fun z => T'.vcomp₃ z (T'.hcomp₃ (yonedaγHom T f₂)
      (T'.id₃ (T'.comp₂ (T'.id₂ (T'.id₁ (F.mapObj b))) (F.F₂ α))))) (gray_leftUnitorNat_eq G (F.F₂ α) hTgtEq).symm)

/-- Polymorphic `GrayCategory` identity matching `yonedaδEquivNat.natInv` to `δFwdSrcNat`. -/
theorem gray_delta_natInv_eq (G : GrayCategory) {a b : G.Obj}
    {iA : G.Hom₁ a a} {f₁ f₂ g₁ g₂ : G.Hom₁ a b}
    (u : G.Hom₂ iA (G.id₁ a))
    (b₁ : G.Hom₂ g₁ (G.comp₁ f₁ iA)) (b₂ : G.Hom₂ g₂ (G.comp₁ f₂ iA))
    (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ (G.comp₁ f₁ (G.id₁ a)) (G.comp₁ f₂ (G.id₁ a)))
    (idI : G.Hom₂ iA iA) (compα : G.Hom₂ g₁ g₂)
    (Φ_id : G.Hom₃ idI ((G.hom a a).id₁ iA))
    (natU_arg : (G.hom a a).Hom2 ((G.hom a a).comp₁ u idI) ((G.hom a a).comp₁ ((G.hom a a).id₁ (G.id₁ a)) u))
    (hNatU : natU_arg =
      (G.hom a a).vcomp ((G.hom a a).eqToHom₂ ((G.hom a a).id_comp₁ u).symm)
        ((G.hom a a).vcomp ((G.hom a a).eqToHom₂ ((G.hom a a).comp₁_id u))
          ((G.hom a a).hcomp ((G.hom a a).id₂ u) Φ_id)))
    (Φ_bin_arg Φ_bin : G.Hom₃ ((G.hom a b).comp₁ b₂ compα) ((G.hom a b).comp₁ (G.interSrc α idI) b₁))
    (hBin : Φ_bin_arg = Φ_bin)
    (h1 : (G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerL₂ f₂ u) b₂) compα =
          (G.hom a b).comp₁ (G.whiskerL₂ f₂ u) ((G.hom a b).comp₁ b₂ compα))
    (h2 : (G.hom a b).comp₁ (G.whiskerL₂ f₂ u)
            ((G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA))) b₁) =
          (G.hom a b).comp₁ (G.interTgt α u) b₁)
    (h3 : (G.hom a b).comp₁ (G.interSrc α u) b₁ =
          (G.hom a b).comp₁ α' ((G.hom a b).comp₁ (G.whiskerL₂ f₁ u) b₁))
    (hm : α' = G.interSrc α ((G.hom a a).id₁ (G.id₁ a))) :
    let C := G.hom a b
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ α (G.id₁ a)) (G.whiskerL₂ f₁ ((G.hom a a).id₁ (G.id₁ a))) (G.whiskerL₂ f₁ u)).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ α (G.id₁ a)))
            (C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp f₁ ((G.hom a a).id₁ (G.id₁ a)) u))
              (C.vcomp (G.whiskerL₃ f₁ natU_arg) (C.eqToHom₂ (G.whiskerL₂_comp f₁ u idI).symm))))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ α (G.id₁ a)) (G.whiskerL₂ f₁ u) (G.whiskerL₂ f₁ idI)))
            (C.vcomp (C.hcomp (G.interInv α u) (C.id₂ (G.whiskerL₂ f₁ idI)))
              (C.eqToHom₂ (C.assoc₁ (G.whiskerL₂ f₂ u) (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ idI)).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.interSrc α ((G.hom a a).id₁ (G.id₁ a))) (G.whiskerL₂ f₁ u) b₁))
        (C.vcomp (C.hcomp natW (C.id₂ b₁))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerL₂ f₂ u) (G.interSrc α idI) b₁).symm)
            (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₂ u)) Φ_bin_arg)
              (C.eqToHom₂ (C.assoc₁ (G.whiskerL₂ f₂ u) b₂ compα)))))
    C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (C.comp₁ (G.whiskerL₂ f₁ u) b₁)) hm).symm)
      (C.vcomp natC (C.eqToHom₂ rfl)) =
      C.vcomp (C.eqToHom₂ h3)
        (C.vcomp (C.hcomp (G.interInv α u) (C.id₂ b₁))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₂ u))
                (C.hcomp (C.hcomp (C.id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id)) (C.id₂ b₁)))
              (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₂ u)) Φ_bin)
                (C.eqToHom₂ h1))))) := by
  subst hNatU; subst hBin
  intro C natW natC
  dsimp only [natC, natW]
  have hWLh : G.whiskerL₃ f₁ ((G.hom a a).hcomp ((G.hom a a).id₂ u) Φ_id) =
      C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp f₁ u ((G.hom a a).id₁ iA)).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₁ u)) (G.whiskerL₃ f₁ Φ_id))
          (C.eqToHom₂ (G.whiskerL₂_comp f₁ u idI))) := by
    have h0 := G.whiskerL₃_hcomp f₁ ((G.hom a a).id₂ u) Φ_id
    rw [G.whiskerL₃_id] at h0
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp f₁ u ((G.hom a a).id₁ iA)).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  rw [G.whiskerL₃_vcomp, G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, G.whiskerL₃_eqToHom₂, hWLh]
  dsimp only [C]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, (G.hom a b).vcomp_assoc]
  -- Swap `(α ▷ id₁ a) ⋆ (f₁ ◁ u ⋆ f₁ ◁ Φ_id)` past `(interInv α u) ⋆ (f₁ ◁ idI)` via interchange!
  have hSwap :
      (G.hom a b).vcomp
        ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ α (G.id₁ a)))
          ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerL₂ f₁ u)) (G.whiskerL₃ f₁ Φ_id)))
        ((G.hom a b).vcomp
          ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerR₂ α (G.id₁ a)) (G.whiskerL₂ f₁ u) (G.whiskerL₂ f₁ idI)))
          ((G.hom a b).hcomp (G.interInv α u) ((G.hom a b).id₂ (G.whiskerL₂ f₁ idI)))) =
      (G.hom a b).vcomp
        ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerR₂ α (G.id₁ a)) (G.whiskerL₂ f₁ u) (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA))))
        ((G.hom a b).vcomp
          ((G.hom a b).hcomp (G.interInv α u) ((G.hom a b).id₂ (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA))))
          ((G.hom a b).vcomp
            ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerL₂ f₂ u) (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA))).symm)
            ((G.hom a b).vcomp
              ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerL₂ f₂ u))
                ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id)))
              ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerL₂ f₂ u) (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ idI)))))) := by
    rw [← (G.hom a b).vcomp_assoc,
        ← s2_assoc_nat (G.hom a b) ((G.hom a b).id₂ (G.whiskerR₂ α (G.id₁ a))) ((G.hom a b).id₂ (G.whiskerL₂ f₁ u)) (G.whiskerL₃ f₁ Φ_id),
        (G.hom a b).hcomp_id (G.whiskerR₂ α (G.id₁ a)) (G.whiskerL₂ f₁ u),
        (G.hom a b).vcomp_assoc,
        ← s2_interchange_LR (G.hom a b) (G.interInv α u) (G.whiskerL₃ f₁ Φ_id),
        ← (G.hom a b).hcomp_id (G.whiskerL₂ f₂ u) (G.whiskerR₂ α iA),
        ← (G.hom a b).vcomp_assoc ((G.hom a b).hcomp (G.interInv α u) _)]
    have hA := s2_assoc_symm_nat (G.hom a b) ((G.hom a b).id₂ (G.whiskerL₂ f₂ u)) ((G.hom a b).id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id)
    have hA' := congrArg (fun z => (G.hom a b).vcomp z ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerL₂ f₂ u) (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ idI)))) hA
    simp only [(G.hom a b).vcomp_assoc, (G.hom a b).vcomp_eqToHom₂_cancel_left, (G.hom a b).vcomp_id] at hA'
    rw [← hA']
    simp only [(G.hom a b).vcomp_assoc]
  have hSwap' := congrArg (fun z => (G.hom a b).hcomp z ((G.hom a b).id₂ b₁)) hSwap
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right] at hSwap'
  simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp,
    Strict2Cat.vcomp_eqToHom₂_assoc]
  rw [← (G.hom a b).vcomp_assoc ((G.hom a b).eqToHom₂ _)
        ((G.hom a b).hcomp ((G.hom a b).hcomp (G.interInv α u) _) _),
      ← (G.hom a b).vcomp_assoc ((G.hom a b).hcomp ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ α (G.id₁ a))) _) _),
      hSwap']
  simp only [(G.hom a b).vcomp_assoc]
  -- Pull `b₁` inside `id₂ (f₂ ◁ u)` using `s2_assoc_nat`
  have hPull :
      (G.hom a b).hcomp ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerL₂ f₂ u))
          ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id))) ((G.hom a b).id₂ b₁) =
      (G.hom a b).vcomp
        ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerL₂ f₂ u) ((G.hom a b).comp₁ (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA))) b₁).symm)
        ((G.hom a b).vcomp
          ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerL₂ f₂ u))
            ((G.hom a b).hcomp ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id)) ((G.hom a b).id₂ b₁)))
          ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerL₂ f₂ u) ((G.hom a b).comp₁ (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ idI)) b₁))) := by
    have h0 := s2_assoc_nat (G.hom a b) ((G.hom a b).id₂ (G.whiskerL₂ f₂ u))
      ((G.hom a b).hcomp ((G.hom a b).id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id)) ((G.hom a b).id₂ b₁)
    have h1' := congrArg ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((G.hom a b).assoc₁ (G.whiskerL₂ f₂ u) ((G.hom a b).comp₁ (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA))) b₁).symm)) h0
    rw [← (G.hom a b).vcomp_assoc, (G.hom a b).vcomp_eqToHom₂_cancel_left, (G.hom a b).id_vcomp] at h1'
    exact h1'
  rw [hPull]
  -- Strip `id₂ (f₁ ◁ id₁ iA)` from `hcomp (interInv α u) (id₂ (f₁ ◁ id₁ iA))`
  have hInter :
      (G.hom a b).hcomp ((G.hom a b).hcomp (G.interInv α u) ((G.hom a b).id₂ (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA)))) ((G.hom a b).id₂ b₁) =
      (G.hom a b).vcomp
        ((G.hom a b).eqToHom₂ (congrArg (fun x => (G.hom a b).comp₁ x b₁)
          ((congrArg ((G.hom a b).comp₁ (G.interSrc α u)) (G.whiskerL₂_id f₁ iA)).trans ((G.hom a b).comp₁_id _))).symm)
        ((G.hom a b).vcomp
          ((G.hom a b).hcomp (G.interInv α u) ((G.hom a b).id₂ b₁))
          ((G.hom a b).eqToHom₂ (congrArg (fun x => (G.hom a b).comp₁ x b₁)
            ((congrArg ((G.hom a b).comp₁ (G.interTgt α u)) (G.whiskerL₂_id f₁ iA)).trans ((G.hom a b).comp₁_id _))))) := by
    have hA := (G.hom a b).hcomp_eqToHom₂_right_comm (G.interInv α u) (G.whiskerL₂_id f₁ iA)
    have hB := (G.hom a b).hcomp_id_right (G.interInv α u)
    have hC := congrArg (fun z =>
      (G.hom a b).vcomp ((G.hom a b).eqToHom₂ ((congrArg ((G.hom a b).comp₁ (G.interSrc α u)) (G.whiskerL₂_id f₁ iA)).trans ((G.hom a b).comp₁_id _)).symm)
        ((G.hom a b).vcomp z ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ (G.interTgt α u)) (G.whiskerL₂_id f₁ iA))))) hB
    rw [(G.hom a b).vcomp_assoc, ← hA] at hC
    simp only [(G.hom a b).vcomp_assoc, s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc] at hC
    rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).id_vcomp] at hC
    have hD := congrArg (fun z => (G.hom a b).hcomp z ((G.hom a b).id₂ b₁)) hC
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right] at hD
    exact hD
  rw [hInter]
  simp only [(G.hom a b).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc,
    (G.hom a b).eqToHom₂_rfl, (G.hom a b).id_vcomp]

/-- Polymorphic `GrayCategory` identity matching the `δSrcNat` factor from `s2MateR_nat_gps`
to `TrihomomorphismData.δSrcNat`. -/
theorem gray_delta_natTo_eq (G : GrayCategory) {a b : G.Obj}
    {iA : G.Hom₁ a a} {f₁ f₂ g₁ g₂ : G.Hom₁ a b}
    (ι₂ : G.Hom₂ (G.id₁ a) iA)
    (χ₁ : G.Hom₂ (G.comp₁ f₁ iA) g₁) (χ₂ : G.Hom₂ (G.comp₁ f₂ iA) g₂)
    (r₁ : G.Hom₂ g₁ (G.comp₁ f₁ (G.id₁ a))) (r₂ : G.Hom₂ g₂ (G.comp₁ f₂ (G.id₁ a)))
    (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ (G.comp₁ f₁ (G.id₁ a)) (G.comp₁ f₂ (G.id₁ a)))
    (idI : G.Hom₂ iA iA) (compα : G.Hom₂ g₁ g₂)
    (natU_arg natU : (G.hom a a).Hom2 ((G.hom a a).comp₁ ι₂ ((G.hom a a).id₁ (G.id₁ a))) ((G.hom a a).comp₁ idI ι₂))
    (hNatU : natU_arg = natU)
    (χNat : G.Hom₃ ((G.hom a b).comp₁ χ₂ (G.interSrc α idI)) ((G.hom a b).comp₁ compα χ₁))
    (rNat_arg rNat : G.Hom₃ ((G.hom a b).comp₁ r₂ compα) ((G.hom a b).comp₁ α' r₁))
    (hRNat : rNat_arg = rNat)
    (hm : α' = G.interSrc α ((G.hom a a).id₁ (G.id₁ a))) :
    let C := G.hom a b
    let T' := G.toGPSTricategory
    let B := T'.hom a b
    let e₁_to := C.comp₁ χ₁ (G.interSrc ((G.hom a b).id₁ f₁) ι₂)
    let e₂_to := C.comp₁ χ₂ (G.interSrc ((G.hom a b).id₁ f₂) ι₂)
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ idI) (G.whiskerL₂ f₁ ι₂)).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ α iA))
            (C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp f₁ idI ι₂))
              (C.vcomp (G.whiskerL₃ f₁ natU_arg) (C.eqToHom₂ (G.whiskerL₂_comp f₁ ι₂ ((G.hom a a).id₁ (G.id₁ a))).symm))))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ ι₂) (G.whiskerL₂ f₁ ((G.hom a a).id₁ (G.id₁ a)))))
            (C.vcomp (C.hcomp (G.interInv α ι₂) (C.id₂ (G.whiskerL₂ f₁ ((G.hom a a).id₁ (G.id₁ a)))))
              (C.eqToHom₂ (C.assoc₁ (G.whiskerL₂ f₂ ι₂) (G.whiskerR₂ α (G.id₁ a)) (G.whiskerL₂ f₁ ((G.hom a a).id₁ (G.id₁ a)))).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ compα χ₁ (G.whiskerL₂ f₁ ι₂)))
        (C.vcomp (C.hcomp χNat (C.id₂ (G.whiskerL₂ f₁ ι₂)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ χ₂ (G.interSrc α idI) (G.whiskerL₂ f₁ ι₂)).symm)
            (C.vcomp (C.hcomp (C.id₂ χ₂) natW)
              (C.eqToHom₂ (C.assoc₁ χ₂ (G.whiskerL₂ f₂ ι₂) (G.interSrc α ((G.hom a a).id₁ (G.id₁ a))))))))
    let N_natTo :=
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ compα) (congrArg (C.comp₁ χ₁) (G.interSrc_id_left f₁ ι₂))).symm)
        (C.vcomp natC
          (C.eqToHom₂ (congr (congrArg C.comp₁ (congrArg (C.comp₁ χ₂) (G.interSrc_id_left f₂ ι₂))) hm)))
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ r₂)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ χ₂)
            (T'.comp2NatL ι₂ ι₂ α ((G.hom a a).id₁ (G.id₁ a)) idI natU))
          (B.assocHom χ₂ (T'.comp₂ (T'.id₂ f₂) ι₂) (T'.comp₂ α (T'.id₂ (T'.id₁ a))))))
      (B.assocHom r₂ e₂_to (T'.comp₂ α (T'.id₂ (T'.id₁ a))))
    let s2 := T'.vcomp₃
      (B.assocInv r₂ compα e₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ r₂)
          (T'.vcomp₃
            (B.assocHom compα χ₁ (T'.comp₂ (T'.id₂ f₁) ι₂))
            (T'.vcomp₃
              (T'.hcomp₃ χNat (T'.id₃ (T'.comp₂ (T'.id₂ f₁) ι₂)))
              (B.assocInv χ₂ (T'.comp₂ α idI) (T'.comp₂ (T'.id₂ f₁) ι₂)))))
        s1)
    let δSrcNat_expr := T'.vcomp₃
      (B.assocHom α' r₁ e₁_to)
      (T'.vcomp₃ (T'.hcomp₃ rNat (T'.id₃ e₁_to)) s2)
    C.vcomp (C.eqToHom₂ (C.assoc₁ α' r₁ e₁_to))
      (C.vcomp (C.hcomp rNat_arg (C.id₂ e₁_to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ r₂ compα e₁_to).symm)
          (C.vcomp (C.hcomp (C.id₂ r₂) N_natTo)
            (C.vcomp (C.eqToHom₂ (C.assoc₁ r₂ e₂_to α'))
              (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ r₂ e₂_to)) hm.symm)))))) =
      δSrcNat_expr := by
  subst hNatU; subst hRNat
  intro C T' B e₁_to e₂_to natW natC N_natTo s1 s2 δSrcNat_expr
  dsimp only [δSrcNat_expr, s2, s1, N_natTo, natC, natW, B, T', GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃,
    GPSTricategoryData.comp₂, GPSTricategoryData.id₂, GPSTricategoryData.id₁,
    Bicategory.ofStrict2Cat]
  rw [gray_comp2NatL_eq G ι₂ ι₂ α ((G.hom a a).id₁ (G.id₁ a)) idI natU_arg]
  dsimp only [C]
  simp only [s2_hcomp_vcomp_right, (G.hom a b).vcomp_assoc]
  have hχ :
      (G.hom a b).hcomp χNat ((G.hom a b).id₂ (G.whiskerL₂ f₁ ι₂)) =
      (G.hom a b).vcomp
        ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ ((G.hom a b).comp₁ compα χ₁)) (G.interSrc_id_left f₁ ι₂)))
        ((G.hom a b).vcomp
          ((G.hom a b).hcomp χNat ((G.hom a b).id₂ (G.interSrc ((G.hom a b).id₁ f₁) ι₂)))
          ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ ((G.hom a b).comp₁ χ₂ (G.interSrc α idI))) (G.interSrc_id_left f₁ ι₂)).symm)) := by
    have h0 := (G.hom a b).hcomp_eqToHom₂_right_comm χNat (G.interSrc_id_left f₁ ι₂)
    have h1 := congrArg (fun z => (G.hom a b).vcomp z
      ((G.hom a b).eqToHom₂ (congrArg ((G.hom a b).comp₁ ((G.hom a b).comp₁ χ₂ (G.interSrc α idI))) (G.interSrc_id_left f₁ ι₂)).symm)) h0
    simp only [(G.hom a b).vcomp_assoc, (G.hom a b).vcomp_eqToHom₂_cancel_right, (G.hom a b).vcomp_id] at h1
    exact h1.symm
  rw [hχ]
  simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp,
    (G.hom a b).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Polymorphic unfolding of `TrihomomorphismData.δSrcNat` over free `S, G, F`,
so instantiating at `st T` never unfolds `F.δSrcNat` in the kernel. -/
theorem gray_trihom_δSrcNat_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismData S G.toGPSTricategory)
    {a b : S.Obj} {f₁ f₂ : S.Hom₁ a b} (α : S.Hom₂ f₁ f₂) :
    let T' := G.toGPSTricategory
    let B := T'.hom (F.mapObj a) (F.mapObj b)
    let e₁_to := T'.vcomp₂ (F.χ₂ f₁ (S.id₁ a)) (T'.comp₂ (T'.id₂ (F.F₁ f₁)) (F.ι₂ a))
    let e₂_to := T'.vcomp₂ (F.χ₂ f₂ (S.id₁ a)) (T'.comp₂ (T'.id₂ (F.F₁ f₂)) (F.ι₂ a))
    let rNat : T'.Hom₃ (T'.vcomp₂ (F.F₂ (S.rightUnitor₂ f₂)) (F.F₂ (S.comp₂ α (S.id₂ (S.id₁ a)))))
                       (T'.vcomp₂ (F.F₂ α) (F.F₂ (S.rightUnitor₂ f₁))) :=
      T'.vcomp₃ (F.mapHom.mapCompInv α (S.rightUnitor₂ f₁))
        (T'.vcomp₃ (F.F₃ (S.rightUnitorNat α))
          (F.mapHom.mapCompHom (S.rightUnitor₂ f₂) (S.comp₂ α (S.id₂ (S.id₁ a)))))
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ (F.F₂ (S.rightUnitor₂ f₂)))
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ (F.χ₂ f₂ (S.id₁ a)))
            (T'.comp2NatL (F.ι₂ a) (F.ι₂ a) (F.F₂ α) (T'.id₂ (T'.id₁ (F.mapObj a))) (F.F₂ (S.id₂ (S.id₁ a))) (F.ιNat a)))
          (B.assocHom (F.χ₂ f₂ (S.id₁ a)) (T'.comp₂ (T'.id₂ (F.F₁ f₂)) (F.ι₂ a))
            (T'.comp₂ (F.F₂ α) (T'.id₂ (T'.id₁ (F.mapObj a)))))))
      (B.assocHom (F.F₂ (S.rightUnitor₂ f₂)) e₂_to (T'.comp₂ (F.F₂ α) (T'.id₂ (T'.id₁ (F.mapObj a)))))
    let s2 := T'.vcomp₃
      (B.assocInv (F.F₂ (S.rightUnitor₂ f₂)) (F.F₂ (S.comp₂ α (S.id₂ (S.id₁ a)))) e₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ (F.F₂ (S.rightUnitor₂ f₂)))
          (T'.vcomp₃
            (B.assocHom (F.F₂ (S.comp₂ α (S.id₂ (S.id₁ a)))) (F.χ₂ f₁ (S.id₁ a)) (T'.comp₂ (T'.id₂ (F.F₁ f₁)) (F.ι₂ a)))
            (T'.vcomp₃
              (T'.hcomp₃ (F.χNat α (S.id₂ (S.id₁ a))) (T'.id₃ (T'.comp₂ (T'.id₂ (F.F₁ f₁)) (F.ι₂ a))))
              (B.assocInv (F.χ₂ f₂ (S.id₁ a)) (T'.comp₂ (F.F₂ α) (F.F₂ (S.id₂ (S.id₁ a)))) (T'.comp₂ (T'.id₂ (F.F₁ f₁)) (F.ι₂ a))))))
        s1)
    F.δSrcNat α = T'.vcomp₃ (B.assocHom (F.F₂ α) (F.F₂ (S.rightUnitor₂ f₁)) e₁_to)
      (T'.vcomp₃ (T'.hcomp₃ rNat (T'.id₃ e₁_to)) s2) := rfl

/-- Full polymorphic `GrayCategory` proof of `δ_nat`: keeps all `S2Equiv`/`S2EquivNat`
algebra completely polymorphic so `yonedaδ_nat` checks in milliseconds without unfolding `st T`. -/
theorem gray_delta_nat (G : GrayCategory) {a b : G.Obj}
    {iA : G.Hom₁ a a} {f₁ f₂ g₁ g₂ : G.Hom₁ a b}
    (eU : S2Equiv (G.hom a a) (G.id₁ a) iA)
    (eB₁ : S2Equiv (G.hom a b) (G.comp₁ f₁ iA) g₁)
    (eB₂ : S2Equiv (G.hom a b) (G.comp₁ f₂ iA) g₂)
    (r₁ : G.Hom₂ g₁ (G.comp₁ f₁ (G.id₁ a))) (r₂ : G.Hom₂ g₂ (G.comp₁ f₂ (G.id₁ a)))
    (α : G.Hom₂ f₁ f₂) (α' : G.Hom₂ (G.comp₁ f₁ (G.id₁ a)) (G.comp₁ f₂ (G.id₁ a)))
    (idI : G.Hom₂ iA iA) (compα : G.Hom₂ g₁ g₂)
    (NU : S2EquivNat eU eU ((G.hom a a).id₁ (G.id₁ a)) idI)
    (NB : S2EquivNat eB₁ eB₂ (G.interSrc α idI) compα)
    (natU : (G.hom a a).Hom2 ((G.hom a a).comp₁ eU.to ((G.hom a a).id₁ (G.id₁ a))) ((G.hom a a).comp₁ idI eU.to))
    (hNatU_to : NU.natTo = natU)
    (Φ_id : G.Hom₃ idI ((G.hom a a).id₁ iA))
    (hNatU_inv : NU.natInv =
      (G.hom a a).vcomp ((G.hom a a).eqToHom₂ ((G.hom a a).id_comp₁ eU.inv).symm)
        ((G.hom a a).vcomp ((G.hom a a).eqToHom₂ ((G.hom a a).comp₁_id eU.inv))
          ((G.hom a a).hcomp ((G.hom a a).id₂ eU.inv) Φ_id)))
    (Φ_bin : G.Hom₃ ((G.hom a b).comp₁ eB₂.inv compα) ((G.hom a b).comp₁ (G.interSrc α idI) eB₁.inv))
    (hBin : NB.natInv = Φ_bin)
    (rNat_arg rNat : G.Hom₃ ((G.hom a b).comp₁ r₂ compα) ((G.hom a b).comp₁ α' r₁))
    (hRNat : rNat_arg = rNat)
    (hm : α' = G.interSrc α ((G.hom a a).id₁ (G.id₁ a)))
    (h1 : (G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerL₂ f₂ eU.inv) eB₂.inv) compα =
          (G.hom a b).comp₁ (G.whiskerL₂ f₂ eU.inv) ((G.hom a b).comp₁ eB₂.inv compα))
    (h2 : (G.hom a b).comp₁ (G.whiskerL₂ f₂ eU.inv)
            ((G.hom a b).comp₁ ((G.hom a b).comp₁ (G.whiskerR₂ α iA) (G.whiskerL₂ f₁ ((G.hom a a).id₁ iA))) eB₁.inv) =
          (G.hom a b).comp₁ (G.interTgt α eU.inv) eB₁.inv)
    (h3 : (G.hom a b).comp₁ (G.interSrc α eU.inv) eB₁.inv =
          (G.hom a b).comp₁ α' ((G.hom a b).comp₁ (G.whiskerL₂ f₁ eU.inv) eB₁.inv))
    (φ₁Inv : G.Hom₃ r₁ (grayDeltaEquiv G eU eB₁).inv)
    (φ₂Inv : G.Hom₃ r₂ (grayDeltaEquiv G eU eB₂).inv)
    (hFwdInv :
      let C := G.hom a b
      let srcNat :=
        C.vcomp (C.eqToHom₂ h3)
          (C.vcomp (C.hcomp (G.interInv α eU.inv) (C.id₂ eB₁.inv))
            (C.vcomp (C.eqToHom₂ h2)
              (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₂ eU.inv))
                  (C.hcomp (C.hcomp (C.id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id)) (C.id₂ eB₁.inv)))
                (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₂ eU.inv)) Φ_bin)
                  (C.eqToHom₂ h1)))))
      C.vcomp (C.hcomp (C.id₂ α') φ₁Inv) rNat_arg =
        C.vcomp srcNat (C.hcomp φ₂Inv (C.id₂ compα)))
    (hTgtEq : (G.hom a b).comp₁ ((G.hom a b).id₁ (G.comp₁ f₂ (G.id₁ a))) (G.interSrc α ((G.hom a a).id₁ (G.id₁ a))) =
      (G.hom a b).comp₁ α' ((G.hom a b).id₁ (G.comp₁ f₁ (G.id₁ a)))) :
    let C := G.hom a b
    let T' := G.toGPSTricategory
    let B := T'.hom a b
    let e₁ := grayDeltaEquiv G eU eB₁
    let e₂ := grayDeltaEquiv G eU eB₂
    let e₁_to := T'.vcomp₂ eB₁.to (T'.comp₂ (T'.id₂ f₁) eU.to)
    let e₂_to := T'.vcomp₂ eB₂.to (T'.comp₂ (T'.id₂ f₂) eU.to)
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ r₂)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ eB₂.to)
            (T'.comp2NatL eU.to eU.to α (T'.id₂ (T'.id₁ a)) idI natU))
          (B.assocHom eB₂.to (T'.comp₂ (T'.id₂ f₂) eU.to) (T'.comp₂ α (T'.id₂ (T'.id₁ a))))))
      (B.assocHom r₂ e₂_to (T'.comp₂ α (T'.id₂ (T'.id₁ a))))
    let s2 := T'.vcomp₃
      (B.assocInv r₂ compα e₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ r₂)
          (T'.vcomp₃
            (B.assocHom compα eB₁.to (T'.comp₂ (T'.id₂ f₁) eU.to))
            (T'.vcomp₃
              (T'.hcomp₃ NB.natTo (T'.id₃ (T'.comp₂ (T'.id₂ f₁) eU.to)))
              (B.assocInv eB₂.to (T'.comp₂ α idI) (T'.comp₂ (T'.id₂ f₁) eU.to)))))
        s1)
    T'.vcomp₃ (T'.hcomp₃ (T'.id₃ α') (s2MateR e₁ φ₁Inv))
        (T'.vcomp₃ (B.assocHom α' r₁ e₁_to) (T'.vcomp₃ (T'.hcomp₃ rNat (T'.id₃ e₁_to)) s2)) =
      T'.vcomp₃ (C.eqToHom₂ hTgtEq)
        (T'.hcomp₃ (s2MateR e₂ φ₂Inv)
          (T'.id₃ (T'.comp₂ α (T'.id₂ (T'.id₁ a))))) := by
  intro C T' B e₁ e₂ e₁_to e₂_to s1 s2
  let N : S2EquivNat e₁ e₂ α' compα :=
    (NB.comp (S2EquivNat.whiskerL_gray α NU)).rebind
      (congrArg (C.comp₁ eB₁.to) (G.interSrc_id_left f₁ eU.to)) rfl
      (congrArg (C.comp₁ eB₂.to) (G.interSrc_id_left f₂ eU.to)) rfl
      hm rfl
  have hN_inv : N.natInv =
      C.vcomp (C.eqToHom₂ h3)
        (C.vcomp (C.hcomp (G.interInv α eU.inv) (C.id₂ eB₁.inv))
          (C.vcomp (C.eqToHom₂ h2)
            (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₂ eU.inv))
                (C.hcomp (C.hcomp (C.id₂ (G.whiskerR₂ α iA)) (G.whiskerL₃ f₁ Φ_id)) (C.id₂ eB₁.inv)))
              (C.vcomp (C.hcomp (C.id₂ (G.whiskerL₂ f₂ eU.inv)) Φ_bin)
                (C.eqToHom₂ h1))))) :=
    gray_delta_natInv_eq G eU.inv eB₁.inv eB₂.inv α α' idI compα Φ_id NU.natInv hNatU_inv NB.natInv Φ_bin hBin h1 h2 h3 hm
  have hMate := s2MateR_nat_gps (C := C) hm N φ₁Inv φ₂Inv rNat_arg
    (hFwdInv.trans (congrArg (fun z => C.vcomp z _) hN_inv.symm)) hTgtEq
  have hSrc := gray_delta_natTo_eq G eU.to eB₁.to eB₂.to r₁ r₂ α α' idI compα NU.natTo natU hNatU_to NB.natTo rNat_arg rNat hRNat hm
  dsimp only [T', GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.id₃, Bicategory.ofStrict2Cat]
  exact (congrArg (C.vcomp (C.hcomp (C.id₂ α') (s2MateR e₁ φ₁Inv))) hSrc.symm).trans hMate

theorem yonedaδ_nat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b}
    (α : T.Hom₂ f₁ f₂) :
    let T' := GrayCategory.toGPSTricategory (st T)
    let F := yonedaTrihomData T
    T'.vcomp₃ (T'.hcomp₃ (T'.id₃ (F.F₂ α)) (yonedaδHom T f₁)) (F.δSrcNat α) =
      T'.vcomp₃ (F.δTgtNat α)
        (T'.hcomp₃ (yonedaδHom T f₂)
          (T'.id₃ (T'.comp₂ (F.F₂ α) (T'.id₂ (T'.id₁ (F.mapObj a)))))) := by
  let G := st T; let C := G.hom a b; let F := yonedaTrihomData T; let T' := G.toGPSTricategory
  have hFwdInv : C.vcomp (C.hcomp (C.id₂ (y₂_st T α)) (δFwdInv T f₁)) (δFwdTgtNat T α) =
      C.vcomp (δFwdSrcNat T α) (C.hcomp (δFwdInv T f₂) (C.id₂ (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a)))))) :=
    s2_nat_of_inv_pre (δFwd T f₁) (δFwdInv T f₁) (δFwd_inv_hom T f₁)
      (δFwd T f₂) (δFwdInv T f₂) (δFwd_hom_inv T f₂)
      (δFwdSrcNat T α) (δFwdTgtNat T α) (δFwd_nat T α)
  have hm : y₂_st T α = G.interSrc (y₂_st T α) ((G.hom a a).id₁ (G.id₁ a)) :=
    ((st_whiskerR₂_id_right T (y₂_st T α)).symm).trans (G.interSrc_id_right (y₂_st T α) (G.id₁ a)).symm
  have hTgtEq : C.comp₁ (C.id₁ (.cons f₂ .nil)) (G.interSrc (y₂_st T α) ((G.hom a a).id₁ (G.id₁ a))) =
      C.comp₁ (y₂_st T α) (C.id₁ (.cons f₁ .nil)) :=
    (C.id_comp₁ _).trans (hm.symm.trans (C.comp₁_id (y₂_st T α)).symm)
  let rNat : T'.Hom₃ (T'.vcomp₂ (F.F₂ (T.rightUnitor₂ f₂)) (F.F₂ (T.comp₂ α (T.id₂ (T.id₁ a)))))
                     (T'.vcomp₂ (F.F₂ α) (F.F₂ (T.rightUnitor₂ f₁))) :=
    T'.vcomp₃ (F.mapHom.mapCompInv α (T.rightUnitor₂ f₁))
      (T'.vcomp₃ (F.F₃ (T.rightUnitorNat α))
        (F.mapHom.mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))))
  have hMain := gray_delta_nat G
    (iA := F.F₁ (T.id₁ a)) (f₁ := F.F₁ f₁) (f₂ := F.F₁ f₂)
    (g₁ := F.F₁ (T.comp₁ f₁ (T.id₁ a))) (g₂ := F.F₁ (T.comp₁ f₂ (T.id₁ a)))
    (S2Equiv.ofPsNatAdjEquiv (F.ι a) ())
    (S2Equiv.ofPsNatAdjEquiv (F.χ a a b) (f₁, T.id₁ a))
    (S2Equiv.ofPsNatAdjEquiv (F.χ a a b) (f₂, T.id₁ a))
    (F.F₂ (T.rightUnitor₂ f₁)) (F.F₂ (T.rightUnitor₂ f₂))
    (F.F₂ α) (F.F₂ α) (F.F₂ (T.id₂ (T.id₁ a))) (F.F₂ (T.comp₂ α (T.id₂ (T.id₁ a))))
    (yonedaUnitEquivNat T a)
    (S2EquivNat.ofPsNatAdjEquiv (F.χ a a b) (a := (f₁, T.id₁ a)) (b := (f₂, T.id₁ a)) (α, T.id₂ (T.id₁ a)))
    (F.ιNat a) (yonedaUnitEquivNat_natTo T a)
    (stMapIdInv T (T.id₁ a)) (yonedaUnitEquivNat_natInv T a)
    (yonedaCompNatHom' T α (T.id₂ (T.id₁ a)))
    (yonedaCompNatHom_eq_prime T α (T.id₂ (T.id₁ a)))
    (δFwdTgtNat T α) rNat rfl hm _ _ _ (δFwdInv T f₁) (δFwdInv T f₂) hFwdInv hTgtEq
  exact ((congrArg (T'.vcomp₃ (T'.hcomp₃ (T'.id₃ (F.F₂ α)) (yonedaδHom T f₁))) (gray_trihom_δSrcNat_eq T G F α)).trans hMain).trans
    (congrArg (fun z => T'.vcomp₃ z (T'.hcomp₃ (yonedaδHom T f₂)
      (T'.id₃ (T'.comp₂ (F.F₂ α) (T'.id₂ (T'.id₁ (F.mapObj a))))))) (gray_rightUnitorNat_eq G (F.F₂ α) hTgtEq).symm)

/-- Polymorphic `Strict2Cat` wrapper around `s2MateLR_nat` when `mL = mR` (e.g. `st_interSrc_assoc`). -/
theorem s2MateLR_nat_gps {C : Strict2Cat}
    {x₁ y₁ z₁ x₂ y₂ z₂ : C.Obj}
    {eL₁ : S2Equiv C x₁ y₁} {eL₂ : S2Equiv C x₂ y₂}
    {eR₁ : S2Equiv C x₁ z₁} {eR₂ : S2Equiv C x₂ z₂}
    {mL mR : C.Hom x₁ x₂} (hm : mL = mR)
    {n : C.Hom y₁ y₂} {p : C.Hom z₁ z₂}
    (NL : S2EquivNat eL₁ eL₂ mL n) (NR : S2EquivNat eR₁ eR₂ mR p)
    {a₁ : C.Hom y₁ z₁} {a₂ : C.Hom y₂ z₂}
    (natA : C.Hom2 (C.comp₁ a₂ n) (C.comp₁ p a₁))
    (φ₁Inv : C.Hom2 (C.comp₁ eR₁.inv a₁) eL₁.inv)
    (φ₂Inv : C.Hom2 (C.comp₁ eR₂.inv a₂) eL₂.inv)
    (hφ_nat : C.vcomp (C.hcomp (C.id₂ mR) φ₁Inv)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ mR eR₁.inv a₁))
          (C.vcomp (C.hcomp NR.natInv (C.id₂ a₁))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.inv p a₁).symm)
              (C.vcomp (C.hcomp (C.id₂ eR₂.inv) natA)
                (C.eqToHom₂ (C.assoc₁ eR₂.inv a₂ n)))))) =
      C.vcomp (C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x eL₁.inv) hm)) NL.natInv)
        (C.hcomp φ₂Inv (C.id₂ n))) :
    C.vcomp (C.hcomp (C.id₂ p) (s2MateLR eL₁ eR₁ a₁ φ₁Inv))
      (C.vcomp (C.eqToHom₂ (C.assoc₁ p a₁ eL₁.to))
        (C.vcomp (C.hcomp natA (C.id₂ eL₁.to))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ a₂ n eL₁.to).symm)
            (C.vcomp (C.hcomp (C.id₂ a₂) NL.natTo)
              (C.eqToHom₂ (C.assoc₁ a₂ eL₂.to mL)))))) =
    C.vcomp
      (C.vcomp NR.natTo (C.eqToHom₂ (congrArg (C.comp₁ eR₂.to) hm)))
      (C.hcomp (s2MateLR eL₂ eR₂ a₂ φ₂Inv) (C.id₂ mL)) := by
  cases hm
  rw [C.eqToHom₂_rfl, C.id_vcomp] at hφ_nat
  rw [C.eqToHom₂_rfl, C.vcomp_id]
  exact s2MateLR_nat NL NR natA φ₁Inv φ₂Inv hφ_nat

/-- Polymorphic `Strict2Cat` helper: strip right whiskering by `C.id₂ (C.id₁ x₁)` off a naturality 2-cell. -/
theorem s2_rebind_hcomp_id {C : Strict2Cat} {x₁ x₂ y₁ y₂ : C.Obj}
    {u₁ v₁ : C.Hom x₁ y₁} {u₂ v₂ : C.Hom x₂ y₂}
    {m m' : C.Hom x₁ x₂} {p : C.Hom y₁ y₂}
    (f : C.Hom2 (C.comp₁ u₂ m) (C.comp₁ p u₁))
    (hv₁ : v₁ = u₁) (hv₂ : v₂ = u₂) (hm : m' = m)
    (h1 : C.comp₁ v₂ m' = C.comp₁ (C.comp₁ u₂ m) (C.id₁ x₁))
    (h2 : C.comp₁ (C.comp₁ p u₁) (C.id₁ x₁) = C.comp₁ p v₁) :
    C.vcomp (C.eqToHom₂ h2) (C.vcomp (C.hcomp f (C.id₂ (C.id₁ x₁))) (C.eqToHom₂ h1)) =
      C.vcomp
        (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ p) hv₁).symm)
          (C.vcomp f (C.eqToHom₂ (congrArg (fun z => C.comp₁ z m) hv₂))))
        (C.eqToHom₂ (congrArg (C.comp₁ v₂) hm)) := by
  subst hv₁; subst hv₂; subst hm
  rw [← C.vcomp_assoc, C.hcomp_id_right f]
  simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id]

/-- Polymorphic `Strict2Cat` helper bridging `ωFwdInv_nat` to the `hφ_nat` premise of `s2MateLR_nat_gps`. -/
theorem s2_omega_fwd_bridge {C : Strict2Cat}
    {x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : C.Obj}
    {l₁ : C.Hom z₁ x₁} {b₁ : C.Hom w₁ z₁} {a₁ : C.Hom y₁ w₁}
    {l₂ : C.Hom z₂ x₂} {b₂ : C.Hom w₂ z₂} {a₂ : C.Hom y₂ w₂}
    {eL₁_inv : C.Hom y₁ x₁} {eL₂_inv : C.Hom y₂ x₂}
    {mL mR : C.Hom x₁ x₂} (hm : mL = mR) {n : C.Hom y₁ y₂}
    (φ₁Fwd : C.Hom2 (C.comp₁ l₁ (C.comp₁ b₁ a₁)) eL₁_inv)
    (φ₂Fwd : C.Hom2 (C.comp₁ l₂ (C.comp₁ b₂ a₂)) eL₂_inv)
    (compNat : C.Hom2 (C.comp₁ (C.comp₁ (C.comp₁ l₂ b₂) a₂) n) (C.comp₁ mR (C.comp₁ (C.comp₁ l₁ b₁) a₁)))
    (fwdTgtNat : C.Hom2 (C.comp₁ (C.comp₁ l₂ (C.comp₁ b₂ a₂)) n) (C.comp₁ mR (C.comp₁ l₁ (C.comp₁ b₁ a₁))))
    (NL_natInv : C.Hom2 (C.comp₁ eL₂_inv n) (C.comp₁ mL eL₁_inv))
    (fwdSrcNat : C.Hom2 (C.comp₁ eL₂_inv n) (C.comp₁ mR eL₁_inv))
    (hTgt : C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ mR) (C.assoc₁ l₁ b₁ a₁)))
              (C.vcomp compNat (C.eqToHom₂ (congrArg (fun x => C.comp₁ x n) (C.assoc₁ l₂ b₂ a₂).symm))) = fwdTgtNat)
    (hSrc : C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x eL₁_inv) hm)) NL_natInv = fwdSrcNat)
    (hFwdInv : C.vcomp (C.hcomp (C.id₂ mR) φ₁Fwd) fwdTgtNat =
               C.vcomp fwdSrcNat (C.hcomp φ₂Fwd (C.id₂ n))) :
    C.vcomp (C.hcomp (C.id₂ mR) (C.vcomp φ₁Fwd (C.eqToHom₂ (C.assoc₁ l₁ b₁ a₁)))) compNat =
      C.vcomp (C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x eL₁_inv) hm)) NL_natInv)
        (C.hcomp (C.vcomp φ₂Fwd (C.eqToHom₂ (C.assoc₁ l₂ b₂ a₂))) (C.id₂ n)) := by
  rw [← hTgt, ← hSrc] at hFwdInv
  have h1 := congrArg (fun z => C.vcomp z (C.eqToHom₂ (congrArg (fun x => C.comp₁ x n) (C.assoc₁ l₂ b₂ a₂)))) hFwdInv
  simp only [s2_hcomp_vcomp_right, s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_left,
    s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp, C.vcomp_assoc,
    C.eqToHom₂_rfl, C.vcomp_id] at h1 ⊢
  exact h1

/-- Polymorphic `GrayCategory` associator naturality is `eqToHom₂ (G.assoc_homEq γ β α)`. -/
theorem gray_assocNat_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂) :
    ((G.toGPSTricategory).assoc a b c d).toFun.natHom
      (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α) =
      (G.hom a d).eqToHom₂ (G.assoc_homEq γ β α) := rfl

/-- Polymorphic `GrayCategory` identity matching `NL.natInv` (for `grayOmegaLEquiv`) to `ωFwdSrcNat`. -/
theorem gray_omegaL_natInv_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {hg₁ hg₂ : G.Hom₁ b d} {hgf₁ hgf₂ : G.Hom₁ a d}
    (u₁ : G.Hom₂ hg₁ (G.comp₁ h₁ g₁)) (u₂ : G.Hom₂ hg₂ (G.comp₁ h₂ g₂))
    (b₁ : G.Hom₂ hgf₁ (G.comp₁ hg₁ f₁)) (b₂ : G.Hom₂ hgf₂ (G.comp₁ hg₂ f₂))
    (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (compGB : G.Hom₂ hg₁ hg₂) (compGBA : G.Hom₂ hgf₁ hgf₂)
    (mR : G.Hom₂ (G.comp₁ (G.comp₁ h₁ g₁) f₁) (G.comp₁ (G.comp₁ h₂ g₂) f₂))
    (hmEq : G.interSrc (G.interSrc γ β) α = mR)
    (Φ_hg : G.Hom₃ ((G.hom b d).comp₁ u₂ compGB) ((G.hom b d).comp₁ (G.interSrc γ β) u₁))
    (Φ_hgf : G.Hom₃ ((G.hom a d).comp₁ b₂ compGBA) ((G.hom a d).comp₁ (G.interSrc compGB α) b₁))
    (h1 : (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerR₂ u₂ f₂) b₂) compGBA =
          (G.hom a d).comp₁ (G.whiskerR₂ u₂ f₂) ((G.hom a d).comp₁ b₂ compGBA))
    (h2 : (G.hom a d).comp₁ (G.whiskerR₂ u₂ f₂) ((G.hom a d).comp₁ (G.interSrc compGB α) b₁) =
          (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerR₂ ((G.hom b d).comp₁ u₂ compGB) f₂) (G.whiskerL₂ hg₁ α)) b₁)
    (h3 : (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerR₂ ((G.hom b d).comp₁ (G.interSrc γ β) u₁) f₂) (G.whiskerL₂ hg₁ α)) b₁ =
          (G.hom a d).comp₁ (G.whiskerR₂ (G.interSrc γ β) f₂) ((G.hom a d).comp₁ (G.interSrc u₁ α) b₁))
    (h4 : (G.hom a d).comp₁ (G.whiskerR₂ (G.interSrc γ β) f₂) ((G.hom a d).comp₁ (G.interTgt u₁ α) b₁) =
          (G.hom a d).comp₁ mR ((G.hom a d).comp₁ (G.whiskerR₂ u₁ f₁) b₁)) :
    let C := G.hom a d
    let w₁ := G.whiskerR₂ u₁ f₁; let w₂ := G.whiskerR₂ u₂ f₂
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ (G.interSrc γ β) f₂) (G.whiskerL₂ (G.comp₁ h₁ g₁) α) w₁).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ (G.interSrc γ β) f₂)) (G.inter u₁ α))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ (G.interSrc γ β) f₂) (G.whiskerR₂ u₁ f₂) (G.whiskerL₂ hg₁ α)))
            (C.vcomp (C.hcomp (C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp (G.interSrc γ β) u₁ f₂))
                (C.vcomp (G.whiskerR₃ Φ_hg f₂) (C.eqToHom₂ (G.whiskerR₂_comp u₂ compGB f₂).symm)))
                (C.id₂ (G.whiskerL₂ hg₁ α)))
              (C.eqToHom₂ (C.assoc₁ w₂ (G.whiskerR₂ compGB f₂) (G.whiskerL₂ hg₁ α)).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.interSrc (G.interSrc γ β) α) w₁ b₁))
        (C.vcomp (C.hcomp natW (C.id₂ b₁))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ w₂ (G.interSrc compGB α) b₁).symm)
            (C.vcomp (C.hcomp (C.id₂ w₂) Φ_hgf)
              (C.eqToHom₂ (C.assoc₁ w₂ b₂ compGBA)))))
    C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (C.comp₁ w₁ b₁)) hmEq)) natC =
      C.vcomp (C.vcomp (C.eqToHom₂ h4) (C.hcomp (C.id₂ (G.whiskerR₂ (G.interSrc γ β) f₂)) (C.hcomp (G.inter u₁ α) (C.id₂ b₁))))
        (C.vcomp (C.vcomp (C.eqToHom₂ h3) (C.hcomp (C.hcomp (G.whiskerR₃ Φ_hg f₂) (C.id₂ (G.whiskerL₂ hg₁ α))) (C.id₂ b₁)))
          (C.vcomp (C.eqToHom₂ h2) (C.vcomp (C.hcomp (C.id₂ w₂) Φ_hgf) (C.eqToHom₂ h1)))) := by
  intro C w₁ w₂ natW natC
  dsimp only [natC, natW]
  simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc]
  have hInter :
      C.hcomp (C.hcomp (C.id₂ (G.whiskerR₂ (G.interSrc γ β) f₂)) (G.inter u₁ α)) (C.id₂ b₁) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ (G.interSrc γ β) f₂) (G.interTgt u₁ α) b₁).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ (G.interSrc γ β) f₂)) (C.hcomp (G.inter u₁ α) (C.id₂ b₁)))
          (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ (G.interSrc γ β) f₂) (G.interSrc u₁ α) b₁))) := by
    have h0 := s2_assoc_nat C (C.id₂ (G.whiskerR₂ (G.interSrc γ β) f₂)) (G.inter u₁ α) (C.id₂ b₁)
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ (G.interSrc γ β) f₂) (G.interTgt u₁ α) b₁).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  rw [hInter]
  simp only [C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Polymorphic `GrayCategory` identity matching `s2CompNat NR.natInv natA` (for `grayOmegaREquiv`) to `ωFwdTgtNat`. -/
theorem gray_omegaR_natInv_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {gf₁ gf₂ : G.Hom₁ a c} {hgf₁ hgf₂ hgfL₁ hgfL₂ : G.Hom₁ a d}
    (u₁ : G.Hom₂ gf₁ (G.comp₁ g₁ f₁)) (u₂ : G.Hom₂ gf₂ (G.comp₁ g₂ f₂))
    (b₁ : G.Hom₂ hgf₁ (G.comp₁ h₁ gf₁)) (b₂ : G.Hom₂ hgf₂ (G.comp₁ h₂ gf₂))
    (a₁ : G.Hom₂ hgfL₁ hgf₁) (a₂ : G.Hom₂ hgfL₂ hgf₂)
    (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (compBA : G.Hom₂ gf₁ gf₂) (compGBA_R : G.Hom₂ hgf₁ hgf₂) (compGBA_L : G.Hom₂ hgfL₁ hgfL₂)
    (Φ_gf : G.Hom₃ ((G.hom a c).comp₁ u₂ compBA) ((G.hom a c).comp₁ (G.interSrc β α) u₁))
    (Φ_hgf : G.Hom₃ ((G.hom a d).comp₁ b₂ compGBA_R) ((G.hom a d).comp₁ (G.interSrc γ compBA) b₁))
    (natA_arg natA : G.Hom₃ ((G.hom a d).comp₁ a₂ compGBA_L) ((G.hom a d).comp₁ compGBA_R a₁))
    (hNatA : natA_arg = natA)
    (h1 : (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerL₂ h₂ u₂) ((G.hom a d).comp₁ b₂ a₂)) compGBA_L =
          (G.hom a d).comp₁ (G.whiskerL₂ h₂ u₂) ((G.hom a d).comp₁ b₂ ((G.hom a d).comp₁ a₂ compGBA_L)))
    (h2 : (G.hom a d).comp₁ (G.whiskerL₂ h₂ u₂) ((G.hom a d).comp₁ b₂ ((G.hom a d).comp₁ compGBA_R a₁)) =
          (G.hom a d).comp₁ (G.whiskerL₂ h₂ u₂) ((G.hom a d).comp₁ ((G.hom a d).comp₁ b₂ compGBA_R) a₁))
    (h3 : (G.hom a d).comp₁ (G.whiskerL₂ h₂ u₂) ((G.hom a d).comp₁ ((G.hom a d).comp₁ (G.interSrc γ compBA) b₁) a₁) =
          (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerL₂ h₂ u₂) (G.whiskerR₂ γ gf₂)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ compBA) ((G.hom a d).comp₁ b₁ a₁)))
    (h4 : (G.hom a d).comp₁ (G.interSrc γ u₂) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ compBA) ((G.hom a d).comp₁ b₁ a₁)) =
          (G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ u₂ compBA)) ((G.hom a d).comp₁ b₁ a₁)))
    (h5 : (G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.interSrc β α) u₁)) ((G.hom a d).comp₁ b₁ a₁)) =
          (G.hom a d).comp₁ (G.interSrc γ (G.interSrc β α)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ u₁) ((G.hom a d).comp₁ b₁ a₁))) :
    let C := G.hom a d
    let l₁ := G.whiskerL₂ h₁ u₁; let l₂ := G.whiskerL₂ h₂ u₂
    let mR := G.interSrc γ (G.interSrc β α)
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (G.whiskerL₂ h₁ (G.interSrc β α)) l₁).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)))
            (C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp h₁ (G.interSrc β α) u₁))
              (C.vcomp (G.whiskerL₃ h₁ Φ_gf) (C.eqToHom₂ (G.whiskerL₂_comp h₁ u₂ compBA).symm))))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (G.whiskerL₂ h₁ u₂) (G.whiskerL₂ h₁ compBA)))
            (C.vcomp (C.hcomp (G.interInv γ u₂) (C.id₂ (G.whiskerL₂ h₁ compBA)))
              (C.eqToHom₂ (C.assoc₁ l₂ (G.whiskerR₂ γ gf₂) (G.whiskerL₂ h₁ compBA)).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ mR l₁ b₁))
        (C.vcomp (C.hcomp natW (C.id₂ b₁))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ l₂ (G.interSrc γ compBA) b₁).symm)
            (C.vcomp (C.hcomp (C.id₂ l₂) Φ_hgf)
              (C.eqToHom₂ (C.assoc₁ l₂ b₂ compGBA_R)))))
    let compNat :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ mR (C.comp₁ l₁ b₁) a₁))
        (C.vcomp (C.hcomp natC (C.id₂ a₁))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ l₂ b₂) compGBA_R a₁).symm)
            (C.vcomp (C.hcomp (C.id₂ (C.comp₁ l₂ b₂)) natA_arg)
              (C.eqToHom₂ (C.assoc₁ (C.comp₁ l₂ b₂) a₂ compGBA_L)))))
    C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ mR) (C.assoc₁ l₁ b₁ a₁))) (C.vcomp compNat (C.eqToHom₂ (congrArg (fun x => C.comp₁ x compGBA_L) (C.assoc₁ l₂ b₂ a₂).symm))) =
      C.vcomp (C.vcomp (C.eqToHom₂ h5) (C.hcomp (C.id₂ (G.whiskerR₂ γ (G.comp₁ g₂ f₂))) (C.hcomp (G.whiskerL₃ h₁ Φ_gf) (C.id₂ (C.comp₁ b₁ a₁)))))
        (C.vcomp (C.vcomp (C.eqToHom₂ h4) (C.hcomp (G.interInv γ u₂) (C.id₂ (C.comp₁ (G.whiskerL₂ h₁ compBA) (C.comp₁ b₁ a₁)))))
          (C.vcomp (C.vcomp (C.eqToHom₂ h3) (C.hcomp (C.id₂ l₂) (C.hcomp Φ_hgf (C.id₂ a₁))))
            (C.vcomp (C.eqToHom₂ h2) (C.vcomp (C.hcomp (C.id₂ l₂) (C.hcomp (C.id₂ b₂) natA)) (C.eqToHom₂ h1))))) := by
  subst hNatA
  intro C l₁ l₂ mR natW natC compNat
  dsimp only [compNat, natC, natW]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_right, C.vcomp_assoc]
  -- Step 1: `hcomp (id₂ (comp₁ l₂ b₂)) natA` -> `hcomp (id₂ l₂) (hcomp (id₂ b₂) natA)`
  have hS1 : C.hcomp (C.id₂ (C.comp₁ l₂ b₂)) natA_arg =
      C.vcomp (C.eqToHom₂ (C.assoc₁ l₂ b₂ (C.comp₁ compGBA_R a₁)).symm)
        (C.vcomp (C.hcomp (C.id₂ l₂) (C.hcomp (C.id₂ b₂) natA_arg))
          (C.eqToHom₂ (C.assoc₁ l₂ b₂ (C.comp₁ a₂ compGBA_L)))) := by
    rw [← C.hcomp_id l₂ b₂]
    have h0 := s2_assoc_nat C (C.id₂ l₂) (C.id₂ b₂) natA_arg
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ l₂ b₂ (C.comp₁ compGBA_R a₁)).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  -- Step 2: `hcomp (hcomp (id₂ l₂) Φ_hgf) (id₂ a₁)` -> `hcomp (id₂ l₂) (hcomp Φ_hgf (id₂ a₁))`
  have hS2 : C.hcomp (C.hcomp (C.id₂ l₂) Φ_hgf) (C.id₂ a₁) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ l₂ (C.comp₁ (G.interSrc γ compBA) b₁) a₁).symm)
        (C.vcomp (C.hcomp (C.id₂ l₂) (C.hcomp Φ_hgf (C.id₂ a₁)))
          (C.eqToHom₂ (C.assoc₁ l₂ (C.comp₁ b₂ compGBA_R) a₁))) := by
    have h0 := s2_assoc_nat C (C.id₂ l₂) Φ_hgf (C.id₂ a₁)
    have h1' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ l₂ (C.comp₁ (G.interSrc γ compBA) b₁) a₁).symm)) h0
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at h1'
    exact h1'
  -- Step 3: `hcomp (hcomp (hcomp (interInv γ u₂) (id₂ lBA)) (id₂ b₁)) (id₂ a₁)` -> `hcomp (interInv γ u₂) (id₂ (comp₁ lBA (comp₁ b₁ a₁)))`
  have hS3 : C.hcomp (C.hcomp (C.hcomp (G.interInv γ u₂) (C.id₂ (G.whiskerL₂ h₁ compBA))) (C.id₂ b₁)) (C.id₂ a₁) =
      C.vcomp (C.eqToHom₂ ((congrArg (fun x => C.comp₁ x a₁) (C.assoc₁ (G.interSrc γ u₂) (G.whiskerL₂ h₁ compBA) b₁)).trans
          ((C.assoc₁ (G.interSrc γ u₂) (C.comp₁ (G.whiskerL₂ h₁ compBA) b₁) a₁).trans
            (congrArg (C.comp₁ (G.interSrc γ u₂)) (C.assoc₁ (G.whiskerL₂ h₁ compBA) b₁ a₁)))).symm)
        (C.vcomp (C.hcomp (G.interInv γ u₂) (C.id₂ (C.comp₁ (G.whiskerL₂ h₁ compBA) (C.comp₁ b₁ a₁))))
          (C.eqToHom₂ ((congrArg (fun x => C.comp₁ x a₁) (C.assoc₁ (G.interTgt γ u₂) (G.whiskerL₂ h₁ compBA) b₁)).trans
            ((C.assoc₁ (G.interTgt γ u₂) (C.comp₁ (G.whiskerL₂ h₁ compBA) b₁) a₁).trans
              (congrArg (C.comp₁ (G.interTgt γ u₂)) (C.assoc₁ (G.whiskerL₂ h₁ compBA) b₁ a₁)))))) := by
    have hA := s2_assoc_nat C (G.interInv γ u₂) (C.id₂ (G.whiskerL₂ h₁ compBA)) (C.id₂ b₁)
    rw [C.hcomp_id (G.whiskerL₂ h₁ compBA) b₁] at hA
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.interSrc γ u₂) (G.whiskerL₂ h₁ compBA) b₁).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    have hA2 := congrArg (fun z => C.hcomp z (C.id₂ a₁)) hA1
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_id_right] at hA2
    have hB := s2_assoc_nat C (G.interInv γ u₂) (C.id₂ (C.comp₁ (G.whiskerL₂ h₁ compBA) b₁)) (C.id₂ a₁)
    rw [C.hcomp_id (C.comp₁ (G.whiskerL₂ h₁ compBA) b₁) a₁] at hB
    have hB1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.interSrc γ u₂) (C.comp₁ (G.whiskerL₂ h₁ compBA) b₁) a₁).symm)) hB
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
    have hC := C.hcomp_eqToHom₂_right_comm (G.interInv γ u₂) (C.assoc₁ (G.whiskerL₂ h₁ compBA) b₁ a₁)
    have hC1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (G.interSrc γ u₂)) (C.assoc₁ (G.whiskerL₂ h₁ compBA) b₁ a₁)).symm)) hC
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hC1
    rw [hA2, hB1, hC1]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc]
  -- Step 4: `hcomp (hcomp (hcomp (id₂ rG₂) (whiskerL₃ h₁ Φ_gf)) (id₂ b₁)) (id₂ a₁)` -> `hcomp (id₂ rG₂) (hcomp (whiskerL₃ h₁ Φ_gf) (id₂ (comp₁ b₁ a₁)))`
  have hS4 : C.hcomp (C.hcomp (C.hcomp (C.id₂ (G.whiskerR₂ γ (G.comp₁ g₂ f₂))) (G.whiskerL₃ h₁ Φ_gf)) (C.id₂ b₁)) (C.id₂ a₁) =
      C.vcomp (C.eqToHom₂ ((congrArg (fun x => C.comp₁ x a₁) (C.assoc₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.interSrc β α) u₁)) b₁)).trans
          ((C.assoc₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (C.comp₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.interSrc β α) u₁)) b₁) a₁).trans
            (congrArg (C.comp₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂))) (C.assoc₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.interSrc β α) u₁)) b₁ a₁)))).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ γ (G.comp₁ g₂ f₂))) (C.hcomp (G.whiskerL₃ h₁ Φ_gf) (C.id₂ (C.comp₁ b₁ a₁))))
          (C.eqToHom₂ ((congrArg (fun x => C.comp₁ x a₁) (C.assoc₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (G.whiskerL₂ h₁ ((G.hom a c).comp₁ u₂ compBA)) b₁)).trans
            ((C.assoc₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (C.comp₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ u₂ compBA)) b₁) a₁).trans
              (congrArg (C.comp₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂))) (C.assoc₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ u₂ compBA)) b₁ a₁)))))) := by
    rw [s2_reassoc_4_mid2 (C := C) (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (G.whiskerL₃ h₁ Φ_gf) b₁ a₁]
    have hInner := s2_assoc_nat C (G.whiskerL₃ h₁ Φ_gf) (C.id₂ b₁) (C.id₂ a₁)
    rw [C.hcomp_id b₁ a₁] at hInner
    have hInner' := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.interSrc β α) u₁)) b₁ a₁).symm)) hInner
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hInner'
    rw [hInner']
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_vcomp, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]
  rw [hS1, hS2, hS3, hS4]
  simp only [s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right, s2_eqToHom₂_vcomp, C.vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Polymorphic `GrayCategory` identity matching the `ωSrcNat` factor from `s2MateLR_nat_gps`
to `TrihomomorphismData.ωSrcNat`. -/
theorem gray_omega_srcNat_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {hg₁ hg₂ : G.Hom₁ b d} {hgfL₁ hgfL₂ hgfR₁ hgfR₂ : G.Hom₁ a d}
    (χHG₁ : G.Hom₂ (G.comp₁ h₁ g₁) hg₁) (χHG₂ : G.Hom₂ (G.comp₁ h₂ g₂) hg₂)
    (χHGF₁ : G.Hom₂ (G.comp₁ hg₁ f₁) hgfL₁) (χHGF₂ : G.Hom₂ (G.comp₁ hg₂ f₂) hgfL₂)
    (a₁ : G.Hom₂ hgfL₁ hgfR₁) (a₂ : G.Hom₂ hgfL₂ hgfR₂)
    (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (compGB : G.Hom₂ hg₁ hg₂) (compGBA_L : G.Hom₂ hgfL₁ hgfL₂) (compGBA_R : G.Hom₂ hgfR₁ hgfR₂)
    (χNatHG : G.Hom₃ ((G.hom b d).comp₁ χHG₂ (G.interSrc γ β)) ((G.hom b d).comp₁ compGB χHG₁))
    (χNatHGF : G.Hom₃ ((G.hom a d).comp₁ χHGF₂ (G.interSrc compGB α)) ((G.hom a d).comp₁ compGBA_L χHGF₁))
    (natA_arg natA : G.Hom₃ ((G.hom a d).comp₁ a₂ compGBA_L) ((G.hom a d).comp₁ compGBA_R a₁))
    (hNatA : natA_arg = natA) :
    let C := G.hom a d
    let T' := G.toGPSTricategory
    let B := T'.hom a d
    let eL₁_to := C.comp₁ χHGF₁ (G.interSrc χHG₁ ((G.hom a b).id₁ f₁))
    let eL₂_to := C.comp₁ χHGF₂ (G.interSrc χHG₂ ((G.hom a b).id₁ f₂))
    let mL := G.interSrc (G.interSrc γ β) α
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ compGB f₂) (G.whiskerL₂ hg₁ α) (G.whiskerR₂ χHG₁ f₁)).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ compGB f₂)) (G.inter χHG₁ α))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ compGB f₂) (G.whiskerR₂ χHG₁ f₂) (G.whiskerL₂ (G.comp₁ h₁ g₁) α)))
            (C.vcomp (C.hcomp (C.vcomp (C.eqToHom₂ (G.whiskerR₂_comp compGB χHG₁ f₂))
                (C.vcomp (G.whiskerR₃ χNatHG f₂) (C.eqToHom₂ (G.whiskerR₂_comp χHG₂ (G.interSrc γ β) f₂).symm)))
                (C.id₂ (G.whiskerL₂ (G.comp₁ h₁ g₁) α)))
              (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ χHG₂ f₂) (G.whiskerR₂ (G.interSrc γ β) f₂) (G.whiskerL₂ (G.comp₁ h₁ g₁) α)).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ compGBA_L χHGF₁ (G.whiskerR₂ χHG₁ f₁)))
        (C.vcomp (C.hcomp χNatHGF (C.id₂ (G.whiskerR₂ χHG₁ f₁)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ χHGF₂ (G.interSrc compGB α) (G.whiskerR₂ χHG₁ f₁)).symm)
            (C.vcomp (C.hcomp (C.id₂ χHGF₂) natW)
              (C.eqToHom₂ (C.assoc₁ χHGF₂ (G.whiskerR₂ χHG₂ f₂) mL)))))
    let NL_natTo :=
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ compGBA_L) (congrArg (C.comp₁ χHGF₁) (G.interSrc_id_right χHG₁ f₁))).symm)
        (C.vcomp natC
          (C.eqToHom₂ (congrArg (fun x => C.comp₁ x mL) (congrArg (C.comp₁ χHGF₂) (G.interSrc_id_right χHG₂ f₂)))))
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ a₂)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ χHGF₂)
            (T'.comp2NatR χHG₁ χHG₂ (G.interSrc γ β) compGB α χNatHG))
          (B.assocHom χHGF₂ (T'.comp₂ χHG₂ (T'.id₂ f₂)) mL)))
      (B.assocHom a₂ eL₂_to mL)
    let s2 := T'.vcomp₃
      (B.assocInv a₂ compGBA_L eL₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ a₂)
          (T'.vcomp₃
            (B.assocHom compGBA_L χHGF₁ (T'.comp₂ χHG₁ (T'.id₂ f₁)))
            (T'.vcomp₃
              (T'.hcomp₃ χNatHGF (T'.id₃ (T'.comp₂ χHG₁ (T'.id₂ f₁))))
              (B.assocInv χHGF₂ (T'.comp₂ compGB α) (T'.comp₂ χHG₁ (T'.id₂ f₁))))))
        s1)
    let ωSrcNat_expr := T'.vcomp₃
      (B.assocHom compGBA_R a₁ eL₁_to)
      (T'.vcomp₃ (T'.hcomp₃ natA (T'.id₃ eL₁_to)) s2)
    C.vcomp (C.eqToHom₂ (C.assoc₁ compGBA_R a₁ eL₁_to))
      (C.vcomp (C.hcomp natA_arg (C.id₂ eL₁_to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ a₂ compGBA_L eL₁_to).symm)
          (C.vcomp (C.hcomp (C.id₂ a₂) NL_natTo)
            (C.eqToHom₂ (C.assoc₁ a₂ eL₂_to mL))))) =
      ωSrcNat_expr := by
  subst hNatA
  intro C T' B eL₁_to eL₂_to mL natW natC NL_natTo s1 s2 ωSrcNat_expr
  dsimp only [ωSrcNat_expr, s2, s1, NL_natTo, natC, natW, B, T', GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃,
    GPSTricategoryData.comp₂, GPSTricategoryData.id₂, GPSTricategoryData.id₁,
    Bicategory.ofStrict2Cat]
  rw [gray_comp2NatR_eq G χHG₁ χHG₂ (G.interSrc γ β) compGB α χNatHG]
  dsimp only [C]
  simp only [s2_hcomp_vcomp_right, (G.hom a d).vcomp_assoc]
  have hχ :
      (G.hom a d).hcomp χNatHGF ((G.hom a d).id₂ (G.whiskerR₂ χHG₁ f₁)) =
      (G.hom a d).vcomp
        ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ ((G.hom a d).comp₁ compGBA_L χHGF₁)) (G.interSrc_id_right χHG₁ f₁)))
        ((G.hom a d).vcomp
          ((G.hom a d).hcomp χNatHGF ((G.hom a d).id₂ (G.interSrc χHG₁ ((G.hom a b).id₁ f₁))))
          ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ ((G.hom a d).comp₁ χHGF₂ (G.interSrc compGB α))) (G.interSrc_id_right χHG₁ f₁)).symm)) := by
    have h0 := (G.hom a d).hcomp_eqToHom₂_right_comm χNatHGF (G.interSrc_id_right χHG₁ f₁)
    have h1 := congrArg (fun z => (G.hom a d).vcomp z
      ((G.hom a d).eqToHom₂ (congrArg ((G.hom a d).comp₁ ((G.hom a d).comp₁ χHGF₂ (G.interSrc compGB α))) (G.interSrc_id_right χHG₁ f₁)).symm)) h0
    simp only [(G.hom a d).vcomp_assoc, (G.hom a d).vcomp_eqToHom₂_cancel_right, (G.hom a d).vcomp_id] at h1
    exact h1.symm
  rw [hχ]
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left, s2_eqToHom₂_hcomp_id_right,
    s2_eqToHom₂_vcomp, (G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Polymorphic `GrayCategory` identity matching the `ωTgtNat` factor (whiskered by `T'.assoc₂ h₁ g₁ f₁`)
to `TrihomomorphismData.ωTgtNat`. -/
theorem gray_omega_tgtNat_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {gf₁ gf₂ : G.Hom₁ a c} {hgfR₁ hgfR₂ : G.Hom₁ a d}
    (χGF₁ : G.Hom₂ (G.comp₁ g₁ f₁) gf₁) (χGF₂ : G.Hom₂ (G.comp₁ g₂ f₂) gf₂)
    (χHGF₁ : G.Hom₂ (G.comp₁ h₁ gf₁) hgfR₁) (χHGF₂ : G.Hom₂ (G.comp₁ h₂ gf₂) hgfR₂)
    (γ : G.Hom₂ h₁ h₂) (β : G.Hom₂ g₁ g₂) (α : G.Hom₂ f₁ f₂)
    (compBA : G.Hom₂ gf₁ gf₂) (compGBA_R : G.Hom₂ hgfR₁ hgfR₂)
    (χNatGF : G.Hom₃ ((G.hom a c).comp₁ χGF₂ (G.interSrc β α)) ((G.hom a c).comp₁ compBA χGF₁))
    (χNatHGF : G.Hom₃ ((G.hom a d).comp₁ χHGF₂ (G.interSrc γ compBA)) ((G.hom a d).comp₁ compGBA_R χHGF₁))
    (hAssocEq : (G.hom a d).comp₁ ((G.toGPSTricategory).assoc₂ h₂ g₂ f₂) (G.interSrc (G.interSrc γ β) α) =
      (G.hom a d).comp₁ (G.interSrc γ (G.interSrc β α)) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁))
    (assocNat : (G.hom a d).Hom2
      ((G.hom a d).comp₁ ((G.toGPSTricategory).assoc₂ h₂ g₂ f₂) (G.interSrc (G.interSrc γ β) α))
      ((G.hom a d).comp₁ (G.interSrc γ (G.interSrc β α)) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁)))
    (hAssocNat : assocNat = (G.hom a d).eqToHom₂ hAssocEq)
    (hPre : (G.hom a d).comp₁ ((G.hom a d).comp₁ χHGF₂ ((G.hom a d).comp₁ (G.interSrc ((G.hom c d).id₁ h₂) χGF₂) ((G.toGPSTricategory).assoc₂ h₂ g₂ f₂))) (G.interSrc (G.interSrc γ β) α) =
      (G.hom a d).comp₁ ((G.hom a d).comp₁ ((G.hom a d).comp₁ χHGF₂ (G.whiskerL₂ h₂ χGF₂)) (G.interSrc γ (G.interSrc β α))) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁))
    (hPost : (G.hom a d).comp₁ ((G.hom a d).comp₁ compGBA_R ((G.hom a d).comp₁ χHGF₁ (G.whiskerL₂ h₁ χGF₁))) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁) =
      (G.hom a d).comp₁ compGBA_R ((G.hom a d).comp₁ χHGF₁ ((G.hom a d).comp₁ (G.interSrc ((G.hom c d).id₁ h₁) χGF₁) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁)))) :
    let C := G.hom a d
    let T' := G.toGPSTricategory
    let B := T'.hom a d
    let mL := G.interSrc (G.interSrc γ β) α
    let mR := G.interSrc γ (G.interSrc β α)
    let natW :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ γ gf₂) (G.whiskerL₂ h₁ compBA) (G.whiskerL₂ h₁ χGF₁)).symm)
        (C.vcomp (C.hcomp (C.id₂ (G.whiskerR₂ γ gf₂))
            (C.vcomp (C.eqToHom₂ (G.whiskerL₂_comp h₁ compBA χGF₁))
              (C.vcomp (G.whiskerL₃ h₁ χNatGF) (C.eqToHom₂ (G.whiskerL₂_comp h₁ χGF₂ (G.interSrc β α)).symm))))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ (G.whiskerR₂ γ gf₂) (G.whiskerL₂ h₁ χGF₂) (G.whiskerL₂ h₁ (G.interSrc β α))))
            (C.vcomp (C.hcomp (G.interInv γ χGF₂) (C.id₂ (G.whiskerL₂ h₁ (G.interSrc β α))))
              (C.eqToHom₂ (C.assoc₁ (G.whiskerL₂ h₂ χGF₂) (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) (G.whiskerL₂ h₁ (G.interSrc β α))).symm))))
    let natC :=
      C.vcomp (C.eqToHom₂ (C.assoc₁ compGBA_R χHGF₁ (G.whiskerL₂ h₁ χGF₁)))
        (C.vcomp (C.hcomp χNatHGF (C.id₂ (G.whiskerL₂ h₁ χGF₁)))
          (C.vcomp (C.eqToHom₂ (C.assoc₁ χHGF₂ (G.interSrc γ compBA) (G.whiskerL₂ h₁ χGF₁)).symm)
            (C.vcomp (C.hcomp (C.id₂ χHGF₂) natW)
              (C.eqToHom₂ (C.assoc₁ χHGF₂ (G.whiskerL₂ h₂ χGF₂) mR)))))
    let a1 := T'.assoc₂ h₁ g₁ f₁
    let a2 := T'.assoc₂ h₂ g₂ f₂
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ χHGF₂)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ (T'.comp₂ (T'.id₂ h₂) χGF₂)) assocNat)
          (B.assocHom (T'.comp₂ (T'.id₂ h₂) χGF₂) a2 mL)))
      (B.assocHom χHGF₂ (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₂) χGF₂) a2) mL)
    let s2 := T'.vcomp₃
      (B.assocInv χHGF₂ (T'.comp₂ γ compBA) (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₁) χGF₁) a1))
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ χHGF₂)
          (T'.vcomp₃
            (B.assocHom (T'.comp₂ γ compBA) (T'.comp₂ (T'.id₂ h₁) χGF₁) a1)
            (T'.vcomp₃
              (T'.hcomp₃ (T'.comp2NatL χGF₁ χGF₂ γ (G.interSrc β α) compBA χNatGF) (T'.id₃ a1))
              (B.assocInv (T'.comp₂ (T'.id₂ h₂) χGF₂) mR a1))))
        s1)
    let ωTgtNat_expr := T'.vcomp₃
      (B.assocHom compGBA_R χHGF₁ (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₁) χGF₁) a1))
      (T'.vcomp₃ (T'.hcomp₃ χNatHGF (T'.id₃ (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₁) χGF₁) a1))) s2)
    C.vcomp (C.eqToHom₂ hPost) (C.vcomp (C.hcomp natC (C.id₂ a1)) (C.eqToHom₂ hPre)) =
      ωTgtNat_expr := by
  subst hAssocNat
  intro C T' B mL mR natW natC a1 a2 s1 s2 ωTgtNat_expr
  dsimp only [ωTgtNat_expr, s2, s1, B, T', GrayCategory.toGPSTricategory,
    GrayCategory.toGPSTricategoryData, GrayCategory.toGPSTricategoryPre,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃,
    GPSTricategoryData.vcomp₂, GPSTricategoryData.comp₂, GPSTricategoryData.id₂,
    GPSTricategoryData.id₁, Bicategory.ofStrict2Cat]
  rw [gray_comp2NatL_eq G χGF₁ χGF₂ γ (G.interSrc β α) compBA χNatGF]
  dsimp only [natC, natW]
  have h1 : C.hcomp (C.hcomp χNatHGF (C.id₂ (G.whiskerL₂ h₁ χGF₁))) (C.id₂ a1) =
      C.vcomp (C.eqToHom₂ ((C.assoc₁ (C.comp₁ compGBA_R χHGF₁) (G.whiskerL₂ h₁ χGF₁) a1).trans
          (congrArg (C.comp₁ (C.comp₁ compGBA_R χHGF₁)) (congrArg (fun x => C.comp₁ x a1) (G.interSrc_id_left h₁ χGF₁).symm))).symm)
        (C.vcomp (C.hcomp χNatHGF (C.id₂ (C.comp₁ (G.interSrc ((G.hom c d).id₁ h₁) χGF₁) a1)))
          (C.eqToHom₂ ((C.assoc₁ (C.comp₁ χHGF₂ (G.interSrc γ compBA)) (G.whiskerL₂ h₁ χGF₁) a1).trans
            (congrArg (C.comp₁ (C.comp₁ χHGF₂ (G.interSrc γ compBA))) (congrArg (fun x => C.comp₁ x a1) (G.interSrc_id_left h₁ χGF₁).symm))))) := by
    have hA := s2_assoc_nat C χNatHGF (C.id₂ (G.whiskerL₂ h₁ χGF₁)) (C.id₂ a1)
    rw [C.hcomp_id (G.whiskerL₂ h₁ χGF₁) a1] at hA
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ (C.comp₁ compGBA_R χHGF₁) (G.whiskerL₂ h₁ χGF₁) a1).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    have hB := C.hcomp_eqToHom₂_right_comm χNatHGF (congrArg (fun x => C.comp₁ x a1) (G.interSrc_id_left h₁ χGF₁).symm)
    have hB1 := congrArg (C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ (C.comp₁ compGBA_R χHGF₁)) (congrArg (fun x => C.comp₁ x a1) (G.interSrc_id_left h₁ χGF₁).symm)).symm)) hB
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hB1
    rw [hA1, hB1]
    simp only [C.vcomp_assoc, s2_eqToHom₂_vcomp, Strict2Cat.vcomp_eqToHom₂_assoc]
  have h2 : C.hcomp (C.hcomp (C.id₂ χHGF₂) (C.hcomp (C.id₂ (G.whiskerR₂ γ gf₂)) (G.whiskerL₃ h₁ χNatGF))) (C.id₂ a1) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ χHGF₂ (C.comp₁ (G.whiskerR₂ γ gf₂) (G.whiskerL₂ h₁ ((G.hom a c).comp₁ compBA χGF₁))) a1).symm)
        (C.vcomp (C.hcomp (C.id₂ χHGF₂) (C.hcomp (C.hcomp (C.id₂ (G.whiskerR₂ γ gf₂)) (G.whiskerL₃ h₁ χNatGF)) (C.id₂ a1)))
          (C.eqToHom₂ (C.assoc₁ χHGF₂ (C.comp₁ (G.whiskerR₂ γ gf₂) (G.whiskerL₂ h₁ ((G.hom a c).comp₁ χGF₂ (G.interSrc β α)))) a1))) := by
    have hA := s2_assoc_nat C (C.id₂ χHGF₂) (C.hcomp (C.id₂ (G.whiskerR₂ γ gf₂)) (G.whiskerL₃ h₁ χNatGF)) (C.id₂ a1)
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ χHGF₂ (C.comp₁ (G.whiskerR₂ γ gf₂) (G.whiskerL₂ h₁ ((G.hom a c).comp₁ compBA χGF₁))) a1).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    exact hA1
  have h3 : C.hcomp (C.hcomp (C.id₂ χHGF₂) (C.hcomp (G.interInv γ χGF₂) (C.id₂ (G.whiskerL₂ h₁ (G.interSrc β α))))) (C.id₂ a1) =
      C.vcomp (C.eqToHom₂ (C.assoc₁ χHGF₂ (C.comp₁ (G.interSrc γ χGF₂) (G.whiskerL₂ h₁ (G.interSrc β α))) a1).symm)
        (C.vcomp (C.hcomp (C.id₂ χHGF₂) (C.hcomp (C.hcomp (G.interInv γ χGF₂) (C.id₂ (G.whiskerL₂ h₁ (G.interSrc β α)))) (C.id₂ a1)))
          (C.eqToHom₂ (C.assoc₁ χHGF₂ (C.comp₁ (G.interTgt γ χGF₂) (G.whiskerL₂ h₁ (G.interSrc β α))) a1))) := by
    have hA := s2_assoc_nat C (C.id₂ χHGF₂) (C.hcomp (G.interInv γ χGF₂) (C.id₂ (G.whiskerL₂ h₁ (G.interSrc β α)))) (C.id₂ a1)
    have hA1 := congrArg (C.vcomp (C.eqToHom₂ (C.assoc₁ χHGF₂ (C.comp₁ (G.interSrc γ χGF₂) (G.whiskerL₂ h₁ (G.interSrc β α))) a1).symm)) hA
    rw [← C.vcomp_assoc, C.vcomp_eqToHom₂_cancel_left, C.id_vcomp] at hA1
    exact hA1
  dsimp only [C] at h1 h2 h3 ⊢
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_id_left,
    s2_eqToHom₂_hcomp_id_right, (G.hom a d).vcomp_assoc]
  rw [h1, h2, h3]
  simp only [s2_eqToHom₂_vcomp, (G.hom a d).vcomp_assoc, Strict2Cat.vcomp_eqToHom₂_assoc]

/-- Polymorphic unfolding of `TrihomomorphismData.ωSrcNat` over free `S, G, F`. -/
theorem gray_trihom_ωSrcNat_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismData S G.toGPSTricategory) {a b c d : S.Obj}
    {h₁ h₂ : S.Hom₁ c d} {g₁ g₂ : S.Hom₁ b c} {f₁ f₂ : S.Hom₁ a b}
    (γ : S.Hom₂ h₁ h₂) (β : S.Hom₂ g₁ g₂) (α : S.Hom₂ f₁ f₂) :
    let T' := G.toGPSTricategory
    let B := T'.hom (F.mapObj a) (F.mapObj d)
    let eL₁_to := T'.vcomp₂ (F.χ₂ (S.comp₁ h₁ g₁) f₁) (T'.comp₂ (F.χ₂ h₁ g₁) (T'.id₂ (F.F₁ f₁)))
    let eL₂_to := T'.vcomp₂ (F.χ₂ (S.comp₁ h₂ g₂) f₂) (T'.comp₂ (F.χ₂ h₂ g₂) (T'.id₂ (F.F₁ f₂)))
    let mL := T'.comp₂ (T'.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ (F.F₂ (S.assoc₂ h₂ g₂ f₂)))
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ (F.χ₂ (S.comp₁ h₂ g₂) f₂))
            (T'.comp2NatR (F.χ₂ h₁ g₁) (F.χ₂ h₂ g₂)
              (T'.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ (S.comp₂ γ β)) (F.F₂ α) (F.χNat γ β)))
          (B.assocHom (F.χ₂ (S.comp₁ h₂ g₂) f₂) (T'.comp₂ (F.χ₂ h₂ g₂) (T'.id₂ (F.F₁ f₂))) mL)))
      (B.assocHom (F.F₂ (S.assoc₂ h₂ g₂ f₂)) eL₂_to mL)
    let s2 := T'.vcomp₃
      (B.assocInv (F.F₂ (S.assoc₂ h₂ g₂ f₂)) (F.F₂ (S.comp₂ (S.comp₂ γ β) α)) eL₁_to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ (F.F₂ (S.assoc₂ h₂ g₂ f₂)))
          (T'.vcomp₃
            (B.assocHom (F.F₂ (S.comp₂ (S.comp₂ γ β) α))
              (F.χ₂ (S.comp₁ h₁ g₁) f₁) (T'.comp₂ (F.χ₂ h₁ g₁) (T'.id₂ (F.F₁ f₁))))
            (T'.vcomp₃
              (T'.hcomp₃ (F.χNat (S.comp₂ γ β) α) (T'.id₃ (T'.comp₂ (F.χ₂ h₁ g₁) (T'.id₂ (F.F₁ f₁)))))
              (B.assocInv (F.χ₂ (S.comp₁ h₂ g₂) f₂)
                (T'.comp₂ (F.F₂ (S.comp₂ γ β)) (F.F₂ α))
                (T'.comp₂ (F.χ₂ h₁ g₁) (T'.id₂ (F.F₁ f₁)))))))
        s1)
    F.ωSrcNat γ β α = T'.vcomp₃
      (B.assocHom (F.F₂ (S.comp₂ γ (S.comp₂ β α))) (F.F₂ (S.assoc₂ h₁ g₁ f₁)) eL₁_to)
      (T'.vcomp₃ (T'.hcomp₃ (F.assocSFNat γ β α) (T'.id₃ eL₁_to)) s2) := rfl

/-- Polymorphic unfolding of `TrihomomorphismData.ωTgtNat` over free `S, G, F`. -/
theorem gray_trihom_ωTgtNat_eq (S : GPSTricategory) (G : GrayCategory)
    (F : TrihomomorphismData S G.toGPSTricategory) {a b c d : S.Obj}
    {h₁ h₂ : S.Hom₁ c d} {g₁ g₂ : S.Hom₁ b c} {f₁ f₂ : S.Hom₁ a b}
    (γ : S.Hom₂ h₁ h₂) (β : S.Hom₂ g₁ g₂) (α : S.Hom₂ f₁ f₂) :
    let T' := G.toGPSTricategory
    let B := T'.hom (F.mapObj a) (F.mapObj d)
    let a1 := T'.assoc₂ (F.F₁ h₁) (F.F₁ g₁) (F.F₁ f₁)
    let a2 := T'.assoc₂ (F.F₁ h₂) (F.F₁ g₂) (F.F₁ f₂)
    let mL := T'.comp₂ (T'.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)
    let mR := T'.comp₂ (F.F₂ γ) (T'.comp₂ (F.F₂ β) (F.F₂ α))
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ (F.χ₂ h₂ (S.comp₁ g₂ f₂)))
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ (T'.comp₂ (T'.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂)))
            ((T'.assoc (F.mapObj a) (F.mapObj b) (F.mapObj c) (F.mapObj d)).toFun.natHom
              (a := ((F.F₁ h₁, F.F₁ g₁), F.F₁ f₁)) (b := ((F.F₁ h₂, F.F₁ g₂), F.F₁ f₂))
              ((F.F₂ γ, F.F₂ β), F.F₂ α)))
          (B.assocHom (T'.comp₂ (T'.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂)) a2 mL)))
      (B.assocHom (F.χ₂ h₂ (S.comp₁ g₂ f₂)) (T'.vcomp₂ (T'.comp₂ (T'.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂)) a2) mL)
    let s2 := T'.vcomp₃
      (B.assocInv (F.χ₂ h₂ (S.comp₁ g₂ f₂)) (T'.comp₂ (F.F₂ γ) (F.F₂ (S.comp₂ β α)))
        (T'.vcomp₂ (T'.comp₂ (T'.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) a1))
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ (F.χ₂ h₂ (S.comp₁ g₂ f₂)))
          (T'.vcomp₃
            (B.assocHom (T'.comp₂ (F.F₂ γ) (F.F₂ (S.comp₂ β α)))
              (T'.comp₂ (T'.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) a1)
            (T'.vcomp₃
              (T'.hcomp₃
                (T'.comp2NatL (F.χ₂ g₁ f₁) (F.χ₂ g₂ f₂) (F.F₂ γ)
                  (T'.comp₂ (F.F₂ β) (F.F₂ α)) (F.F₂ (S.comp₂ β α)) (F.χNat β α))
                (T'.id₃ a1))
              (B.assocInv (T'.comp₂ (T'.id₂ (F.F₁ h₂)) (F.χ₂ g₂ f₂)) mR a1))))
        s1)
    F.ωTgtNat γ β α = T'.vcomp₃
      (B.assocHom (F.F₂ (S.comp₂ γ (S.comp₂ β α))) (F.χ₂ h₁ (S.comp₁ g₁ f₁))
        (T'.vcomp₂ (T'.comp₂ (T'.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) a1))
      (T'.vcomp₃
        (T'.hcomp₃ (F.χNat γ (S.comp₂ β α))
          (T'.id₃ (T'.vcomp₂ (T'.comp₂ (T'.id₂ (F.F₁ h₁)) (F.χ₂ g₁ f₁)) a1)))
        s2) := rfl

/-- Polymorphic `GrayCategory` naturality of `grayOmegaLEquiv`. -/
def grayOmegaLNat (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {hg₁ hg₂ : G.Hom₁ b d} {hgf₁ hgf₂ : G.Hom₁ a d}
    {eHG₁ : S2Equiv (G.hom b d) (G.comp₁ h₁ g₁) hg₁}
    {eHG₂ : S2Equiv (G.hom b d) (G.comp₁ h₂ g₂) hg₂}
    {eHGF₁ : S2Equiv (G.hom a d) (G.comp₁ hg₁ f₁) hgf₁}
    {eHGF₂ : S2Equiv (G.hom a d) (G.comp₁ hg₂ f₂) hgf₂}
    {γ : G.Hom₂ h₁ h₂} {β : G.Hom₂ g₁ g₂} {α : G.Hom₂ f₁ f₂}
    {compGB : G.Hom₂ hg₁ hg₂} {compGBA : G.Hom₂ hgf₁ hgf₂}
    (NHG : S2EquivNat eHG₁ eHG₂ (G.interSrc γ β) compGB)
    (NHGF : S2EquivNat eHGF₁ eHGF₂ (G.interSrc compGB α) compGBA) :
    S2EquivNat (grayOmegaLEquiv G eHG₁ eHGF₁) (grayOmegaLEquiv G eHG₂ eHGF₂)
      (G.interSrc (G.interSrc γ β) α) compGBA :=
  (NHGF.comp (NHG.whiskerR_gray α)).rebind
    (congrArg ((G.hom a d).comp₁ eHGF₁.to) (G.interSrc_id_right eHG₁.to f₁)) rfl
    (congrArg ((G.hom a d).comp₁ eHGF₂.to) (G.interSrc_id_right eHG₂.to f₂)) rfl
    rfl rfl

/-- Polymorphic `GrayCategory` naturality of `grayOmegaREquiv`. -/
def grayOmegaRNat (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {gf₁ gf₂ : G.Hom₁ a c} {hgf₁ hgf₂ : G.Hom₁ a d}
    {eGF₁ : S2Equiv (G.hom a c) (G.comp₁ g₁ f₁) gf₁}
    {eGF₂ : S2Equiv (G.hom a c) (G.comp₁ g₂ f₂) gf₂}
    {eHGF₁ : S2Equiv (G.hom a d) (G.comp₁ h₁ gf₁) hgf₁}
    {eHGF₂ : S2Equiv (G.hom a d) (G.comp₁ h₂ gf₂) hgf₂}
    {γ : G.Hom₂ h₁ h₂} {β : G.Hom₂ g₁ g₂} {α : G.Hom₂ f₁ f₂}
    {compBA : G.Hom₂ gf₁ gf₂} {compGBA : G.Hom₂ hgf₁ hgf₂}
    (NGF : S2EquivNat eGF₁ eGF₂ (G.interSrc β α) compBA)
    (NHGF : S2EquivNat eHGF₁ eHGF₂ (G.interSrc γ compBA) compGBA) :
    S2EquivNat (grayOmegaREquiv G eGF₁ eHGF₁) (grayOmegaREquiv G eGF₂ eHGF₂)
      (G.interSrc γ (G.interSrc β α)) compGBA :=
  let C := G.hom a d
  (NHGF.comp (S2EquivNat.whiskerL_gray γ NGF)).rebind
    (congrArg (C.comp₁ eHGF₁.to)
      ((C.comp₁_id (G.interSrc ((G.hom c d).id₁ h₁) eGF₁.to)).trans
        (G.interSrc_id_left h₁ eGF₁.to))) rfl
    (congrArg (C.comp₁ eHGF₂.to)
      ((C.comp₁_id (G.interSrc ((G.hom c d).id₁ h₂) eGF₂.to)).trans
        (G.interSrc_id_left h₂ eGF₂.to))) rfl
    rfl rfl

private theorem s2EquivNat_rebind_natInv_rfl {C : Strict2Cat} {x₁ y₁ x₂ y₂ : C.Obj}
    {e₁ : S2Equiv C x₁ y₁} {e₂ : S2Equiv C x₂ y₂}
    {m : C.Hom x₁ x₂} {n : C.Hom y₁ y₂}
    (N : S2EquivNat e₁ e₂ m n)
    {to₁' : C.Hom x₁ y₁} {to₂' : C.Hom x₂ y₂}
    (hto₁ : to₁' = e₁.to) (hto₂ : to₂' = e₂.to) :
    (N.rebind hto₁ rfl hto₂ rfl rfl rfl).natInv = N.natInv := by
  simp only [S2EquivNat.rebind, S2Equiv.rebind, C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id]

/-- Polymorphic wrapper for `(grayOmegaLNat G NHG NHGF).natInv` so `st T` is never unfolded. -/
theorem grayOmegaLNat_natInv_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {hg₁ hg₂ : G.Hom₁ b d} {hgf₁ hgf₂ : G.Hom₁ a d}
    {eHG₁ : S2Equiv (G.hom b d) (G.comp₁ h₁ g₁) hg₁}
    {eHG₂ : S2Equiv (G.hom b d) (G.comp₁ h₂ g₂) hg₂}
    {eHGF₁ : S2Equiv (G.hom a d) (G.comp₁ hg₁ f₁) hgf₁}
    {eHGF₂ : S2Equiv (G.hom a d) (G.comp₁ hg₂ f₂) hgf₂}
    {γ : G.Hom₂ h₁ h₂} {β : G.Hom₂ g₁ g₂} {α : G.Hom₂ f₁ f₂}
    {compGB : G.Hom₂ hg₁ hg₂} {compGBA : G.Hom₂ hgf₁ hgf₂}
    (NHG : S2EquivNat eHG₁ eHG₂ (G.interSrc γ β) compGB)
    (NHGF : S2EquivNat eHGF₁ eHGF₂ (G.interSrc compGB α) compGBA)
    (mR : G.Hom₂ (G.comp₁ (G.comp₁ h₁ g₁) f₁) (G.comp₁ (G.comp₁ h₂ g₂) f₂))
    (hmEq : G.interSrc (G.interSrc γ β) α = mR)
    (Φ_hg : G.Hom₃ ((G.hom b d).comp₁ eHG₂.inv compGB) ((G.hom b d).comp₁ (G.interSrc γ β) eHG₁.inv))
    (hHG : NHG.natInv = Φ_hg)
    (Φ_hgf : G.Hom₃ ((G.hom a d).comp₁ eHGF₂.inv compGBA) ((G.hom a d).comp₁ (G.interSrc compGB α) eHGF₁.inv))
    (hHGF : NHGF.natInv = Φ_hgf)
    (h1 : (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerR₂ eHG₂.inv f₂) eHGF₂.inv) compGBA =
          (G.hom a d).comp₁ (G.whiskerR₂ eHG₂.inv f₂) ((G.hom a d).comp₁ eHGF₂.inv compGBA))
    (h2 : (G.hom a d).comp₁ (G.whiskerR₂ eHG₂.inv f₂) ((G.hom a d).comp₁ (G.interSrc compGB α) eHGF₁.inv) =
          (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerR₂ ((G.hom b d).comp₁ eHG₂.inv compGB) f₂) (G.whiskerL₂ hg₁ α)) eHGF₁.inv)
    (h3 : (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerR₂ ((G.hom b d).comp₁ (G.interSrc γ β) eHG₁.inv) f₂) (G.whiskerL₂ hg₁ α)) eHGF₁.inv =
          (G.hom a d).comp₁ (G.whiskerR₂ (G.interSrc γ β) f₂) ((G.hom a d).comp₁ (G.interSrc eHG₁.inv α) eHGF₁.inv))
    (h4 : (G.hom a d).comp₁ (G.whiskerR₂ (G.interSrc γ β) f₂) ((G.hom a d).comp₁ (G.interTgt eHG₁.inv α) eHGF₁.inv) =
          (G.hom a d).comp₁ mR ((G.hom a d).comp₁ (G.whiskerR₂ eHG₁.inv f₁) eHGF₁.inv)) :
    let C := G.hom a d
    let w₂ := G.whiskerR₂ eHG₂.inv f₂
    C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (grayOmegaLEquiv G eHG₁ eHGF₁).inv) hmEq))
      (grayOmegaLNat G NHG NHGF).natInv =
      C.vcomp (C.vcomp (C.eqToHom₂ h4) (C.hcomp (C.id₂ (G.whiskerR₂ (G.interSrc γ β) f₂)) (C.hcomp (G.inter eHG₁.inv α) (C.id₂ eHGF₁.inv))))
        (C.vcomp (C.vcomp (C.eqToHom₂ h3) (C.hcomp (C.hcomp (G.whiskerR₃ Φ_hg f₂) (C.id₂ (G.whiskerL₂ hg₁ α))) (C.id₂ eHGF₁.inv)))
          (C.vcomp (C.eqToHom₂ h2) (C.vcomp (C.hcomp (C.id₂ w₂) Φ_hgf) (C.eqToHom₂ h1)))) := by
  subst hHG; subst hHGF
  have hNat : (grayOmegaLNat G NHG NHGF).natInv = (NHGF.comp (NHG.whiskerR_gray α)).natInv :=
    s2EquivNat_rebind_natInv_rfl (NHGF.comp (NHG.whiskerR_gray α)) _ _
  rw [hNat]
  exact gray_omegaL_natInv_eq G eHG₁.inv eHG₂.inv eHGF₁.inv eHGF₂.inv γ β α compGB compGBA
    mR hmEq NHG.natInv NHGF.natInv h1 h2 h3 h4

/-- Polymorphic wrapper for `(grayOmegaRNat G NGF NHGF).natInv` so `st T` is never unfolded. -/
theorem grayOmegaRNat_natInv_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {gf₁ gf₂ : G.Hom₁ a c} {hgf₁ hgf₂ hgfL₁ hgfL₂ : G.Hom₁ a d}
    {eGF₁ : S2Equiv (G.hom a c) (G.comp₁ g₁ f₁) gf₁}
    {eGF₂ : S2Equiv (G.hom a c) (G.comp₁ g₂ f₂) gf₂}
    {eHGF₁ : S2Equiv (G.hom a d) (G.comp₁ h₁ gf₁) hgf₁}
    {eHGF₂ : S2Equiv (G.hom a d) (G.comp₁ h₂ gf₂) hgf₂}
    {a₁ : G.Hom₂ hgfL₁ hgf₁} {a₂ : G.Hom₂ hgfL₂ hgf₂}
    {γ : G.Hom₂ h₁ h₂} {β : G.Hom₂ g₁ g₂} {α : G.Hom₂ f₁ f₂}
    {compBA : G.Hom₂ gf₁ gf₂} {compGBA_R : G.Hom₂ hgf₁ hgf₂} {compGBA_L : G.Hom₂ hgfL₁ hgfL₂}
    (NGF : S2EquivNat eGF₁ eGF₂ (G.interSrc β α) compBA)
    (NHGF : S2EquivNat eHGF₁ eHGF₂ (G.interSrc γ compBA) compGBA_R)
    (Φ_gf : G.Hom₃ ((G.hom a c).comp₁ eGF₂.inv compBA) ((G.hom a c).comp₁ (G.interSrc β α) eGF₁.inv))
    (hGF : NGF.natInv = Φ_gf)
    (Φ_hgf : G.Hom₃ ((G.hom a d).comp₁ eHGF₂.inv compGBA_R) ((G.hom a d).comp₁ (G.interSrc γ compBA) eHGF₁.inv))
    (hHGF : NHGF.natInv = Φ_hgf)
    (natA : G.Hom₃ ((G.hom a d).comp₁ a₂ compGBA_L) ((G.hom a d).comp₁ compGBA_R a₁))
    (h1 : (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerL₂ h₂ eGF₂.inv) ((G.hom a d).comp₁ eHGF₂.inv a₂)) compGBA_L =
          (G.hom a d).comp₁ (G.whiskerL₂ h₂ eGF₂.inv) ((G.hom a d).comp₁ eHGF₂.inv ((G.hom a d).comp₁ a₂ compGBA_L)))
    (h2 : (G.hom a d).comp₁ (G.whiskerL₂ h₂ eGF₂.inv) ((G.hom a d).comp₁ eHGF₂.inv ((G.hom a d).comp₁ compGBA_R a₁)) =
          (G.hom a d).comp₁ (G.whiskerL₂ h₂ eGF₂.inv) ((G.hom a d).comp₁ ((G.hom a d).comp₁ eHGF₂.inv compGBA_R) a₁))
    (h3 : (G.hom a d).comp₁ (G.whiskerL₂ h₂ eGF₂.inv) ((G.hom a d).comp₁ ((G.hom a d).comp₁ (G.interSrc γ compBA) eHGF₁.inv) a₁) =
          (G.hom a d).comp₁ ((G.hom a d).comp₁ (G.whiskerL₂ h₂ eGF₂.inv) (G.whiskerR₂ γ gf₂)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ compBA) ((G.hom a d).comp₁ eHGF₁.inv a₁)))
    (h4 : (G.hom a d).comp₁ (G.interSrc γ eGF₂.inv) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ compBA) ((G.hom a d).comp₁ eHGF₁.inv a₁)) =
          (G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ eGF₂.inv compBA)) ((G.hom a d).comp₁ eHGF₁.inv a₁)))
    (h5 : (G.hom a d).comp₁ (G.whiskerR₂ γ (G.comp₁ g₂ f₂)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ ((G.hom a c).comp₁ (G.interSrc β α) eGF₁.inv)) ((G.hom a d).comp₁ eHGF₁.inv a₁)) =
          (G.hom a d).comp₁ (G.interSrc γ (G.interSrc β α)) ((G.hom a d).comp₁ (G.whiskerL₂ h₁ eGF₁.inv) ((G.hom a d).comp₁ eHGF₁.inv a₁))) :
    let C := G.hom a d
    let mR := G.interSrc γ (G.interSrc β α)
    let l₁ := G.whiskerL₂ h₁ eGF₁.inv; let l₂ := G.whiskerL₂ h₂ eGF₂.inv
    let eR₁ := grayOmegaREquiv G eGF₁ eHGF₁; let eR₂ := grayOmegaREquiv G eGF₂ eHGF₂
    let NR := grayOmegaRNat G NGF NHGF
    C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ mR) (C.assoc₁ l₁ eHGF₁.inv a₁)))
      (C.vcomp
        (C.vcomp (C.eqToHom₂ (C.assoc₁ mR eR₁.inv a₁))
          (C.vcomp (C.hcomp NR.natInv (C.id₂ a₁))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.inv compGBA_R a₁).symm)
              (C.vcomp (C.hcomp (C.id₂ eR₂.inv) natA)
                (C.eqToHom₂ (C.assoc₁ eR₂.inv a₂ compGBA_L))))))
        (C.eqToHom₂ (congrArg (fun x => C.comp₁ x compGBA_L) (C.assoc₁ l₂ eHGF₂.inv a₂).symm))) =
      C.vcomp (C.vcomp (C.eqToHom₂ h5) (C.hcomp (C.id₂ (G.whiskerR₂ γ (G.comp₁ g₂ f₂))) (C.hcomp (G.whiskerL₃ h₁ Φ_gf) (C.id₂ (C.comp₁ eHGF₁.inv a₁)))))
        (C.vcomp (C.vcomp (C.eqToHom₂ h4) (C.hcomp (G.interInv γ eGF₂.inv) (C.id₂ (C.comp₁ (G.whiskerL₂ h₁ compBA) (C.comp₁ eHGF₁.inv a₁)))))
          (C.vcomp (C.vcomp (C.eqToHom₂ h3) (C.hcomp (C.id₂ l₂) (C.hcomp Φ_hgf (C.id₂ a₁))))
            (C.vcomp (C.eqToHom₂ h2) (C.vcomp (C.hcomp (C.id₂ l₂) (C.hcomp (C.id₂ eHGF₂.inv) natA)) (C.eqToHom₂ h1))))) := by
  subst hGF; subst hHGF
  intro C mR l₁ l₂ eR₁ eR₂ NR
  have hNat : NR.natInv = (NHGF.comp (S2EquivNat.whiskerL_gray γ NGF)).natInv :=
    s2EquivNat_rebind_natInv_rfl (NHGF.comp (S2EquivNat.whiskerL_gray γ NGF)) _ _
  rw [hNat]
  exact gray_omegaR_natInv_eq G eGF₁.inv eGF₂.inv eHGF₁.inv eHGF₂.inv a₁ a₂ γ β α
    compBA compGBA_R compGBA_L NGF.natInv NHGF.natInv natA natA rfl h1 h2 h3 h4 h5

/-- Polymorphic wrapper for `(grayOmegaLNat G NHG NHGF).natTo` so `st T` is never unfolded. -/
theorem grayOmegaLNat_srcNat_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {hg₁ hg₂ : G.Hom₁ b d} {hgfL₁ hgfL₂ hgfR₁ hgfR₂ : G.Hom₁ a d}
    {eHG₁ : S2Equiv (G.hom b d) (G.comp₁ h₁ g₁) hg₁}
    {eHG₂ : S2Equiv (G.hom b d) (G.comp₁ h₂ g₂) hg₂}
    {eHGF₁ : S2Equiv (G.hom a d) (G.comp₁ hg₁ f₁) hgfL₁}
    {eHGF₂ : S2Equiv (G.hom a d) (G.comp₁ hg₂ f₂) hgfL₂}
    (a₁ : G.Hom₂ hgfL₁ hgfR₁) (a₂ : G.Hom₂ hgfL₂ hgfR₂)
    {γ : G.Hom₂ h₁ h₂} {β : G.Hom₂ g₁ g₂} {α : G.Hom₂ f₁ f₂}
    {compGB : G.Hom₂ hg₁ hg₂} {compGBA_L : G.Hom₂ hgfL₁ hgfL₂} {compGBA_R : G.Hom₂ hgfR₁ hgfR₂}
    (NHG : S2EquivNat eHG₁ eHG₂ (G.interSrc γ β) compGB)
    (NHGF : S2EquivNat eHGF₁ eHGF₂ (G.interSrc compGB α) compGBA_L)
    (natA : G.Hom₃ ((G.hom a d).comp₁ a₂ compGBA_L) ((G.hom a d).comp₁ compGBA_R a₁)) :
    let C := G.hom a d
    let T' := G.toGPSTricategory
    let B := T'.hom a d
    let eL₁ := grayOmegaLEquiv G eHG₁ eHGF₁; let eL₂ := grayOmegaLEquiv G eHG₂ eHGF₂
    let mL := G.interSrc (G.interSrc γ β) α
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ a₂)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ eHGF₂.to)
            (T'.comp2NatR eHG₁.to eHG₂.to (G.interSrc γ β) compGB α NHG.natTo))
          (B.assocHom eHGF₂.to (T'.comp₂ eHG₂.to (T'.id₂ f₂)) mL)))
      (B.assocHom a₂ eL₂.to mL)
    let s2 := T'.vcomp₃
      (B.assocInv a₂ compGBA_L eL₁.to)
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ a₂)
          (T'.vcomp₃
            (B.assocHom compGBA_L eHGF₁.to (T'.comp₂ eHG₁.to (T'.id₂ f₁)))
            (T'.vcomp₃
              (T'.hcomp₃ NHGF.natTo (T'.id₃ (T'.comp₂ eHG₁.to (T'.id₂ f₁))))
              (B.assocInv eHGF₂.to (T'.comp₂ compGB α) (T'.comp₂ eHG₁.to (T'.id₂ f₁))))))
        s1)
    C.vcomp (C.eqToHom₂ (C.assoc₁ compGBA_R a₁ eL₁.to))
      (C.vcomp (C.hcomp natA (C.id₂ eL₁.to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ a₂ compGBA_L eL₁.to).symm)
          (C.vcomp (C.hcomp (C.id₂ a₂) (grayOmegaLNat G NHG NHGF).natTo)
            (C.eqToHom₂ (C.assoc₁ a₂ eL₂.to mL))))) =
      T'.vcomp₃ (B.assocHom compGBA_R a₁ eL₁.to) (T'.vcomp₃ (T'.hcomp₃ natA (T'.id₃ eL₁.to)) s2) :=
  gray_omega_srcNat_eq G eHG₁.to eHG₂.to eHGF₁.to eHGF₂.to a₁ a₂ γ β α
    compGB compGBA_L compGBA_R NHG.natTo NHGF.natTo natA natA rfl

/-- Polymorphic wrapper for `(NHGF.comp (S2EquivNat.whiskerL_gray γ NGF)).natTo` matching `ωTgtNat`. -/
theorem grayOmegaRNat_hcomp_eq (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {gf₁ gf₂ : G.Hom₁ a c} {hgfR₁ hgfR₂ : G.Hom₁ a d}
    {eGF₁ : S2Equiv (G.hom a c) (G.comp₁ g₁ f₁) gf₁}
    {eGF₂ : S2Equiv (G.hom a c) (G.comp₁ g₂ f₂) gf₂}
    {eHGF₁ : S2Equiv (G.hom a d) (G.comp₁ h₁ gf₁) hgfR₁}
    {eHGF₂ : S2Equiv (G.hom a d) (G.comp₁ h₂ gf₂) hgfR₂}
    {γ : G.Hom₂ h₁ h₂} {β : G.Hom₂ g₁ g₂} {α : G.Hom₂ f₁ f₂}
    {compBA : G.Hom₂ gf₁ gf₂} {compGBA_R : G.Hom₂ hgfR₁ hgfR₂}
    (NGF : S2EquivNat eGF₁ eGF₂ (G.interSrc β α) compBA)
    (NHGF : S2EquivNat eHGF₁ eHGF₂ (G.interSrc γ compBA) compGBA_R)
    (hAssocEq : (G.hom a d).comp₁ ((G.toGPSTricategory).assoc₂ h₂ g₂ f₂) (G.interSrc (G.interSrc γ β) α) =
      (G.hom a d).comp₁ (G.interSrc γ (G.interSrc β α)) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁))
    (assocNat : (G.hom a d).Hom2
      ((G.hom a d).comp₁ ((G.toGPSTricategory).assoc₂ h₂ g₂ f₂) (G.interSrc (G.interSrc γ β) α))
      ((G.hom a d).comp₁ (G.interSrc γ (G.interSrc β α)) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁)))
    (hAssocNat : assocNat = (G.hom a d).eqToHom₂ hAssocEq)
    (hPre : (G.hom a d).comp₁ ((G.hom a d).comp₁ eHGF₂.to ((G.hom a d).comp₁ (G.interSrc ((G.hom c d).id₁ h₂) eGF₂.to) ((G.toGPSTricategory).assoc₂ h₂ g₂ f₂))) (G.interSrc (G.interSrc γ β) α) =
      (G.hom a d).comp₁ ((G.hom a d).comp₁ ((G.hom a d).comp₁ eHGF₂.to (G.whiskerL₂ h₂ eGF₂.to)) (G.interSrc γ (G.interSrc β α))) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁))
    (hPost : (G.hom a d).comp₁ ((G.hom a d).comp₁ compGBA_R ((G.hom a d).comp₁ eHGF₁.to (G.whiskerL₂ h₁ eGF₁.to))) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁) =
      (G.hom a d).comp₁ compGBA_R ((G.hom a d).comp₁ eHGF₁.to ((G.hom a d).comp₁ (G.interSrc ((G.hom c d).id₁ h₁) eGF₁.to) ((G.toGPSTricategory).assoc₂ h₁ g₁ f₁)))) :
    let C := G.hom a d
    let T' := G.toGPSTricategory
    let B := T'.hom a d
    let mL := G.interSrc (G.interSrc γ β) α
    let mR := G.interSrc γ (G.interSrc β α)
    let a1 := T'.assoc₂ h₁ g₁ f₁; let a2 := T'.assoc₂ h₂ g₂ f₂
    let s1 := T'.vcomp₃
      (T'.hcomp₃ (T'.id₃ eHGF₂.to)
        (T'.vcomp₃
          (T'.hcomp₃ (T'.id₃ (T'.comp₂ (T'.id₂ h₂) eGF₂.to)) assocNat)
          (B.assocHom (T'.comp₂ (T'.id₂ h₂) eGF₂.to) a2 mL)))
      (B.assocHom eHGF₂.to (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₂) eGF₂.to) a2) mL)
    let s2 := T'.vcomp₃
      (B.assocInv eHGF₂.to (T'.comp₂ γ compBA) (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₁) eGF₁.to) a1))
      (T'.vcomp₃
        (T'.hcomp₃ (T'.id₃ eHGF₂.to)
          (T'.vcomp₃
            (B.assocHom (T'.comp₂ γ compBA) (T'.comp₂ (T'.id₂ h₁) eGF₁.to) a1)
            (T'.vcomp₃
              (T'.hcomp₃ (T'.comp2NatL eGF₁.to eGF₂.to γ (G.interSrc β α) compBA NGF.natTo) (T'.id₃ a1))
              (B.assocInv (T'.comp₂ (T'.id₂ h₂) eGF₂.to) mR a1))))
        s1)
    C.vcomp (C.eqToHom₂ hPost)
      (C.vcomp (C.hcomp (NHGF.comp (S2EquivNat.whiskerL_gray γ NGF)).natTo (C.id₂ a1))
        (C.eqToHom₂ hPre)) =
      T'.vcomp₃ (B.assocHom compGBA_R eHGF₁.to (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₁) eGF₁.to) a1))
        (T'.vcomp₃ (T'.hcomp₃ NHGF.natTo (T'.id₃ (T'.vcomp₂ (T'.comp₂ (T'.id₂ h₁) eGF₁.to) a1))) s2) :=
  gray_omega_tgtNat_eq G eGF₁.to eGF₂.to eHGF₁.to eHGF₂.to γ β α compBA compGBA_R
    NGF.natTo NHGF.natTo hAssocEq assocNat hAssocNat hPre hPost

/-- Polymorphic wrapper around `s2_rebind_hcomp_id` for `(grayOmegaRNat G NGF NHGF).natTo`. -/
theorem grayOmegaRNat_strip_id (G : GrayCategory) {a b c d : G.Obj}
    {h₁ h₂ : G.Hom₁ c d} {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {gf₁ gf₂ : G.Hom₁ a c} {hgfR₁ hgfR₂ : G.Hom₁ a d}
    {eGF₁ : S2Equiv (G.hom a c) (G.comp₁ g₁ f₁) gf₁}
    {eGF₂ : S2Equiv (G.hom a c) (G.comp₁ g₂ f₂) gf₂}
    {eHGF₁ : S2Equiv (G.hom a d) (G.comp₁ h₁ gf₁) hgfR₁}
    {eHGF₂ : S2Equiv (G.hom a d) (G.comp₁ h₂ gf₂) hgfR₂}
    {γ : G.Hom₂ h₁ h₂} {β : G.Hom₂ g₁ g₂} {α : G.Hom₂ f₁ f₂}
    {compBA : G.Hom₂ gf₁ gf₂} {compGBA_R : G.Hom₂ hgfR₁ hgfR₂}
    (NGF : S2EquivNat eGF₁ eGF₂ (G.interSrc β α) compBA)
    (NHGF : S2EquivNat eHGF₁ eHGF₂ (G.interSrc γ compBA) compGBA_R)
    (mL : G.Hom₂ (G.comp₁ h₁ (G.comp₁ g₁ f₁)) (G.comp₁ h₂ (G.comp₁ g₂ f₂)))
    (hm : mL = G.interSrc γ (G.interSrc β α)) :
    let C := G.hom a d
    let hto₁ : (grayOmegaREquiv G eGF₁ eHGF₁).to = C.comp₁ eHGF₁.to (G.whiskerL₂ h₁ eGF₁.to) :=
      congrArg (C.comp₁ eHGF₁.to)
        ((C.comp₁_id (G.interSrc ((G.hom c d).id₁ h₁) eGF₁.to)).trans
          (G.interSrc_id_left h₁ eGF₁.to))
    let hto₂ : (grayOmegaREquiv G eGF₂ eHGF₂).to = C.comp₁ eHGF₂.to (G.whiskerL₂ h₂ eGF₂.to) :=
      congrArg (C.comp₁ eHGF₂.to)
        ((C.comp₁_id (G.interSrc ((G.hom c d).id₁ h₂) eGF₂.to)).trans
          (G.interSrc_id_left h₂ eGF₂.to))
    let h1 : C.comp₁ (grayOmegaREquiv G eGF₂ eHGF₂).to mL =
        C.comp₁ (C.comp₁ (C.comp₁ eHGF₂.to (G.whiskerL₂ h₂ eGF₂.to)) (G.interSrc γ (G.interSrc β α)))
          (C.id₁ (G.comp₁ h₁ (G.comp₁ g₁ f₁))) :=
      (congr (congrArg C.comp₁ hto₂) hm).trans (C.comp₁_id _).symm
    let h2 : C.comp₁ (C.comp₁ compGBA_R (C.comp₁ eHGF₁.to (G.whiskerL₂ h₁ eGF₁.to)))
          (C.id₁ (G.comp₁ h₁ (G.comp₁ g₁ f₁))) =
        C.comp₁ compGBA_R (grayOmegaREquiv G eGF₁ eHGF₁).to :=
      (C.comp₁_id _).trans (congrArg (C.comp₁ compGBA_R) hto₁.symm)
    C.vcomp (C.eqToHom₂ h2)
      (C.vcomp (C.hcomp (NHGF.comp (S2EquivNat.whiskerL_gray γ NGF)).natTo
          (C.id₂ (C.id₁ (G.comp₁ h₁ (G.comp₁ g₁ f₁)))))
        (C.eqToHom₂ h1)) =
      C.vcomp (grayOmegaRNat G NGF NHGF).natTo
        (C.eqToHom₂ (congrArg (C.comp₁ (grayOmegaREquiv G eGF₂ eHGF₂).to) hm)) := by
  intro C hto₁ hto₂ h1 h2
  exact s2_rebind_hcomp_id (C := C)
    (NHGF.comp (S2EquivNat.whiskerL_gray γ NGF)).natTo hto₁ hto₂ hm h1 h2

/-- Polymorphic `Strict2Cat` assembly of `ω_nat` via `s2MateLR_nat_gps`, avoiding `whnf` blowup at `st T`. -/
private theorem s2_omega_nat_via_mate {C : Strict2Cat}
    {x₁ y₁ z₁ x₂ y₂ z₂ : C.Obj}
    {eL₁ : S2Equiv C x₁ y₁} {eL₂ : S2Equiv C x₂ y₂}
    {eR₁ : S2Equiv C x₁ z₁} {eR₂ : S2Equiv C x₂ z₂}
    {mL mR : C.Hom x₁ x₂} (hm : mL = mR)
    {n : C.Hom y₁ y₂} {p : C.Hom z₁ z₂}
    (NL : S2EquivNat eL₁ eL₂ mL n) (NR : S2EquivNat eR₁ eR₂ mR p)
    {a₁ : C.Hom y₁ z₁} {a₂ : C.Hom y₂ z₂}
    (natA : C.Hom2 (C.comp₁ a₂ n) (C.comp₁ p a₁))
    (φ₁Inv : C.Hom2 (C.comp₁ eR₁.inv a₁) eL₁.inv)
    (φ₂Inv : C.Hom2 (C.comp₁ eR₂.inv a₂) eL₂.inv)
    (hφ_nat : C.vcomp (C.hcomp (C.id₂ mR) φ₁Inv)
        (C.vcomp (C.eqToHom₂ (C.assoc₁ mR eR₁.inv a₁))
          (C.vcomp (C.hcomp NR.natInv (C.id₂ a₁))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.inv p a₁).symm)
              (C.vcomp (C.hcomp (C.id₂ eR₂.inv) natA)
                (C.eqToHom₂ (C.assoc₁ eR₂.inv a₂ n)))))) =
      C.vcomp (C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x eL₁.inv) hm)) NL.natInv)
        (C.hcomp φ₂Inv (C.id₂ n)))
    {ω₁ : C.Hom2 (C.comp₁ a₁ eL₁.to) eR₁.to}
    {ω₂ : C.Hom2 (C.comp₁ a₂ eL₂.to) eR₂.to}
    (hω₁ : ω₁ = s2MateLR eL₁ eR₁ a₁ φ₁Inv)
    (hω₂ : ω₂ = s2MateLR eL₂ eR₂ a₂ φ₂Inv)
    {srcNat : C.Hom2 (C.comp₁ (C.comp₁ a₂ eL₂.to) mL) (C.comp₁ p (C.comp₁ a₁ eL₁.to))}
    {tgtNat : C.Hom2 (C.comp₁ eR₂.to mL) (C.comp₁ p eR₁.to)}
    (hSrc : C.vcomp (C.eqToHom₂ (C.assoc₁ p a₁ eL₁.to))
      (C.vcomp (C.hcomp natA (C.id₂ eL₁.to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ a₂ n eL₁.to).symm)
          (C.vcomp (C.hcomp (C.id₂ a₂) NL.natTo)
            (C.eqToHom₂ (C.assoc₁ a₂ eL₂.to mL))))) = srcNat)
    (hTgt : C.vcomp NR.natTo (C.eqToHom₂ (congrArg (C.comp₁ eR₂.to) hm)) = tgtNat) :
    C.vcomp (C.hcomp (C.id₂ p) ω₁) srcNat =
      C.vcomp tgtNat (C.hcomp ω₂ (C.id₂ mL)) := by
  subst hω₁; subst hω₂; subst hSrc; subst hTgt
  exact s2MateLR_nat_gps hm NL NR natA φ₁Inv φ₂Inv hφ_nat

private def yonedaCompEquivNat (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    S2EquivNat
      (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a b c) (g₁, f₁))
      (S2Equiv.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a b c) (g₂, f₂))
      ((st T).interSrc ((yonedaTrihomData T).F₂ β) ((yonedaTrihomData T).F₂ α))
      ((yonedaTrihomData T).F₂ (T.comp₂ β α)) :=
  S2EquivNat.ofPsNatAdjEquiv ((yonedaTrihomData T).χ a b c) (a := (g₁, f₁)) (b := (g₂, f₂)) (β, α)

private def yonedaωLNat (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    S2EquivNat (yonedaωLEquiv T h₁ g₁ f₁) (yonedaωLEquiv T h₂ g₂ f₂)
      ((st T).interSrc ((st T).interSrc ((yonedaTrihomData T).F₂ γ) ((yonedaTrihomData T).F₂ β)) ((yonedaTrihomData T).F₂ α))
      ((yonedaTrihomData T).F₂ (T.comp₂ (T.comp₂ γ β) α)) :=
  grayOmegaLNat (st T) (yonedaCompEquivNat T γ β) (yonedaCompEquivNat T (T.comp₂ γ β) α)

private def yonedaωRNat (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    S2EquivNat (yonedaωREquiv T h₁ g₁ f₁) (yonedaωREquiv T h₂ g₂ f₂)
      ((st T).interSrc ((yonedaTrihomData T).F₂ γ) ((st T).interSrc ((yonedaTrihomData T).F₂ β) ((yonedaTrihomData T).F₂ α)))
      ((yonedaTrihomData T).F₂ (T.comp₂ γ (T.comp₂ β α))) :=
  grayOmegaRNat (st T) (yonedaCompEquivNat T β α) (yonedaCompEquivNat T γ (T.comp₂ β α))

private theorem yonedaω_hSrcInv (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let G := st T; let C := G.hom a d; let F := yonedaTrihomData T
    let hm : G.interSrc (G.interSrc (F.F₂ γ) (F.F₂ β)) (F.F₂ α) =
        G.interSrc (F.F₂ γ) (G.interSrc (F.F₂ β) (F.F₂ α)) :=
      st_interSrc_assoc T (F.F₂ γ) (F.F₂ β) (F.F₂ α)
    C.vcomp (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (yonedaωLEquiv T h₁ g₁ f₁).inv) hm))
      (yonedaωLNat T γ β α).natInv = ωFwdSrcNat T γ β α := by
  intro G C F hm
  exact grayOmegaLNat_natInv_eq G
    (yonedaCompEquivNat T γ β) (yonedaCompEquivNat T (T.comp₂ γ β) α)
    (ωFwdU3 T γ β α) hm
    (yonedaCompNatHom' T γ β) (yonedaCompNatHom_eq_prime T γ β)
    (yonedaCompNatHom' T (T.comp₂ γ β) α) (yonedaCompNatHom_eq_prime T (T.comp₂ γ β) α)
    _ _ _ _

private theorem yonedaω_hTgtInv (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let G := st T; let C := G.hom a d; let F := yonedaTrihomData T
    let mR := ωFwdU3 T γ β α
    let l₁ := G.whiskerL₂ (F.F₁ h₁) (S2Equiv.ofPsNatAdjEquiv (F.χ a b c) (g₁, f₁)).inv
    let l₂ := G.whiskerL₂ (F.F₁ h₂) (S2Equiv.ofPsNatAdjEquiv (F.χ a b c) (g₂, f₂)).inv
    let eR₁ := yonedaωREquiv T h₁ g₁ f₁
    let eR₂ := yonedaωREquiv T h₂ g₂ f₂
    let b₁ := (S2Equiv.ofPsNatAdjEquiv (F.χ a c d) (h₁, T.comp₁ g₁ f₁)).inv
    let b₂ := (S2Equiv.ofPsNatAdjEquiv (F.χ a c d) (h₂, T.comp₁ g₂ f₂)).inv
    C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ mR) (C.assoc₁ l₁ b₁ (F.F₂ (T.assoc₂ h₁ g₁ f₁)))))
      (C.vcomp
        (C.vcomp (C.eqToHom₂ (C.assoc₁ mR eR₁.inv (F.F₂ (T.assoc₂ h₁ g₁ f₁))))
          (C.vcomp (C.hcomp (yonedaωRNat T γ β α).natInv (C.id₂ (F.F₂ (T.assoc₂ h₁ g₁ f₁))))
            (C.vcomp (C.eqToHom₂ (C.assoc₁ eR₂.inv (F.F₂ (T.comp₂ γ (T.comp₂ β α))) (F.F₂ (T.assoc₂ h₁ g₁ f₁))).symm)
              (C.vcomp (C.hcomp (C.id₂ eR₂.inv) (F.assocSFNat γ β α))
                (C.eqToHom₂ (C.assoc₁ eR₂.inv (F.F₂ (T.assoc₂ h₂ g₂ f₂)) (F.F₂ (T.comp₂ (T.comp₂ γ β) α))))))))
        (C.eqToHom₂ (congrArg (fun x => C.comp₁ x (F.F₂ (T.comp₂ (T.comp₂ γ β) α))) (C.assoc₁ l₂ b₂ (F.F₂ (T.assoc₂ h₂ g₂ f₂))).symm))) =
    ωFwdTgtNat T γ β α := by
  intro G C F
  exact grayOmegaRNat_natInv_eq G
    (yonedaCompEquivNat T β α) (yonedaCompEquivNat T γ (T.comp₂ β α))
    (yonedaCompNatHom' T β α) (yonedaCompNatHom_eq_prime T β α)
    (yonedaCompNatHom' T γ (T.comp₂ β α)) (yonedaCompNatHom_eq_prime T γ (T.comp₂ β α))
    (F.assocSFNat γ β α) _ _ _ _ _

private theorem yonedaω_hSrcEq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let G := st T; let C := G.hom a d; let F := yonedaTrihomData T
    let eL₁ := yonedaωLEquiv T h₁ g₁ f₁
    let eL₂ := yonedaωLEquiv T h₂ g₂ f₂
    let mL := G.interSrc (G.interSrc (F.F₂ γ) (F.F₂ β)) (F.F₂ α)
    C.vcomp (C.eqToHom₂ (C.assoc₁ (F.F₂ (T.comp₂ γ (T.comp₂ β α))) (F.F₂ (T.assoc₂ h₁ g₁ f₁)) eL₁.to))
      (C.vcomp (C.hcomp (F.assocSFNat γ β α) (C.id₂ eL₁.to))
        (C.vcomp (C.eqToHom₂ (C.assoc₁ (F.F₂ (T.assoc₂ h₂ g₂ f₂)) (F.F₂ (T.comp₂ (T.comp₂ γ β) α)) eL₁.to).symm)
          (C.vcomp (C.hcomp (C.id₂ (F.F₂ (T.assoc₂ h₂ g₂ f₂))) (yonedaωLNat T γ β α).natTo)
            (C.eqToHom₂ (C.assoc₁ (F.F₂ (T.assoc₂ h₂ g₂ f₂)) eL₂.to mL))))) =
      F.ωSrcNat γ β α := by
  intro G C F eL₁ eL₂ mL
  exact (grayOmegaLNat_srcNat_eq G
    (F.F₂ (T.assoc₂ h₁ g₁ f₁)) (F.F₂ (T.assoc₂ h₂ g₂ f₂))
    (yonedaCompEquivNat T γ β) (yonedaCompEquivNat T (T.comp₂ γ β) α)
    (F.assocSFNat γ β α)).trans (gray_trihom_ωSrcNat_eq T G F γ β α).symm

private theorem yonedaω_hTgtFull (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let G := st T; let C := G.hom a d; let F := yonedaTrihomData T
    let eR₂ := yonedaωREquiv T h₂ g₂ f₂
    let hm : G.interSrc (G.interSrc (F.F₂ γ) (F.F₂ β)) (F.F₂ α) =
        G.interSrc (F.F₂ γ) (G.interSrc (F.F₂ β) (F.F₂ α)) :=
      st_interSrc_assoc T (F.F₂ γ) (F.F₂ β) (F.F₂ α)
    C.vcomp (yonedaωRNat T γ β α).natTo (C.eqToHom₂ (congrArg (C.comp₁ eR₂.to) hm)) =
      F.ωTgtNat γ β α := by
  intro G C F eR₂ hm
  let T' := G.toGPSTricategory
  let mL := G.interSrc (G.interSrc (F.F₂ γ) (F.F₂ β)) (F.F₂ α)
  have hTgtStrip := grayOmegaRNat_strip_id G
    (yonedaCompEquivNat T β α) (yonedaCompEquivNat T γ (T.comp₂ β α)) mL hm
  have hTgtEq := grayOmegaRNat_hcomp_eq G
    (yonedaCompEquivNat T β α) (yonedaCompEquivNat T γ (T.comp₂ β α))
    (G.assoc_homEq (F.F₂ γ) (F.F₂ β) (F.F₂ α))
    (((T'.assoc a b c d).toFun.natHom (a := ((F.F₁ h₁, F.F₁ g₁), F.F₁ f₁)) (b := ((F.F₁ h₂, F.F₁ g₂), F.F₁ f₂)) ((F.F₂ γ, F.F₂ β), F.F₂ α)))
    (gray_assocNat_eq G (F.F₂ γ) (F.F₂ β) (F.F₂ α))
    ((congr (congrArg C.comp₁ (congrArg (C.comp₁ (F.χ₂ h₂ (T.comp₁ g₂ f₂))) ((C.comp₁_id _).trans (G.interSrc_id_left (F.F₁ h₂) (F.χ₂ g₂ f₂))))) hm).trans (C.comp₁_id _).symm)
    ((C.comp₁_id _).trans (congrArg (C.comp₁ (F.F₂ (T.comp₂ γ (T.comp₂ β α)))) (congrArg (C.comp₁ (F.χ₂ h₁ (T.comp₁ g₁ f₁))) ((C.comp₁_id _).trans (G.interSrc_id_left (F.F₁ h₁) (F.χ₂ g₁ f₁)))).symm))
  refine hTgtStrip.symm.trans (hTgtEq.trans ?_)
  exact (gray_trihom_ωTgtNat_eq T G F γ β α).symm

theorem yonedaω_nat (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    let T' := GrayCategory.toGPSTricategory (st T)
    let F := yonedaTrihomData T
    T'.vcomp₃ (T'.hcomp₃ (T'.id₃ (F.F₂ (T.comp₂ γ (T.comp₂ β α)))) (yonedaωHom T h₁ g₁ f₁))
        (F.ωSrcNat γ β α) =
      T'.vcomp₃ (F.ωTgtNat γ β α)
        (T'.hcomp₃ (yonedaωHom T h₂ g₂ f₂)
          (T'.id₃ (T'.comp₂ (T'.comp₂ (F.F₂ γ) (F.F₂ β)) (F.F₂ α)))) := by
  let G := st T; let C := G.hom a d; let F := yonedaTrihomData T
  have hm : G.interSrc (G.interSrc (F.F₂ γ) (F.F₂ β)) (F.F₂ α) =
      G.interSrc (F.F₂ γ) (G.interSrc (F.F₂ β) (F.F₂ α)) :=
    st_interSrc_assoc T (F.F₂ γ) (F.F₂ β) (F.F₂ α)
  have hφ_nat := s2_omega_fwd_bridge (C := C) hm (ωFwdInv T h₁ g₁ f₁) (ωFwdInv T h₂ g₂ f₂)
    _ (ωFwdTgtNat T γ β α) (yonedaωLNat T γ β α).natInv (ωFwdSrcNat T γ β α)
    (yonedaω_hTgtInv T γ β α) (yonedaω_hSrcInv T γ β α) (ωFwdInv_nat T γ β α)
  have hω₁ : yonedaωHom T h₁ g₁ f₁ =
      s2MateLR (yonedaωLEquiv T h₁ g₁ f₁) (yonedaωREquiv T h₁ g₁ f₁) (F.F₂ (T.assoc₂ h₁ g₁ f₁))
        (C.vcomp (ωFwdInv T h₁ g₁ f₁) (C.eqToHom₂ (C.assoc₁ _ _ _))) := rfl
  have hω₂ : yonedaωHom T h₂ g₂ f₂ =
      s2MateLR (yonedaωLEquiv T h₂ g₂ f₂) (yonedaωREquiv T h₂ g₂ f₂) (F.F₂ (T.assoc₂ h₂ g₂ f₂))
        (C.vcomp (ωFwdInv T h₂ g₂ f₂) (C.eqToHom₂ (C.assoc₁ _ _ _))) := rfl
  have hFinal := s2_omega_nat_via_mate (C := C) hm (yonedaωLNat T γ β α) (yonedaωRNat T γ β α)
    (F.assocSFNat γ β α)
    (C.vcomp (ωFwdInv T h₁ g₁ f₁) (C.eqToHom₂ (C.assoc₁ _ _ _)))
    (C.vcomp (ωFwdInv T h₂ g₂ f₂) (C.eqToHom₂ (C.assoc₁ _ _ _)))
    hφ_nat hω₁ hω₂
    (yonedaω_hSrcEq T γ β α) (yonedaω_hTgtFull T γ β α)
  dsimp only [GrayCategory.toGPSTricategory, GrayCategory.toGPSTricategoryData,
    GrayCategory.toGPSTricategoryPre, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.id₃, GPSTricategoryData.comp₂, Bicategory.ofStrict2Cat]
  exact hFinal

/-- The pre-trihomomorphism `T → st T` with all three invertible coherence modifications
`(ω, γ, δ)` and their modification naturality laws. -/
def yonedaTrihomPre (T : GPSTricategory) :
    TrihomomorphismPre T (GrayCategory.toGPSTricategory (st T)) where
  toTrihomomorphismData := yonedaTrihomData T
  ωHom := fun h g f => yonedaωHom T h g f
  ωInv := fun h g f => yonedaωInv T h g f
  ω_inv_hom := fun h g f => yonedaω_inv_hom T h g f
  ω_hom_inv := fun h g f => yonedaω_hom_inv T h g f
  ω_nat := fun γ β α => yonedaω_nat T γ β α
  γHom := fun f => yonedaγHom T f
  γInv := fun f => yonedaγInv T f
  γ_inv_hom := fun f => yonedaγ_inv_hom T f
  γ_hom_inv := fun f => yonedaγ_hom_inv T f
  γ_nat := fun α => yonedaγ_nat T α
  δHom := fun f => yonedaδHom T f
  δInv := fun f => yonedaδInv T f
  δ_inv_hom := fun f => yonedaδ_inv_hom T f
  δ_hom_inv := fun f => yonedaδ_hom_inv T f
  δ_nat := fun α => yonedaδ_nat T α

end YonedaModsNat

end TriDHTT
