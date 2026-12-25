import TriDHTT.Coherence.GPSCoherenceCohEnd
import TriDHTT.Coherence.GPSCoherencePre

set_option autoImplicit false

namespace TriDHTT

/-! ## Yoneda Unmating & Middle-Unit Coherence (`yoneda_unit_coh`) -/

section YonedaUnitCoherence

private theorem s2UnmateNat_of_s2MateR_ofEq {C : Strict2Cat} {x y : C.Obj}
    (eL : S2AdjEquiv C x y) (h : x = x) {p : C.Hom y x}
    (α : C.Hom2 p eL.inv) :
    s2UnmateNat eL.toS2Equiv (S2AdjEquiv.ofEq C h).toS2Equiv
      (C.vcomp (C.eqToHom₂ (C.comp₁_id (C.eqToHom₁ h)).symm) (s2MateR eL.toS2Equiv α)) =
    C.vcomp (C.eqToHom₂ (C.id_comp₁ eL.inv).symm)
      (C.vcomp α (C.eqToHom₂ (C.id_comp₁ p))) := by
  cases h
  exact s2UnmateNat_of_s2MateR eL α

private theorem s2UnmateNat_of_s2MateLR_rebind2 {C : Strict2Cat} {x y z : C.Obj}
    (eL : S2AdjEquiv C x y) (e0 : S2AdjEquiv C x z)
    (h : x = x) {to1 to2 : C.Hom x z} (hto1 : to1 = e0.to) (hto2 : to2 = e0.to)
    {p : C.Hom y z}
    (α : C.Hom2 (C.comp₁ e0.inv p) eL.inv) :
    s2UnmateNat eL.toS2Equiv (e0.rebind hto1 rfl).toS2Equiv
      (C.vcomp (C.eqToHom₂ (show (e0.rebind hto2 rfl).to = C.comp₁ (e0.rebind hto1 rfl).to (C.eqToHom₁ h) by
        cases h; exact hto2.trans (hto1.symm.trans (C.comp₁_id to1).symm)))
        (s2MateLR eL.toS2Equiv (e0.rebind hto2 rfl).toS2Equiv p α)) =
    C.vcomp (C.eqToHom₂ (show C.comp₁ (C.eqToHom₁ h) eL.inv = eL.inv by
      cases h; exact C.id_comp₁ eL.inv).symm) α := by
  cases h; cases hto1; cases hto2
  exact s2UnmateNat_of_s2MateLR eL (e0.rebind rfl rfl) α

/-- Unmating `(yonedaTrihomPre T).δHom g` yields `δFwdInv T g` up to `eqToHom₂`. -/
theorem yonedaδHom_unmate (T : GPSTricategory) {b c : T.Obj} (g : T.Hom₁ b c) :
    s2UnmateNat
        (grayDeltaAdjEquiv (st T) (trihomIotaAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData b)
          (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData g (T.id₁ b))).toS2Equiv
        (S2AdjEquiv.ofEq ((st T).hom b c) ((st T).comp₁_id ((yonedaTrihomPre T).F₁ g))).toS2Equiv
        (((st T).hom b c).vcomp
          (((st T).hom b c).eqToHom₂
            (((st T).hom b c).comp₁_id
              (((st T).hom b c).eqToHom₁ ((st T).comp₁_id ((yonedaTrihomPre T).F₁ g)))).symm)
          ((yonedaTrihomPre T).δHom g)) =
      ((st T).hom b c).vcomp
        (((st T).hom b c).eqToHom₂
          (((st T).hom b c).id_comp₁
            (grayDeltaAdjEquiv (st T) (trihomIotaAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData b)
              (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData g (T.id₁ b))).inv).symm)
        (((st T).hom b c).vcomp (δFwdInv T g)
          (((st T).hom b c).eqToHom₂ (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g))))) := by
  dsimp only [yonedaTrihomPre, yonedaδHom]
  exact s2UnmateNat_of_s2MateR_ofEq
    (grayDeltaAdjEquiv (st T) (trihomIotaAdjEquiv (yonedaTrihomData T) b)
      (trihomChiAdjEquiv (yonedaTrihomData T) g (T.id₁ b)))
    ((st T).comp₁_id ((yonedaTrihomData T).F₁ g))
    (δFwdInv T g)

/-- Unmating `(yonedaTrihomPre T).γHom f` yields `γFwdInv T f` up to `eqToHom₂`. -/
theorem yonedaγHom_unmate (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    s2UnmateNat
        (grayGammaAdjEquiv (st T) (trihomIotaAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData b)
          (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData (T.id₁ b) f)).toS2Equiv
        (S2AdjEquiv.ofEq ((st T).hom a b) ((st T).id_comp₁ ((yonedaTrihomPre T).F₁ f))).toS2Equiv
        (((st T).hom a b).vcomp
          (((st T).hom a b).eqToHom₂
            (((st T).hom a b).comp₁_id
              (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ ((yonedaTrihomPre T).F₁ f)))).symm)
          ((yonedaTrihomPre T).γHom f)) =
      ((st T).hom a b).vcomp
        (((st T).hom a b).eqToHom₂
          (((st T).hom a b).id_comp₁
            (grayGammaAdjEquiv (st T) (trihomIotaAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData b)
              (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData (T.id₁ b) f)).inv).symm)
        (((st T).hom a b).vcomp (γFwdInv T f)
          (((st T).hom a b).eqToHom₂ (((st T).hom a b).id_comp₁ (y₂_st T (T.leftUnitor₂ f))))) := by
  dsimp only [yonedaTrihomPre, yonedaγHom]
  exact s2UnmateNat_of_s2MateR_ofEq
    (grayGammaAdjEquiv (st T) (trihomIotaAdjEquiv (yonedaTrihomData T) b)
      (trihomChiAdjEquiv (yonedaTrihomData T) (T.id₁ b) f))
    ((st T).id_comp₁ ((yonedaTrihomData T).F₁ f))
    (γFwdInv T f)

/-- Polymorphic unmating of `(yonedaTrihomPre T).ωHom h g f` yielding `ωFwdInv T h g f`
(up to `eqToHom₂`). Reused in both `yoneda_unit_coh` and `yoneda_assoc_coh`. -/
theorem yonedaωHom_unmate (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    s2UnmateNat
        (grayOmegaLAdjEquiv (st T)
          (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData h g)
          (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData (T.comp₁ h g) f)).toS2Equiv
        (grayOmegaRAdjEquiv (st T)
          (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData g f)
          (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData h (T.comp₁ g f))).toS2Equiv
        (((st T).hom a d).vcomp
          (((st T).hom a d).eqToHom₂
            (((st T).hom a d).assoc₁ _ _ _).symm)
          ((yonedaTrihomPre T).ωHom h g f)) =
      ((st T).hom a d).vcomp
        (((st T).hom a d).eqToHom₂ (((st T).hom a d).id_comp₁ _).symm)
        (((st T).hom a d).vcomp (ωFwdInv T h g f)
          (((st T).hom a d).eqToHom₂ (((st T).hom a d).assoc₁ _ _ _))) := by
  dsimp only [yonedaTrihomPre, yonedaωHom]
  let C := (st T).hom a d
  let eOmL := grayOmegaLAdjEquiv (st T)
    (trihomChiAdjEquiv (yonedaTrihomData T) h g)
    (trihomChiAdjEquiv (yonedaTrihomData T) (T.comp₁ h g) f)
  let eGF := trihomChiAdjEquiv (yonedaTrihomData T) g f
  let eHGF := trihomChiAdjEquiv (yonedaTrihomData T) h (T.comp₁ g f)
  let e0 := eHGF.comp (eGF.whiskerL_gray ((yonedaTrihomData T).F₁ h))
  exact s2UnmateNat_of_s2MateLR_rebind2 eOmL e0
    ((st T).assoc₁ ((yonedaTrihomData T).F₁ h) ((yonedaTrihomData T).F₁ g) ((yonedaTrihomData T).F₁ f))
    (congrArg (C.comp₁ eHGF.to) ((st T).interSrc_id_left ((yonedaTrihomData T).F₁ h) eGF.to))
    ((congrArg (C.comp₁ eHGF.to) (C.comp₁_id _)).trans
      (congrArg (C.comp₁ eHGF.to) ((st T).interSrc_id_left ((yonedaTrihomData T).F₁ h) eGF.to)))
    (C.vcomp (ωFwdInv T h g f) (C.eqToHom₂ (C.assoc₁ _ _ _)))

/-- Generic inverse-uniqueness helper in `strictifyBicat B`: if `u ∘ v = id`, `v ≍ v'`, and `v' ∘ u' = id`, then `u ≍ u'`. -/
private theorem s2_left_inv_heq {C : Strict2Cat} {x y : C.Obj}
    {f g f' g' : C.Hom x y} (hf : f = f') (hg : g = g')
    (u : C.Hom2 g f) (v : C.Hom2 f g) (u' : C.Hom2 g' f') (v' : C.Hom2 f' g')
    (huv : C.vcomp u v = C.id₂ f)
    (hv : HEq v v')
    (hvu' : C.vcomp v' u' = C.id₂ g') :
    HEq u u' := by
  subst hf; subst hg
  cases hv
  have h1 := congrArg (fun w => C.vcomp w u') huv
  rw [C.vcomp_assoc, hvu', C.vcomp_id, C.id_vcomp] at h1
  exact heq_of_eq h1

/-- Pointwise evaluation of `γFwdInv T f` at `(z, x)` is `HEq` to `lift12 (T.hom z b) (T.lamInv f x)`. -/
theorem γFwdInv_app_app_heq (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((γFwdInv T f).app z).app x) (lift12 (T.hom z b) (T.lamInv f x)) := by
  have hInvHom := congrArg (fun m => (m.app z).app x) (γFwd_inv_hom T f)
  exact s2_left_inv_heq (C := strictifyBicat (T.hom z b))
    (γFwdSrc_app_app_eq T f z x) rfl
    (((γFwdInv T f).app z).app x) (((γFwd T f).app z).app x)
    (lift12 (T.hom z b) (T.lamInv f x)) (lift21 (T.hom z b) (T.lamHom f x))
    hInvHom (γFwd_app_app_heq T f z x)
    (lift21_lift12 (T.hom z b) (T.lamHom f x) (T.lamInv f x) (T.lam_hom_inv f x))

/-- Pointwise evaluation of `δFwdInv T g` at `(z, x)` is `HEq` to `lift12 (T.hom z c) (T.muInv g x)`. -/
theorem δFwdInv_app_app_heq (T : GPSTricategory) {b c : T.Obj} (g : T.Hom₁ b c)
    (z : T.Obj) (x : T.Hom₁ z b) :
    HEq (((δFwdInv T g).app z).app x) (lift12 (T.hom z c) (T.muInv g x)) := by
  have hInvHom := congrArg (fun m => (m.app z).app x) (δFwd_inv_hom T g)
  exact s2_left_inv_heq (C := strictifyBicat (T.hom z c))
    (δFwdSrc_app_app_eq T g z x) rfl
    (((δFwdInv T g).app z).app x) (((δFwd T g).app z).app x)
    (lift12 (T.hom z c) (T.muInv g x)) (lift21 (T.hom z c) (T.muHom g x))
    hInvHom (δFwd_app_app_heq T g z x)
    (lift21_lift12 (T.hom z c) (T.muHom g x) (T.muInv g x) (T.mu_hom_inv g x))

private theorem s2_vcomp_lift1_lift21 (B : Bicategory) {x y z : B.Obj}
    {u : B.Hom y z} {v : B.Hom x y} {w w' : B.Hom x z}
    (a : B.Hom2 w w') (b : B.Hom2 (B.comp₁ u v) w) :
    (strictifyBicat B).vcomp (lift1 B a) (lift21 B b) = lift21 B (B.vcomp a b) := by
  change B.vcomp (B.hcomp a (B.id₂ (B.id₁ x)))
    (B.vcomp (B.hcomp b (B.id₂ (B.id₁ x))) (B.assocInv u v (B.id₁ x))) =
    B.vcomp (B.hcomp (B.vcomp a b) (B.id₂ (B.id₁ x))) (B.assocInv u v (B.id₁ x))
  rw [← B.vcomp_assoc, B.interchange, B.id_vcomp]

private theorem r3_conj_lift23 (B : Bicategory) {x0 x1 x2 x3 x4 : B.Obj}
    {f : B.Hom x2 x4} {g : B.Hom x0 x2}
    {a : B.Hom x3 x4} {b : B.Hom x1 x3} {c : B.Hom x0 x1}
    (m : B.Hom2 (B.comp₁ f g) (B.comp₁ a (B.comp₁ b c))) :
    B.vcomp (r3Hom B a b c) (B.vcomp (lift23 B m) (r2Inv B f g)) = m := by
  dsimp only [lift23]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (r3Hom B a b c), r3_hom_inv, B.id_vcomp, r2_hom_inv, B.vcomp_id]

private theorem r3_conj_hcomp_idInv_id (B : Bicategory) {x y z : B.Obj}
    {k : B.Hom z z} (e' : B.Hom y z) (v₁ : B.Hom x y)
    (d : B.Hom2 k (B.id₁ z)) :
    let d' : (strictifyBicat B).Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ z)) (B.hcomp d (B.id₂ (B.id₁ z)))
    B.vcomp (r2Hom B e' v₁)
      (B.vcomp ((strictifyBicat B).hcomp
          ((strictifyBicat B).hcomp d' ((strictifyBicat B).id₂ (.cons e' .nil)))
          ((strictifyBicat B).id₂ (.cons v₁ .nil)))
        (r3Inv B k e' v₁)) =
      B.vcomp
        (B.hcomp (B.vcomp (B.leftUnitorHom e') (B.hcomp d (B.id₂ e'))) (B.id₂ v₁))
        (B.assocInv k e' v₁) := by
  intro d'
  have hassoc : (strictifyBicat B).hcomp
      ((strictifyBicat B).hcomp d' ((strictifyBicat B).id₂ (.cons e' .nil)))
      ((strictifyBicat B).id₂ (.cons v₁ .nil)) =
      (strictifyBicat B).hcomp d' ((strictifyBicat B).id₂ (.cons e' (.cons v₁ .nil))) := by
    have h := (strictifyBicat B).hcomp_assoc d' ((strictifyBicat B).id₂ (.cons e' .nil))
      ((strictifyBicat B).id₂ (.cons v₁ .nil))
    rw [(strictifyBicat B).hcomp_id] at h
    change (strictifyBicat B).vcomp ((strictifyBicat B).id₂ _) _ =
      (strictifyBicat B).vcomp _ ((strictifyBicat B).id₂ _) at h
    rw [(strictifyBicat B).id_vcomp, (strictifyBicat B).vcomp_id] at h
    exact h
  rw [hassoc, strictifyBicat_hcomp_idInv_id B d (.cons e' (.cons v₁ .nil))]
  change B.vcomp (r2Hom B e' v₁)
    (B.vcomp (B.vcomp (B.leftUnitorHom (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x))))
      (B.hcomp d (B.id₂ (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x))))))
      (B.hcomp (B.id₂ k) (r2Inv B e' v₁))) = _
  rw [← B.vcomp_assoc (r2Hom B e' v₁), ← B.vcomp_assoc (r2Hom B e' v₁),
      B.leftUnitor_natural (r2Hom B e' v₁),
      B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) _),
      B.interchange, B.id_vcomp, B.vcomp_id,
      B.interchange, B.vcomp_id, r2_hom_inv B e' v₁,
      ← bicat_leftUnitor_comp₁ B e' v₁, B.vcomp_assoc,
      ← B.hcomp_id e' v₁, ← B.assocInv_natural d (B.id₂ e') (B.id₂ v₁),
      ← B.vcomp_assoc, B.interchange, B.id_vcomp]

private theorem r3_conj_hcomp_id_idInvR (B : Bicategory) {x y z : B.Obj}
    (e : B.Hom y z) {k : B.Hom y y} (v₁ : B.Hom x y)
    (d : B.Hom2 k (B.id₁ y)) :
    let d' : (strictifyBicat B).Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp d (B.id₂ (B.id₁ y)))
    B.vcomp (r2Hom B e v₁)
      (B.vcomp ((strictifyBicat B).hcomp
          ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) d')
          ((strictifyBicat B).id₂ (.cons v₁ .nil)))
        (r3Inv B e k v₁)) =
      B.vcomp
        (B.hcomp (B.vcomp (B.rightUnitorHom e) (B.hcomp (B.id₂ e) d)) (B.id₂ v₁))
        (B.assocInv e k v₁) := by
  intro d'
  have hassoc : (strictifyBicat B).hcomp
      ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) d')
      ((strictifyBicat B).id₂ (.cons v₁ .nil)) =
      (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil))
        ((strictifyBicat B).hcomp d' ((strictifyBicat B).id₂ (.cons v₁ .nil))) := by
    have h := (strictifyBicat B).hcomp_assoc ((strictifyBicat B).id₂ (.cons e .nil))
      d' ((strictifyBicat B).id₂ (.cons v₁ .nil))
    change (strictifyBicat B).vcomp ((strictifyBicat B).id₂ _) _ =
      (strictifyBicat B).vcomp _ ((strictifyBicat B).id₂ _) at h
    rw [(strictifyBicat B).id_vcomp, (strictifyBicat B).vcomp_id] at h
    exact h
  rw [hassoc, strictifyBicat_hcomp_idInv_id B d (.cons v₁ .nil)]
  let inner1 : (strictifyBicat B).Hom2 (.cons k (.cons v₁ .nil)) (.cons v₁ .nil) :=
    B.vcomp (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x)))
      (B.hcomp d (B.id₂ (B.comp₁ v₁ (B.id₁ x))))
  have hid_e : (strictifyBicat B).id₂ (.cons e .nil) = lift1 B (B.id₂ e) :=
    (B.hcomp_id e (B.id₁ y)).symm
  have hcons_e : (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) inner1 =
      B.hcomp (B.id₂ e) inner1 := by
    rw [hid_e]
    exact strictifyBicat_hcomp_cons1_left B (B.id₂ e) inner1
  change B.vcomp (r2Hom B e v₁)
    (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) inner1)
      (r3Inv B e k v₁)) = _
  rw [hcons_e]
  dsimp only [inner1]
  change B.vcomp (B.hcomp (B.id₂ e) (B.rightUnitorHom v₁))
    (B.vcomp (B.hcomp (B.id₂ e)
      (B.vcomp (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x)))
        (B.hcomp d (B.id₂ (B.comp₁ v₁ (B.id₁ x))))))
      (B.hcomp (B.id₂ e) (B.hcomp (B.id₂ k) (B.rightUnitorInv v₁)))) = _
  rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
  have hInner :
      B.vcomp (B.rightUnitorHom v₁)
        (B.vcomp (B.vcomp (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x)))
            (B.hcomp d (B.id₂ (B.comp₁ v₁ (B.id₁ x)))))
          (B.hcomp (B.id₂ k) (B.rightUnitorInv v₁))) =
      B.vcomp (B.leftUnitorHom v₁) (B.hcomp d (B.id₂ v₁)) := by
    rw [← B.vcomp_assoc (B.rightUnitorHom v₁), ← B.vcomp_assoc (B.rightUnitorHom v₁),
        B.leftUnitor_natural (B.rightUnitorHom v₁),
        B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ y)) _),
        B.interchange, B.id_vcomp, B.vcomp_id,
        B.interchange, B.vcomp_id, B.rightUnitor_hom_inv v₁]
  rw [hInner]
  have hSplit : B.hcomp (B.id₂ e) (B.vcomp (B.leftUnitorHom v₁) (B.hcomp d (B.id₂ v₁))) =
      B.vcomp (B.hcomp (B.id₂ e) (B.leftUnitorHom v₁))
        (B.hcomp (B.id₂ e) (B.hcomp d (B.id₂ v₁))) := by
    rw [B.interchange, B.id_vcomp]
  have hTri : B.hcomp (B.id₂ e) (B.leftUnitorHom v₁) =
      B.vcomp (B.hcomp (B.rightUnitorHom e) (B.id₂ v₁)) (B.assocInv e (B.id₁ y) v₁) := by
    apply bicat_cancel_right_inv B (B.assocHom e (B.id₁ y) v₁) (B.assocInv e (B.id₁ y) v₁)
      (B.assoc_hom_inv _ _ _)
    rw [B.vcomp_assoc, B.assoc_inv_hom, B.vcomp_id, B.triangle e v₁]
  rw [hSplit, hTri, B.vcomp_assoc,
      ← B.assocInv_natural (B.id₂ e) d (B.id₂ v₁),
      ← B.vcomp_assoc, B.interchange, B.id_vcomp]

private theorem yoneda_unit_m1_hom_inv (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (T.hom z c).vcomp
      ((T.hom z c).vcomp (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamHom f x))
        (T.comp2L_merge g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x)))
      ((T.hom z c).vcomp (T.comp2L_split g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
        (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamInv f x))) =
    (T.hom z c).id₂ (T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x))) := by
  dsimp only [GPSTricategoryPre.comp2L_merge, GPSTricategoryPre.comp2L_split,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  simp only [(T.hom z c).vcomp_assoc]
  rw [← (T.hom z c).vcomp_assoc ((T.comp z b c).mapCompHom _ _),
      (T.comp z b c).mapComp_hom_inv, (T.hom z c).id_vcomp,
      ← (T.comp z b c).map_vcomp, ← (T.comp z b c).map_vcomp, ← (T.comp z b c).map_vcomp]
  have hP : ((T.hom b c).vcomp ((T.hom b c).id₂ (T.id₂ g))
        ((T.hom b c).vcomp ((T.hom b c).leftUnitorHom (T.id₂ g))
          ((T.hom b c).vcomp ((T.hom b c).leftUnitorInv (T.id₂ g)) ((T.hom b c).id₂ (T.id₂ g)))),
      (T.hom z b).vcomp (T.lamHom f x)
        ((T.hom z b).vcomp ((T.hom z b).id₂ (T.lamSrc f x))
          ((T.hom z b).vcomp ((T.hom z b).id₂ (T.lamSrc f x)) (T.lamInv f x)))) =
      ((T.hom b c).id₂ (T.id₂ g), (T.hom z b).id₂ (T.lamTgt f x)) := by
    apply Prod.ext
    · rw [(T.hom b c).id_vcomp, (T.hom b c).vcomp_id, (T.hom b c).leftUnitor_hom_inv]
    · rw [(T.hom z b).id_vcomp, (T.hom z b).id_vcomp]
      exact T.lam_hom_inv f x
  exact (congrArg (T.comp z b c).mapHom2 hP).trans ((T.comp z b c).map_id₂ _)

private theorem yoneda_unit_p3Inv_eq (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let rTgt := T.comp₂ (T.rightUnitor₂ g) (T.id₂ (T.comp₁ f x))
    let a2 := T.assoc₂ (T.comp₁ g (T.id₁ b)) f x
    let k := T.comp₂ (T.id₂ (T.comp₁ g (T.id₁ b))) (T.comp₂ (T.id₂ f) (T.id₂ x))
    let d_f := (T.comp z a b).mapIdInv (f, x)
    let d_k := (T.comp z b c).mapIdInv (T.comp₁ g (T.id₁ b), T.comp₁ f x)
    let d_tot := B.vcomp d_k (T.comp₃ (T.id₃ (T.id₂ (T.comp₁ g (T.id₁ b)))) d_f)
    let d_tot' : S.Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x))))
        (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x)))))
    S.vcomp
      (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil)))
      (lift23 B (yonedaCompNatBicat T z (T.rightUnitor₂ g) (T.id₂ f) x)) =
    lift2 B ((y2NatMod T z a b c (T.rightUnitor₂ g) x).app f) := by
  intro B S rTgt a2 k d_f d_k d_tot d_tot'
  let v1 := T.assoc₂ g f x
  let v2 := T.comp₂ (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)) (T.id₂ x)
  let m : B.Hom2 (B.comp₁ v1 v2) (B.comp₁ rTgt a2) := (y2NatMod T z a b c (T.rightUnitor₂ g) x).app f
  change _ = lift2 B m
  apply bicat_cancel_left_inv B (r2Inv B rTgt a2) (r2Hom B rTgt a2) (r2_inv_hom B rTgt a2)
  apply bicat_cancel_right_inv B (r2Inv B v1 v2) (r2Hom B v1 v2) (r2_inv_hom B v1 v2)
  rw [B.vcomp_assoc, B.vcomp_assoc (r2Hom B rTgt a2) (lift2 B m), r2_conj_lift2 B m]
  have hSplit :
      B.vcomp (r2Hom B rTgt a2)
        (B.vcomp (S.vcomp (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil)))
          (lift23 B (yonedaCompNatBicat T z (T.rightUnitor₂ g) (T.id₂ f) x))) (r2Inv B v1 v2)) =
      B.vcomp
        (B.vcomp (r2Hom B rTgt a2)
          (B.vcomp (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil)))
            (r3Inv B rTgt k a2)))
        (B.vcomp (r3Hom B rTgt k a2)
          (B.vcomp (lift23 B (yonedaCompNatBicat T z (T.rightUnitor₂ g) (T.id₂ f) x)) (r2Inv B v1 v2))) := by
    change B.vcomp (r2Hom B rTgt a2) (B.vcomp (B.vcomp _ _) (r2Inv B v1 v2)) = _
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (r3Inv B rTgt k a2), r3_inv_hom, B.id_vcomp]
  rw [hSplit, r3_conj_hcomp_id_idInvR B rTgt a2 d_tot,
      r3_conj_lift23 B (yonedaCompNatBicat T z (T.rightUnitor₂ g) (T.id₂ f) x)]
  dsimp only [yonedaCompNatBicat]
  rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv rTgt k a2), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc, B.interchange, B.id_vcomp]
  have hSplitNat :
      B.vcomp (B.hcomp (B.id₂ rTgt) (T.comp₃ (T.id₃ (T.id₂ (T.comp₁ g (T.id₁ b)))) d_f))
        (gpsComp2Split T (T.rightUnitor₂ g) (T.comp₂ (T.id₂ f) (T.id₂ x))) =
      B.vcomp (gpsComp2Split T (T.rightUnitor₂ g) (T.id₂ (T.comp₁ f x)))
        (T.comp₃ (T.id₃ (T.rightUnitor₂ g)) d_f) := by
    dsimp only [B, gpsComp2Split, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    let P := (T.hom b c).prod (T.hom z b)
    let u₀ : P.Hom (T.comp₁ g (T.id₁ b), T.comp₁ f x) (g, T.comp₁ f x) :=
      (T.rightUnitor₂ g, T.id₂ (T.comp₁ f x))
    have hNat := (T.comp z b c).mapCompInv_natural
      (a := (T.comp₁ g (T.id₁ b), T.comp₁ f x)) (b := (T.comp₁ g (T.id₁ b), T.comp₁ f x))
      (c := (g, T.comp₁ f x))
      (P.id₂ u₀)
      (((T.hom b c).id₂ (T.id₂ (T.comp₁ g (T.id₁ b))), d_f) :
        P.Hom2 (T.id₂ (T.comp₁ g (T.id₁ b)), T.comp₂ (T.id₂ f) (T.id₂ x))
               (T.id₂ (T.comp₁ g (T.id₁ b)), T.id₂ (T.comp₁ f x)))
    have hIdL : (T.comp z b c).mapHom2 (P.id₂ u₀) = (T.hom z c).id₂ rTgt :=
      (T.comp z b c).map_id₂ u₀
    erw [hIdL] at hNat
    rw [← (T.hom z c).vcomp_assoc, hNat, (T.hom z c).vcomp_assoc, (T.hom z c).vcomp_assoc,
        ← (T.comp z b c).map_vcomp, ← (T.comp z b c).map_vcomp]
    congr 1
    apply congrArg (T.comp z b c).mapHom2
    apply Prod.ext
    · dsimp only [Bicategory.prod]
      rw [(T.hom b c).hcomp_id, (T.hom b c).id_vcomp, (T.hom b c).vcomp_id]
    · dsimp only [Bicategory.prod]
      exact (T.hom z b).leftUnitorInv_natural d_f
  have hdtot : B.hcomp (B.id₂ rTgt) d_tot =
      B.vcomp (B.hcomp (B.id₂ rTgt) d_k)
        (B.hcomp (B.id₂ rTgt) (T.comp₃ (T.id₃ (T.id₂ (T.comp₁ g (T.id₁ b)))) d_f)) := by
    dsimp only [d_tot]; rw [B.interchange, B.id_vcomp]
  rw [hdtot, B.vcomp_assoc (B.rightUnitorHom rTgt), B.vcomp_assoc (B.hcomp (B.id₂ rTgt) d_k),
      hSplitNat, ← B.vcomp_assoc (B.hcomp (B.id₂ rTgt) d_k), ← B.vcomp_assoc (B.rightUnitorHom rTgt),
      gpsComp2Split_cancel_right T (T.rightUnitor₂ g) (T.comp₁ f x), B.id_vcomp]
  rfl

private theorem yoneda_unit_r2Inv_eq (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let w1 := T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x))
    let u3 := T.assoc₂ g (T.comp₁ (T.id₁ b) f) x
    let k := T.comp₂ (T.id₂ g) (T.id₂ (T.comp₁ f x))
    let d := (T.comp z b c).mapIdInv (g, T.comp₁ f x)
    let d' : S.Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ g (T.comp₁ f x))))
        (B.hcomp d (B.id₂ (B.id₁ (T.comp₁ g (T.comp₁ f x)))))
    S.vcomp
      (S.hcomp (S.hcomp d' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil)))
      (lift23 B (yonedaCompNatBicat T z (T.id₂ g) (T.leftUnitor₂ f) x)) =
    lift2 B ((T.assoc z a b c).toFun.natHom
      (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
      ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x)) := by
  intro B S w1 u3 k d d'
  let v1 := T.assoc₂ g f x
  let t1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.id₂ x)
  apply bicat_cancel_left_inv B (r2Inv B w1 u3) (r2Hom B w1 u3) (r2_inv_hom B w1 u3)
  apply bicat_cancel_right_inv B (r2Inv B v1 t1) (r2Hom B v1 t1) (r2_inv_hom B v1 t1)
  rw [B.vcomp_assoc (r2Hom B w1 u3), B.vcomp_assoc (r2Hom B w1 u3)]
  erw [r2_conj_lift2 B ((T.assoc z a b c).toFun.natHom
        (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
        ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x))]
  have hSplit :
      B.vcomp (r2Hom B w1 u3)
        (B.vcomp (S.vcomp (S.hcomp (S.hcomp d' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil)))
          (lift23 B (yonedaCompNatBicat T z (T.id₂ g) (T.leftUnitor₂ f) x))) (r2Inv B v1 t1)) =
      B.vcomp
        (B.vcomp (r2Hom B w1 u3)
          (B.vcomp (S.hcomp (S.hcomp d' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil)))
            (r3Inv B k w1 u3)))
        (B.vcomp (r3Hom B k w1 u3)
          (B.vcomp (lift23 B (yonedaCompNatBicat T z (T.id₂ g) (T.leftUnitor₂ f) x)) (r2Inv B v1 t1))) := by
    change B.vcomp (r2Hom B w1 u3) (B.vcomp (B.vcomp _ _) (r2Inv B v1 t1)) = _
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (r3Inv B k w1 u3), r3_inv_hom, B.id_vcomp]
  rw [hSplit, r3_conj_hcomp_idInv_id B w1 u3 d,
      r3_conj_lift23 B (yonedaCompNatBicat T z (T.id₂ g) (T.leftUnitor₂ f) x)]
  dsimp only [yonedaCompNatBicat]
  rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv k w1 u3), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc, B.interchange, B.id_vcomp, B.vcomp_assoc,
      gpsComp2Split_cancel_left T g (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x)),
      B.hcomp_id, B.id_vcomp]

private theorem s2_cancel_right_hcomp_id {C : Strict2Cat} {x y z : C.Obj}
    (e : C.Hom y z) {a b : C.Hom x y}
    (mInv : C.Hom2 a b) (mHom : C.Hom2 b a) (hm : C.vcomp mHom mInv = C.id₂ a)
    {d : C.Hom x z} {L R : C.Hom2 (C.comp₁ e a) d}
    (h : C.vcomp L (C.hcomp (C.id₂ e) mHom) = C.vcomp R (C.hcomp (C.id₂ e) mHom)) :
    L = R := by
  have h1 := congrArg (fun t => C.vcomp t (C.hcomp (C.id₂ e) mInv)) h
  simp only [C.vcomp_assoc, C.interchange, C.id_vcomp, hm, C.hcomp_id, C.vcomp_id] at h1
  exact h1

private theorem s2_vcomp_cancel_7_right {C : Strict2Cat} {x y z : C.Obj}
    (e : C.Hom y z) {a b : C.Hom x y}
    (mInv : C.Hom2 a b) (mHom : C.Hom2 b a) (hm : C.vcomp mInv mHom = C.id₂ b)
    {d0 d1 d2 d3 d4 d5 d6 : C.Hom x z}
    (f1 : C.Hom2 d1 d0) (f2 : C.Hom2 d2 d1) (f3 : C.Hom2 d3 d2) (f4 : C.Hom2 d4 d3)
    (f5 : C.Hom2 d5 d4) (f6 : C.Hom2 d6 d5) (f7 : C.Hom2 (C.comp₁ e b) d6) :
    C.vcomp
      (C.vcomp f1 (C.vcomp f2 (C.vcomp f3 (C.vcomp f4 (C.vcomp f5 (C.vcomp f6 (C.vcomp f7 (C.hcomp (C.id₂ e) mInv))))))))
      (C.hcomp (C.id₂ e) mHom) =
    C.vcomp f1 (C.vcomp f2 (C.vcomp f3 (C.vcomp f4 (C.vcomp f5 (C.vcomp f6 f7))))) := by
  simp only [C.vcomp_assoc, C.interchange, C.id_vcomp, hm, C.hcomp_id, C.vcomp_id]

theorem st_whiskerR₃_app_app_heq_of (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {α β : ((st T).hom b c).Hom q₁ q₂}
    (Φ : ((st T).hom b c).Hom2 α β) (p : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) (y : T.Hom₁ z b)
    (hy : (((eval1G T p).app z).mapObj x) = y)
    {γ : Type} {v : γ} (hΦ : HEq ((Φ.app z).app y) v) :
    HEq ((((st T).whiskerR₃ Φ p).app z).app x) v := by
  subst hy
  exact (st_whiskerR₃_app_app_heq T Φ p z x).trans hΦ

theorem st_whiskerR₂_app_app_heq_of (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} (β : ((st T).hom b c).Hom q₁ q₂) (p : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) (y : T.Hom₁ z b)
    (hy : (((eval1G T p).app z).mapObj x) = y)
    {γ : Type} {v : γ} (hβ : HEq ((β.1.app z).app y) v) :
    HEq ((((st T).whiskerR₂ β p).1.app z).app x) v := by
  subst hy
  exact (st_whiskerR₂_app_app_heq T β p z x).trans hβ

theorem st_whiskerR₂_congr_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {β₁ β₂ : ((st T).hom b c).Hom q₁ q₂}
    (h : β₁ = β₂) (p : (st T).Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a)
    {γ : Type} {v : γ} (hv : HEq ((((st T).whiskerR₂ β₂ p).1.app z).app x) v) :
    HEq ((((st T).whiskerR₂ β₁ p).1.app z).app x) v := by
  subst h; exact hv

theorem st_whiskerL₂_congr_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} {α₁ α₂ : ((st T).hom a b).Hom p₁ p₂}
    (h : α₁ = α₂) (z : T.Obj) (x : T.Hom₁ z a)
    {γ : Type} {v : γ} (hv : HEq ((((st T).whiskerL₂ q α₂).1.app z).app x) v) :
    HEq ((((st T).whiskerL₂ q α₁).1.app z).app x) v := by
  subst h; exact hv

theorem st_whiskerL₂_mapHom_heq_of (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} (α : ((st T).hom a b).Hom p₁ p₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {y₁ y₂ : T.Hom₁ z b}
    (hy₁ : (((eval1G T p₁).app z).mapObj x) = y₁)
    (hy₂ : (((eval1G T p₂).app z).mapObj x) = y₂)
    (u : (strictifyBicat (T.hom z b)).Hom y₁ y₂)
    (hα : HEq ((α.1.app z).app x) u)
    {γ : Type} {v : γ} (hv : HEq (((eval1G T q).app z).mapHom u) v) :
    HEq ((((st T).whiskerL₂ q α).1.app z).app x) v := by
  subst hy₁; subst hy₂
  cases eq_of_heq hα
  exact (st_whiskerL₂_app_app_heq T q α z x).trans hv

private theorem δInv_app_app_heq (T : GPSTricategory) {b c : T.Obj} (g : T.Hom₁ b c)
    (z : T.Obj) (y : T.Hom₁ z b) :
    HEq (((((st T).hom b c).vcomp (δFwdInv T g)
      (((st T).hom b c).eqToHom₂ (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g))))).app z).app y)
      (lift12 (T.hom z c) (T.muInv g y)) :=
  (st_eqToHom₂_vcomp_right_heq T (δFwdInv T g) (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g))) z y).trans
    (δFwdInv_app_app_heq T g z y)

private theorem yoneda_unit_core (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let u1 := T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))
    let u2 := T.comp₂ (T.id₂ g) (T.assoc₂ (T.id₁ b) f x)
    let u3 := T.assoc₂ g (T.comp₁ (T.id₁ b) f) x
    let u4 := T.comp₂ (T.assoc₂ g (T.id₁ b) f) (T.id₂ x)
    let v1 := T.assoc₂ g f x
    let v2 := T.comp₂ (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)) (T.id₂ x)
    let w1 := T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x))
    let a1 := T.assoc₂ g (T.id₁ b) (T.comp₁ f x)
    let a2 := T.assoc₂ (T.comp₁ g (T.id₁ b)) f x
    let rTgt := T.comp₂ (T.rightUnitor₂ g) (T.id₂ (T.comp₁ f x))
    let t1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.id₂ x)
    let m1Inv : B.Hom2 w1 (B.comp₁ u1 u2) :=
      B.vcomp (T.comp2L_split g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
        (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamInv f x))
    let m3 : B.Hom2 (B.comp₁ t1 u4) v2 :=
      B.vcomp (T.comp₃ (T.muHom g f) (T.id₃ (T.id₂ x)))
        (T.comp2R_merge (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f) x)
    let p1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons u1 (.cons a1 (.cons a2 .nil))) :=
      S.hcomp (S.id₂ (.cons u1 .nil)) (lift32 B (T.pentHom g (T.id₁ b) f x))
    let p2InvS : S.Hom2 (.cons rTgt (.cons a2 .nil)) (.cons u1 (.cons a1 (.cons a2 .nil))) :=
      S.hcomp (lift12 B (T.muInv g (T.comp₁ f x))) (S.id₂ (.cons a2 .nil))
    let p3InvS : S.Hom2 (.cons v1 (.cons v2 .nil)) (.cons rTgt (.cons a2 .nil)) :=
      lift2 B ((y2NatMod T z a b c (T.rightUnitor₂ g) x).app f)
    let r1InvS : S.Hom2 (.cons w1 (.cons u3 (.cons u4 .nil))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
      S.hcomp (lift12 B m1Inv) (S.id₂ (.cons u3 (.cons u4 .nil)))
    let r2InvS : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons w1 (.cons u3 (.cons u4 .nil))) :=
      S.hcomp (lift2 B ((T.assoc z a b c).toFun.natHom
        (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
        ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x)))
        (S.id₂ (.cons u4 .nil))
    let r3S : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons v1 (.cons v2 .nil)) :=
      S.hcomp (S.id₂ (.cons v1 .nil)) (lift21 B m3)
    S.vcomp p2InvS (S.vcomp p3InvS r3S) = S.vcomp p1S (S.vcomp r1InvS r2InvS) := by
  intro B S u1 u2 u3 u4 v1 v2 w1 a1 a2 rTgt t1 m1Inv m3 p1S p2InvS p3InvS r1InvS r2InvS r3S
  let m1 : B.Hom2 (B.comp₁ u1 u2) w1 :=
    B.vcomp (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamHom f x))
      (T.comp2L_merge g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
  let p2S : S.Hom2 (.cons u1 (.cons a1 (.cons a2 .nil))) (.cons rTgt (.cons a2 .nil)) :=
    S.hcomp (lift21 B (T.muHom g (T.comp₁ f x))) (S.id₂ (.cons a2 .nil))
  let p3S : S.Hom2 (.cons rTgt (.cons a2 .nil)) (.cons v1 (.cons v2 .nil)) :=
    lift2 B (T.assocNatL (T.rightUnitor₂ g) f x)
  let r1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons w1 (.cons u3 (.cons u4 .nil))) :=
    S.hcomp (lift21 B m1) (S.id₂ (.cons u3 (.cons u4 .nil)))
  let r2S : S.Hom2 (.cons w1 (.cons u3 (.cons u4 .nil))) (.cons v1 (.cons t1 (.cons u4 .nil))) :=
    S.hcomp (lift2 B (T.assocNatM g (T.leftUnitor₂ f) x)) (S.id₂ (.cons u4 .nil))
  have hLHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
      T.ta3LHS g f x := by
    have hp3 := r2_conj_lift2 B (T.assocNatL (T.rightUnitor₂ g) f x)
    have hp2 := r2_conj_hcomp_lift21_id B (T.muHom g (T.comp₁ f x)) a2
    have hp1 := r4_conj_hcomp_id_lift32 B u1 (T.pentHom g (T.id₁ b) f x)
    change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) = _
    calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4))
        = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp p3S (r2Inv B rTgt a2)))
            (B.vcomp (B.vcomp (r2Hom B rTgt a2) (B.vcomp p2S (r3Inv B u1 a1 a2)))
              (B.vcomp (r3Hom B u1 a1 a2) (B.vcomp p1S (r4Inv B u1 u2 u3 u4)))) := by
          simp only [B.vcomp_assoc]
          rw [← B.vcomp_assoc (r2Inv B rTgt a2), r2_inv_hom, B.id_vcomp,
              ← B.vcomp_assoc (r3Inv B u1 a1 a2), r3_inv_hom, B.id_vcomp]
      _ = T.ta3LHS g f x := by erw [hp3, hp2, hp1]; rfl
  have hRHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) =
      T.ta3RHS g f x := by
    have hr3 := r2_conj_hcomp_id_lift21 B v1 m3
    have hr2 := r3_conj_hcomp_lift2_id B u4 (T.assocNatM g (T.leftUnitor₂ f) x)
    have hr1 := r4_conj_hcomp_lift21_id2 B m1 u3 u4
    change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) = _
    calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4))
        = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp r3S (r3Inv B v1 t1 u4)))
            (B.vcomp (B.vcomp (r3Hom B v1 t1 u4) (B.vcomp r2S (r3Inv B w1 u3 u4)))
              (B.vcomp (r3Hom B w1 u3 u4) (B.vcomp r1S (r4Inv B u1 u2 u3 u4)))) := by
          simp only [B.vcomp_assoc]
          rw [← B.vcomp_assoc (r3Inv B v1 t1 u4), r3_inv_hom, B.id_vcomp,
              ← B.vcomp_assoc (r3Inv B w1 u3 u4), r3_inv_hom, B.id_vcomp]
      _ = T.ta3RHS g f x := by erw [hr3, hr2, hr1]; rfl
  have hS_eq : S.vcomp p3S (S.vcomp p2S p1S) = S.vcomp r3S (S.vcomp r2S r1S) := by
    have h0 : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
        B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) :=
      hLHS_conj.trans ((T.ta3_midNorm g f x).trans hRHS_conj.symm)
    have h1 := congrArg (fun t => B.vcomp (r2Inv B v1 v2) (B.vcomp t (r4Hom B u1 u2 u3 u4))) h0
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
        r4_inv_hom, B.vcomp_id, B.vcomp_id] at h1
    exact h1
  have hp3_inv : S.vcomp p3InvS p3S = S.id₂ (.cons rTgt (.cons a2 .nil)) :=
    lift2_vcomp_id B (T.assocNatL (T.rightUnitor₂ g) f x)
      ((y2NatMod T z a b c (T.rightUnitor₂ g) x).app f)
      (y2NatMod_inv_assocNatL T z a b c (T.rightUnitor₂ g) x f)
  have hp2_inv : S.vcomp p2InvS p2S = S.id₂ (.cons u1 (.cons a1 (.cons a2 .nil))) := by
    dsimp only [p2InvS, p2S]
    rw [S.interchange, S.id_vcomp,
        lift12_lift21 B (T.muHom g (T.comp₁ f x)) (T.muInv g (T.comp₁ f x))
          (T.mu_inv_hom g (T.comp₁ f x)), S.hcomp_id]
  have hr1_inv : S.vcomp r1S r1InvS = S.id₂ (.cons w1 (.cons u3 (.cons u4 .nil))) := by
    dsimp only [r1S, r1InvS]
    rw [S.interchange, S.id_vcomp,
        lift21_lift12 B m1 m1Inv (yoneda_unit_m1_hom_inv T g f x), S.hcomp_id]
  have hr2_inv : S.vcomp r2S r2InvS = S.id₂ (.cons v1 (.cons t1 (.cons u4 .nil))) := by
    dsimp only [r2S, r2InvS]
    rw [S.interchange, S.id_vcomp,
        lift2_vcomp_id B _ (T.assocNatM g (T.leftUnitor₂ f) x)
          ((T.assoc z a b c).toFun.nat_inv_hom
            (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
            ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x)),
        S.hcomp_id]
  have h1 := congrArg (fun t => S.vcomp p2InvS (S.vcomp p3InvS (S.vcomp t (S.vcomp r1InvS r2InvS)))) hS_eq
  simp only [S.vcomp_assoc] at h1
  rw [← S.vcomp_assoc p3InvS p3S, hp3_inv, S.id_vcomp,
      ← S.vcomp_assoc p2InvS p2S, hp2_inv, S.id_vcomp] at h1
  rw [← S.vcomp_assoc r1S r1InvS, hr1_inv, S.id_vcomp,
      hr2_inv, S.vcomp_id] at h1
  exact h1.symm

theorem st_whiskerR₂_eqToHom₁_app_app (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} (h : q₁ = q₂) (p : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₂ (((st T).hom b c).eqToHom₁ h) p).1.app z).app x)
      ((strictifyBicat (T.hom z c)).id₁ ((((eval1G T q₁).app z).mapObj (((eval1G T p).app z).mapObj x)))) := by
  subst h
  exact st_whiskerR₂_app_app_heq T (((st T).hom b c).id₁ q₁) p z x

theorem st_whiskerL₂_eqToHom₁_app_app (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} (h : p₁ = p₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerL₂ q (((st T).hom a b).eqToHom₁ h)).1.app z).app x)
      ((strictifyBicat (T.hom z c)).id₁ ((((eval1G T q).app z).mapObj (((eval1G T p₁).app z).mapObj x)))) := by
  subst h
  exact (st_whiskerL₂_app_app_heq T q (((st T).hom a b).id₁ p₁) z x).trans
    (heq_of_eq (((eval1G T q).app z).map_id₁ (((eval1G T p₁).app z).mapObj x)))

theorem st_toGPS_comp₃_idL_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {p₁ p₂ : (st T).Hom₁ a b}
    (β : ((st T).hom b c).Hom q₁ q₂) {α₁ α₂ : ((st T).hom a b).Hom p₁ p₂}
    (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {y₁ y₂ y₃ : T.Hom₁ z c}
    (hy₁ : (((eval1G T ((st T).comp₁ q₁ p₁)).app z).mapObj x) = y₁)
    (hy₂ : (((eval1G T ((st T).comp₁ q₁ p₂)).app z).mapObj x) = y₂)
    (hy₃ : (((eval1G T ((st T).comp₁ q₂ p₂)).app z).mapObj x) = y₃)
    {u : (strictifyBicat (T.hom z c)).Hom y₂ y₃}
    {v₁ v₂ : (strictifyBicat (T.hom z c)).Hom y₁ y₂}
    {m : (strictifyBicat (T.hom z c)).Hom2 v₁ v₂}
    (hβ : HEq ((((st T).whiskerR₂ β p₂).1.app z).app x) u)
    (hα₁ : HEq ((((st T).whiskerL₂ q₁ α₁).1.app z).app x) v₁)
    (hα₂ : HEq ((((st T).whiskerL₂ q₁ α₂).1.app z).app x) v₂)
    (hΦ : HEq ((((st T).whiskerL₃ q₁ Φ).app z).app x) m) :
    HEq (((((st T).toGPSTricategory.comp₃
            ((st T).toGPSTricategory.id₃ β) Φ)).app z).app x)
      ((strictifyBicat (T.hom z c)).hcomp ((strictifyBicat (T.hom z c)).id₂ u) m) := by
  have hWR : (st T).whiskerR₃ (((st T).hom b c).id₂ β) p₂ =
      ((st T).hom a c).id₂ ((st T).whiskerR₂ β p₂) := (st T).whiskerR₃_id β p₂
  have hEq : (st T).toGPSTricategory.comp₃ ((st T).toGPSTricategory.id₃ β) Φ =
      ((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ β p₂))
        ((st T).whiskerL₃ q₁ Φ) :=
    congrArg (fun t => ((st T).hom a c).hcomp t ((st T).whiskerL₃ q₁ Φ)) hWR
  rw [hEq]
  exact st_hcomp_idL_app_app_heq T ((st T).whiskerR₂ β p₂) ((st T).whiskerL₃ q₁ Φ) z x
    hy₁ hy₂ hy₃ hβ hα₁ hα₂ hΦ

theorem st_toGPS_comp₃_idR_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {p₁ p₂ : (st T).Hom₁ a b}
    {β₁ β₂ : ((st T).hom b c).Hom q₁ q₂}
    (Ψ : ((st T).hom b c).Hom2 β₁ β₂) (α : ((st T).hom a b).Hom p₁ p₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {y₁ y₂ y₃ : T.Hom₁ z c}
    (hy₁ : (((eval1G T ((st T).comp₁ q₁ p₁)).app z).mapObj x) = y₁)
    (hy₂ : (((eval1G T ((st T).comp₁ q₁ p₂)).app z).mapObj x) = y₂)
    (hy₃ : (((eval1G T ((st T).comp₁ q₂ p₂)).app z).mapObj x) = y₃)
    {u₁ u₂ : (strictifyBicat (T.hom z c)).Hom y₂ y₃}
    {v : (strictifyBicat (T.hom z c)).Hom y₁ y₂}
    {m : (strictifyBicat (T.hom z c)).Hom2 u₁ u₂}
    (hβ₁ : HEq ((((st T).whiskerR₂ β₁ p₂).1.app z).app x) u₁)
    (hβ₂ : HEq ((((st T).whiskerR₂ β₂ p₂).1.app z).app x) u₂)
    (hα : HEq ((((st T).whiskerL₂ q₁ α).1.app z).app x) v)
    (hΨ : HEq ((((st T).whiskerR₃ Ψ p₂).app z).app x) m) :
    HEq (((((st T).toGPSTricategory.comp₃
            Ψ ((st T).toGPSTricategory.id₃ α))).app z).app x)
      ((strictifyBicat (T.hom z c)).hcomp m ((strictifyBicat (T.hom z c)).id₂ v)) := by
  have hWL : (st T).whiskerL₃ q₁ (((st T).hom a b).id₂ α) =
      ((st T).hom a c).id₂ ((st T).whiskerL₂ q₁ α) := (st T).whiskerL₃_id q₁ α
  have hEq : (st T).toGPSTricategory.comp₃ Ψ ((st T).toGPSTricategory.id₃ α) =
      ((st T).hom a c).hcomp ((st T).whiskerR₃ Ψ p₂)
        (((st T).hom a c).id₂ ((st T).whiskerL₂ q₁ α)) :=
    congrArg (fun t => ((st T).hom a c).hcomp ((st T).whiskerR₃ Ψ p₂) t) hWL
  rw [hEq]
  exact st_hcomp_idR_app_app_heq T ((st T).whiskerR₃ Ψ p₂) ((st T).whiskerL₂ q₁ α) z x
    hy₁ hy₂ hy₃ hβ₁ hβ₂ hα hΨ

theorem s2_mapHom2_heq {C D : Strict2Cat} (F : Strict2Functor C D)
    {x y : C.Obj} {f₁ g₁ f₂ g₂ : C.Hom x y}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    {m₁ : C.Hom2 f₁ g₁} {m₂ : C.Hom2 f₂ g₂} (hm : HEq m₁ m₂) :
    HEq (F.mapHom2 m₁) (F.mapHom2 m₂) := by
  subst hf; subst hg; cases hm; exact HEq.rfl

theorem st_eqToHom₂_vcomp_both_heq (T : GPSTricategory) {z a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α α' β γ : ((st T).hom a b).Hom p q}
    (h1 : β = γ) (h2 : α' = α) (Φ : ((st T).hom a b).Hom2 α β) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h1)
      (((st T).hom a b).vcomp Φ (((st T).hom a b).eqToHom₂ h2))).app z).app x)
      ((Φ.app z).app x) :=
  (st_eqToHom₂_vcomp_left_heq T h1 _ z x).trans (st_eqToHom₂_vcomp_right_heq T Φ h2 z x)

theorem ωInv_app_app_heq (T : GPSTricategory) {z a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      ((((((st T).hom a d).vcomp (((st T).hom a d).eqToHom₂ (((st T).hom a d).id_comp₁ (ωFwdSrc T h g f)).symm)
        (((st T).hom a d).vcomp (ωFwdInv T h g f)
          (((st T).hom a d).eqToHom₂ (((st T).hom a d).assoc₁
            ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
            (stBinCompTo' T h (T.comp₁ g f))
            (y₂_st T (T.assoc₂ h g f)))))).app z).app x))
      (lift32 (T.hom z d) (T.pentHom h g f x)) :=
  (st_eqToHom₂_vcomp_both_heq T _ _ (ωFwdInv T h g f) x).trans (ωFwdInv_app_app_heq T h g f x)

theorem γInv_app_app_heq (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).vcomp (γFwdInv T f)
      (((st T).hom a b).eqToHom₂ (((st T).hom a b).id_comp₁ (y₂_st T (T.leftUnitor₂ f))))).app z).app x)
      (lift12 (T.hom z b) (T.lamInv f x)) :=
  (st_eqToHom₂_vcomp_right_heq T (γFwdInv T f) (((st T).hom a b).id_comp₁ (y₂_st T (T.leftUnitor₂ f))) z x).trans
    (γFwdInv_app_app_heq T f z x)

theorem st_whiskerR₂_eqToHom₁_eq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} (h : q₁ = q₂) (p : (st T).Hom₁ a b) :
    (st T).whiskerR₂ (((st T).hom b c).eqToHom₁ h) p =
      ((st T).hom a c).eqToHom₁ (congrArg (fun q => (st T).comp₁ q p) h) := by
  subst h; exact (st T).whiskerR₂_id q₁ p

theorem st_whiskerL₂_eqToHom₁_eq (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} (h : p₁ = p₂) :
    (st T).whiskerL₂ q (((st T).hom a b).eqToHom₁ h) =
      ((st T).hom a c).eqToHom₁ (congrArg ((st T).comp₁ q) h) := by
  subst h; exact (st T).whiskerL₂_id q p₁

theorem st_whiskerR₂_eqToHom₁_comp₁_id_eq_id (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (st T).whiskerR₂ (((st T).hom b c).eqToHom₁ ((st T).comp₁_id (.cons g .nil))) (.cons f .nil) =
      ((st T).hom a c).id₁ ((st T).comp₁ (.cons g .nil) (.cons f .nil)) :=
  st_whiskerR₂_eqToHom₁_eq T ((st T).comp₁_id (.cons g .nil)) (.cons f .nil)

theorem st_whiskerL₂_eqToHom₁_id_comp₁_eq_id (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil))) =
      ((st T).hom a c).id₁ ((st T).comp₁ (.cons g .nil) (.cons f .nil)) :=
  st_whiskerL₂_eqToHom₁_eq T (.cons g .nil) ((st T).id_comp₁ (.cons f .nil))

theorem st_hcomp_idL_eqToHom₁_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ : (st T).Hom₁ a b} (h : p₁ = p₂)
    {β : ((st T).hom a b).Hom p₁ p₂} (hβ : β = ((st T).hom a b).eqToHom₁ h)
    {α₁ α₂ : ((st T).hom a b).Hom p₀ p₁} (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).hcomp (((st T).hom a b).id₂ β) Φ).app z).app x)
      ((Φ.app z).app x) := by
  subst hβ; subst h
  have hid := ((st T).hom a b).id_hcomp Φ
  have h1 := st_eqToHom₂_vcomp_left_heq T (((st T).hom a b).id_comp₁ α₂)
    (((st T).hom a b).hcomp (((st T).hom a b).id₂ (((st T).hom a b).id₁ p₁)) Φ) z x
  have h2 := st_eqToHom₂_vcomp_right_heq T Φ (((st T).hom a b).id_comp₁ α₁) z x
  exact h1.symm.trans ((heq_of_eq (congrArg (fun m => (m.app z).app x) hid)).trans h2)

theorem st_comp₁_eqToHom₁_left_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ : (st T).Hom₁ a b} (h : p₁ = p₂)
    {β : ((st T).hom a b).Hom p₁ p₂} (hβ : β = ((st T).hom a b).eqToHom₁ h)
    (α : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).comp₁ β α).1.app z).app x)
      ((α.1.app z).app x) := by
  subst hβ; subst h
  exact heq_of_eq (congrArg (fun m => (m.1.app z).app x) (((st T).hom a b).id_comp₁ α))

theorem stLeftUnitTo'_app_app_eq (T : GPSTricategory) (b : T.Obj) (z : T.Obj) (y : T.Hom₁ z b) :
    (((stLeftUnitTo' T b).1.app z).app y) = BicatPath1.cons (T.leftUnitor₂ y) BicatPath1.nil :=
  congrFun (congrArg Strict2PsNat.app
    (diag2_transportR_app_eq (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) b)).symm
      (Diag2Cell.whiskerR (lUnitRaw T b) (Diag1Cell.id (gpsDiagData T) b)) z rfl)) y

theorem st_toGPS_comp₂_eq_interSrc (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : (st T).Hom₁ b c} {f₁ f₂ : (st T).Hom₁ a b}
    (β : (st T).Hom₂ g₁ g₂) (α : (st T).Hom₂ f₁ f₂) :
    (st T).toGPSTricategory.comp₂ β α = (st T).interSrc β α := rfl

theorem st_toGPS_comp₂_app_app_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : (st T).Hom₁ b c} {f₁ f₂ : (st T).Hom₁ a b}
    (β : (st T).Hom₂ g₁ g₂) (α : (st T).Hom₂ f₁ f₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u : (strictifyBicat (T.hom z c)).Hom _ _}
    {v : (strictifyBicat (T.hom z c)).Hom _ _}
    (hβ : ((((st T).whiskerR₂ β f₂).1.app z).app x) = u)
    (hα : ((((st T).whiskerL₂ g₁ α).1.app z).app x) = v) :
    ((((st T).toGPSTricategory.comp₂ β α).1.app z).app x) =
      (strictifyBicat (T.hom z c)).comp₁ u v :=
  (congrArg (fun m => (m.1.app z).app x) (st_toGPS_comp₂_eq_interSrc T β α)).trans
    ((st_interSrc_app_app T β α z x).trans (s2_comp₁_eq (strictifyBicat (T.hom z c)) hβ hα))

theorem eval1G_cons_mapHom_cons (T : GPSTricategory) {z b c : T.Obj}
    (g : T.Hom₁ b c) {y₁ y₂ : T.Hom₁ z b} (α : T.Hom₂ y₁ y₂) :
    ((eval1G T (.cons g .nil)).app z).mapHom (BicatPath1.cons α BicatPath1.nil) =
      BicatPath1.cons (T.comp₂ (T.id₂ g) α) BicatPath1.nil := rfl

theorem st_comp₁_app_app_fast (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r) (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a) :
    (((((st T).hom a b).comp₁ β α).1.app z).app x) =
      (strictifyBicat (T.hom z b)).comp₁ ((β.1.app z).app x) ((α.1.app z).app x) := rfl

theorem st_hcomp_idR_app_app_fast (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    {β₁ β₂ : ((st T).hom a b).Hom q r} (Ψ : ((st T).hom a b).Hom2 β₁ β₂)
    (α : ((st T).hom a b).Hom p q) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).hcomp Ψ (((st T).hom a b).id₂ α)).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp ((Ψ.app z).app x) ((strictifyBicat (T.hom z b)).id₂ ((α.1.app z).app x))) :=
  HEq.rfl

theorem st_hcomp_idL_app_app_fast (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r)
    {α₁ α₂ : ((st T).hom a b).Hom p q} (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).hcomp (((st T).hom a b).id₂ β) Φ).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp ((strictifyBicat (T.hom z b)).id₂ ((β.1.app z).app x)) ((Φ.app z).app x)) :=
  HEq.rfl

theorem s2_hcomp_idR_congr (S : Strict2Cat) {u v w : S.Obj}
    {g₁ g₂ g₁' g₂' : S.Hom v w} {f f' : S.Hom u v}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (hf : f = f')
    {Ψ : S.Hom2 g₁ g₂} {Ψ' : S.Hom2 g₁' g₂'} (hΨ : HEq Ψ Ψ') :
    HEq (S.hcomp Ψ (S.id₂ f)) (S.hcomp Ψ' (S.id₂ f')) := by
  subst hg₁; subst hg₂; subst hf; cases hΨ; exact HEq.rfl

theorem s2_hcomp_idL_congr (S : Strict2Cat) {u v w : S.Obj}
    {g g' : S.Hom v w} {f₁ f₂ f₁' f₂' : S.Hom u v}
    (hg : g = g') (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂')
    {Φ : S.Hom2 f₁ f₂} {Φ' : S.Hom2 f₁' f₂'} (hΦ : HEq Φ Φ') :
    HEq (S.hcomp (S.id₂ g) Φ) (S.hcomp (S.id₂ g') Φ') := by
  subst hg; subst hf₁; subst hf₂; cases hΦ; exact HEq.rfl

theorem st_hcomp_eqToHom₂_idR_eq (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ : (st T).Hom₁ a b} {γ₁ γ₂ : ((st T).hom a b).Hom p₁ p₂}
    (h : γ₁ = γ₂) (α : ((st T).hom a b).Hom p₀ p₁) :
    ((st T).hom a b).hcomp (((st T).hom a b).eqToHom₂ h) (((st T).hom a b).id₂ α) =
      ((st T).hom a b).eqToHom₂ (congrArg (fun t => ((st T).hom a b).comp₁ t α) h) := by
  subst h; exact ((st T).hom a b).hcomp_id γ₁ α

theorem st_hcomp_idL_id₁_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ : (st T).Hom₁ a b}
    {α₁ α₂ : ((st T).hom a b).Hom p₀ p₁} (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).hcomp (((st T).hom a b).id₂ (((st T).hom a b).id₁ p₁)) Φ).app z).app x)
      ((Φ.app z).app x) :=
  st_hcomp_idL_eqToHom₁_app_app_heq T rfl rfl Φ z x

theorem st_hcomp_idR_idL_strip_heq (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ : (st T).Hom₁ a b}
    {γ₁ γ₂ : ((st T).hom a b).Hom p₁ p₂}
    (Φ : ((st T).hom a b).Hom2 γ₁ γ₂)
    (α : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).hcomp
      (((st T).hom a b).hcomp (((st T).hom a b).id₂ (((st T).hom a b).id₁ p₂)) Φ)
      (((st T).hom a b).id₂ α)).app z).app x)
      (((((st T).hom a b).hcomp Φ (((st T).hom a b).id₂ α)).app z).app x) := by
  let C := (st T).hom a b
  have h1 := C.id_hcomp Φ
  have h2 := congrArg (fun t => C.hcomp t (C.id₂ α)) h1
  have hL : C.hcomp (C.vcomp (C.eqToHom₂ (C.id_comp₁ γ₂)) (C.hcomp (C.id₂ (C.id₁ p₂)) Φ)) (C.id₂ α) =
      C.vcomp (C.eqToHom₂ (congrArg (fun t => C.comp₁ t α) (C.id_comp₁ γ₂)))
        (C.hcomp (C.hcomp (C.id₂ (C.id₁ p₂)) Φ) (C.id₂ α)) := by
    have hi := C.interchange (C.eqToHom₂ (C.id_comp₁ γ₂)) (C.hcomp (C.id₂ (C.id₁ p₂)) Φ) (C.id₂ α) (C.id₂ α)
    rw [C.id_vcomp, st_hcomp_eqToHom₂_idR_eq] at hi
    exact hi.symm
  have hR : C.hcomp (C.vcomp Φ (C.eqToHom₂ (C.id_comp₁ γ₁))) (C.id₂ α) =
      C.vcomp (C.hcomp Φ (C.id₂ α)) (C.eqToHom₂ (congrArg (fun t => C.comp₁ t α) (C.id_comp₁ γ₁))) := by
    have hi := C.interchange Φ (C.eqToHom₂ (C.id_comp₁ γ₁)) (C.id₂ α) (C.id₂ α)
    rw [C.id_vcomp, st_hcomp_eqToHom₂_idR_eq] at hi
    exact hi.symm
  rw [hL, hR] at h2
  have hEL := st_eqToHom₂_vcomp_left_heq T (congrArg (fun t => C.comp₁ t α) (C.id_comp₁ γ₂))
    (C.hcomp (C.hcomp (C.id₂ (C.id₁ p₂)) Φ) (C.id₂ α)) z x
  have hER := st_eqToHom₂_vcomp_right_heq T (C.hcomp Φ (C.id₂ α))
    (congrArg (fun t => C.comp₁ t α) (C.id_comp₁ γ₁)) z x
  exact hEL.symm.trans ((heq_of_eq (congrArg (fun m => (m.app z).app x) h2)).trans hER)

theorem st_hcomp_idR_eqToHom₁_strip_heq (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ p₃ : (st T).Hom₁ a b} (hp : p₂ = p₃)
    {β : ((st T).hom a b).Hom p₂ p₃} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    {γ₁ γ₂ : ((st T).hom a b).Hom p₁ p₂}
    (Φ : ((st T).hom a b).Hom2 γ₁ γ₂)
    (α : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).hcomp
      (((st T).hom a b).hcomp (((st T).hom a b).id₂ β) Φ)
      (((st T).hom a b).id₂ α)).app z).app x)
      (((((st T).hom a b).hcomp Φ (((st T).hom a b).id₂ α)).app z).app x) := by
  subst hp; subst hβ
  exact st_hcomp_idR_idL_strip_heq T Φ α z x

private theorem yoneda_unit_p2Inv_core (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      ((((((st T).hom a c).hcomp
        ((st T).whiskerR₃ (((st T).hom b c).vcomp (δFwdInv T g)
          (((st T).hom b c).eqToHom₂ (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g))))) (.cons f .nil))
        (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))).app z).app x))
      ((strictifyBicat (T.hom z c)).hcomp
        (lift12 (T.hom z c) (T.muInv g (T.comp₁ f x)))
        ((strictifyBicat (T.hom z c)).id₂ (.cons (T.assoc₂ (T.comp₁ g (T.id₁ b)) f x) .nil))) := by
  refine st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl ?_ ?_ ?_ ?_
  · exact st_whiskerR₂_congr_app_app_heq T (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g))) (.cons f .nil) z x
      (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  · exact st_whiskerR₂_app_app_heq_of T (δFwdSrc T g) (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (δFwdSrc_app_app_eq T g z (T.comp₁ f x)))
  · exact heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ g (T.id₁ b)) f z x)
  · exact st_whiskerR₃_app_app_heq_of T _ (.cons f .nil) z x (T.comp₁ f x) rfl
      (δInv_app_app_heq T g z (T.comp₁ f x))

theorem st_hcomp_idR_eqToHom₁_strip_heq_bridge (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ p₃ : (st T).Hom₁ a b} (hp : p₂ = p₃)
    {β : ((st T).hom a b).Hom p₂ p₃} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    {γ₁ γ₂ : ((st T).hom a b).Hom p₁ p₂}
    (Φ : ((st T).hom a b).Hom2 γ₁ γ₂)
    (α : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a)
    {τ : Type} {v : τ}
    {γ₁' γ₂' : ((st T).hom a b).Hom p₁ p₃}
    {Φ' : ((st T).hom a b).Hom2 γ₁' γ₂'}
    (hγ₁ : HEq γ₁ γ₁') (hγ₂ : HEq γ₂ γ₂') (hΦ : HEq Φ Φ')
    (hv : HEq (((((st T).hom a b).hcomp Φ' (((st T).hom a b).id₂ α)).app z).app x) v) :
    HEq (((((st T).hom a b).hcomp
      (((st T).hom a b).hcomp (((st T).hom a b).id₂ β) Φ)
      (((st T).hom a b).id₂ α)).app z).app x) v := by
  subst hp; subst hβ; cases hγ₁; cases hγ₂; cases hΦ
  exact (st_hcomp_idR_idL_strip_heq T Φ α z x).trans hv

private theorem yoneda_unit_p2Inv_heq (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      ((((((st T).hom a c).hcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).id₂ ((st T).whiskerR₂ (((st T).hom b c).eqToHom₁ ((st T).comp₁_id (.cons g .nil))) (.cons f .nil)))
          ((st T).whiskerR₃ (((st T).hom b c).vcomp (δFwdInv T g)
            (((st T).hom b c).eqToHom₂ (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g))))) (.cons f .nil)))
        (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))).app z).app x))
      ((strictifyBicat (T.hom z c)).hcomp
        (lift12 (T.hom z c) (T.muInv g (T.comp₁ f x)))
        ((strictifyBicat (T.hom z c)).id₂ (.cons (T.assoc₂ (T.comp₁ g (T.id₁ b)) f x) .nil))) :=
  st_hcomp_idR_eqToHom₁_strip_heq_bridge T
    (congrArg (fun q => (st T).comp₁ q (.cons f .nil)) ((st T).comp₁_id (.cons g .nil)))
    (st_whiskerR₂_eqToHom₁_eq T ((st T).comp₁_id (.cons g .nil)) (.cons f .nil))
    _ _ z x HEq.rfl HEq.rfl HEq.rfl (yoneda_unit_p2Inv_core T g f x)

private theorem yoneda_unit_comp3_idF_heq (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let rTgt := T.comp₂ (T.rightUnitor₂ g) (T.id₂ (T.comp₁ f x))
    let a2 := T.assoc₂ (T.comp₁ g (T.id₁ b)) f x
    let k_p3 := T.comp₂ (T.id₂ (T.comp₁ g (T.id₁ b))) (T.comp₂ (T.id₂ f) (T.id₂ x))
    let d_f := (T.comp z a b).mapIdInv (f, x)
    let d_k := (T.comp z b c).mapIdInv (T.comp₁ g (T.id₁ b), T.comp₁ f x)
    let d_tot := B.vcomp d_k (T.comp₃ (T.id₃ (T.id₂ (T.comp₁ g (T.id₁ b)))) d_f)
    let d_tot' : S.Hom2 (.cons k_p3 .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x))))
        (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x)))))
    HEq
      ((((((st T).hom a c).hcomp ((st T).toGPSTricategory.comp₃
          ((st T).toGPSTricategory.id₃ (y₂_st T (T.rightUnitor₂ g))) (stMapIdInv T f))
        (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))).app z).app x))
      (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil))) := by
  intro B S rTgt a2 k_p3 d_f d_k d_tot d_tot'
  have hMapId_f : HEq (((((st T).whiskerL₃ (.cons (T.comp₁ g (T.id₁ b)) .nil) (stMapIdInv T f)).app z).app x)) d_tot' := by
    refine (st_whiskerL₃_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (stMapIdInv T f) z x).trans ?_
    have h0 := congrArg (strictifyMap (gpsCompL T z b c (T.comp₁ g (T.id₁ b)))).mapHom2
      (stMapIdInv_app_fwd T f z x)
    have h1 := strictifyMap_idInv_app (gpsCompL T z b c (T.comp₁ g (T.id₁ b))) d_f
    have hMapId : (gpsCompL T z b c (T.comp₁ g (T.id₁ b))).mapIdInv (T.comp₁ f x) = d_k := by
      dsimp only [gpsCompL, Pseudofunctor.comp, Pseudofunctor.fixLeft, d_k]
      rw [(T.comp z b c).map_id₂]
      first | exact (T.hom z c).id_vcomp _ | exact (T.hom z c).vcomp_id _
    rw [hMapId] at h1
    erw [h0]
    exact heq_of_eq h1
  have hrTgt_w : ((((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil)).1.app z).app x) = .cons rTgt .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hkp3_w : ((((st T).whiskerL₂ (.cons (T.comp₁ g (T.id₁ b)) .nil) (y₂_st T (T.id₂ f))).1.app z).app x) = .cons k_p3 .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (y₂_st T (T.id₂ f)) z x)
  have hid_f_w : ((((st T).whiskerL₂ (.cons (T.comp₁ g (T.id₁ b)) .nil) (((st T).hom a b).id₁ (.cons f .nil))).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (((st T).hom a b).id₁ (.cons f .nil)) z x)
  refine st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl ?_ ?_ ?_ ?_
  · exact heq_of_eq (st_toGPS_comp₂_app_app_eq T (y₂_st T (T.rightUnitor₂ g)) (y₂_st T (T.id₂ f)) z x hrTgt_w hkp3_w)
  · exact heq_of_eq (st_toGPS_comp₂_app_app_eq T (y₂_st T (T.rightUnitor₂ g)) (((st T).hom a b).id₁ (.cons f .nil)) z x hrTgt_w hid_f_w)
  · exact heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ g (T.id₁ b)) f z x)
  · exact st_toGPS_comp₃_idL_app_app_heq T (y₂_st T (T.rightUnitor₂ g)) (stMapIdInv T f) z x rfl rfl rfl
      (heq_of_eq hrTgt_w) (heq_of_eq hkp3_w) (heq_of_eq hid_f_w) hMapId_f

theorem st_comp₁_eqToHom₁_left_eq_heq (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ : (st T).Hom₁ a b} (hp : p₁ = p₂)
    {β : ((st T).hom a b).Hom p₁ p₂} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    (α : ((st T).hom a b).Hom p₀ p₁) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).comp₁ β α).1.app z).app x) ((α.1.app z).app x) := by
  subst hp; subst hβ
  exact heq_of_eq (congrArg (fun m => (m.1.app z).app x) (((st T).hom a b).id_comp₁ α))

theorem st_comp₁_eqToHom₁_left_bridge (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ : (st T).Hom₁ a b} (hp : p₁ = p₂)
    {β : ((st T).hom a b).Hom p₁ p₂} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    (α : ((st T).hom a b).Hom p₀ p₁) (z : T.Obj) (x : T.Hom₁ z a)
    {τ : Type} {v : τ}
    {α' : ((st T).hom a b).Hom p₀ p₂} (hα : HEq α α')
    (hv : HEq ((α'.1.app z).app x) v) :
    HEq (((((st T).hom a b).comp₁ β α).1.app z).app x) v := by
  subst hp; subst hβ; cases hα
  exact (st_comp₁_eqToHom₁_left_eq_heq T rfl rfl α z x).trans hv

private theorem yoneda_unit_u1_heq (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let u1 := T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))
    HEq ((((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil))).1.app z).app x)
      (BicatPath1.cons u1 BicatPath1.nil) :=
  st_whiskerL₂_mapHom_heq_of T (.cons g .nil) _ z x rfl rfl
    (BicatPath1.cons (T.leftUnitor₂ (T.comp₁ f x)) BicatPath1.nil)
    (st_whiskerR₂_app_app_heq_of T (stLeftUnitTo' T b) (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (stLeftUnitTo'_app_app_eq T b z (T.comp₁ f x))))
    HEq.rfl

private theorem yoneda_unit_p1_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      ((((((st T).hom a c).hcomp
        (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil))))
        (ωFwdInv T g (T.id₁ b) f)).app z).app x))
      ((strictifyBicat (T.hom z c)).hcomp
        ((strictifyBicat (T.hom z c)).id₂ (.cons (T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))) .nil))
        (lift32 (T.hom z c) (T.pentHom g (T.id₁ b) f x))) :=
  st_hcomp_idL_app_app_heq T
    ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)))
    (ωFwdInv T g (T.id₁ b) f) z x rfl rfl rfl
    (yoneda_unit_u1_heq T g f x)
    (heq_of_eq (ωFwdTgt_app_app_eq T g (T.id₁ b) f x))
    (heq_of_eq (ωFwdSrc_app_app_eq T g (T.id₁ b) f x))
    (ωFwdInv_app_app_heq T g (T.id₁ b) f x)

private theorem yoneda_unit_p1_heq (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      ((((((st T).hom a c).hcomp
        (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil)))))
        (((st T).hom a c).hcomp
          (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil))))
          (ωFwdInv T g (T.id₁ b) f))).app z).app x))
      ((strictifyBicat (T.hom z c)).hcomp
        ((strictifyBicat (T.hom z c)).id₂ (.cons (T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))) .nil))
        (lift32 (T.hom z c) (T.pentHom g (T.id₁ b) f x))) :=
  (st_hcomp_idL_eqToHom₁_app_app_heq T
    (congrArg ((st T).comp₁ (.cons g .nil)) ((st T).id_comp₁ (.cons f .nil)))
    (st_whiskerL₂_eqToHom₁_eq T (.cons g .nil) ((st T).id_comp₁ (.cons f .nil))) _ z x).trans
    (yoneda_unit_p1_pure T g f x)

private theorem yoneda_unit_r1Inv_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      ((((((st T).hom a c).hcomp
        (((st T).hom a c).hcomp
          ((st T).whiskerL₃ (.cons g .nil) (γFwdInv T f))
          (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
        (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f)))).app z).app x))
      ((strictifyBicat (T.hom z c)).hcomp
        (lift12 (T.hom z c) ((T.hom z c).vcomp (T.comp2L_split g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
          (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamInv f x))))
        ((strictifyBicat (T.hom z c)).id₂ (.cons (T.assoc₂ g (T.comp₁ (T.id₁ b) f) x)
          (.cons (T.comp₂ (T.assoc₂ g (T.id₁ b) f) (T.id₂ x)) .nil)))) := by
  let B := T.hom z c
  let S := strictifyBicat B
  let u1 := T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))
  let u2 := T.comp₂ (T.id₂ g) (T.assoc₂ (T.id₁ b) f x)
  let u3 := T.assoc₂ g (T.comp₁ (T.id₁ b) f) x
  let u4 := T.comp₂ (T.assoc₂ g (T.id₁ b) f) (T.id₂ x)
  let w1 := T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x))
  let m1Inv : B.Hom2 w1 (B.comp₁ u1 u2) :=
    B.vcomp (T.comp2L_split g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
      (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamInv f x))
  have hu3 : (((stBinCompTo' T g (T.comp₁ (T.id₁ b) f)).1.app z).app x) = .cons u3 .nil :=
    stBinCompTo'_app_app_eq T g (T.comp₁ (T.id₁ b) f) z x
  have hγInv_pt : HEq (((((st T).whiskerL₃ (.cons g .nil) (γFwdInv T f)).app z).app x)) (lift12 B m1Inv) := by
    refine (st_whiskerL₃_app_app_heq T (.cons g .nil) (γFwdInv T f) z x).trans ?_
    have hMapEq := s2_mapHom2_heq ((eval1G T (.cons g .nil)).app z) rfl
      (γFwdSrc_app_app_eq T f z x) (γFwdInv_app_app_heq T f z x)
    exact hMapEq.trans (heq_of_eq (strictifyMap_lift12 (gpsCompL T z b c g) (T.lamInv f x)))
  have hγSrc_pt : HEq ((((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f))).1.app z).app x) (BicatPath1.cons w1 BicatPath1.nil) :=
    st_whiskerL₂_app_app_heq T (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)) z x
  have hγTgt_pt : HEq ((((st T).whiskerL₂ (.cons g .nil) (γFwdSrc T f)).1.app z).app x)
      (BicatPath1.cons u1 (BicatPath1.cons u2 BicatPath1.nil)) :=
    st_whiskerL₂_mapHom_heq_of T (.cons g .nil) (γFwdSrc T f) z x rfl rfl
      (.cons (T.leftUnitor₂ (T.comp₁ f x)) (.cons (T.assoc₂ (T.id₁ b) f x) .nil))
      (heq_of_eq (γFwdSrc_app_app_eq T f z x))
      HEq.rfl
  have hIn2 := st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl hγSrc_pt hγTgt_pt (heq_of_eq hu3) hγInv_pt
  have hSrc2 := st_comp₁_app_app_eq T _ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)) z x (eq_of_heq hγSrc_pt) hu3
  have hTgt2 := st_comp₁_app_app_eq T _ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)) z x (eq_of_heq hγTgt_pt) hu3
  have hOut := st_hcomp_idR_app_app_heq T _ (y₂_st T (T.assoc₂ g (T.id₁ b) f)) z x rfl rfl rfl
    (heq_of_eq hSrc2) (heq_of_eq hTgt2) HEq.rfl hIn2
  have hAssoc : S.hcomp (S.hcomp (lift12 B m1Inv) (S.id₂ (.cons u3 .nil))) (S.id₂ (.cons u4 .nil)) =
      S.hcomp (lift12 B m1Inv) (S.id₂ (.cons u3 (.cons u4 .nil))) := by
    have ha := S.hcomp_assoc (lift12 B m1Inv) (S.id₂ (.cons u3 .nil)) (S.id₂ (.cons u4 .nil))
    change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at ha
    rw [S.id_vcomp, S.vcomp_id] at ha
    exact ha.trans (congrArg (S.hcomp _) (S.hcomp_id _ _))
  exact hOut.trans (heq_of_eq hAssoc)

private theorem yoneda_unit_r2Inv_in2_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let w1 := T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x))
    let u3 := T.assoc₂ g (T.comp₁ (T.id₁ b) f) x
    let k_r2 := T.comp₂ (T.id₂ g) (T.id₂ (T.comp₁ f x))
    let d_g := (T.comp z b c).mapIdInv (g, T.comp₁ f x)
    let d_g' : S.Hom2 (.cons k_r2 .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ g (T.comp₁ f x))))
        (B.hcomp d_g (B.id₂ (B.id₁ (T.comp₁ g (T.comp₁ f x)))))
    HEq
      ((((((st T).hom a c).hcomp
        (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T g) (.cons f .nil))
          (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))))
        (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))).app z).app x))
      (S.hcomp (S.hcomp d_g' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil))) := by
  intro B S w1 u3 k_r2 d_g d_g'
  have hu3 : (((stBinCompTo' T g (T.comp₁ (T.id₁ b) f)).1.app z).app x) = .cons u3 .nil :=
    stBinCompTo'_app_app_eq T g (T.comp₁ (T.id₁ b) f) z x
  have hMapId_g : HEq (((((st T).whiskerR₃ (stMapIdInv T g) (.cons f .nil)).app z).app x)) d_g' :=
    st_whiskerR₃_app_app_heq_of T (stMapIdInv T g) (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (stMapIdInv_app_fwd T g z (T.comp₁ f x)))
  have hkr2_w : ((((st T).whiskerR₂ (y₂_st T (T.id₂ g)) (.cons f .nil)).1.app z).app x) = .cons k_r2 .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.id₂ g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hid_g_w : ((((st T).whiskerR₂ (((st T).hom b c).id₁ (.cons g .nil)) (.cons f .nil)).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (((st T).hom b c).id₁ (.cons g .nil)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hw1_w : ((((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f))).1.app z).app x) = .cons w1 .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)) z x)
  have hIn := st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl (heq_of_eq hkr2_w) (heq_of_eq hid_g_w) (heq_of_eq hw1_w) hMapId_g
  exact st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hkr2_w hw1_w))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hid_g_w hw1_w))
    (heq_of_eq hu3) hIn

private theorem r2_hSrc_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (((((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)))).1.app z).app x) =
      .cons (T.assoc₂ g f x) (.cons (T.comp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.id₂ x)) .nil) :=
  st_comp₁_app_app_eq T _ _ z x (stBinCompTo'_app_app_eq T g f z x) rfl

private theorem r2_hMid_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T (T.id₂ g)) (y₂_st T (T.leftUnitor₂ f)))
      (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ g) (T.id₂ (T.comp₁ f x)))
        (.cons (T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x)))
          (.cons (T.assoc₂ g (T.comp₁ (T.id₁ b) f) x) .nil)) := by
  have hkr2_w := eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.id₂ g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hw1_w := eq_of_heq (st_whiskerL₂_app_app_heq T (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)) z x)
  exact st_comp₁_app_app_eq T _ _ z x
    ((st_interSrc_app_app T _ _ z x).trans (s2_comp₁_eq (strictifyBicat (T.hom z c)) hkr2_w hw1_w))
    (stBinCompTo'_app_app_eq T g (T.comp₁ (T.id₁ b) f) z x)

private theorem r2_hTgt_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (((((st T).hom a c).comp₁ ((st T).interSrc (((st T).hom b c).id₁ (.cons g .nil)) (y₂_st T (T.leftUnitor₂ f)))
      (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x)))
        (.cons (T.assoc₂ g (T.comp₁ (T.id₁ b) f) x) .nil) := by
  have hid_g_w := eq_of_heq (st_whiskerR₂_app_app_heq_of T (((st T).hom b c).id₁ (.cons g .nil)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hw1_w := eq_of_heq (st_whiskerL₂_app_app_heq T (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)) z x)
  exact st_comp₁_app_app_eq T _ _ z x
    ((st_interSrc_app_app T _ _ z x).trans (s2_comp₁_eq (strictifyBicat (T.hom z c)) hid_g_w hw1_w))
    (stBinCompTo'_app_app_eq T g (T.comp₁ (T.id₁ b) f) z x)

private theorem yoneda_unit_r2Inv_in3_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    HEq
      ((((((st T).hom a c).vcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T g) (.cons f .nil))
            (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))))
          (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
        (yonedaCompNatHom' T (T.id₂ g) (T.leftUnitor₂ f))).app z).app x))
      (lift2 B ((T.assoc z a b c).toFun.natHom
        (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
        ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x))) :=
  (st_vcomp_app_app_heq_gen T _ _ z x rfl rfl
    (heq_of_eq (r2_hSrc_pure T g f x)) (heq_of_eq (r2_hMid_pure T g f x)) (heq_of_eq (r2_hTgt_pure T g f x))
    (yoneda_unit_r2Inv_in2_pure T g f x)
    (yonedaCompNatHom'_app_app_heq T (T.id₂ g) (T.leftUnitor₂ f) z x)).trans
    (heq_of_eq (yoneda_unit_r2Inv_eq T g f x))

private theorem yoneda_unit_r2Inv_heq_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let u4 := T.comp₂ (T.assoc₂ g (T.id₁ b) f) (T.id₂ x)
    HEq
      ((((((st T).hom a c).hcomp
        (((st T).hom a c).vcomp
          (((st T).hom a c).hcomp
            (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T g) (.cons f .nil))
              (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))))
            (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
          (yonedaCompNatHom' T (T.id₂ g) (T.leftUnitor₂ f)))
        (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f)))).app z).app x))
      (S.hcomp (lift2 B ((T.assoc z a b c).toFun.natHom
        (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
        ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x)))
        (S.id₂ (.cons u4 .nil))) :=
  st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl
    (heq_of_eq (r2_hSrc_pure T g f x))
    (heq_of_eq (r2_hTgt_pure T g f x))
    HEq.rfl
    (yoneda_unit_r2Inv_in3_pure T g f x)

private theorem yoneda_unit_comp3_idF_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let rTgt := T.comp₂ (T.rightUnitor₂ g) (T.id₂ (T.comp₁ f x))
    let a2 := T.assoc₂ (T.comp₁ g (T.id₁ b)) f x
    let k_p3 := T.comp₂ (T.id₂ (T.comp₁ g (T.id₁ b))) (T.comp₂ (T.id₂ f) (T.id₂ x))
    let d_f := (T.comp z a b).mapIdInv (f, x)
    let d_k := (T.comp z b c).mapIdInv (T.comp₁ g (T.id₁ b), T.comp₁ f x)
    let d_tot := B.vcomp d_k (T.comp₃ (T.id₃ (T.id₂ (T.comp₁ g (T.id₁ b)))) d_f)
    let d_tot' : S.Hom2 (.cons k_p3 .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x))))
        (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x)))))
    HEq
      ((((((st T).hom a c).hcomp
        (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil)))
          ((st T).whiskerL₃ (.cons (T.comp₁ g (T.id₁ b)) .nil) (stMapIdInv T f)))
        (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))).app z).app x))
      (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil))) := by
  intro B S rTgt a2 k_p3 d_f d_k d_tot d_tot'
  have hMapId_f : HEq (((((st T).whiskerL₃ (.cons (T.comp₁ g (T.id₁ b)) .nil) (stMapIdInv T f)).app z).app x)) d_tot' := by
    refine (st_whiskerL₃_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (stMapIdInv T f) z x).trans ?_
    have h0 := congrArg (strictifyMap (gpsCompL T z b c (T.comp₁ g (T.id₁ b)))).mapHom2
      (stMapIdInv_app_fwd T f z x)
    have h1 := strictifyMap_idInv_app (gpsCompL T z b c (T.comp₁ g (T.id₁ b))) d_f
    have hMapId : (gpsCompL T z b c (T.comp₁ g (T.id₁ b))).mapIdInv (T.comp₁ f x) = d_k := by
      dsimp only [gpsCompL, Pseudofunctor.comp, Pseudofunctor.fixLeft, d_k]
      rw [(T.comp z b c).map_id₂]
      first | exact (T.hom z c).id_vcomp _ | exact (T.hom z c).vcomp_id _
    rw [hMapId] at h1
    erw [h0]
    exact heq_of_eq h1
  have hrTgt_w : ((((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil)).1.app z).app x) = .cons rTgt .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hkp3_w : ((((st T).whiskerL₂ (.cons (T.comp₁ g (T.id₁ b)) .nil) (y₂_st T (T.id₂ f))).1.app z).app x) = .cons k_p3 .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (y₂_st T (T.id₂ f)) z x)
  have hid_f_w : ((((st T).whiskerL₂ (.cons (T.comp₁ g (T.id₁ b)) .nil) (((st T).hom a b).id₁ (.cons f .nil))).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (((st T).hom a b).id₁ (.cons f .nil)) z x)
  have hIn := st_hcomp_idL_app_app_heq T _ _ z x rfl rfl rfl
    (heq_of_eq hrTgt_w) (heq_of_eq hkp3_w) (heq_of_eq hid_f_w) hMapId_f
  exact st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hrTgt_w hkp3_w))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hrTgt_w hid_f_w))
    (heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ g (T.id₁ b)) f z x)) hIn

theorem gray_toGPS_comp₃_idL_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    (β : G.Hom₂ g₁ g₂) {α₁ α₂ : G.Hom₂ f₁ f₂} (Φ : G.Hom₃ α₁ α₂) :
    G.toGPSTricategory.comp₃ (G.toGPSTricategory.id₃ β) Φ =
      (G.hom a c).hcomp ((G.hom a c).id₂ (G.whiskerR₂ β f₂)) (G.whiskerL₃ g₁ Φ) := by
  change (G.hom a c).hcomp (G.whiskerR₃ ((G.hom b c).id₂ β) f₂) (G.whiskerL₃ g₁ Φ) = _
  rw [G.whiskerR₃_id]

theorem gray_toGPS_comp₃_idR_eq (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ g₁ g₂} (Ψ : G.Hom₃ β₁ β₂) (α : G.Hom₂ f₁ f₂) :
    G.toGPSTricategory.comp₃ Ψ (G.toGPSTricategory.id₃ α) =
      (G.hom a c).hcomp (G.whiskerR₃ Ψ f₂) ((G.hom a c).id₂ (G.whiskerL₂ g₁ α)) := by
  change (G.hom a c).hcomp (G.whiskerR₃ Ψ f₂) (G.whiskerL₃ g₁ ((G.hom a b).id₂ α)) = _
  rw [G.whiskerL₃_id]

theorem s2_hcomp_idL_vcomp_eqToHom₂ {C : Strict2Cat} {p q r : C.Obj}
    (β : C.Hom q r) {α₀ α₁ α₂ α₃ : C.Hom p q}
    (h1 : α₂ = α₃) (h2 : α₀ = α₁) (Φ : C.Hom2 α₁ α₂) :
    C.hcomp (C.id₂ β) (C.vcomp (C.eqToHom₂ h1) (C.vcomp Φ (C.eqToHom₂ h2))) =
      C.vcomp (C.eqToHom₂ (congrArg (C.comp₁ β) h1))
        (C.vcomp (C.hcomp (C.id₂ β) Φ) (C.eqToHom₂ (congrArg (C.comp₁ β) h2))) := by
  subst h1; subst h2
  simp only [C.eqToHom₂_rfl, C.vcomp_id, C.id_vcomp]

theorem gray_whiskerL₃_vcomp_eqToHom₂ (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b}
    {α₀ α₁ α₂ : (G.hom a b).Hom f₁ f₂} (h : α₀ = α₁) (Φ : (G.hom a b).Hom2 α₁ α₂) :
    G.whiskerL₃ g ((G.hom a b).vcomp Φ ((G.hom a b).eqToHom₂ h)) =
      (G.hom a c).vcomp (G.whiskerL₃ g Φ) ((G.hom a c).eqToHom₂ (congrArg (G.whiskerL₂ g) h)) := by
  subst h
  rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).vcomp_id, (G.hom a c).eqToHom₂_rfl, (G.hom a c).vcomp_id]

theorem s2_hcomp_idR_vcomp_eqToHom₂ {C : Strict2Cat} {p q r : C.Obj}
    {β₀ β₁ β₂ : C.Hom q r} (h : β₀ = β₁) (Ψ : C.Hom2 β₁ β₂) (α : C.Hom p q) :
    C.hcomp (C.vcomp Ψ (C.eqToHom₂ h)) (C.id₂ α) =
      C.vcomp (C.hcomp Ψ (C.id₂ α)) (C.eqToHom₂ (congrArg (fun t => C.comp₁ t α) h)) := by
  subst h
  rw [C.eqToHom₂_rfl, C.vcomp_id, C.eqToHom₂_rfl, C.vcomp_id]

theorem s2_hcomp_idL_vcomp_eqToHom₂_right {C : Strict2Cat} {p q r : C.Obj}
    (β : C.Hom q r) {α₀ α₁ α₂ : C.Hom p q} (h : α₀ = α₁) (Φ : C.Hom2 α₁ α₂) :
    C.hcomp (C.id₂ β) (C.vcomp Φ (C.eqToHom₂ h)) =
      C.vcomp (C.hcomp (C.id₂ β) Φ) (C.eqToHom₂ (congrArg (C.comp₁ β) h)) := by
  subst h
  rw [C.eqToHom₂_rfl, C.vcomp_id, C.eqToHom₂_rfl, C.vcomp_id]

theorem s2_hcomp_idR2_id_strip_eq {C : Strict2Cat} {p₀ p₁ p₂ p₃ : C.Obj}
    {β : C.Hom p₃ p₃} (hβ : β = C.id₁ p₃)
    {γ₁ γ₂ : C.Hom p₂ p₃} (Φ : C.Hom2 γ₁ γ₂)
    (α₁ : C.Hom p₁ p₂) (α₂ : C.Hom p₀ p₁) :
    C.hcomp (C.hcomp (C.hcomp (C.id₂ β) Φ) (C.id₂ α₁)) (C.id₂ α₂) =
      C.vcomp (C.eqToHom₂ (by subst hβ; exact congrArg (fun t => C.comp₁ (C.comp₁ t α₁) α₂) (C.id_comp₁ γ₂).symm))
        (C.vcomp (C.hcomp (C.hcomp Φ (C.id₂ α₁)) (C.id₂ α₂))
          (C.eqToHom₂ (by subst hβ; exact congrArg (fun t => C.comp₁ (C.comp₁ t α₁) α₂) (C.id_comp₁ γ₁)))) := by
  subst hβ
  have h1 := C.id_hcomp Φ
  have h1' : C.hcomp (C.id₂ (C.id₁ p₃)) Φ =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ γ₂).symm)
        (C.vcomp Φ (C.eqToHom₂ (C.id_comp₁ γ₁))) := by
    have ha := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ γ₂).symm)) h1
    rw [← C.vcomp_assoc, s2_eqToHom₂_vcomp, C.eqToHom₂_rfl, C.id_vcomp] at ha
    exact ha
  have hStepL : ∀ {u v w : C.Hom p₂ p₃} (e : v = w) (Ψ : C.Hom2 u v),
      C.hcomp (C.hcomp (C.vcomp (C.eqToHom₂ e) Ψ) (C.id₂ α₁)) (C.id₂ α₂) =
      C.vcomp (C.eqToHom₂ (congrArg (fun t => C.comp₁ (C.comp₁ t α₁) α₂) e))
        (C.hcomp (C.hcomp Ψ (C.id₂ α₁)) (C.id₂ α₂)) := by
    intro u v w e Ψ; subst e; rw [C.eqToHom₂_rfl, C.id_vcomp, C.eqToHom₂_rfl, C.id_vcomp]
  have hStepR : ∀ {u v w : C.Hom p₂ p₃} (e : u = v) (Ψ : C.Hom2 v w),
      C.hcomp (C.hcomp (C.vcomp Ψ (C.eqToHom₂ e)) (C.id₂ α₁)) (C.id₂ α₂) =
      C.vcomp (C.hcomp (C.hcomp Ψ (C.id₂ α₁)) (C.id₂ α₂))
        (C.eqToHom₂ (congrArg (fun t => C.comp₁ (C.comp₁ t α₁) α₂) e)) := by
    intro u v w e Ψ; subst e; rw [C.eqToHom₂_rfl, C.vcomp_id, C.eqToHom₂_rfl, C.vcomp_id]
  rw [h1', hStepL, hStepR]

theorem st_comp₁_comp₁_eqToHom₁_strip (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ p₃ : (st T).Hom₁ a b} (hp : p₂ = p₃)
    {β : ((st T).hom a b).Hom p₂ p₃} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    (γ : ((st T).hom a b).Hom p₁ p₂) (α : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).comp₁ (((st T).hom a b).comp₁ β γ) α).1.app z).app x)
      (((((st T).hom a b).comp₁ γ α).1.app z).app x) := by
  subst hp; subst hβ
  exact heq_of_eq (congrArg (fun m => ((((st T).hom a b).comp₁ m α).1.app z).app x) (((st T).hom a b).id_comp₁ γ))

theorem st_comp₁_comp₁_eqToHom₁_strip_bridge (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ p₃ : (st T).Hom₁ a b} (hp : p₂ = p₃)
    {β : ((st T).hom a b).Hom p₂ p₃} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    (γ : ((st T).hom a b).Hom p₁ p₂) (α : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a)
    {τ : Type} {v : τ}
    {γ' : ((st T).hom a b).Hom p₁ p₃} (hγ : HEq γ γ')
    (hv : HEq (((((st T).hom a b).comp₁ γ' α).1.app z).app x) v) :
    HEq (((((st T).hom a b).comp₁ (((st T).hom a b).comp₁ β γ) α).1.app z).app x) v := by
  subst hp; subst hβ; cases hγ
  exact (st_comp₁_comp₁_eqToHom₁_strip T rfl rfl γ α z x).trans hv

theorem st_comp₁_comp₁_comp₁_eqToHom₁_strip (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ p₃ p₄ : (st T).Hom₁ a b} (hp : p₃ = p₄)
    {β : ((st T).hom a b).Hom p₃ p₄} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    (γ : ((st T).hom a b).Hom p₂ p₃) (α₁ : ((st T).hom a b).Hom p₁ p₂) (α₂ : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).comp₁ (((st T).hom a b).comp₁ (((st T).hom a b).comp₁ β γ) α₁) α₂).1.app z).app x)
      (((((st T).hom a b).comp₁ (((st T).hom a b).comp₁ γ α₁) α₂).1.app z).app x) := by
  subst hp; subst hβ
  exact heq_of_eq (congrArg (fun m => ((((st T).hom a b).comp₁ (((st T).hom a b).comp₁ m α₁) α₂).1.app z).app x)
    (((st T).hom a b).id_comp₁ γ))

theorem st_comp₁_comp₁_comp₁_eqToHom₁_strip_bridge (T : GPSTricategory) {a b : T.Obj}
    {p₀ p₁ p₂ p₃ p₄ : (st T).Hom₁ a b} (hp : p₃ = p₄)
    {β : ((st T).hom a b).Hom p₃ p₄} (hβ : β = ((st T).hom a b).eqToHom₁ hp)
    (γ : ((st T).hom a b).Hom p₂ p₃) (α₁ : ((st T).hom a b).Hom p₁ p₂) (α₂ : ((st T).hom a b).Hom p₀ p₁)
    (z : T.Obj) (x : T.Hom₁ z a)
    {τ : Type} {v : τ}
    {γ' : ((st T).hom a b).Hom p₂ p₄} (hγ : HEq γ γ')
    (hv : HEq (((((st T).hom a b).comp₁ (((st T).hom a b).comp₁ γ' α₁) α₂).1.app z).app x) v) :
    HEq (((((st T).hom a b).comp₁ (((st T).hom a b).comp₁ (((st T).hom a b).comp₁ β γ) α₁) α₂).1.app z).app x) v := by
  subst hp; subst hβ; cases hγ
  exact (st_comp₁_comp₁_comp₁_eqToHom₁_strip T rfl rfl γ α₁ α₂ z x).trans hv

private theorem yoneda_unit_p2Inv_pure (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      ((((((st T).hom a c).hcomp
        ((st T).whiskerR₃ (δFwdInv T g) (.cons f .nil))
        (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))).app z).app x))
      ((strictifyBicat (T.hom z c)).hcomp
        (lift12 (T.hom z c) (T.muInv g (T.comp₁ f x)))
        ((strictifyBicat (T.hom z c)).id₂ (.cons (T.assoc₂ (T.comp₁ g (T.id₁ b)) f x) .nil))) :=
  st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl
    (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
    (st_whiskerR₂_app_app_heq_of T (δFwdSrc T g) (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (δFwdSrc_app_app_eq T g z (T.comp₁ f x))))
    (heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ g (T.id₁ b)) f z x))
    (st_whiskerR₃_app_app_heq_of T (δFwdInv T g) (.cons f .nil) z x (T.comp₁ f x) rfl
      (δFwdInv_app_app_heq T g z (T.comp₁ f x)))

private theorem s2_hcomp_idR_id_strip_eq {C : Strict2Cat} {p₀ p₁ p₂ : C.Obj}
    {β : C.Hom p₂ p₂} (hβ : β = C.id₁ p₂)
    {γ₁ γ₂ : C.Hom p₁ p₂} (Φ : C.Hom2 γ₁ γ₂)
    (α : C.Hom p₀ p₁) :
    C.hcomp (C.hcomp (C.id₂ β) Φ) (C.id₂ α) =
      C.vcomp (C.eqToHom₂ (by subst hβ; exact congrArg (fun t => C.comp₁ t α) (C.id_comp₁ γ₂).symm))
        (C.vcomp (C.hcomp Φ (C.id₂ α))
          (C.eqToHom₂ (by subst hβ; exact congrArg (fun t => C.comp₁ t α) (C.id_comp₁ γ₁)))) := by
  subst hβ
  have h1 := C.id_hcomp Φ
  have h1' : C.hcomp (C.id₂ (C.id₁ p₂)) Φ =
      C.vcomp (C.eqToHom₂ (C.id_comp₁ γ₂).symm)
        (C.vcomp Φ (C.eqToHom₂ (C.id_comp₁ γ₁))) := by
    have ha := congrArg (C.vcomp (C.eqToHom₂ (C.id_comp₁ γ₂).symm)) h1
    rw [← C.vcomp_assoc, s2_eqToHom₂_vcomp, C.eqToHom₂_rfl, C.id_vcomp] at ha
    exact ha
  have hStepL : ∀ {u v w : C.Hom p₁ p₂} (e : v = w) (Ψ : C.Hom2 u v),
      C.hcomp (C.vcomp (C.eqToHom₂ e) Ψ) (C.id₂ α) =
      C.vcomp (C.eqToHom₂ (congrArg (fun t => C.comp₁ t α) e)) (C.hcomp Ψ (C.id₂ α)) := by
    intro u v w e Ψ; subst e; rw [C.eqToHom₂_rfl, C.id_vcomp, C.eqToHom₂_rfl, C.id_vcomp]
  have hStepR : ∀ {u v w : C.Hom p₁ p₂} (e : u = v) (Ψ : C.Hom2 v w),
      C.hcomp (C.vcomp Ψ (C.eqToHom₂ e)) (C.id₂ α) =
      C.vcomp (C.hcomp Ψ (C.id₂ α)) (C.eqToHom₂ (congrArg (fun t => C.comp₁ t α) e)) := by
    intro u v w e Ψ; subst e; rw [C.eqToHom₂_rfl, C.vcomp_id, C.eqToHom₂_rfl, C.vcomp_id]
  rw [h1', hStepL, hStepR]

private theorem gray_p2Inv_strip_eq (G : GrayCategory) {a b c : G.Obj}
    {g₀ g₁ : G.Hom₁ b c} (f : G.Hom₁ a b)
    (e : (G.hom a c).Hom (G.comp₁ g₁ f) (G.comp₁ g₁ f)) (he : e = (G.hom a c).id₁ (G.comp₁ g₁ f))
    {α₀ α₁ α₂ : (G.hom b c).Hom g₀ g₁} (hα : α₀ = α₁) (Φ : (G.hom b c).Hom2 α₁ α₂)
    {p : G.Hom₁ a c} (γ : (G.hom a c).Hom p (G.comp₁ g₀ f)) :
    let C := G.hom a c
    C.hcomp (C.hcomp (C.id₂ e)
      (G.whiskerR₃ ((G.hom b c).vcomp Φ ((G.hom b c).eqToHom₂ hα)) f)) (C.id₂ γ) =
    C.vcomp (C.eqToHom₂ (by subst he; exact congrArg (fun t => C.comp₁ t γ) (C.id_comp₁ _).symm))
      (C.vcomp (C.hcomp (G.whiskerR₃ Φ f) (C.id₂ γ))
        (C.eqToHom₂ (by subst he; subst hα; exact congrArg (fun t => C.comp₁ t γ) (C.id_comp₁ _)))) := by
  subst he; subst hα
  intro C
  rw [(G.hom b c).eqToHom₂_rfl, (G.hom b c).vcomp_id]
  exact s2_hcomp_idR_id_strip_eq rfl (G.whiskerR₃ Φ f) γ

private theorem yonedaCompAdj_inv_eq (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (S2AdjEquiv.ofPsNatAdjEquiv (yonedaCompAdj T a b c) (g, f)).inv = stBinCompTo' T g f := rfl

private theorem s2_hcomp_idL_congr_eq {C : Strict2Cat} {p q r : C.Obj}
    {m₁ m₂ : C.Hom q r} (hm : m₁ = m₂)
    {α₁ α₂ : C.Hom p q} (Φ : C.Hom2 α₁ α₂) :
    C.hcomp (C.id₂ m₁) Φ =
      C.vcomp (C.eqToHom₂ (congrArg (fun m => C.comp₁ m α₂) hm.symm))
        (C.vcomp (C.hcomp (C.id₂ m₂) Φ) (C.eqToHom₂ (congrArg (fun m => C.comp₁ m α₁) hm))) := by
  subst hm; simp only [C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id]

private theorem s2_unit_lhs_rewrite {C : Strict2Cat} {p q : C.Obj}
    {a0 a1 a1' a2 a2' a3 a4 a5 a5' a6 a6' a7 : C.Hom p q}
    (e1 : a1 = a0)
    (f1 : C.Hom2 a2 a1) (e1L : a1' = a1) (f1' : C.Hom2 a2' a1') (e1R : a2 = a2')
    (hf1 : f1 = C.vcomp (C.eqToHom₂ e1L) (C.vcomp f1' (C.eqToHom₂ e1R)))
    (e2 : a3 = a2)
    (f2 f2' : C.Hom2 a4 a3) (hf2 : f2 = f2')
    (f3 f3' : C.Hom2 a5 a4) (hf3 : f3 = f3')
    (f4 : C.Hom2 a6 a5) (e4L : a5' = a5) (f4' : C.Hom2 a6' a5') (e4R : a6 = a6')
    (hf4 : f4 = C.vcomp (C.eqToHom₂ e4L) (C.vcomp f4' (C.eqToHom₂ e4R)))
    (f5 : C.Hom2 a7 a6) :
    C.vcomp (C.vcomp (C.eqToHom₂ e1) (C.vcomp f1 (C.vcomp (C.eqToHom₂ e2) (C.vcomp f2 (C.vcomp f3 f4))))) f5 =
    C.vcomp (C.eqToHom₂ (e1L.trans e1))
      (C.vcomp f1' (C.vcomp (C.eqToHom₂ (e2.trans e1R))
        (C.vcomp f2' (C.vcomp f3' (C.vcomp (C.eqToHom₂ e4L) (C.vcomp f4' (C.vcomp (C.eqToHom₂ e4R) f5))))))) := by
  subst hf1; subst hf2; subst hf3; subst hf4
  subst e1; subst e1L; subst e1R; subst e2; subst e4L; subst e4R
  simp only [C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id, C.vcomp_assoc]

private theorem s2_unit_rhs_rewrite {C : Strict2Cat} {p q : C.Obj}
    {b0 b1 b1' b2 b2' b3 b3' b4 b4' b5 b6 b7 : C.Hom p q}
    (e1 : b1 = b0)
    (p1 : C.Hom2 b2 b1) (e1L : b1' = b1) (p1' : C.Hom2 b2' b1') (e1R : b2 = b2')
    (hp1 : p1 = C.vcomp (C.eqToHom₂ e1L) (C.vcomp p1' (C.eqToHom₂ e1R)))
    (e2 : b3 = b2)
    (r1 : C.Hom2 b4 b3) (e2L : b3' = b3) (r1' : C.Hom2 b4' b3') (e2R : b4 = b4')
    (hr1 : r1 = C.vcomp (C.eqToHom₂ e2L) (C.vcomp r1' (C.eqToHom₂ e2R)))
    (e3 : b5 = b4)
    (r2 r2' : C.Hom2 b6 b5) (hr2 : r2 = r2')
    (e4 : b7 = b6) :
    C.vcomp (C.eqToHom₂ e1) (C.vcomp p1 (C.vcomp (C.eqToHom₂ e2) (C.vcomp r1 (C.vcomp (C.eqToHom₂ e3) (C.vcomp r2 (C.eqToHom₂ e4)))))) =
    C.vcomp (C.eqToHom₂ (e1L.trans e1))
      (C.vcomp p1'
        (C.vcomp (C.eqToHom₂ (e2L.trans (e2.trans e1R)))
          (C.vcomp r1'
            (C.vcomp (C.eqToHom₂ (e3.trans e2R))
              (C.vcomp r2' (C.eqToHom₂ e4)))))) := by
  subst hp1; subst hr1; subst hr2
  subst e1; subst e1L; subst e1R; subst e2; subst e2L; subst e2R; subst e3; subst e4
  simp only [C.eqToHom₂_rfl, C.id_vcomp, C.vcomp_id]

private theorem yonedaUnitAdj_inv_eq (T : GPSTricategory) (b : T.Obj) :
    (trihomIotaAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData b).inv = stLeftUnitTo' T b := rfl

private theorem s2_hcomp_idL2_vcomp_eqToHom₂ {C : Strict2Cat} {p q r s : C.Obj}
    (e : C.Hom r s) {β β' : C.Hom q r} (hβ : β = β') {α₀ α₁ α₂ α₃ : C.Hom p q}
    (h1 : α₂ = α₃) (h2 : α₀ = α₁) (Φ : C.Hom2 α₁ α₂) :
    C.hcomp (C.id₂ e) (C.hcomp (C.id₂ β) (C.vcomp (C.eqToHom₂ h1) (C.vcomp Φ (C.eqToHom₂ h2)))) =
      C.vcomp (C.eqToHom₂ (by subst hβ; exact congrArg (C.comp₁ e) (congrArg (C.comp₁ β) h1)))
        (C.vcomp (C.hcomp (C.id₂ e) (C.hcomp (C.id₂ β') Φ))
          (C.eqToHom₂ (by subst hβ; exact congrArg (C.comp₁ e) (congrArg (C.comp₁ β) h2)))) := by
  subst hβ; subst h1; subst h2
  simp only [C.eqToHom₂_rfl, C.vcomp_id, C.id_vcomp]

private theorem gray_r1Inv_strip_eq (G : GrayCategory) {a b c : G.Obj}
    (g : G.Hom₁ b c) {f₀ f₁ : G.Hom₁ a b}
    (e : (G.hom a c).Hom (G.comp₁ g f₁) (G.comp₁ g f₁)) (he : e = (G.hom a c).id₁ (G.comp₁ g f₁))
    {α₀ α₁ α₂ : (G.hom a b).Hom f₀ f₁} (hα : α₀ = α₁) (Φ : (G.hom a b).Hom2 α₁ α₂)
    {p₀ p₁ : G.Hom₁ a c} (γ₁ : (G.hom a c).Hom p₁ (G.comp₁ g f₀)) (γ₂ : (G.hom a c).Hom p₀ p₁) :
    let C := G.hom a c
    C.hcomp (C.hcomp (C.hcomp (C.id₂ e)
      (G.whiskerL₃ g ((G.hom a b).vcomp Φ ((G.hom a b).eqToHom₂ hα)))) (C.id₂ γ₁)) (C.id₂ γ₂) =
    C.vcomp (C.eqToHom₂ (by subst he; exact congrArg (fun t => C.comp₁ (C.comp₁ t γ₁) γ₂) (C.id_comp₁ _).symm))
      (C.vcomp (C.hcomp (C.hcomp (G.whiskerL₃ g Φ) (C.id₂ γ₁)) (C.id₂ γ₂))
        (C.eqToHom₂ (by subst he; subst hα; exact congrArg (fun t => C.comp₁ (C.comp₁ t γ₁) γ₂) (C.id_comp₁ _)))) := by
  subst he; subst hα
  intro C
  rw [(G.hom a b).eqToHom₂_rfl, (G.hom a b).vcomp_id]
  exact s2_hcomp_idR2_id_strip_eq rfl (G.whiskerL₃ g Φ) γ₁ γ₂

private theorem gray_r2Inv_rewrite (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} {f₁ f₂ : G.Hom₁ a b}
    {β₁ β₂ : G.Hom₂ g₁ g₂} (Ψ : G.Hom₃ β₁ β₂) (α : G.Hom₂ f₁ f₂)
    {p q : G.Hom₁ a c} (γ₁ : (G.hom a c).Hom q (G.comp₁ g₁ f₁))
    {δ : (G.hom a c).Hom q (G.comp₁ g₂ f₂)}
    (Φ Φ' : (G.hom a c).Hom2 δ ((G.hom a c).comp₁ (G.interSrc β₁ α) γ₁)) (hΦ : Φ = Φ')
    (γ₂ : (G.hom a c).Hom p q) :
    let C := G.hom a c
    C.hcomp (C.vcomp (C.hcomp (G.toGPSTricategory.comp₃ Ψ (G.toGPSTricategory.id₃ α)) (C.id₂ γ₁)) Φ) (C.id₂ γ₂) =
    C.hcomp (C.vcomp (C.hcomp (C.hcomp (G.whiskerR₃ Ψ f₂) (C.id₂ (G.whiskerL₂ g₁ α))) (C.id₂ γ₁)) Φ') (C.id₂ γ₂) := by
  subst hΦ; intro C
  rw [gray_toGPS_comp₃_idR_eq G Ψ α]

private theorem yoneda_unit_coh_lhs (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    {a0 : ((st T).hom a c).Hom (.cons (T.comp₁ (T.comp₁ g (T.id₁ b)) f) .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))}
    (e1 : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (δFwdSrc T g) (.cons f .nil))
        (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f) = a0)
    (e2 : ((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T (T.rightUnitor₂ g)) (((st T).hom a b).id₁ (.cons f .nil)))
        (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f) =
      ((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil))
        (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))
    (e3 : ((st T).hom a c).comp₁ (stBinCompTo' T g f) ((stToFun T a c).mapHom (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f))) =
      ((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f))))
    (e4 : ((st T).hom a c).comp₁ (stBinCompTo' T g f)
        ((stToFun T a c).mapHom (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f))) =
      ((st T).hom a c).comp₁ (stBinCompTo' T g f)
        ((stToFun T a c).mapHom (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)))) :
    let B := T.hom z c
    let S := strictifyBicat B
    let v1 := T.assoc₂ g f x
    let v2 := T.comp₂ (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)) (T.id₂ x)
    let a2 := T.assoc₂ (T.comp₁ g (T.id₁ b)) f x
    let t1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.id₂ x)
    let u4 := T.comp₂ (T.assoc₂ g (T.id₁ b) f) (T.id₂ x)
    let m3 : B.Hom2 (B.comp₁ t1 u4) v2 :=
      B.vcomp (T.comp₃ (T.muHom g f) (T.id₃ (T.id₂ x)))
        (T.comp2R_merge (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f) x)
    HEq
      (((((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e1)
        (((st T).hom a c).vcomp
          (((st T).hom a c).hcomp ((st T).whiskerR₃ (δFwdInv T g) (.cons f .nil))
            (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)))
          (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e2)
            (((st T).hom a c).vcomp
              (((st T).hom a c).hcomp
                (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil)))
                  ((st T).whiskerL₃ (.cons (T.comp₁ g (T.id₁ b)) .nil) (stMapIdInv T f)))
                (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)))
              (((st T).hom a c).vcomp (yonedaCompNatHom' T (T.rightUnitor₂ g) (T.id₂ f))
                (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e3)
                  (((st T).hom a c).vcomp
                    (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo' T g f))
                      ((stToFun T a c).mapHom2 (T.muHom g f)))
                    (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e4)
                      (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo' T g f))
                        ((stToFun T a c).mapCompHom (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))
                          (T.assoc₂ g (T.id₁ b) f))))))))))).app z).app x)
      (S.vcomp
        (S.hcomp (lift12 B (T.muInv g (T.comp₁ f x))) (S.id₂ (.cons a2 .nil)))
        (S.vcomp
          (lift2 B ((y2NatMod T z a b c (T.rightUnitor₂ g) x).app f))
          (S.hcomp (S.id₂ (.cons v1 .nil)) (lift21 B m3)))) := by
  intro B S v1 v2 a2 t1 u4 m3
  let u1 := T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))
  let a1 := T.assoc₂ g (T.id₁ b) (T.comp₁ f x)
  let rTgt := T.comp₂ (T.rightUnitor₂ g) (T.id₂ (T.comp₁ f x))
  let k_p3 := T.comp₂ (T.id₂ (T.comp₁ g (T.id₁ b))) (T.comp₂ (T.id₂ f) (T.id₂ x))
  let d_f := (T.comp z a b).mapIdInv (f, x)
  let d_k := (T.comp z b c).mapIdInv (T.comp₁ g (T.id₁ b), T.comp₁ f x)
  let d_tot := B.vcomp d_k (T.comp₃ (T.id₃ (T.id₂ (T.comp₁ g (T.id₁ b)))) d_f)
  let d_tot' : S.Hom2 (.cons k_p3 .nil) .nil :=
    B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x))))
      (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ (T.comp₁ g (T.id₁ b)) (T.comp₁ f x)))))
  have hv1 : (((stBinCompTo' T g f).1.app z).app x) = .cons v1 .nil :=
    stBinCompTo'_app_app_eq T g f z x
  have ha2 : (((stBinCompTo' T (T.comp₁ g (T.id₁ b)) f).1.app z).app x) = .cons a2 .nil :=
    stBinCompTo'_app_app_eq T (T.comp₁ g (T.id₁ b)) f z x
  have hδTgt_pt : HEq ((((st T).whiskerR₂ (δFwdSrc T g) (.cons f .nil)).1.app z).app x)
      (BicatPath1.cons u1 (BicatPath1.cons a1 BicatPath1.nil)) :=
    st_whiskerR₂_app_app_heq_of T (δFwdSrc T g) (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (δFwdSrc_app_app_eq T g z (T.comp₁ f x)))
  have hrTgt_w : ((((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil)).1.app z).app x) = .cons rTgt .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hkp3_w : ((((st T).whiskerL₂ (.cons (T.comp₁ g (T.id₁ b)) .nil) (y₂_st T (T.id₂ f))).1.app z).app x) = .cons k_p3 .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (y₂_st T (T.id₂ f)) z x)
  have hid_f_w : ((((st T).whiskerL₂ (.cons (T.comp₁ g (T.id₁ b)) .nil) (((st T).hom a b).id₁ (.cons f .nil))).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons (T.comp₁ g (T.id₁ b)) .nil) (((st T).hom a b).id₁ (.cons f .nil)) z x)
  have hMu_pt : HEq
      ((((((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo' T g f))
          ((stToFun T a c).mapHom2 (T.muHom g f))).app z).app x))
      (S.hcomp (S.id₂ (.cons v1 .nil)) (lift1 B (T.comp₃ (T.muHom g f) (T.id₃ (T.id₂ x))))) :=
    st_hcomp_idL_app_app_heq T _ _ z x rfl rfl rfl (heq_of_eq hv1) HEq.rfl HEq.rfl HEq.rfl
  have hCompHom_pt : HEq
      ((((((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo' T g f))
          ((stToFun T a c).mapCompHom (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f))).app z).app x))
      (S.hcomp (S.id₂ (.cons v1 .nil))
        (lift21 B ((gpsCompL₂_vcomp_hom T z a c (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)).app x))) :=
    st_hcomp_idL_app_app_heq T _ _ z x rfl rfl rfl (heq_of_eq hv1) HEq.rfl HEq.rfl
      (heq_of_eq (stToFun_compHom_app_fwd T _ _ z x))
  have hR3_comb :
      S.vcomp
        (S.hcomp (S.id₂ (.cons v1 .nil)) (lift1 B (T.comp₃ (T.muHom g f) (T.id₃ (T.id₂ x)))))
        (S.hcomp (S.id₂ (.cons v1 .nil))
          (lift21 B ((gpsCompL₂_vcomp_hom T z a c (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)).app x))) =
      S.hcomp (S.id₂ (.cons v1 .nil)) (lift21 B m3) := by
    rw [S.interchange, S.id_vcomp]
    exact congrArg (S.hcomp (S.id₂ (.cons v1 .nil))) (s2_vcomp_lift1_lift21 B _ _)
  have hSrcL : ((((((st T).hom a c).comp₁ (stBinCompTo' T g f)
      (((st T).hom a c).comp₁ ((stToFun T a c).mapHom (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)))
        ((stToFun T a c).mapHom (T.assoc₂ g (T.id₁ b) f)))).1.app z).app x)) =
      .cons v1 (.cons t1 (.cons u4 .nil)) :=
    st_comp₁_app_app_eq T _ _ z x hv1 rfl
  have hMid1 : ((((((st T).hom a c).comp₁ (stBinCompTo' T g f)
      ((stToFun T a c).mapHom (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)))).1.app z).app x)) =
      .cons v1 (.cons (T.comp₂ (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)) (T.id₂ x)) .nil) :=
    st_comp₁_app_app_eq T _ _ z x hv1 rfl
  have hMid2 : ((((((st T).hom a c).comp₁ (stBinCompTo' T g f)
      ((stToFun T a c).mapHom (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f)))).1.app z).app x)) = .cons v1 (.cons v2 .nil) :=
    st_comp₁_app_app_eq T _ _ z x hv1 rfl
  have hMid3 : ((((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T (T.rightUnitor₂ g)) (y₂_st T (T.id₂ f)))
      (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)).1.app z).app x)) =
      .cons rTgt (.cons k_p3 (.cons a2 .nil)) :=
    st_comp₁_app_app_eq T _ _ z x ((st_interSrc_app_app T _ _ z x).trans (s2_comp₁_eq S hrTgt_w hkp3_w)) ha2
  have hMid4 : ((((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T (T.rightUnitor₂ g)) (((st T).hom a b).id₁ (.cons f .nil)))
      (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)).1.app z).app x)) =
      .cons rTgt (.cons a2 .nil) :=
    st_comp₁_app_app_eq T _ _ z x ((st_interSrc_app_app T _ _ z x).trans (s2_comp₁_eq S hrTgt_w hid_f_w)) ha2
  have hMid4' : (((((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil))
      (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)).1.app z).app x) =
      .cons rTgt (.cons a2 .nil) :=
    st_comp₁_app_app_eq T _ _ z x hrTgt_w ha2
  have hTgtL_eq : (((((st T).hom a c).comp₁ ((st T).whiskerR₂ (δFwdSrc T g) (.cons f .nil))
      (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)).1.app z).app x) =
      .cons u1 (.cons a1 (.cons a2 .nil)) :=
    st_comp₁_app_app_eq T _ _ z x (eq_of_heq hδTgt_pt) ha2
  have hLHS_alg :
      S.vcomp
        (S.hcomp (lift12 B (T.muInv g (T.comp₁ f x))) (S.id₂ (.cons a2 .nil)))
        (S.vcomp
          (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil)))
          (S.vcomp
            (lift23 B (yonedaCompNatBicat T z (T.rightUnitor₂ g) (T.id₂ f) x))
            (S.vcomp
              (S.hcomp (S.id₂ (.cons v1 .nil)) (lift1 B (T.comp₃ (T.muHom g f) (T.id₃ (T.id₂ x)))))
              (S.hcomp (S.id₂ (.cons v1 .nil))
                (lift21 B ((gpsCompL₂_vcomp_hom T z a c (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f)).app x)))))) =
      S.vcomp
        (S.hcomp (lift12 B (T.muInv g (T.comp₁ f x))) (S.id₂ (.cons a2 .nil)))
        (S.vcomp
          (lift2 B ((y2NatMod T z a b c (T.rightUnitor₂ g) x).app f))
          (S.hcomp (S.id₂ (.cons v1 .nil)) (lift21 B m3))) := by
    rw [← S.vcomp_assoc (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil))),
        yoneda_unit_p3Inv_eq T g f x, hR3_comb]
    rfl
  refine (st_eqToHom₂_vcomp_left_heq T e1 _ z x).trans ?_
  refine HEq.trans ?_ (heq_of_eq hLHS_alg)
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl (heq_of_eq hSrcL) (heq_of_eq hMid4') (heq_of_eq hTgtL_eq)
    (yoneda_unit_p2Inv_pure T g f x) ?_
  refine (st_eqToHom₂_vcomp_left_heq T e2 _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl (heq_of_eq hSrcL) (heq_of_eq hMid3) (heq_of_eq hMid4)
    (yoneda_unit_comp3_idF_pure T g f x) ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl (heq_of_eq hSrcL) (heq_of_eq hMid2) (heq_of_eq hMid3)
    (yonedaCompNatHom'_app_app_heq T (T.rightUnitor₂ g) (T.id₂ f) z x) ?_
  refine (st_eqToHom₂_vcomp_left_heq T e3 _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl (heq_of_eq hSrcL) (heq_of_eq hMid1) (heq_of_eq hMid2)
    hMu_pt ?_
  exact (st_eqToHom₂_vcomp_left_heq T e4 _ z x).trans hCompHom_pt

private theorem yoneda_unit_coh_rhs_tail (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    {b7 : ((st T).hom a c).Hom (.cons (T.comp₁ (T.comp₁ g (T.id₁ b)) f) .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))}
    (e3 : ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).interSrc (((st T).hom b c).id₁ (.cons g .nil)) (y₂_st T (T.leftUnitor₂ f)))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)) =
      ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)))
    (e4 : b7 =
      ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f))) :
    let B := T.hom z c
    let S := strictifyBicat B
    let u1 := T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))
    let u2 := T.comp₂ (T.id₂ g) (T.assoc₂ (T.id₁ b) f x)
    let u3 := T.assoc₂ g (T.comp₁ (T.id₁ b) f) x
    let u4 := T.comp₂ (T.assoc₂ g (T.id₁ b) f) (T.id₂ x)
    let v1 := T.assoc₂ g f x
    let w1 := T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x))
    let t1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.id₂ x)
    let m1Inv : B.Hom2 w1 (B.comp₁ u1 u2) :=
      B.vcomp (T.comp2L_split g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
        (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamInv f x))
    let r1InvS : S.Hom2 (.cons w1 (.cons u3 (.cons u4 .nil))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
      S.hcomp (lift12 B m1Inv) (S.id₂ (.cons u3 (.cons u4 .nil)))
    let r2InvS : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons w1 (.cons u3 (.cons u4 .nil))) :=
      S.hcomp (lift2 B ((T.assoc z a b c).toFun.natHom
        (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
        ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x)))
        (S.id₂ (.cons u4 .nil))
    HEq
      (((((st T).hom a c).vcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).hcomp ((st T).whiskerL₃ (.cons g .nil) (γFwdInv T f))
            (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
          (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f))))
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e3)
          (((st T).hom a c).vcomp
            (((st T).hom a c).hcomp
              (((st T).hom a c).vcomp
                (((st T).hom a c).hcomp
                  (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T g) (.cons f .nil))
                    (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))))
                  (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
                (yonedaCompNatHom' T (T.id₂ g) (T.leftUnitor₂ f)))
              (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f))))
            (((st T).hom a c).eqToHom₂ e4)))).app z).app x)
      (S.vcomp r1InvS r2InvS) := by
  subst e4
  intro B S u1 u2 u3 u4 v1 w1 t1 m1Inv r1InvS r2InvS
  have hv1 : (((stBinCompTo' T g f).1.app z).app x) = .cons v1 .nil :=
    stBinCompTo'_app_app_eq T g f z x
  have hu3 : (((stBinCompTo' T g (T.comp₁ (T.id₁ b) f)).1.app z).app x) = .cons u3 .nil :=
    stBinCompTo'_app_app_eq T g (T.comp₁ (T.id₁ b) f) z x
  have hSrcR : (((((st T).hom a c).comp₁
      (((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))))
      (y₂_st T (T.assoc₂ g (T.id₁ b) f))).1.app z).app x) =
      .cons v1 (.cons t1 (.cons u4 .nil)) :=
    st_comp₁_app_app_eq T _ _ z x (st_comp₁_app_app_eq T _ _ z x hv1 rfl) rfl
  have hMidR1 : (((((st T).hom a c).comp₁
      (((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))
        (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
      (y₂_st T (T.assoc₂ g (T.id₁ b) f))).1.app z).app x) =
      .cons w1 (.cons u3 (.cons u4 .nil)) := by
    have hw1 := eq_of_heq (st_whiskerL₂_app_app_heq T (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)) z x)
    exact st_comp₁_app_app_eq T _ _ z x (st_comp₁_app_app_eq T _ _ z x hw1 hu3) rfl
  have hMidR2 : (((((st T).hom a c).comp₁
      (((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons g .nil) (γFwdSrc T f))
        (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
      (y₂_st T (T.assoc₂ g (T.id₁ b) f))).1.app z).app x) =
      .cons u1 (.cons u2 (.cons u3 (.cons u4 .nil))) := by
    have hγTgt := eq_of_heq (st_whiskerL₂_mapHom_heq_of T (.cons g .nil) (γFwdSrc T f) z x rfl rfl
      (.cons (T.leftUnitor₂ (T.comp₁ f x)) (.cons (T.assoc₂ (T.id₁ b) f x) .nil))
      (heq_of_eq (γFwdSrc_app_app_eq T f z x)) HEq.rfl)
    exact st_comp₁_app_app_eq T _ _ z x (st_comp₁_app_app_eq T _ _ z x hγTgt hu3) rfl
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl (heq_of_eq hSrcR) (heq_of_eq hMidR1) (heq_of_eq hMidR2)
    (yoneda_unit_r1Inv_pure T g f x) ?_
  refine (st_eqToHom₂_vcomp_left_heq T e3 _ z x).trans ?_
  exact (st_eqToHom₂_vcomp_right_heq T _ rfl z x).trans (yoneda_unit_r2Inv_heq_pure T g f x)

private theorem yoneda_unit_coh_rhs (T : GPSTricategory) {z a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    {b0 b7 : ((st T).hom a c).Hom (.cons (T.comp₁ (T.comp₁ g (T.id₁ b)) f) .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))}
    (e1 : ((st T).hom a c).comp₁
        ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil))))
        (((st T).hom a c).comp₁
          ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)))
          (ωFwdSrc T g (T.id₁ b) f)) = b0)
    (e2 : ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons g .nil) (γFwdSrc T f))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)) =
      ((st T).hom a c).comp₁
        ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil))))
        (((st T).hom a c).comp₁
          ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)))
          (ωFwdTgt T g (T.id₁ b) f)))
    (e3 : ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).interSrc (((st T).hom b c).id₁ (.cons g .nil)) (y₂_st T (T.leftUnitor₂ f)))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)) =
      ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)))
    (e4 : b7 =
      ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f))) :
    let B := T.hom z c
    let S := strictifyBicat B
    let u1 := T.comp₂ (T.id₂ g) (T.leftUnitor₂ (T.comp₁ f x))
    let u2 := T.comp₂ (T.id₂ g) (T.assoc₂ (T.id₁ b) f x)
    let u3 := T.assoc₂ g (T.comp₁ (T.id₁ b) f) x
    let u4 := T.comp₂ (T.assoc₂ g (T.id₁ b) f) (T.id₂ x)
    let v1 := T.assoc₂ g f x
    let w1 := T.comp₂ (T.id₂ g) (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x))
    let a1 := T.assoc₂ g (T.id₁ b) (T.comp₁ f x)
    let a2 := T.assoc₂ (T.comp₁ g (T.id₁ b)) f x
    let t1 := T.comp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.id₂ x)
    let m1Inv : B.Hom2 w1 (B.comp₁ u1 u2) :=
      B.vcomp (T.comp2L_split g (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
        (T.comp₃ (T.id₃ (T.id₂ g)) (T.lamInv f x))
    let p1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons u1 (.cons a1 (.cons a2 .nil))) :=
      S.hcomp (S.id₂ (.cons u1 .nil)) (lift32 B (T.pentHom g (T.id₁ b) f x))
    let r1InvS : S.Hom2 (.cons w1 (.cons u3 (.cons u4 .nil))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
      S.hcomp (lift12 B m1Inv) (S.id₂ (.cons u3 (.cons u4 .nil)))
    let r2InvS : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons w1 (.cons u3 (.cons u4 .nil))) :=
      S.hcomp (lift2 B ((T.assoc z a b c).toFun.natHom
        (a := ((g, T.comp₁ (T.id₁ b) f), x)) (b := ((g, f), x))
        ((T.id₂ g, T.leftUnitor₂ f), T.id₂ x)))
        (S.id₂ (.cons u4 .nil))
    HEq
      (((((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e1)
        (((st T).hom a c).vcomp
          (((st T).hom a c).hcomp
            (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil)))))
            (((st T).hom a c).hcomp
              (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil))))
              (ωFwdInv T g (T.id₁ b) f)))
          (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e2)
            (((st T).hom a c).vcomp
              (((st T).hom a c).hcomp
                (((st T).hom a c).hcomp ((st T).whiskerL₃ (.cons g .nil) (γFwdInv T f))
                  (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
                (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f))))
              (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e3)
                (((st T).hom a c).vcomp
                  (((st T).hom a c).hcomp
                    (((st T).hom a c).vcomp
                      (((st T).hom a c).hcomp
                        (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T g) (.cons f .nil))
                          (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))))
                        (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
                      (yonedaCompNatHom' T (T.id₂ g) (T.leftUnitor₂ f)))
                    (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f))))
                  (((st T).hom a c).eqToHom₂ e4))))))).app z).app x)
      (S.vcomp p1S (S.vcomp r1InvS r2InvS)) := by
  subst e4
  intro B S u1 u2 u3 u4 v1 w1 a1 a2 t1 m1Inv p1S r1InvS r2InvS
  have hv1 : (((stBinCompTo' T g f).1.app z).app x) = .cons v1 .nil :=
    stBinCompTo'_app_app_eq T g f z x
  have hSrcR : (((((st T).hom a c).comp₁
      (((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))))
      (y₂_st T (T.assoc₂ g (T.id₁ b) f))).1.app z).app x) =
      .cons v1 (.cons t1 (.cons u4 .nil)) :=
    st_comp₁_app_app_eq T _ _ z x (st_comp₁_app_app_eq T _ _ z x hv1 rfl) rfl
  have hMidR2' : HEq (((((st T).hom a c).comp₁
        ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil))))
        (((st T).hom a c).comp₁
          ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)))
          (ωFwdTgt T g (T.id₁ b) f))).1.app z).app x)
      (BicatPath1.cons u1 (BicatPath1.cons u2 (BicatPath1.cons u3 (BicatPath1.cons u4 BicatPath1.nil)))) :=
    (st_comp₁_eqToHom₁_left_app_app_heq T
      (congrArg ((st T).comp₁ (.cons g .nil)) ((st T).id_comp₁ (.cons f .nil)))
      (st_whiskerL₂_eqToHom₁_eq T (.cons g .nil) ((st T).id_comp₁ (.cons f .nil))) _ z x).trans
      (st_comp₁_app_app_heq_gen T _ _ z x rfl rfl rfl
        (yoneda_unit_u1_heq T g f x) (heq_of_eq (ωFwdTgt_app_app_eq T g (T.id₁ b) f x)))
  have hTgtR : HEq (((((st T).hom a c).comp₁
        ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil))))
        (((st T).hom a c).comp₁
          ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)))
          (ωFwdSrc T g (T.id₁ b) f))).1.app z).app x)
      (BicatPath1.cons u1 (BicatPath1.cons a1 (BicatPath1.cons a2 BicatPath1.nil))) :=
    (st_comp₁_eqToHom₁_left_app_app_heq T
      (congrArg ((st T).comp₁ (.cons g .nil)) ((st T).id_comp₁ (.cons f .nil)))
      (st_whiskerL₂_eqToHom₁_eq T (.cons g .nil) ((st T).id_comp₁ (.cons f .nil))) _ z x).trans
      (st_comp₁_app_app_heq_gen T _ _ z x rfl rfl rfl
        (yoneda_unit_u1_heq T g f x) (heq_of_eq (ωFwdSrc_app_app_eq T g (T.id₁ b) f x)))
  refine (st_eqToHom₂_vcomp_left_heq T e1 _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl
    (heq_of_eq hSrcR) hMidR2' hTgtR (yoneda_unit_p1_heq T g f x) ?_
  exact (st_eqToHom₂_vcomp_left_heq T e2 _ z x).trans (yoneda_unit_coh_rhs_tail T g f x e3 rfl)

private theorem yoneda_unit_coh_mid (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {a0 : ((st T).hom a c).Hom (.cons (T.comp₁ (T.comp₁ g (T.id₁ b)) f) .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))}
    (e1 : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (δFwdSrc T g) (.cons f .nil))
        (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f) = a0)
    (e2 : ((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T (T.rightUnitor₂ g)) (((st T).hom a b).id₁ (.cons f .nil)))
        (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f) =
      ((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil))
        (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))
    (e3 : ((st T).hom a c).comp₁ (stBinCompTo' T g f) ((stToFun T a c).mapHom (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f))) =
      ((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.rightUnitor₂ g) (T.id₂ f))))
    (e4 : ((st T).hom a c).comp₁ (stBinCompTo' T g f)
        ((stToFun T a c).mapHom (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f))) =
      ((st T).hom a c).comp₁ (stBinCompTo' T g f)
        ((stToFun T a c).mapHom (T.vcomp₂ (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f))))
    (r1 : ((st T).hom a c).comp₁
        ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil))))
        (((st T).hom a c).comp₁
          ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)))
          (ωFwdSrc T g (T.id₁ b) f)) = a0)
    (r2 : ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons g .nil) (γFwdSrc T f))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)) =
      ((st T).hom a c).comp₁
        ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil))))
        (((st T).hom a c).comp₁
          ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)))
          (ωFwdTgt T g (T.id₁ b) f)))
    (r3 : ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).interSrc (((st T).hom b c).id₁ (.cons g .nil)) (y₂_st T (T.leftUnitor₂ f)))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)) =
      ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f)))
    (r4 : ((st T).hom a c).comp₁ (stBinCompTo' T g f)
        (((st T).hom a c).comp₁ ((stToFun T a c).mapHom (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)))
          ((stToFun T a c).mapHom (T.assoc₂ g (T.id₁ b) f))) =
      ((st T).hom a c).comp₁
        (((st T).hom a c).comp₁ (stBinCompTo' T g f) (y₂_st T (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))))
        (y₂_st T (T.assoc₂ g (T.id₁ b) f))) :
    ((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e1)
      (((st T).hom a c).vcomp
        (((st T).hom a c).hcomp ((st T).whiskerR₃ (δFwdInv T g) (.cons f .nil))
          (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)))
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e2)
          (((st T).hom a c).vcomp
            (((st T).hom a c).hcomp
              (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T (T.rightUnitor₂ g)) (.cons f .nil)))
                ((st T).whiskerL₃ (.cons (T.comp₁ g (T.id₁ b)) .nil) (stMapIdInv T f)))
              (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)))
            (((st T).hom a c).vcomp (yonedaCompNatHom' T (T.rightUnitor₂ g) (T.id₂ f))
              (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e3)
                (((st T).hom a c).vcomp
                  (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo' T g f))
                    ((stToFun T a c).mapHom2 (T.muHom g f)))
                  (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ e4)
                    (((st T).hom a c).hcomp (((st T).hom a c).id₂ (stBinCompTo' T g f))
                      ((stToFun T a c).mapCompHom (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f))
                        (T.assoc₂ g (T.id₁ b) f)))))))))) =
    ((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ r1)
      (((st T).hom a c).vcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (((st T).hom a b).eqToHom₁ ((st T).id_comp₁ (.cons f .nil)))))
          (((st T).hom a c).hcomp
            (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil))))
            (ωFwdInv T g (T.id₁ b) f)))
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ r2)
          (((st T).hom a c).vcomp
            (((st T).hom a c).hcomp
              (((st T).hom a c).hcomp ((st T).whiskerL₃ (.cons g .nil) (γFwdInv T f))
                (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
              (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f))))
            (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ r3)
              (((st T).hom a c).vcomp
                (((st T).hom a c).hcomp
                  (((st T).hom a c).vcomp
                    (((st T).hom a c).hcomp
                      (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T g) (.cons f .nil))
                        (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons g .nil) (y₂_st T (T.leftUnitor₂ f)))))
                      (((st T).hom a c).id₂ (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))))
                    (yonedaCompNatHom' T (T.id₂ g) (T.leftUnitor₂ f)))
                  (((st T).hom a c).id₂ (y₂_st T (T.assoc₂ g (T.id₁ b) f))))
                (((st T).hom a c).eqToHom₂ r4)))))) := by
  apply st_hom2_ext_fwd T (a := a) (b := c) (q := (st T).comp₁ (.cons g .nil) (.cons f .nil)) _ _
  intro z x
  exact eq_of_heq
    ((yoneda_unit_coh_lhs T g f x e1 e2 e3 e4).trans
      ((heq_of_eq (yoneda_unit_core T g f x)).trans
        (yoneda_unit_coh_rhs T g f x r1 r2 r3 r4).symm))

/-- Middle-unit coherence (`unit_coh`) for `yonedaTrihomPre T`, proved via
`gray_unit_coh` + `st_hom2_ext_fwd` + `T.ta3_midNorm`. -/
theorem yoneda_unit_coh (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (yonedaTrihomPre T).unitCohLHS g f = (yonedaTrihomPre T).unitCohRHS g f := by
  apply gray_unit_coh T (st T) (yonedaTrihomPre T) g f
    (((st T).hom b c).vcomp (δFwdInv T g) (((st T).hom b c).eqToHom₂ (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g)))))
    (yonedaδHom_unmate T g)
    (((st T).hom a b).vcomp (γFwdInv T f) (((st T).hom a b).eqToHom₂ (((st T).hom a b).id_comp₁ (y₂_st T (T.leftUnitor₂ f)))))
    (yonedaγHom_unmate T f)
    (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ (((st T).hom a c).id_comp₁ (ωFwdSrc T g (T.id₁ b) f)).symm)
      (((st T).hom a c).vcomp (ωFwdInv T g (T.id₁ b) f)
        (((st T).hom a c).eqToHom₂ (((st T).hom a c).assoc₁
          ((st T).whiskerL₂ (.cons g .nil) (stBinCompTo' T (T.id₁ b) f))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f))
          (y₂_st T (T.assoc₂ g (T.id₁ b) f))))))
    (yonedaωHom_unmate T g (T.id₁ b) f)
  dsimp only [yonedaTrihomPre, yonedaTrihomData, trihomChiAdjEquiv, trihomIotaAdjEquiv,
    grayUnitLAdjEquiv, grayDeltaAdjEquiv, grayGammaAdjEquiv, grayOmegaLAdjEquiv, grayOmegaRAdjEquiv,
    S2AdjEquiv.rebind, S2Equiv.rebind, S2AdjEquiv.comp, S2Equiv.comp,
    S2AdjEquiv.whiskerL_gray, S2Equiv.whiskerL_gray, S2AdjEquiv.whiskerR_gray, S2Equiv.whiskerR_gray,
    TrihomomorphismData.F₁, TrihomomorphismData.F₂, TrihomomorphismData.F₃,
    TrihomomorphismData.χ₂, TrihomomorphismData.ι₂]
  apply s2_cancel_right_hcomp_id (C := (st T).hom a c) (z := (st T).comp₁ (.cons g .nil) (.cons f .nil))
    (stBinCompTo' T g f)
    ((stToFun T a c).mapCompInv (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f))
    ((stToFun T a c).mapCompHom (T.comp₂ (T.id₂ g) (T.leftUnitor₂ f)) (T.assoc₂ g (T.id₁ b) f))
    ((stToFun T a c).mapComp_hom_inv _ _)
  refine Eq.trans ?_ (s2_vcomp_cancel_7_right (C := (st T).hom a c) _ _ _
    ((stToFun T a c).mapComp_inv_hom _ _) _ _ _ _ _ _ _).symm
  refine Eq.trans
    (s2_unit_lhs_rewrite (C := (st T).hom a c) (q := (st T).comp₁ (.cons g .nil) (.cons f .nil)) _ _ _ _ _
      (gray_p2Inv_strip_eq (st T) (.cons f .nil) _ (st_whiskerR₂_eqToHom₁_comp₁_id_eq_id T g f)
        (((st T).hom b c).id_comp₁ (y₂_st T (T.rightUnitor₂ g))) (δFwdInv T g)
        (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f))
      _ _ _
      (congrArg (fun m => ((st T).hom a c).hcomp m (((st T).hom a c).id₂ (stBinCompTo' T (T.comp₁ g (T.id₁ b)) f)))
        (gray_toGPS_comp₃_idL_eq (st T) (y₂_st T (T.rightUnitor₂ g)) (stMapIdInv T f)))
      _ (yonedaCompNatHom' T (T.rightUnitor₂ g) (T.id₂ f))
      (yonedaCompNatHom_eq_prime T (T.rightUnitor₂ g) (T.id₂ f))
      _ _ _ _
      (s2_hcomp_idL_congr_eq (C := (st T).hom a c) (yonedaCompAdj_inv_eq T g f) ((stToFun T a c).mapHom2 (T.muHom g f))) _)
    (Eq.trans ?_
      (s2_unit_rhs_rewrite (C := (st T).hom a c) (q := (st T).comp₁ (.cons g .nil) (.cons f .nil)) _ _ _ _ _
        (s2_hcomp_idL2_vcomp_eqToHom₂ (C := (st T).hom a c) _
          (congrArg ((st T).whiskerL₂ (.cons g .nil))
            (congrArg (fun u => (st T).whiskerR₂ u (.cons f .nil)) (yonedaUnitAdj_inv_eq T b)))
          _ _ (ωFwdInv T g (T.id₁ b) f))
        _ _ _ _ _
        (gray_r1Inv_strip_eq (st T) (.cons g .nil) _ (st_whiskerL₂_eqToHom₁_id_comp₁_eq_id T g f)
          (((st T).hom a b).id_comp₁ (y₂_st T (T.leftUnitor₂ f))) (γFwdInv T f)
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)) (y₂_st T (T.assoc₂ g (T.id₁ b) f)))
        _ _ _
        (gray_r2Inv_rewrite (st T) (stMapIdInv T g) (y₂_st T (T.leftUnitor₂ f))
          (stBinCompTo' T g (T.comp₁ (T.id₁ b) f)) _ (yonedaCompNatHom' T (T.id₂ g) (T.leftUnitor₂ f))
          (yonedaCompNatHom_eq_prime T (T.id₂ g) (T.leftUnitor₂ f)) (y₂_st T (T.assoc₂ g (T.id₁ b) f)))
        _).symm)
  exact yoneda_unit_coh_mid T g f _ _ _ _ _ _ _ _

end YonedaUnitCoherence

end TriDHTT
