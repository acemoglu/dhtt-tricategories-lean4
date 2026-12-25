/-
  TriDHTT — Converse Gordon–Power–Street Coherence Theorem (Forward Modifications)
  Importing frozen `TriDHTT.Coherence.GPSCoherenceDataEnd`, constructs the three
  forward invertible modifications for `yonedaTrihomData T` in `(st T).hom`:
  - Section 1: Left unit forward modification `γFwd` / `γFwdInv`, inverse laws, and `γFwd_nat`
    (pointwise `T.lamHom`, perturbation from `T.ta2_leftNorm`, naturality from `T.lam_nat`).
  - Section 2: Right unit forward modification `δFwd` / `δFwdInv`, inverse laws, and `δFwd_nat`
    (pointwise `T.muHom`, perturbation from `T.ta3_midNorm`, naturality from `T.mu_nat`).
  - Section 3: Associativity forward modification `ωFwd` / `ωFwdInv`, inverse laws, and `ωFwd_nat`
    (pointwise `T.pentInv`, perturbation from `T.ta1_K5`, naturality from `T.pent_nat`).
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSCoherenceDataEnd

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 0: Generic Transport & Strictification Helpers -/

section FwdHelpers

theorem s2_hom2_eq_of_heq (S : Strict2Cat) {a b : S.Obj}
    {f₁ f₂ g₁ g₂ : S.Hom a b} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (Φ : S.Hom2 f₁ g₁) (Ψ : S.Hom2 f₂ g₂) (h : HEq Φ Ψ) :
    Φ = S.vcomp (S.eqToHom₂ hg.symm) (S.vcomp Ψ (S.eqToHom₂ hf)) := by
  cases hf; cases hg; cases h
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]
  rw [S.id_vcomp, S.vcomp_id]

theorem diag2_transportR_app_eq {Δ : DiagData} {a b : Δ.Obj} {F G₁ G₂ : Diag1Cell Δ a b}
    (hG : G₂ = G₁) (θ : Diag2Cell F G₁) (z : Δ.I) (hApp : G₂.app z = G₁.app z) :
    (s2TransportHom ((diagramGray Δ).hom a b) rfl hG θ).app z = hApp ▸ θ.app z := by
  cases hG; rfl

theorem diag2_transportR_nat_app_heq {Δ : DiagData} {a b : Δ.Obj} {F G₁ G₂ : Diag1Cell Δ a b}
    (hG : G₂ = G₁) (θ : Diag2Cell F G₁) {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    HEq (((s2TransportHom ((diagramGray Δ).hom a b) rfl hG θ).nat k).app x) ((θ.nat k).app x) := by
  cases hG; exact HEq.rfl

theorem s2_eqToHom₂_id_fwd (S : Strict2Cat) {a b : S.Obj} {f : S.Hom a b} (h : f = f) :
    S.eqToHom₂ h = S.id₂ f := rfl

theorem s2_hcomp_vcomp_eqToHom₂_id (S : Strict2Cat) {a b c : S.Obj}
    {g₁ g₂ g₃ : S.Hom b c} (hg : g₁ = g₂) (α : S.Hom2 g₂ g₃) (f : S.Hom a b) :
    S.hcomp (S.vcomp α (S.eqToHom₂ hg)) (S.id₂ f) =
      S.vcomp (S.hcomp α (S.id₂ f)) (S.eqToHom₂ (congrArg (fun g => S.comp₁ g f) hg)) := by
  cases hg; dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]; rw [S.vcomp_id, S.vcomp_id]

theorem s2_hcomp_id_vcomp_eqToHom₂ (S : Strict2Cat) {a b c : S.Obj}
    (g : S.Hom b c) {f₁ f₂ f₃ : S.Hom a b} (hf : f₁ = f₂) (α : S.Hom2 f₂ f₃) :
    S.hcomp (S.id₂ g) (S.vcomp α (S.eqToHom₂ hf)) =
      S.vcomp (S.hcomp (S.id₂ g) α) (S.eqToHom₂ (congrArg (S.comp₁ g) hf)) := by
  cases hf; dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]; rw [S.vcomp_id, S.vcomp_id]

theorem s2_five_rfl (S : Strict2Cat) {a b : S.Obj}
    {f₀ f₂ f₄ : S.Hom a b}
    (p₅ : f₄ = f₄) (m₄ : S.Hom2 f₂ f₄) (p₃ : f₂ = f₂) (m₂ : S.Hom2 f₀ f₂) (p₁ : f₀ = f₀) :
    S.vcomp (S.eqToHom₂ p₅) (S.vcomp m₄ (S.vcomp (S.eqToHom₂ p₃) (S.vcomp m₂ (S.eqToHom₂ p₁)))) =
    S.vcomp m₄ m₂ := by
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]
  rw [S.vcomp_id, S.id_vcomp, S.id_vcomp]

theorem s2_functor_map_vcomp_eqToHom₂ {A B : Strict2Cat} (F : Strict2Functor A B)
    {x y : A.Obj} {f₁ f₂ g : A.Hom x y} (h : f₁ = f₂) (m : A.Hom2 f₂ g)
    {m' : B.Hom2 (F.mapHom f₂) (F.mapHom g)} (hm : F.mapHom2 m = m') :
    F.mapHom2 (A.vcomp m (A.eqToHom₂ h)) =
      B.vcomp m' (B.eqToHom₂ (congrArg F.mapHom h)) := by
  cases h
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]
  rw [A.vcomp_id, hm, B.vcomp_id]

theorem s2_hcomp_vcomp_id_right (S : Strict2Cat) {a b c : S.Obj}
    {g₁ g₂ g₃ : S.Hom b c} (β₂ : S.Hom2 g₂ g₃) (β₁ : S.Hom2 g₁ g₂) (f : S.Hom a b) :
    S.hcomp (S.vcomp β₂ β₁) (S.id₂ f) = S.vcomp (S.hcomp β₂ (S.id₂ f)) (S.hcomp β₁ (S.id₂ f)) :=
  ((S.interchange β₂ β₁ (S.id₂ f) (S.id₂ f)).trans
    (congrArg (S.hcomp (S.vcomp β₂ β₁)) (S.id_vcomp (S.id₂ f)))).symm

theorem s2_vcomp_cancel_eqToHom₂_mid (S : Strict2Cat) {a b : S.Obj}
    {f₀ f₁ f₂ f₂' f₃ f₄ : S.Hom a b}
    (h1 : f₀ = f₁) (h2 : f₂' = f₂)
    (m1 : S.Hom2 f₁ f₂) (m2 : S.Hom2 f₂ f₄)
    (n1 : S.Hom2 f₁ f₃) (n2 : S.Hom2 f₃ f₄)
    (hCore : S.vcomp m2 m1 = S.vcomp n2 n1) :
    S.vcomp (S.vcomp m2 (S.eqToHom₂ h2))
      (S.vcomp (S.eqToHom₂ h2.symm) (S.vcomp m1 (S.eqToHom₂ h1))) =
    S.vcomp n2 (S.vcomp n1 (S.eqToHom₂ h1)) := by
  cases h1; cases h2
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]
  rw [S.vcomp_id, S.vcomp_id, S.id_vcomp, S.vcomp_id, hCore]

theorem s2_vcomp_conj_eq_id_left (S : Strict2Cat) {a b : S.Obj}
    {f₁ f₂ g : S.Hom a b} (h : f₁ = f₂) (m : S.Hom2 f₂ g) (mInv : S.Hom2 g f₂)
    (hm : S.vcomp mInv m = S.id₂ f₂) :
    S.vcomp (S.vcomp (S.eqToHom₂ h.symm) mInv) (S.vcomp m (S.eqToHom₂ h)) = S.id₂ f₁ := by
  cases h; dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]
  rw [S.id_vcomp, S.vcomp_id, hm]

theorem s2_vcomp_conj_eq_id_right (S : Strict2Cat) {a b : S.Obj}
    {f₁ f₂ g : S.Hom a b} (h : f₁ = f₂) (m : S.Hom2 f₂ g) (mInv : S.Hom2 g f₂)
    (hm : S.vcomp m mInv = S.id₂ g) :
    S.vcomp (S.vcomp m (S.eqToHom₂ h)) (S.vcomp (S.eqToHom₂ h.symm) mInv) = S.id₂ g := by
  cases h; dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]
  rw [S.id_vcomp, S.vcomp_id, hm]

theorem st_id_whiskerL₂ (T : GPSTricategory) {a b : T.Obj}
    {f f' : (st T).Hom₁ a b} (α : (st T).Hom₂ f f') :
    (st T).whiskerL₂ ((st T).id₁ b) α = α := by
  let C := (st T).hom a b
  have h := (st T).id_whiskerL₂ α
  change C.comp₁ (C.id₁ f') ((st T).whiskerL₂ ((st T).id₁ b) α) = C.comp₁ α (C.id₁ f) at h
  exact (C.id_comp₁ _).symm.trans (h.trans (C.comp₁_id _))

theorem st_eqToHom₂_app_app_fwd (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {θ η : (st T).Hom₂ p q} (h : θ = η)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((st T).hom a b).eqToHom₂ h).app z).app x =
      (strictifyBicat (T.hom z b)).eqToHom₂ (congrArg (fun t => (t.1.app z).app x) h) := by
  cases h; rfl

theorem bicat_leftUnitorInv_id_eq_rightUnitorInv_id (B : Bicategory) (a : B.Obj) :
    B.leftUnitorInv (B.id₁ a) = B.rightUnitorInv (B.id₁ a) := by
  have h := B.leftUnitor_id_eq_rightUnitor_id a
  calc B.leftUnitorInv (B.id₁ a)
      = B.vcomp (B.id₂ _) (B.leftUnitorInv (B.id₁ a)) := (B.id_vcomp _).symm
    _ = B.vcomp (B.vcomp (B.rightUnitorInv (B.id₁ a)) (B.rightUnitorHom (B.id₁ a))) (B.leftUnitorInv (B.id₁ a)) := by rw [B.rightUnitor_inv_hom]
    _ = B.vcomp (B.rightUnitorInv (B.id₁ a)) (B.vcomp (B.leftUnitorHom (B.id₁ a)) (B.leftUnitorInv (B.id₁ a))) := by rw [B.vcomp_assoc, h]
    _ = B.rightUnitorInv (B.id₁ a) := by rw [B.leftUnitor_hom_inv, B.vcomp_id]

theorem gpsComp2Split_cancel_left (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} (γ : T.Hom₂ f₁ f₂) :
    let B := T.hom a c
    B.vcomp (B.leftUnitorHom (T.comp₂ (T.id₂ g) γ))
      (B.vcomp (B.hcomp ((T.comp a b c).mapIdInv (g, f₂)) (B.id₂ (T.comp₂ (T.id₂ g) γ)))
        (gpsComp2Split T (T.id₂ g) γ)) =
      B.id₂ (T.comp₂ (T.id₂ g) γ) := by
  let B := T.hom a c
  let Q := T.comp a b c
  let P := (T.hom b c).prod (T.hom a b)
  have hLU := Q.map_leftUnitor (a := (g, f₁)) (b := (g, f₂)) (T.id₂ g, γ)
  have hInv : B.vcomp (B.leftUnitorHom (T.comp₂ (T.id₂ g) γ))
      (B.vcomp (B.hcomp (Q.mapIdInv (g, f₂)) (B.id₂ (T.comp₂ (T.id₂ g) γ)))
        (B.vcomp (Q.mapCompInv (a := (g, f₁)) (b := (g, f₂)) (c := (g, f₂)) (P.id₁ (g, f₂)) (T.id₂ g, γ))
          (Q.mapHom2 (P.leftUnitorInv (a := (g, f₁)) (b := (g, f₂)) (T.id₂ g, γ))))) =
      B.id₂ (T.comp₂ (T.id₂ g) γ) := by
    dsimp only [B]
    rw [← hLU]
    simp only [(T.hom a c).vcomp_assoc]
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp (Q.mapIdHom (g, f₂)) _), (T.hom a c).interchange,
        Q.mapId_hom_inv, (T.hom a c).id_vcomp, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp,
        ← (T.hom a c).vcomp_assoc (Q.mapCompHom _ _), Q.mapComp_hom_inv, (T.hom a c).id_vcomp,
        ← Q.map_vcomp, P.leftUnitor_hom_inv, Q.map_id₂]
  have hEq : P.leftUnitorInv (a := (g, f₁)) (b := (g, f₂)) (T.id₂ g, γ) =
      ((T.hom b c).rightUnitorInv (T.id₂ g), (T.hom a b).leftUnitorInv γ) :=
    Prod.ext (bicat_leftUnitorInv_id_eq_rightUnitorInv_id (T.hom b c) g) rfl
  dsimp only [gpsComp2Split, GPSTricategoryData.comp₃]
  rw [← hEq]
  exact hInv

theorem gpsComp2Split_cancel_right (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} (β : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) :
    let B := T.hom a c
    B.vcomp (B.rightUnitorHom (T.comp₂ β (T.id₂ f)))
      (B.vcomp (B.hcomp (B.id₂ (T.comp₂ β (T.id₂ f))) ((T.comp a b c).mapIdInv (g₁, f)))
        (gpsComp2Split T β (T.id₂ f))) =
      B.id₂ (T.comp₂ β (T.id₂ f)) := by
  let B := T.hom a c
  let Q := T.comp a b c
  let P := (T.hom b c).prod (T.hom a b)
  have hRU := Q.map_rightUnitor (a := (g₁, f)) (b := (g₂, f)) (β, T.id₂ f)
  have hInv : B.vcomp (B.rightUnitorHom (T.comp₂ β (T.id₂ f)))
      (B.vcomp (B.hcomp (B.id₂ (T.comp₂ β (T.id₂ f))) (Q.mapIdInv (g₁, f)))
        (B.vcomp (Q.mapCompInv (a := (g₁, f)) (b := (g₁, f)) (c := (g₂, f)) (β, T.id₂ f) (P.id₁ (g₁, f)))
          (Q.mapHom2 (P.rightUnitorInv (a := (g₁, f)) (b := (g₂, f)) (β, T.id₂ f))))) =
      B.id₂ (T.comp₂ β (T.id₂ f)) := by
    dsimp only [B]
    rw [← hRU]
    simp only [(T.hom a c).vcomp_assoc]
    rw [← (T.hom a c).vcomp_assoc ((T.hom a c).hcomp _ (Q.mapIdHom (g₁, f))), (T.hom a c).interchange,
        (T.hom a c).id_vcomp, Q.mapId_hom_inv, (T.hom a c).hcomp_id, (T.hom a c).id_vcomp,
        ← (T.hom a c).vcomp_assoc (Q.mapCompHom _ _), Q.mapComp_hom_inv, (T.hom a c).id_vcomp,
        ← Q.map_vcomp, P.rightUnitor_hom_inv, Q.map_id₂]
  have hEq : P.rightUnitorInv (a := (g₁, f)) (b := (g₂, f)) (β, T.id₂ f) =
      ((T.hom b c).rightUnitorInv β, (T.hom a b).leftUnitorInv (T.id₂ f)) :=
    Prod.ext rfl (bicat_leftUnitorInv_id_eq_rightUnitorInv_id (T.hom a b) f).symm
  dsimp only [gpsComp2Split, GPSTricategoryData.comp₃]
  rw [← hEq]
  exact hInv

theorem y2NatMod_inv_assocNatL (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    (T.hom z' b).vcomp ((y2NatMod T z' z a b α k).app x) (T.assocNatL α x k) =
      (T.hom z' b).id₂ (T.vcomp₂ (T.comp₂ α (T.id₂ (T.comp₁ x k))) (T.assoc₂ f x k)) :=
  (y2NatModIso T z' z a b α k).hom_inv x

theorem lift2_vcomp_id (C : Bicategory) {x y₁ y₂ z : C.Obj}
    {u : C.Hom y₁ z} {v : C.Hom x y₁} {u' : C.Hom y₂ z} {v' : C.Hom x y₂}
    (m₁ : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) (m₂ : C.Hom2 (C.comp₁ u' v') (C.comp₁ u v))
    (hm : C.vcomp m₂ m₁ = C.id₂ (C.comp₁ u v)) :
    (strictifyBicat C).vcomp (lift2 C m₂) (lift2 C m₁) =
      (strictifyBicat C).id₂ (.cons u (.cons v .nil)) := by
  change C.vcomp (lift2 C m₂) (lift2 C m₁) = C.id₂ _
  dsimp only [lift2]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.assocInv u' v' (C.id₁ x)), C.assoc_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp m₂ (C.id₂ (C.id₁ x))), C.interchange, hm, C.id_vcomp,
      C.hcomp_id, C.id_vcomp, C.assoc_hom_inv]

/-- Inverse of `T.leftUnitorNat α`. -/
def leftUnitorNatInv (T : GPSTricategory) {a b : T.Obj}
    {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    T.Hom₃ (T.vcomp₂ α (T.leftUnitor₂ f₁))
           (T.vcomp₂ (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)) :=
  T.vcomp₃
    (T.hcomp₃ (T.id₃ (T.leftUnitor₂ f₂))
      (T.comp₃ ((T.unit b).mapIdInv ()) (T.id₃ α)))
    ((T.leftUnitor a b).toFun.natInv α)

theorem leftUnitorNat_hom_inv (T : GPSTricategory) {a b : T.Obj}
    {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    T.vcomp₃ (T.leftUnitorNat α) (leftUnitorNatInv T α) =
      T.id₃ (T.vcomp₂ α (T.leftUnitor₂ f₁)) := by
  let B := T.hom a b
  dsimp only [GPSTricategoryData.leftUnitorNat, leftUnitorNatInv,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃,
    GPSTricategoryData.comp₃]
  rw [B.vcomp_assoc,
      ← B.vcomp_assoc (B.hcomp (B.id₂ (T.leftUnitor₂ f₂)) _),
      B.interchange, B.id_vcomp]
  have h1 : B.vcomp
      (T.comp₃ ((T.unit b).mapIdHom ()) (T.id₃ α))
      (T.comp₃ ((T.unit b).mapIdInv ()) (T.id₃ α)) =
      B.id₂ (T.comp₂ ((T.unit b).mapHom ()) α) := by
    dsimp only [GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [← (T.comp a b b).map_vcomp]
    dsimp only [Bicategory.prod]
    rw [(T.unit b).mapId_hom_inv (), B.id_vcomp, (T.comp a b b).map_id₂]
  erw [h1, B.hcomp_id, B.id_vcomp]
  exact (T.leftUnitor a b).toFun.nat_hom_inv α

/-- Pointwise evaluation of `(lUnitApp T a z).natInv (.cons α .nil)` as `lift2 (leftUnitorNatInv T α)`. -/
theorem lUnitApp_natInv_single (T : GPSTricategory) (a z : T.Obj)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (lUnitApp T a z).natInv (.cons α .nil) =
      lift2 (T.hom z a) (leftUnitorNatInv T α) := by
  let S := strictifyBicat (T.hom z a)
  let B := T.hom z a
  let fInv : S.Hom2 (.cons α (.cons (T.leftUnitor₂ x) .nil))
                    (.cons (T.leftUnitor₂ y) (.cons (T.comp₂ (T.id₂ (T.id₁ a)) α) .nil)) :=
    (lUnitApp T a z).natInv (.cons α .nil)
  have hHom : (lUnitApp T a z).natHom (.cons α .nil) = lift2 B (T.leftUnitorNat α) :=
    lUnitApp_natHom_single T a z α
  have h2 : S.vcomp (lift2 B (T.leftUnitorNat α)) (lift2 B (leftUnitorNatInv T α)) =
      S.id₂ (.cons α (.cons (T.leftUnitor₂ x) .nil)) :=
    lift2_vcomp_id B (leftUnitorNatInv T α) (T.leftUnitorNat α) (leftUnitorNat_hom_inv T α)
  have h3 : S.vcomp fInv (lift2 B (T.leftUnitorNat α)) =
      S.id₂ (.cons (T.leftUnitor₂ y) (.cons (T.comp₂ (T.id₂ (T.id₁ a)) α) .nil)) := by
    have h0 := (lUnitApp T a z).nat_inv_hom (.cons α .nil)
    erw [hHom] at h0
    exact h0
  change fInv = lift2 B (leftUnitorNatInv T α)
  calc fInv
      = S.vcomp fInv (S.id₂ _) := (S.vcomp_id fInv).symm
    _ = S.vcomp fInv (S.vcomp (lift2 B (T.leftUnitorNat α)) (lift2 B (leftUnitorNatInv T α))) := by rw [h2]
    _ = S.vcomp (S.vcomp fInv (lift2 B (T.leftUnitorNat α))) (lift2 B (leftUnitorNatInv T α)) := (S.vcomp_assoc _ _ _).symm
    _ = S.vcomp (S.id₂ _) (lift2 B (leftUnitorNatInv T α)) := by rw [h3]
    _ = lift2 B (leftUnitorNatInv T α) := S.id_vcomp _

/-- Generic perturbation helper for `Diag3Cell` whose source is `s2TransportHom D rfl hG θ`. -/
def diag3_of_transportSrc {Δ : DiagData} {a b : Δ.Obj}
    {F G₁ G₂ : Diag1Cell Δ a b} (hG : G₂ = G₁)
    (θ : Diag2Cell F G₁) (η : Diag2Cell F G₂)
    (Φ : ∀ z, Strict2Mod ((s2TransportHom ((diagramGray Δ).hom a b) rfl hG θ).app z) (η.app z))
    (hPert : ∀ {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj),
      let S := Δ.K b z'
      S.vcomp
        (S.hcomp ((Φ z').app ((Δ.D a k).mapObj x)) (S.id₂ ((F.nat k).app x)))
        (((s2TransportHom ((diagramGray Δ).hom a b) rfl hG θ).nat k).app x) =
      S.vcomp
        ((η.nat k).app x)
        (S.hcomp (S.id₂ ((G₂.nat k).app x)) ((Δ.D b k).mapHom2 ((Φ z).app x)))) :
    Diag3Cell (s2TransportHom ((diagramGray Δ).hom a b) rfl hG θ) η where
  app := Φ
  pert k := Strict2Mod.ext (hPert k)

/-- Helper: transport `Strict2Mod` along an equality of source `Strict2PsNat`s. -/
def s2Mod_of_srcEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ η : Strict2PsNat F G} (h : θ₁ = θ₂) (m : Strict2Mod θ₂ η) :
    Strict2Mod θ₁ η :=
  h ▸ m

theorem s2Mod_of_srcEq_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ η : Strict2PsNat F G} (h : θ₁ = θ₂) (m : Strict2Mod θ₂ η) (x : A.Obj) :
    (s2Mod_of_srcEq h m).app x =
      B.vcomp (m.app x) (B.eqToHom₂ (congrArg (fun p => p.app x) h)) := by
  cases h
  exact (B.vcomp_id (m.app x)).symm

/-- Right-whiskering `s2TransportHom` in a `GrayCategory`. -/
theorem gray_whiskerR₂_transport (G : GrayCategory) {a b c : G.Obj}
    {g₁ g₁' g₂ g₂' : G.Hom₁ b c} (h₁ : g₁' = g₁) (h₂ : g₂' = g₂)
    (β : G.Hom₂ g₁ g₂) (f : G.Hom₁ a b) :
    G.whiskerR₂ (s2TransportHom (G.hom b c) h₁ h₂ β) f =
      s2TransportHom (G.hom a c)
        (congrArg (fun x => G.comp₁ x f) h₁) (congrArg (fun x => G.comp₁ x f) h₂)
        (G.whiskerR₂ β f) := by
  cases h₁; cases h₂; rfl

theorem psnat2cat_five_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {α₀ α₁ α₂ α₃ α₄ α₅ : Strict2PsNat F G}
    (p₅ : α₄ = α₅) (m₄ : Strict2Mod α₃ α₄) (p₃ : α₂ = α₃) (m₂ : Strict2Mod α₁ α₂) (p₁ : α₀ = α₁)
    (x : A.Obj) :
    let C := PsNat2Cat A B
    (C.vcomp (C.eqToHom₂ p₅) (C.vcomp m₄ (C.vcomp (C.eqToHom₂ p₃) (C.vcomp m₂ (C.eqToHom₂ p₁))))).app x =
    B.vcomp (B.eqToHom₂ (congrArg (fun t => t.app x) p₅))
      (B.vcomp (m₄.app x)
        (B.vcomp (B.eqToHom₂ (congrArg (fun t => t.app x) p₃))
          (B.vcomp (m₂.app x)
            (B.eqToHom₂ (congrArg (fun t => t.app x) p₁))))) := by
  cases p₅; cases p₃; cases p₁; rfl

theorem diag_vcomp_nat_app {Δ : DiagData} {a b : Δ.Obj} {F G H : Diag1Cell Δ a b}
    (θ₂ : Diag2Cell G H) (θ₁ : Diag2Cell F G)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ (p1 : (Δ.K b z').comp₁ ((H.nat k).app x) ((Δ.D b k).mapHom ((Δ.K b z).comp₁ ((θ₂.app z).app x) ((θ₁.app z).app x))) =
            (Δ.K b z').comp₁ ((Δ.K b z').comp₁ ((H.nat k).app x) ((Δ.D b k).mapHom ((θ₂.app z).app x))) ((Δ.D b k).mapHom ((θ₁.app z).app x)))
      (p2 : (Δ.K b z').comp₁ ((Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((G.nat k).app x)) ((Δ.D b k).mapHom ((θ₁.app z).app x)) =
            (Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((Δ.K b z').comp₁ ((G.nat k).app x) ((Δ.D b k).mapHom ((θ₁.app z).app x))))
      (p3 : (Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((Δ.K b z').comp₁ ((θ₁.app z').app ((Δ.D a k).mapObj x)) ((F.nat k).app x)) =
            (Δ.K b z').comp₁ ((Δ.K b z').comp₁ ((θ₂.app z').app ((Δ.D a k).mapObj x)) ((θ₁.app z').app ((Δ.D a k).mapObj x))) ((F.nat k).app x)),
      ((Diag2Cell.vcomp θ₂ θ₁).nat k).app x =
        (Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ p3)
          ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((θ₂.app z').app ((Δ.D a k).mapObj x))) ((θ₁.nat k).app x))
            ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ p2)
              ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((θ₂.nat k).app x) ((Δ.K b z').id₂ ((Δ.D b k).mapHom ((θ₁.app z).app x))))
                ((Δ.K b z').eqToHom₂ p1)))) :=
  ⟨_, _, _, psnat2cat_five_app _ _ _ _ _ x⟩

theorem diag_whiskerL_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    (G : Diag1Cell Δ b c) {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ (p1 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x)) ((G.nat k).app ((F₂.app z).mapObj x)))
              ((Δ.D c k).mapHom ((G.app z).mapHom ((θ.app z).app x))) =
            (Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x))
              ((Δ.K c z').comp₁ ((G.nat k).app ((F₂.app z).mapObj x)) ((Δ.D c k).mapHom ((G.app z).mapHom ((θ.app z).app x)))))
      (p2 : (Δ.K c z').comp₁ ((G.app z').mapHom ((F₂.nat k).app x))
              ((Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.D b k).mapHom ((θ.app z).app x))) ((G.nat k).app ((F₁.app z).mapObj x))) =
            (Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.K b z').comp₁ ((F₂.nat k).app x) ((Δ.D b k).mapHom ((θ.app z).app x))))
              ((G.nat k).app ((F₁.app z).mapObj x)))
      (p3 : (Δ.K c z').comp₁ ((G.app z').mapHom ((Δ.K b z').comp₁ ((θ.app z').app ((Δ.D a k).mapObj x)) ((F₁.nat k).app x)))
              ((G.nat k).app ((F₁.app z).mapObj x)) =
            (Δ.K c z').comp₁ ((G.app z').mapHom ((θ.app z').app ((Δ.D a k).mapObj x)))
              ((Δ.K c z').comp₁ ((G.app z').mapHom ((F₁.nat k).app x)) ((G.nat k).app ((F₁.app z).mapObj x)))),
      ((Diag2Cell.whiskerL G θ).nat k).app x =
        (Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p3)
          ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((G.app z').mapHom2 ((θ.nat k).app x)) ((Δ.K c z').id₂ ((G.nat k).app ((F₁.app z).mapObj x))))
            ((Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p2)
              ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((G.app z').mapHom ((F₂.nat k).app x))) ((G.nat k).natHom ((θ.app z).app x)))
                ((Δ.K c z').eqToHom₂ p1)))) :=
  ⟨_, _, _, psnat2cat_five_app _ _ _ _ _ x⟩

theorem diag_whiskerR_nat_app {Δ : DiagData} {a b c : Δ.Obj}
    {G₁ G₂ : Diag1Cell Δ b c} (η : Diag2Cell G₁ G₂) (F : Diag1Cell Δ a b)
    {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    ∃ (p1 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x)) ((G₂.nat k).app ((F.app z).mapObj x)))
              ((Δ.D c k).mapHom ((η.app z).app ((F.app z).mapObj x))) =
            (Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x))
              ((Δ.K c z').comp₁ ((G₂.nat k).app ((F.app z).mapObj x)) ((Δ.D c k).mapHom ((η.app z).app ((F.app z).mapObj x)))))
      (p2 : (Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x))
              ((Δ.K c z').comp₁ ((η.app z').app ((Δ.D b k).mapObj ((F.app z).mapObj x))) ((G₁.nat k).app ((F.app z).mapObj x))) =
            (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((G₂.app z').mapHom ((F.nat k).app x)) ((η.app z').app ((Δ.D b k).mapObj ((F.app z).mapObj x))))
              ((G₁.nat k).app ((F.app z).mapObj x)))
      (p3 : (Δ.K c z').comp₁ ((Δ.K c z').comp₁ ((η.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x))) ((G₁.app z').mapHom ((F.nat k).app x)))
              ((G₁.nat k).app ((F.app z).mapObj x)) =
            (Δ.K c z').comp₁ ((η.app z').app ((F.app z').mapObj ((Δ.D a k).mapObj x)))
              ((Δ.K c z').comp₁ ((G₁.app z').mapHom ((F.nat k).app x)) ((G₁.nat k).app ((F.app z).mapObj x)))),
      ((Diag2Cell.whiskerR η F).nat k).app x =
        (Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p3)
          ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((η.app z').natInv ((F.nat k).app x)) ((Δ.K c z').id₂ ((G₁.nat k).app ((F.app z).mapObj x))))
            ((Δ.K c z').vcomp ((Δ.K c z').eqToHom₂ p2)
              ((Δ.K c z').vcomp ((Δ.K c z').hcomp ((Δ.K c z').id₂ ((G₂.app z').mapHom ((F.nat k).app x))) ((η.nat k).app ((F.app z).mapObj x)))
                ((Δ.K c z').eqToHom₂ p1)))) :=
  ⟨_, _, _, psnat2cat_five_app _ _ _ _ _ x⟩

end FwdHelpers


/-- Pointwise extensionality for 3-cells in `(st T).hom a b`. -/
theorem st_hom2_ext_fwd (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β : ((st T).hom a b).Hom p q}
    (Φ Ψ : ((st T).hom a b).Hom2 α β)
    (h : ∀ (z : T.Obj) (x : T.Hom₁ z a), (Φ.app z).app x = (Ψ.app z).app x) : Φ = Ψ := by
  cases Φ with | mk fΦ mΦ =>
  cases Ψ with | mk fΨ mΨ =>
  have hf : fΦ = fΨ := by
    funext z
    cases hΦ : fΦ z with | mk gΦ nΦ =>
    cases hΨ : fΨ z with | mk gΨ nΨ =>
    have hg : gΦ = gΨ := funext fun x => by
      have hx := h z x
      dsimp only at hx
      rw [hΦ, hΨ] at hx
      exact hx
    subst hg; rfl
  subst hf; rfl

theorem s2_vcomp_eqToHom₂_left_heq (S : Strict2Cat) {a b : S.Obj}
    {f g g' : S.Hom a b} (h : g = g') (Φ : S.Hom2 f g) :
    HEq (S.vcomp (S.eqToHom₂ h) Φ) Φ := by
  subst h; simp only [S.eqToHom₂_refl, S.id_vcomp]; exact HEq.rfl

theorem s2_vcomp_eqToHom₂_right_heq (S : Strict2Cat) {a b : S.Obj}
    {f f' g : S.Hom a b} (Φ : S.Hom2 f g) (h : f' = f) :
    HEq (S.vcomp Φ (S.eqToHom₂ h)) Φ := by
  subst h; simp only [S.eqToHom₂_refl, S.vcomp_id]; exact HEq.rfl

theorem s2_vcomp_heq (S : Strict2Cat) {a b : S.Obj}
    {f₁ f₂ g₁ g₂ h₁ h₂ : S.Hom a b}
    {Ψ₁ : S.Hom2 g₁ h₁} {Ψ₂ : S.Hom2 g₂ h₂}
    {Φ₁ : S.Hom2 f₁ g₁} {Φ₂ : S.Hom2 f₂ g₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hΨ : HEq Ψ₁ Ψ₂) (hΦ : HEq Φ₁ Φ₂) :
    HEq (S.vcomp Ψ₁ Φ₁) (S.vcomp Ψ₂ Φ₂) := by
  subst hf; subst hg; subst hh; cases hΨ; cases hΦ; exact HEq.rfl

theorem s2_hcomp_heq (S : Strict2Cat) {a b c : S.Obj}
    {g₁ g₂ g₁' g₂' : S.Hom b c} {f₁ f₂ f₁' f₂' : S.Hom a b}
    {Ψ₁ : S.Hom2 g₁ g₁'} {Ψ₂ : S.Hom2 g₂ g₂'}
    {Φ₁ : S.Hom2 f₁ f₁'} {Φ₂ : S.Hom2 f₂ f₂'}
    (hg : g₁ = g₂) (hg' : g₁' = g₂') (hf : f₁ = f₂) (hf' : f₁' = f₂')
    (hΨ : HEq Ψ₁ Ψ₂) (hΦ : HEq Φ₁ Φ₂) :
    HEq (S.hcomp Ψ₁ Φ₁) (S.hcomp Ψ₂ Φ₂) := by
  subst hg; subst hg'; subst hf; subst hf'; cases hΨ; cases hΦ; exact HEq.rfl

theorem s2_id₂_heq (S : Strict2Cat) {a b : S.Obj} {f₁ f₂ : S.Hom a b} (h : f₁ = f₂) :
    HEq (S.id₂ f₁) (S.id₂ f₂) := by
  subst h; exact HEq.rfl

theorem s2_comp₁_eq (S : Strict2Cat) {a b c : S.Obj}
    {g₁ g₂ : S.Hom b c} {f₁ f₂ : S.Hom a b}
    (hg : g₁ = g₂) (hf : f₁ = f₂) :
    S.comp₁ g₁ f₁ = S.comp₁ g₂ f₂ := by
  subst hg; subst hf; rfl

theorem diag_vcomp_eqToHom₂_left_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : ((diagramGray (gpsDiagData T)).hom a b).Obj}
    {α β γ : ((diagramGray (gpsDiagData T)).hom a b).Hom p q}
    (h : β = γ) (Φ : ((diagramGray (gpsDiagData T)).hom a b).Hom2 α β)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((diagramGray (gpsDiagData T)).hom a b).vcomp
      (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ h) Φ).app z).app x)
      ((Φ.app z).app x) := by
  subst h
  have heq : ((diagramGray (gpsDiagData T)).hom a b).vcomp
      (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ rfl) Φ = Φ :=
    ((diagramGray (gpsDiagData T)).hom a b).id_vcomp Φ
  exact congrArg (fun m => (m.app z).app x) heq ▸ HEq.rfl

theorem diag_vcomp_eqToHom₂_right_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : ((diagramGray (gpsDiagData T)).hom a b).Obj}
    {α α' β : ((diagramGray (gpsDiagData T)).hom a b).Hom p q}
    (Φ : ((diagramGray (gpsDiagData T)).hom a b).Hom2 α β) (h : α' = α)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((diagramGray (gpsDiagData T)).hom a b).vcomp
      Φ (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ h)).app z).app x)
      ((Φ.app z).app x) := by
  subst h
  have heq : ((diagramGray (gpsDiagData T)).hom a b).vcomp
      Φ (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ rfl) = Φ :=
    ((diagramGray (gpsDiagData T)).hom a b).vcomp_id Φ
  exact congrArg (fun m => (m.app z).app x) heq ▸ HEq.rfl

theorem s2TransportHom_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p₁ p₂ q₁ q₂ : ((diagramGray (gpsDiagData T)).hom a b).Obj}
    (hp : p₂ = p₁) (hq : q₂ = q₁)
    (α : ((diagramGray (gpsDiagData T)).hom a b).Hom p₁ q₁)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) hp hq α).app z).app x)
      ((α.app z).app x) := by
  subst hp; subst hq; exact HEq.rfl

theorem st_whiskerR₂_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} (β : ((st T).hom b c).Hom q₁ q₂) (p : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₂ β p).1.app z).app x)
      ((β.1.app z).app (((eval1G T p).app z).mapObj x)) :=
  (heq_of_eq (congrArg (fun m : Diag2Cell _ _ => (m.app z).app x) (st_whiskerR₂_val T β p))).trans
    (s2TransportHom_app_app_heq T (eval1G_comp_eq T q₁ p) (eval1G_comp_eq T q₂ p)
      ((diagramGray (gpsDiagData T)).whiskerR₂ β.1 (eval1G T p)) z x)

theorem st_whiskerL₂_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} (α : ((st T).hom a b).Hom p₁ p₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerL₂ q α).1.app z).app x)
      (((eval1G T q).app z).mapHom ((α.1.app z).app x)) :=
  (heq_of_eq (congrArg (fun m : Diag2Cell _ _ => (m.app z).app x) (st_whiskerL₂_val T q α))).trans
    (s2TransportHom_app_app_heq T (eval1G_comp_eq T q p₁) (eval1G_comp_eq T q p₂)
      ((diagramGray (gpsDiagData T)).whiskerL₂ (eval1G T q) α.1) z x)

theorem s2TransportHom2_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p₁ p₂ q₁ q₂ : ((diagramGray (gpsDiagData T)).hom a b).Obj}
    (hp : p₂ = p₁) (hq : q₂ = q₁)
    {α β : ((diagramGray (gpsDiagData T)).hom a b).Hom p₁ q₁}
    (Φ : ((diagramGray (gpsDiagData T)).hom a b).Hom2 α β) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a b) hp hq Φ).app z).app x)
      ((Φ.app z).app x) := by
  subst hp; subst hq; exact HEq.rfl

theorem st_comp₁_app_app (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r) (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a) :
    (((((st T).hom a b).comp₁ β α).1.app z).app x) =
      (strictifyBicat (T.hom z b)).comp₁ ((β.1.app z).app x) ((α.1.app z).app x) := rfl

theorem st_comp₁_app_app_eq (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r) (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {g : (strictifyBicat (T.hom z b)).Hom
      ((((gpsPullbackData T).eval q).app z).mapObj x)
      ((((gpsPullbackData T).eval r).app z).mapObj x)}
    {f : (strictifyBicat (T.hom z b)).Hom
      ((((gpsPullbackData T).eval p).app z).mapObj x)
      ((((gpsPullbackData T).eval q).app z).mapObj x)}
    (hβ : ((β.1.app z).app x) = g) (hα : ((α.1.app z).app x) = f) :
    (((((st T).hom a b).comp₁ β α).1.app z).app x) =
      (strictifyBicat (T.hom z b)).comp₁ g f := by
  subst hβ; subst hα; rfl

theorem st_interSrc_app_app (T : GPSTricategory) {a b c : T.Obj}
    {g g' : (st T).Hom₁ b c} {f f' : (st T).Hom₁ a b}
    (β : (st T).Hom₂ g g') (α : (st T).Hom₂ f f')
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((st T).interSrc β α).1.app z).app x) =
      (strictifyBicat (T.hom z c)).comp₁
        ((((st T).whiskerR₂ β f').1.app z).app x)
        ((((st T).whiskerL₂ g α).1.app z).app x) := rfl

theorem st_interTgt_app_app (T : GPSTricategory) {a b c : T.Obj}
    {g g' : (st T).Hom₁ b c} {f f' : (st T).Hom₁ a b}
    (β : (st T).Hom₂ g g') (α : (st T).Hom₂ f f')
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((st T).interTgt β α).1.app z).app x) =
      (strictifyBicat (T.hom z c)).comp₁
        ((((st T).whiskerL₂ g' α).1.app z).app x)
        ((((st T).whiskerR₂ β f).1.app z).app x) := rfl

theorem stToFun_mapObj_eq (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (stToFun T a b).mapObj f = .cons f .nil := rfl

theorem stToFun_mapHom_eq (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (stToFun T a b).mapHom α = y₂_st T α := rfl

theorem st_eval_comp₁_mapObj_left (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    ((((gpsPullbackData T).eval ((st T).comp₁ ((stToFun T b c).mapObj g) (.cons f .nil))).app z).mapObj x) =
      T.comp₁ g (T.comp₁ f x) :=
  congrArg (fun p => (((gpsPullbackData T).eval ((st T).comp₁ p (.cons f .nil))).app z).mapObj x)
    (stToFun_mapObj_eq T g)

theorem st_whiskerL₂_congr_app_app (T : GPSTricategory) {a b c : T.Obj}
    {p q : (st T).Hom₁ b c} (h : p = q)
    {f₁ f₂ : (st T).Hom₁ a b} (α : (st T).Hom₂ f₁ f₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerL₂ p α).1.app z).app x)
        ((((st T).whiskerL₂ q α).1.app z).app x) := by
  subst h; exact HEq.rfl

theorem st_whiskerR₂_congr_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ q₁' q₂' : (st T).Hom₁ b c} (h₁ : q₁ = q₁') (h₂ : q₂ = q₂')
    {β₁ : (st T).Hom₂ q₁ q₂} {β₂ : (st T).Hom₂ q₁' q₂'} (hβ : HEq β₁ β₂)
    (p : (st T).Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₂ β₁ p).1.app z).app x)
        ((((st T).whiskerR₂ β₂ p).1.app z).app x) := by
  subst h₁; subst h₂; cases eq_of_heq hβ; exact HEq.rfl

theorem st_whiskerR₂_id₁_congr_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} (h : q₁ = q₂)
    (p : (st T).Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₂ (((st T).hom b c).id₁ q₁) p).1.app z).app x)
        ((((st T).whiskerR₂ (((st T).hom b c).id₁ q₂) p).1.app z).app x) := by
  subst h; exact HEq.rfl

theorem st_hcomp_app_app_heq_gen (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    {β₁ β₂ : ((st T).hom a b).Hom q r} {α₁ α₂ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 β₁ β₂) (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    (hw : ((((gpsPullbackData T).eval r).app z).mapObj x) = w)
    {g₁ g₂ : (strictifyBicat (T.hom z b)).Hom v w}
    {f₁ f₂ : (strictifyBicat (T.hom z b)).Hom u v}
    {Ψ' : (strictifyBicat (T.hom z b)).Hom2 g₁ g₂}
    {Φ' : (strictifyBicat (T.hom z b)).Hom2 f₁ f₂}
    (hg₁ : HEq ((β₁.1.app z).app x) g₁) (hg₂ : HEq ((β₂.1.app z).app x) g₂)
    (hf₁ : HEq ((α₁.1.app z).app x) f₁) (hf₂ : HEq ((α₂.1.app z).app x) f₂)
    (hΨ : HEq ((Ψ.app z).app x) Ψ') (hΦ : HEq ((Φ.app z).app x) Φ') :
    HEq (((((st T).hom a b).hcomp Ψ Φ).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp Ψ' Φ') := by
  subst hu; subst hv; subst hw
  cases eq_of_heq hg₁; cases eq_of_heq hg₂; cases eq_of_heq hf₁; cases eq_of_heq hf₂
  cases hΨ; cases hΦ; exact HEq.rfl

theorem st_id₂_app_app_heq_gen (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    {f : (strictifyBicat (T.hom z b)).Hom u v}
    (hα : HEq ((α.1.app z).app x) f) :
    HEq (((((st T).hom a b).id₂ α).app z).app x)
      ((strictifyBicat (T.hom z b)).id₂ f) := by
  subst hu; subst hv; cases eq_of_heq hα; exact HEq.rfl

theorem st_comp₁_app_app_heq_gen (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r) (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    (hw : ((((gpsPullbackData T).eval r).app z).mapObj x) = w)
    {g : (strictifyBicat (T.hom z b)).Hom v w}
    {f : (strictifyBicat (T.hom z b)).Hom u v}
    (hβ : HEq ((β.1.app z).app x) g) (hα : HEq ((α.1.app z).app x) f) :
    HEq (((((st T).hom a b).comp₁ β α).1.app z).app x)
      ((strictifyBicat (T.hom z b)).comp₁ g f) := by
  subst hu; subst hv; subst hw; cases eq_of_heq hβ; cases eq_of_heq hα; exact HEq.rfl

theorem st_vcomp_app_app (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β γ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 β γ) (Φ : ((st T).hom a b).Hom2 α β)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((st T).hom a b).vcomp Ψ Φ).app z).app x =
      (strictifyBicat (T.hom z b)).vcomp ((Ψ.app z).app x) ((Φ.app z).app x) := rfl

theorem st_vcomp_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β γ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 β γ) (Φ : ((st T).hom a b).Hom2 α β)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).vcomp Ψ Φ).app z).app x)
      ((strictifyBicat (T.hom z b)).vcomp ((Ψ.app z).app x) ((Φ.app z).app x)) := HEq.rfl

theorem st_hcomp_app_app (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    {β₁ β₂ : ((st T).hom a b).Hom q r} {α₁ α₂ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 β₁ β₂) (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((st T).hom a b).hcomp Ψ Φ).app z).app x =
      (strictifyBicat (T.hom z b)).hcomp ((Ψ.app z).app x) ((Φ.app z).app x) := rfl

theorem st_hcomp_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    {β₁ β₂ : ((st T).hom a b).Hom q r} {α₁ α₂ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 β₁ β₂) (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).hcomp Ψ Φ).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp ((Ψ.app z).app x) ((Φ.app z).app x)) := HEq.rfl

theorem stBinCompTo_app_app_eq (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    (((stBinCompTo T f g).1.app z).app x) = .cons (T.assoc₂ f g x) .nil :=
  eq_of_heq (s2TransportHom_app_app_heq T rfl
    (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
    (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)) z x)

theorem st_id₂_app_app (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((st T).hom a b).id₂ α).app z).app x =
      (strictifyBicat (T.hom z b)).id₂ ((α.1.app z).app x) := rfl

theorem st_eq_diag_vcomp_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 α β)
    {α' β' : ((diagramGray (gpsDiagData T)).hom a b).Hom (eval1G T p) (eval1G T q)}
    (hL : β' = β.1) (hR : α.1 = α')
    (Φ : ((diagramGray (gpsDiagData T)).hom a b).Hom2 α' β')
    (hEq : Ψ = ((diagramGray (gpsDiagData T)).hom a b).vcomp
      (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hL)
      (((diagramGray (gpsDiagData T)).hom a b).vcomp Φ
        (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hR)))
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((Ψ.app z).app x) ((Φ.app z).app x) := by
  let D := (diagramGray (gpsDiagData T)).hom a b
  have h0 : HEq ((Ψ.app z).app x) (((D.vcomp (D.eqToHom₂ hL) (D.vcomp Φ (D.eqToHom₂ hR))).app z).app x) :=
    heq_of_eq (congrArg (fun m : Diag3Cell _ _ => (m.app z).app x) hEq)
  refine h0.trans ?_
  subst hL; subst hR
  have h1 : D.vcomp (D.eqToHom₂ rfl) (D.vcomp Φ (D.eqToHom₂ rfl)) = Φ :=
    (D.id_vcomp _).trans (D.vcomp_id Φ)
  exact heq_of_eq (congrArg (fun m : Diag3Cell _ _ => (m.app z).app x) h1)

theorem st_eq_diag_vcomp_right_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 α β)
    {α' : ((diagramGray (gpsDiagData T)).hom a b).Hom (eval1G T p) (eval1G T q)}
    (hR : α.1 = α')
    (Φ : ((diagramGray (gpsDiagData T)).hom a b).Hom2 α' β.1)
    (hEq : Ψ = ((diagramGray (gpsDiagData T)).hom a b).vcomp Φ
      (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hR))
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((Ψ.app z).app x) ((Φ.app z).app x) := by
  let D := (diagramGray (gpsDiagData T)).hom a b
  have h0 : HEq ((Ψ.app z).app x) (((D.vcomp Φ (D.eqToHom₂ hR)).app z).app x) :=
    heq_of_eq (congrArg (fun m : Diag3Cell _ _ => (m.app z).app x) hEq)
  refine h0.trans ?_
  subst hR
  exact heq_of_eq (congrArg (fun m : Diag3Cell _ _ => (m.app z).app x) (D.vcomp_id Φ))

theorem st_eqToHom₂_vcomp_left_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β γ : ((st T).hom a b).Hom p q}
    (h : β = γ) (Φ : ((st T).hom a b).Hom2 α β) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h) Φ).app z).app x)
      ((Φ.app z).app x) := by
  subst h
  have heq : ((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ rfl) Φ = Φ :=
    ((st T).hom a b).id_vcomp Φ
  exact congrArg (fun m => (m.app z).app x) heq ▸ HEq.rfl

theorem st_eqToHom₂_vcomp_right_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α α' β : ((st T).hom a b).Hom p q}
    (Φ : ((st T).hom a b).Hom2 α β) (h : α' = α) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).vcomp Φ (((st T).hom a b).eqToHom₂ h)).app z).app x)
      ((Φ.app z).app x) := by
  subst h
  have heq : ((st T).hom a b).vcomp Φ (((st T).hom a b).eqToHom₂ rfl) = Φ :=
    ((st T).hom a b).vcomp_id Φ
  exact congrArg (fun m => (m.app z).app x) heq ▸ HEq.rfl

theorem st_whiskerR₃_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {α β : ((st T).hom b c).Hom q₁ q₂}
    (Φ : ((st T).hom b c).Hom2 α β) (p : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₃ Φ p).app z).app x)
      ((Φ.app z).app (((eval1G T p).app z).mapObj x)) :=
  s2TransportHom2_app_app_heq T (eval1G_comp_eq T q₁ p) (eval1G_comp_eq T q₂ p)
    ((diagramGray (gpsDiagData T)).whiskerR₃ Φ (eval1G T p)) z x

theorem st_whiskerL₃_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b} {α β : ((st T).hom a b).Hom p₁ p₂}
    (Φ : ((st T).hom a b).Hom2 α β) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerL₃ q Φ).app z).app x)
      (((eval1G T q).app z).mapHom2 ((Φ.app z).app x)) :=
  s2TransportHom2_app_app_heq T (eval1G_comp_eq T q p₁) (eval1G_comp_eq T q p₂)
    ((diagramGray (gpsDiagData T)).whiskerL₃ (eval1G T q) Φ) z x

theorem diag_eqToHom₂_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : Diag1Cell (gpsDiagData T) a b}
    {α β : Diag2Cell p q} (h : α = β) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((diagramHom2Cat (gpsDiagData T) a b).eqToHom₂ h).app z).app x)
      ((strictifyBicat (T.hom z b)).id₂ ((α.app z).app x)) := by
  subst h; exact HEq.rfl

theorem pullbackGray_inter_eq_fwd (G : GrayCategory) (D : GrayPullbackData G) {a b c : G.Obj}
    {q₁ q₂ : D.Hom₁ b c} {p₁ p₂ : D.Hom₁ a b}
    (β : (pullbackGray G D).Hom₂ q₁ q₂) (α : (pullbackGray G D).Hom₂ p₁ p₂) :
    let K := G.hom a c
    @Eq (K.Hom2
          (K.comp₁ (s2TransportHom K (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂) (G.whiskerR₂ β (D.eval p₂)))
                   (s2TransportHom K (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (G.whiskerL₂ (D.eval q₁) α)))
          (K.comp₁ (s2TransportHom K (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂) (G.whiskerL₂ (D.eval q₂) α))
                   (s2TransportHom K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (G.whiskerR₂ β (D.eval p₁)))))
      ((pullbackGray G D).inter β α)
      (K.vcomp (K.eqToHom₂ (s2TransportHom_comp₁ K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂)
          (G.whiskerL₂ (D.eval q₂) α) (G.whiskerR₂ β (D.eval p₁))).symm)
        (K.vcomp (s2TransportHom2 K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.inter β α))
          (K.eqToHom₂ (s2TransportHom_comp₁ K (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂)
            (G.whiskerR₂ β (D.eval p₂)) (G.whiskerL₂ (D.eval q₁) α))))) := by
  intro K
  dsimp only [pullbackGray]
  generalize h00 : D.eval_comp q₁ p₁ = e00
  generalize h01 : D.eval_comp q₁ p₂ = e01
  generalize h10 : D.eval_comp q₂ p₁ = e10
  generalize h11 : D.eval_comp q₂ p₂ = e11
  clear h00 h01 h10 h11
  generalize D.eval (D.comp₁ q₁ p₁) = gf at e00 ⊢
  generalize D.eval (D.comp₁ q₁ p₂) = gf' at e01 ⊢
  generalize D.eval (D.comp₁ q₂ p₁) = g'f at e10 ⊢
  generalize D.eval (D.comp₁ q₂ p₂) = g'f' at e11 ⊢
  subst e00; subst e01; subst e10; subst e11
  change G.inter β α = K.vcomp (K.id₂ _) (K.vcomp (G.inter β α) (K.id₂ _))
  rw [K.id_vcomp, K.vcomp_id]

set_option maxHeartbeats 400000 in
theorem st_inter_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {p₁ p₂ : (st T).Hom₁ a b}
    (β : ((st T).hom b c).Hom q₁ q₂) (α : ((st T).hom a b).Hom p₁ p₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).inter β α).app z).app x)
      ((β.1.app z).natHom ((α.1.app z).app x)) := by
  let G := diagramGray (gpsDiagData T)
  let D := gpsPullbackData T
  let hL := (s2TransportHom_comp₁ (G.hom a c)
    (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂)
    (G.whiskerL₂ (D.eval q₂) α.1) (G.whiskerR₂ β.1 (D.eval p₁))).symm
  let hR := s2TransportHom_comp₁ (G.hom a c)
    (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂)
    (G.whiskerR₂ β.1 (D.eval p₂)) (G.whiskerL₂ (D.eval q₁) α.1)
  let M := s2TransportHom2 (G.hom a c) (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.inter β.1 α.1)
  have hEq : ((st T).inter β α) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ hL)
        ((G.hom a c).vcomp M ((G.hom a c).eqToHom₂ hR)) :=
    pullbackGray_inter_eq_fwd G D β.1 α.1
  refine (heq_of_eq (congrArg (fun m : Diag3Cell _ _ => (m.app z).app x) hEq)).trans ?_
  refine (diag_vcomp_eqToHom₂_left_app_heq T hL ((G.hom a c).vcomp M ((G.hom a c).eqToHom₂ hR)) z x).trans ?_
  refine (diag_vcomp_eqToHom₂_right_app_heq T M hR z x).trans ?_
  exact s2TransportHom2_app_app_heq T (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂)
    (G.inter β.1 α.1) z x

theorem yonedaCompNatHom_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((yonedaCompNatHom T β α).app z).app x)
      (lift23 (T.hom z c) (yonedaCompNatBicat T z β α x)) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let W := G.whiskerR₃ (yonedaCompNatRaw T β α) (G.id₁ a)
  let M := s2TransportHom2 D rfl (G.assoc₁ (y₁ T g₂) (y₁ T f₂) (G.id₁ a)).symm W
  refine (st_eq_diag_vcomp_app_app_heq T (yonedaCompNatHom T β α)
    (yonedaComp_tgt_eq T β α).symm (yonedaComp_src_eq T β α) M
    (yonedaCompNatHom_eq_G T β α) z x).trans ?_
  exact s2TransportHom2_app_app_heq T rfl (G.assoc₁ (y₁ T g₂) (y₁ T f₂) (G.id₁ a)).symm W z x

theorem stToFun_compHom_app_fwd (T : GPSTricategory) {a b : T.Obj}
    {f g h : T.Hom₁ a b} (β : T.Hom₂ g h) (α : T.Hom₂ f g) (z : T.Obj) (x : T.Hom₁ z a) :
    ((((stToFun T a b).mapCompHom β α).app z).app x) =
      lift21 (T.hom z b) ((gpsCompL₂_vcomp_hom T z a b β α).app x) := by
  let S := strictifyBicat (T.hom z b)
  have hId : ((((diagramHom2Cat (gpsDiagData T) a b).eqToHom₂
      (Diag2Cell.whiskerR_vcomp (y₂ T β) (y₂ T α) (eval1G T .nil)).symm).app z).app x) =
      S.id₂ (.cons (T.comp₂ β (T.id₂ x)) (.cons (T.comp₂ α (T.id₂ x)) .nil)) :=
    eq_of_heq (diag_eqToHom₂_app_app_heq T
      (Diag2Cell.whiskerR_vcomp (y₂ T β) (y₂ T α) (eval1G T .nil)).symm z x)
  change S.vcomp (lift21 (T.hom z b) ((gpsCompL₂_vcomp_hom T z a b β α).app x)) _ = _
  rw [hId]
  exact S.vcomp_id _

def stMapIdInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).Hom2 (y₂_st T (T.id₂ f)) (((st T).hom a b).id₁ (.cons f .nil)) :=
  (stToFun T a b).mapIdInv f

def stLeftUnitTo' (T : GPSTricategory) (a : T.Obj) :
    ((st T).hom a a).Hom (.cons (T.id₁ a) .nil) ((st T).id₁ a) :=
  stLeftUnitTo T a

def stBinCompTo' (T : GPSTricategory) {a b c : T.Obj} (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    ((st T).hom a c).Hom (.cons (T.comp₁ f g) .nil) ((st T).comp₁ (.cons f .nil) (.cons g .nil)) :=
  stBinCompTo T f g

theorem stBinCompTo'_app_app_eq (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    (((stBinCompTo' T f g).1.app z).app x) = .cons (T.assoc₂ f g x) .nil :=
  stBinCompTo_app_app_eq T f g z x

theorem st_hcomp_idR_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    {β₁ β₂ : ((st T).hom a b).Hom q r} (Ψ : ((st T).hom a b).Hom2 β₁ β₂)
    (α : ((st T).hom a b).Hom p q) (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    (hw : ((((gpsPullbackData T).eval r).app z).mapObj x) = w)
    {g₁ g₂ : (strictifyBicat (T.hom z b)).Hom v w}
    {f : (strictifyBicat (T.hom z b)).Hom u v}
    {Ψ' : (strictifyBicat (T.hom z b)).Hom2 g₁ g₂}
    (hg₁ : HEq ((β₁.1.app z).app x) g₁) (hg₂ : HEq ((β₂.1.app z).app x) g₂)
    (hf : HEq ((α.1.app z).app x) f) (hΨ : HEq ((Ψ.app z).app x) Ψ') :
    HEq (((((st T).hom a b).hcomp Ψ (((st T).hom a b).id₂ α)).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp Ψ' ((strictifyBicat (T.hom z b)).id₂ f)) := by
  subst hu; subst hv; subst hw
  cases eq_of_heq hg₁; cases eq_of_heq hg₂; cases eq_of_heq hf
  cases hΨ; exact HEq.rfl

theorem st_hcomp_idL_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r)
    {α₁ α₂ : ((st T).hom a b).Hom p q} (Φ : ((st T).hom a b).Hom2 α₁ α₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    (hw : ((((gpsPullbackData T).eval r).app z).mapObj x) = w)
    {g : (strictifyBicat (T.hom z b)).Hom v w}
    {f₁ f₂ : (strictifyBicat (T.hom z b)).Hom u v}
    {Φ' : (strictifyBicat (T.hom z b)).Hom2 f₁ f₂}
    (hg : HEq ((β.1.app z).app x) g)
    (hf₁ : HEq ((α₁.1.app z).app x) f₁) (hf₂ : HEq ((α₂.1.app z).app x) f₂)
    (hΦ : HEq ((Φ.app z).app x) Φ') :
    HEq (((((st T).hom a b).hcomp (((st T).hom a b).id₂ β) Φ).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp ((strictifyBicat (T.hom z b)).id₂ g) Φ') := by
  subst hu; subst hv; subst hw
  cases eq_of_heq hg; cases eq_of_heq hf₁; cases eq_of_heq hf₂
  cases hΦ; exact HEq.rfl

theorem st_vcomp_app_app_heq_gen (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β γ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 β γ) (Φ : ((st T).hom a b).Hom2 α β)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    {f g h : (strictifyBicat (T.hom z b)).Hom u v}
    {Ψ' : (strictifyBicat (T.hom z b)).Hom2 g h}
    {Φ' : (strictifyBicat (T.hom z b)).Hom2 f g}
    (hf : HEq ((α.1.app z).app x) f) (hg : HEq ((β.1.app z).app x) g)
    (hh : HEq ((γ.1.app z).app x) h)
    (hΨ : HEq ((Ψ.app z).app x) Ψ') (hΦ : HEq ((Φ.app z).app x) Φ') :
    HEq (((((st T).hom a b).vcomp Ψ Φ).app z).app x)
      ((strictifyBicat (T.hom z b)).vcomp Ψ' Φ') := by
  subst hu; subst hv; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hh
  cases hΨ; cases hΦ; exact HEq.rfl

theorem yonedaComp_src_eq' (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α))).1) =
    s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
      (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (Diag2Cell.vcomp (binCompRaw T g₂ f₂) (y₂ T (T.comp₂ β α)))
        (Diag1Cell.id (gpsDiagData T) a)) :=
  yonedaComp_src_eq T β α

theorem yonedaComp_tgt_eq' (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo' T g₁ f₁)).1) =
    s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
      (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR
        (Diag2Cell.vcomp ((diagramGray (gpsDiagData T)).interSrc (y₂ T β) (y₂ T α)) (binCompRaw T g₁ f₁))
        (Diag1Cell.id (gpsDiagData T) a)) :=
  yonedaComp_tgt_eq T β α

def yonedaCompNatHom' (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a c).Hom2
      (((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α)))
      (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo' T g₁ f₁)) :=
  let D := (diagramGray (gpsDiagData T)).hom a c
  let id_a := Diag1Cell.id (gpsDiagData T) a
  D.vcomp (D.eqToHom₂ (yonedaComp_tgt_eq' T β α).symm)
    (D.vcomp
      (s2TransportHom2 D rfl (Diag1Cell.comp_assoc (y₁ T g₂) (y₁ T f₂) id_a).symm
        (Diag3Cell.whiskerR (yonedaCompNatRaw T β α) id_a))
      (D.eqToHom₂ (yonedaComp_src_eq' T β α)))

theorem yonedaCompNatHom'_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((yonedaCompNatHom' T β α).app z).app x)
      (lift23 (T.hom z c) (yonedaCompNatBicat T z β α x)) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a c
  let W := G.whiskerR₃ (yonedaCompNatRaw T β α) (G.id₁ a)
  let M := s2TransportHom2 D rfl (G.assoc₁ (y₁ T g₂) (y₁ T f₂) (G.id₁ a)).symm W
  refine (st_eq_diag_vcomp_app_app_heq T (yonedaCompNatHom' T β α)
    (yonedaComp_tgt_eq' T β α).symm (yonedaComp_src_eq' T β α) M rfl z x).trans ?_
  exact s2TransportHom2_app_app_heq T rfl (G.assoc₁ (y₁ T g₂) (y₁ T f₂) (G.id₁ a)).symm W z x

theorem st_vcomp_3steps_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b}
    {α₀ α₁ α₂ α₃ α₄ α₅ α₆ : ((st T).hom a b).Hom p q}
    (h1 : α₀ = α₁) (s1 : ((st T).hom a b).Hom2 α₁ α₂)
    (s2 : ((st T).hom a b).Hom2 α₂ α₃) (h2 : α₃ = α₄)
    (s3 : ((st T).hom a b).Hom2 α₄ α₅) (h3 : α₅ = α₆)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    {f₁ f₂ f₃ f₄ : (strictifyBicat (T.hom z b)).Hom u v}
    {m1 : (strictifyBicat (T.hom z b)).Hom2 f₁ f₂}
    {m2 : (strictifyBicat (T.hom z b)).Hom2 f₂ f₃}
    {m3 : (strictifyBicat (T.hom z b)).Hom2 f₃ f₄}
    (hf₁ : HEq ((α₁.1.app z).app x) f₁) (hf₂ : HEq ((α₂.1.app z).app x) f₂)
    (hf₃ : HEq ((α₃.1.app z).app x) f₃) (hf₅ : HEq ((α₅.1.app z).app x) f₄)
    (hs1 : HEq ((s1.app z).app x) m1) (hs2 : HEq ((s2.app z).app x) m2)
    (hs3 : HEq ((s3.app z).app x) m3) :
    let C := (st T).hom a b
    let S := strictifyBicat (T.hom z b)
    HEq (((C.vcomp (C.eqToHom₂ h3) (C.vcomp s3 (C.vcomp (C.eqToHom₂ h2) (C.vcomp s2 (C.vcomp s1 (C.eqToHom₂ h1)))))).app z).app x)
      (S.vcomp m3 (S.vcomp m2 m1)) := by
  subst h1; subst h2; subst h3
  subst hu; subst hv
  cases eq_of_heq hf₁; cases eq_of_heq hf₂; cases eq_of_heq hf₃; cases eq_of_heq hf₅
  cases hs1; cases hs2; cases hs3
  intro C S
  have heq : C.vcomp (C.eqToHom₂ rfl) (C.vcomp s3 (C.vcomp (C.eqToHom₂ rfl) (C.vcomp s2 (C.vcomp s1 (C.eqToHom₂ rfl))))) =
      C.vcomp s3 (C.vcomp s2 s1) := by
    simp only [C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id]
  exact heq_of_eq (congrArg (fun m => (m.app z).app x) heq)

set_option maxHeartbeats 400000 in
theorem stMapIdInv_app_fwd (T : GPSTricategory) {a b : T.Obj}
    (f : T.Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    (((stMapIdInv T f).app z).app x) =
      (T.hom z b).vcomp ((T.hom z b).leftUnitorHom ((T.hom z b).id₁ (T.comp₁ f x)))
        ((T.hom z b).hcomp ((T.comp z a b).mapIdInv (f, x))
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x)))) :=
  eq_of_heq (diag_vcomp_eqToHom₂_left_app_heq T
    (Diag2Cell.whiskerR_id (y₁ T f) (eval1G T .nil))
    (Diag3Cell.whiskerR (y₂_id_inv T f) (eval1G T .nil)) z x)

theorem bicat_cancel_left_inv (B : Bicategory) {x y : B.Obj} {f g h : B.Hom x y}
    (kInv : B.Hom2 h g) (k : B.Hom2 g h) (hk : B.vcomp kInv k = B.id₂ g)
    {p q : B.Hom2 f g} (heq : B.vcomp k p = B.vcomp k q) : p = q := by
  have h1 := congrArg (B.vcomp kInv) heq
  rw [← B.vcomp_assoc, ← B.vcomp_assoc, hk, B.id_vcomp, B.id_vcomp] at h1
  exact h1

theorem bicat_cancel_right_inv (B : Bicategory) {x y : B.Obj} {f g h : B.Hom x y}
    (k : B.Hom2 f g) (kInv : B.Hom2 g f) (hk : B.vcomp k kInv = B.id₂ g)
    {p q : B.Hom2 g h} (heq : B.vcomp p k = B.vcomp q k) : p = q := by
  have h1 := congrArg (fun m => B.vcomp m kInv) heq
  rw [B.vcomp_assoc, B.vcomp_assoc, hk, B.vcomp_id, B.vcomp_id] at h1
  exact h1

theorem bicat_rightUnitor_comp₁ (B : Bicategory) {x y z : B.Obj}
    (g : B.Hom y z) (f : B.Hom x y) :
    B.vcomp (B.hcomp (B.id₂ g) (B.rightUnitorHom f)) (B.assocHom g f (B.id₁ x)) =
      B.rightUnitorHom (B.comp₁ g f) := by
  have hconj : ∀ {u v : B.Hom x z} (p q : B.Hom2 u v),
      B.hcomp p (B.id₂ (B.id₁ x)) = B.hcomp q (B.id₂ (B.id₁ x)) → p = q := fun {u v} p q h => by
    have hp : B.vcomp (B.rightUnitorHom v) (B.vcomp (B.hcomp p (B.id₂ (B.id₁ x))) (B.rightUnitorInv u)) = p := by
      rw [← B.vcomp_assoc, ← B.rightUnitor_natural, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id]
    have hq : B.vcomp (B.rightUnitorHom v) (B.vcomp (B.hcomp q (B.id₂ (B.id₁ x))) (B.rightUnitorInv u)) = q := by
      rw [← B.vcomp_assoc, ← B.rightUnitor_natural, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id]
    rw [← hp, ← hq, h]
  apply hconj
  apply bicat_cancel_left_inv B (B.assocInv g f (B.id₁ x)) (B.assocHom g f (B.id₁ x))
    (B.assoc_inv_hom _ _ _)
  rw [← B.triangle (B.comp₁ g f) (B.id₁ x), ← B.vcomp_assoc,
      ← B.hcomp_id g f, ← B.assoc_natural (B.id₂ g) (B.id₂ f) (B.leftUnitorHom (B.id₁ x)),
      B.vcomp_assoc, ← B.pentagon g f (B.id₁ x) (B.id₁ x),
      ← B.vcomp_assoc (B.hcomp (B.id₂ g) _),
      B.interchange, B.id_vcomp, B.triangle f (B.id₁ x),
      ← B.vcomp_assoc (B.hcomp (B.id₂ g) _),
      B.assoc_natural (B.id₂ g) (B.rightUnitorHom f) (B.id₂ (B.id₁ x)),
      B.vcomp_assoc, B.interchange, B.id_vcomp]

theorem bicat_leftUnitor_comp₁ (B : Bicategory) {x y z : B.Obj}
    (g : B.Hom y z) (f : B.Hom x y) :
    B.vcomp (B.hcomp (B.leftUnitorHom g) (B.id₂ f)) (B.assocInv (B.id₁ z) g f) =
      B.leftUnitorHom (B.comp₁ g f) := by
  have h0 : B.vcomp (B.leftUnitorHom (B.comp₁ g f)) (B.assocHom (B.id₁ z) g f) =
      B.hcomp (B.leftUnitorHom g) (B.id₂ f) := by
    have hconj : ∀ {u v : B.Hom x z} (p q : B.Hom2 u v),
        B.hcomp (B.id₂ (B.id₁ z)) p = B.hcomp (B.id₂ (B.id₁ z)) q → p = q := fun {u v} p q h => by
      have hp : B.vcomp (B.leftUnitorHom v) (B.vcomp (B.hcomp (B.id₂ (B.id₁ z)) p) (B.leftUnitorInv u)) = p := by
        rw [← B.vcomp_assoc, ← B.leftUnitor_natural, B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id]
      have hq : B.vcomp (B.leftUnitorHom v) (B.vcomp (B.hcomp (B.id₂ (B.id₁ z)) q) (B.leftUnitorInv u)) = q := by
        rw [← B.vcomp_assoc, ← B.leftUnitor_natural, B.vcomp_assoc, B.leftUnitor_hom_inv, B.vcomp_id]
      rw [← hp, ← hq, h]
    apply hconj
    let R := B.vcomp (B.assocHom (B.id₁ z) (B.comp₁ (B.id₁ z) g) f)
      (B.hcomp (B.assocHom (B.id₁ z) (B.id₁ z) g) (B.id₂ f))
    let Rinv := B.vcomp (B.hcomp (B.assocInv (B.id₁ z) (B.id₁ z) g) (B.id₂ f))
      (B.assocInv (B.id₁ z) (B.comp₁ (B.id₁ z) g) f)
    have hRR : B.vcomp R Rinv = B.id₂ _ := by
      dsimp only [R, Rinv]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.assocHom _ _ _) _), B.interchange,
          B.assoc_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp, B.assoc_hom_inv]
    apply bicat_cancel_right_inv B R Rinv hRR
    dsimp only [R]
    have hsplit : B.hcomp (B.id₂ (B.id₁ z))
        (B.vcomp (B.leftUnitorHom (B.comp₁ g f)) (B.assocHom (B.id₁ z) g f)) =
        B.vcomp (B.hcomp (B.id₂ (B.id₁ z)) (B.leftUnitorHom (B.comp₁ g f)))
          (B.hcomp (B.id₂ (B.id₁ z)) (B.assocHom (B.id₁ z) g f)) := by
      rw [B.interchange, B.id_vcomp]
    have hsplit2 : B.hcomp
        (B.vcomp (B.hcomp (B.id₂ (B.id₁ z)) (B.leftUnitorHom g)) (B.assocHom (B.id₁ z) (B.id₁ z) g))
        (B.id₂ f) =
        B.vcomp (B.hcomp (B.hcomp (B.id₂ (B.id₁ z)) (B.leftUnitorHom g)) (B.id₂ f))
          (B.hcomp (B.assocHom (B.id₁ z) (B.id₁ z) g) (B.id₂ f)) := by
      rw [B.interchange, B.id_vcomp]
    rw [hsplit, B.vcomp_assoc, B.pentagon (B.id₁ z) (B.id₁ z) g f,
        ← B.vcomp_assoc, B.triangle (B.id₁ z) (B.comp₁ g f),
        ← B.hcomp_id g f, B.assoc_natural (B.rightUnitorHom (B.id₁ z)) (B.id₂ g) (B.id₂ f),
        ← B.triangle (B.id₁ z) g, hsplit2,
        ← B.vcomp_assoc, ← B.assoc_natural (B.id₂ (B.id₁ z)) (B.leftUnitorHom g) (B.id₂ f),
        B.vcomp_assoc]
  rw [← h0, B.vcomp_assoc, B.assoc_hom_inv, B.vcomp_id]

theorem bicat_assocInv_r2Inv (B : Bicategory) {x y z : B.Obj}
    (g : B.Hom y z) (f : B.Hom x y) :
    B.vcomp (B.assocInv g f (B.id₁ x)) (r2Inv B g f) = B.rightUnitorInv (B.comp₁ g f) := by
  apply bicat_cancel_left_inv B (B.rightUnitorInv (B.comp₁ g f)) (B.rightUnitorHom (B.comp₁ g f))
    (B.rightUnitor_inv_hom _)
  rw [B.rightUnitor_hom_inv, ← bicat_rightUnitor_comp₁ B g f, B.vcomp_assoc,
      ← B.vcomp_assoc (B.assocHom g f (B.id₁ x)), B.assoc_hom_inv, B.id_vcomp,
      r2Inv, B.interchange, B.id_vcomp, B.rightUnitor_hom_inv, B.hcomp_id]

theorem r1_conj_lift1 (B : Bicategory) {x y : B.Obj} {f g : B.Hom x y} (m : B.Hom2 f g) :
    B.vcomp (B.rightUnitorHom g) (B.vcomp (lift1 B m) (B.rightUnitorInv f)) = m := by
  dsimp only [lift1]
  rw [← B.vcomp_assoc, ← B.rightUnitor_natural, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id]

theorem r1_conj_lift21 (B : Bicategory) {x y z : B.Obj}
    {g : B.Hom y z} {f : B.Hom x y} {h : B.Hom x z} (m : B.Hom2 (B.comp₁ g f) h) :
    B.vcomp (B.rightUnitorHom h) (B.vcomp (lift21 B m) (r2Inv B g f)) = m := by
  dsimp only [lift21]
  rw [B.vcomp_assoc, bicat_assocInv_r2Inv]
  exact r1_conj_lift1 B m

theorem strictifyBicat_hcomp_idInv_id (B : Bicategory) {x y : B.Obj}
    {k : B.Hom y y} (d : B.Hom2 k (B.id₁ y)) (p : BicatPath1 B x y) :
    let d' : (strictifyBicat B).Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp d (B.id₂ (B.id₁ y)))
    (strictifyBicat B).hcomp d' ((strictifyBicat B).id₂ p) =
      B.vcomp (B.leftUnitorHom p.eval₁) (B.hcomp d (B.id₂ p.eval₁)) := by
  intro d'
  have hd' : d' = B.vcomp d (B.rightUnitorHom k) := by
    dsimp only [d']
    rw [B.leftUnitor_id_eq_rightUnitor_id y, ← B.rightUnitor_natural]
  change B.vcomp (B.leftUnitorHom p.eval₁)
    (B.vcomp (B.hcomp d' (B.id₂ p.eval₁))
      (B.vcomp (B.assocInv k (B.id₁ y) p.eval₁) (B.hcomp (B.id₂ k) (B.leftUnitorInv p.eval₁)))) = _
  have hsplit : B.hcomp (B.vcomp d (B.rightUnitorHom k)) (B.id₂ p.eval₁) =
      B.vcomp (B.hcomp d (B.id₂ p.eval₁)) (B.hcomp (B.rightUnitorHom k) (B.id₂ p.eval₁)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hd', hsplit, B.vcomp_assoc (B.hcomp d _),
      ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom k) _), ← B.triangle k p.eval₁,
      B.vcomp_assoc (B.hcomp (B.id₂ k) (B.leftUnitorHom p.eval₁)),
      B.assoc_hom_inv, B.vcomp_id,
      B.interchange, B.id_vcomp, B.leftUnitor_hom_inv, B.hcomp_id, B.vcomp_id]

theorem r4_conj_hcomp_id_idInv (B : Bicategory) {x y z w : B.Obj}
    (u : B.Hom z w) {k : B.Hom z z} (e' : B.Hom y z) (v₁ : B.Hom x y)
    (d : B.Hom2 k (B.id₁ z)) :
    let d' : (strictifyBicat B).Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ z)) (B.hcomp d (B.id₂ (B.id₁ z)))
    B.vcomp (r3Hom B u e' v₁)
      (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons u .nil))
        ((strictifyBicat B).hcomp
          ((strictifyBicat B).hcomp d' ((strictifyBicat B).id₂ (.cons e' .nil)))
          ((strictifyBicat B).id₂ (.cons v₁ .nil))))
        (r4Inv B u k e' v₁)) =
      B.hcomp (B.id₂ u)
        (B.vcomp
          (B.hcomp (B.vcomp (B.leftUnitorHom e') (B.hcomp d (B.id₂ e'))) (B.id₂ v₁))
          (B.assocInv k e' v₁)) := by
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
  have hid : (strictifyBicat B).id₂ (.cons u .nil) = lift1 B (B.id₂ u) :=
    (B.hcomp_id u (B.id₁ z)).symm
  have hcons : (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons u .nil))
      (B.vcomp (B.leftUnitorHom (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x))))
        (B.hcomp d (B.id₂ (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x))))) :
        (strictifyBicat B).Hom2 (.cons k (.cons e' (.cons v₁ .nil))) (.cons e' (.cons v₁ .nil))) =
      B.hcomp (B.id₂ u)
        (B.vcomp (B.leftUnitorHom (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x))))
          (B.hcomp d (B.id₂ (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x)))))) := by
    rw [hid]
    exact strictifyBicat_hcomp_cons1_left B (B.id₂ u) _
  rw [hcons]
  change B.vcomp (B.hcomp (B.id₂ u) (r2Hom B e' v₁))
    (B.vcomp (B.hcomp (B.id₂ u) _) (B.hcomp (B.id₂ u) (r3Inv B k e' v₁))) = _
  rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
  apply congrArg (B.hcomp (B.id₂ u))
  change B.vcomp (r2Hom B e' v₁)
    (B.vcomp (B.vcomp (B.leftUnitorHom (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x))))
      (B.hcomp d (B.id₂ (B.comp₁ e' (B.comp₁ v₁ (B.id₁ x))))))
      (B.hcomp (B.id₂ k) (r2Inv B e' v₁))) = _
  rw [← B.vcomp_assoc (r2Hom B e' v₁), ← B.vcomp_assoc (r2Hom B e' v₁),
      B.leftUnitor_natural (r2Hom B e' v₁),
      B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ (B.id₁ z)) _),
      B.interchange, B.id_vcomp, B.vcomp_id,
      B.interchange, B.vcomp_id]
  have hr2 : B.vcomp (r2Hom B e' v₁) (r2Inv B e' v₁) = B.id₂ (B.comp₁ e' v₁) :=
    r2_hom_inv B e' v₁
  rw [hr2, ← bicat_leftUnitor_comp₁ B e' v₁, B.vcomp_assoc,
      ← B.hcomp_id e' v₁, ← B.assocInv_natural d (B.id₂ e') (B.id₂ v₁),
      ← B.vcomp_assoc, B.interchange, B.id_vcomp]

theorem gpsCompL2_vcomp_comp2NatR_eq (T : GPSTricategory) (z : T.Obj) {a b : T.Obj}
    {g₁ g₂ g₁' g₂' : T.Hom₁ a b}
    (θ₁ : T.Hom₂ g₁ g₁') (θ₂ : T.Hom₂ g₂ g₂')
    (β : T.Hom₂ g₁ g₂) (β' : T.Hom₂ g₁' g₂') (x : T.Hom₁ z a)
    (nat : T.Hom₃ (T.vcomp₂ θ₂ β) (T.vcomp₂ β' θ₁)) :
    (T.hom z b).vcomp ((gpsCompL₂_vcomp_hom T z a b β' θ₁).app x)
      (T.comp2NatR θ₁ θ₂ β β' (T.id₂ x) nat) =
    (T.hom z b).vcomp (T.comp₃ nat ((T.hom z a).id₂ (T.id₂ x)))
      ((gpsCompL₂_vcomp_hom T z a b θ₂ β).app x) := by
  let P := (T.hom a b).prod (T.hom z a)
  have hGoal :
      (T.hom z b).vcomp
        ((T.hom z b).vcomp ((T.comp z a b).mapHom2 (a := (g₁, x)) (b := (g₂', x))
            (f := (T.vcomp₂ β' θ₁, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))) (g := (T.vcomp₂ β' θ₁, T.id₂ x))
            ((T.hom a b).id₂ (T.vcomp₂ β' θ₁), (T.hom z a).leftUnitorHom (T.id₂ x)))
          ((T.comp z a b).mapCompHom (a := (g₁, x)) (b := (g₁', x)) (c := (g₂', x)) (β', T.id₂ x) (θ₁, T.id₂ x)))
        ((T.hom z b).vcomp ((T.comp z a b).mapCompInv (a := (g₁, x)) (b := (g₁', x)) (c := (g₂', x)) (β', T.id₂ x) (θ₁, T.id₂ x))
          ((T.hom z b).vcomp ((T.comp z a b).mapHom2 (a := (g₁, x)) (b := (g₂', x))
              (f := (T.vcomp₂ θ₂ β, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
              (g := (T.vcomp₂ β' θ₁, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)))
              (nat, (T.hom z a).vcomp ((T.hom z a).rightUnitorInv (T.id₂ x)) ((T.hom z a).leftUnitorHom (T.id₂ x))))
            ((T.comp z a b).mapCompHom (a := (g₁, x)) (b := (g₂, x)) (c := (g₂', x)) (θ₂, T.id₂ x) (β, T.id₂ x)))) =
      (T.hom z b).vcomp ((T.comp z a b).mapHom2 (a := (g₁, x)) (b := (g₂', x))
          (f := (T.vcomp₂ θ₂ β, T.id₂ x)) (g := (T.vcomp₂ β' θ₁, T.id₂ x))
          (nat, (T.hom z a).id₂ (T.id₂ x)))
        ((T.hom z b).vcomp ((T.comp z a b).mapHom2 (a := (g₁, x)) (b := (g₂', x))
            (f := (T.vcomp₂ θ₂ β, (T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))) (g := (T.vcomp₂ θ₂ β, T.id₂ x))
            ((T.hom a b).id₂ (T.vcomp₂ θ₂ β), (T.hom z a).leftUnitorHom (T.id₂ x)))
          ((T.comp z a b).mapCompHom (a := (g₁, x)) (b := (g₂, x)) (c := (g₂', x)) (θ₂, T.id₂ x) (β, T.id₂ x))) := by
    rw [(T.hom z b).vcomp_assoc, ← (T.hom z b).vcomp_assoc ((T.comp z a b).mapCompHom _ _),
        (T.comp z a b).mapComp_hom_inv, (T.hom z b).id_vcomp,
        ← (T.hom z b).vcomp_assoc, ← (T.comp z a b).map_vcomp,
        ← (T.hom z b).vcomp_assoc, ← (T.comp z a b).map_vcomp]
    congr 1
    apply congrArg (T.comp z a b).mapHom2
    apply Prod.ext
    · dsimp only [Bicategory.prod]
      rw [(T.hom a b).id_vcomp, (T.hom a b).vcomp_id]
    · dsimp only [Bicategory.prod]
      rw [(T.hom z a).id_vcomp, ← (T.hom z a).vcomp_assoc,
          ← bicat_leftUnitorInv_id_eq_rightUnitorInv_id (T.hom z a) x,
          (T.hom z a).leftUnitor_hom_inv, (T.hom z a).id_vcomp]
  exact hGoal

/-! ## Section 1: Left Unit Forward Modification `γFwd` -/

section GammaFwd

/-- Raw source 2-cell in `diagramGray (gpsDiagData T)` for `γFwd`:
`(lUnitRaw T b ▷ y₁ T f) • binCompRaw T (T.id₁ b) f`, transported to codomain `y₁ T f`. -/
def γFwdRawSrc (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag2Cell (y₁ T (T.comp₁ (T.id₁ b) f)) (y₁ T f) :=
  s2TransportHom ((diagramGray (gpsDiagData T)).hom a b)
    rfl (Diag1Cell.id_comp (y₁ T f)).symm
    ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f))

/-- Relating `(gpsCompL₂ T z a b (T.leftUnitor₂ f)).natHom α` to `T.lamTgtNat (T.id₂ f) α`
precomposed with `gpsBinSrcIsoHom T z (T.id₁ b) f α`. -/
private theorem gpsCompL2_natHom_leftUnitor (T : GPSTricategory) (z a b : T.Obj)
    (f : T.Hom₁ a b) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (gpsCompL₂ T z a b (T.leftUnitor₂ f)).natHom α =
      (T.hom z b).vcomp (T.lamTgtNat (T.id₂ f) α)
        ((T.hom z b).hcomp ((T.hom z b).id₂ (T.lamTgt f y))
          (gpsBinSrcIsoHom T z (T.id₁ b) f α)) := by
  let B := T.hom z b
  let Ba := T.hom a b
  let Bz := T.hom z a
  have hId : Ba.vcomp (T.leftUnitorNat (T.id₂ f))
      (Ba.hcomp (Ba.id₂ (T.leftUnitor₂ f)) ((T.comp a b b).mapIdHom (T.id₁ b, f))) =
      Ba.vcomp (Ba.leftUnitorInv (T.leftUnitor₂ f)) (Ba.rightUnitorHom (T.leftUnitor₂ f)) := by
    have h0 := (T.leftUnitor a b).toFun.nat_id f
    have h1 : Ba.vcomp (T.leftUnitorNat (T.id₂ f))
        (Ba.hcomp (Ba.id₂ (T.leftUnitor₂ f)) ((T.comp a b b).mapIdHom (T.id₁ b, f))) =
        Ba.vcomp ((T.leftUnitor a b).toFun.natHom (T.id₂ f))
          (Ba.hcomp (Ba.id₂ (T.leftUnitor₂ f))
            (Ba.vcomp (T.comp₃ ((T.unit b).mapIdHom ()) (Ba.id₂ (T.id₂ f)))
              ((T.comp a b b).mapIdHom (T.id₁ b, f)))) := by
      dsimp only [GPSTricategoryData.leftUnitorNat, GPSTricategoryData.vcomp₃,
        GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
      rw [Ba.vcomp_assoc, Ba.interchange, Ba.id_vcomp]
    rw [h1]
    have hMapId :
        (((T.comp a b b).comp
            (((T.unit b).prod (Pseudofunctor.id (T.hom a b))).comp
              (Pseudofunctor.leftUnitInsert (T.hom a b)))).mapIdHom f) =
        Ba.vcomp (T.comp₃ ((T.unit b).mapIdHom ()) (Ba.id₂ (T.id₂ f)))
          ((T.comp a b b).mapIdHom (T.id₁ b, f)) := by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
        Pseudofunctor.leftUnitInsert, GPSTricategoryData.comp₃]
      rw [(T.unit b).map_id₂, (T.hom b b).id_vcomp, Ba.id_vcomp]
    rw [← hMapId]
    have h' := h0.symm
    dsimp only [Pseudofunctor.id] at h'
    rw [(T.hom a b).hcomp_id] at h'
    exact h'.trans ((T.hom a b).id_vcomp _)
  dsimp only [gpsCompL₂, psNatWhiskerL, fixLeft₂, GPSTricategoryData.lamTgtNat,
    GPSTricategoryData.comp2NatR, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃, GPSTricategoryData.lamTgt, gpsBinSrcIsoHom]
  rw [(T.hom z b).vcomp_assoc]
  refine congrArg ((T.hom z b).vcomp _) ?_
  let P := (T.hom a b).prod (T.hom z a)
  let g₀ : P.Hom (T.comp₁ (T.id₁ b) f, y) (f, y) := (T.leftUnitor₂ f, T.id₂ y)
  let f₁₀ : P.Hom (T.comp₁ (T.id₁ b) f, x) (T.comp₁ (T.id₁ b) f, y) := (T.id₂ (T.comp₁ (T.id₁ b) f), α)
  let f₂₀ : P.Hom (T.comp₁ (T.id₁ b) f, x) (T.comp₁ (T.id₁ b) f, y) := (T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ f), α)
  have hNat := (T.comp z a b).mapComp_natural (P.id₂ g₀)
    (((T.comp a b b).mapIdHom (T.id₁ b, f), (T.hom z a).id₂ α) : P.Hom2 f₁₀ f₂₀)
  have hIdR : (T.comp z a b).mapHom2 (P.id₂ g₀) = B.id₂ ((T.comp z a b).mapHom g₀) :=
    (T.comp z a b).map_id₂ g₀
  rw [hIdR] at hNat
  erw [B.vcomp_assoc ((T.comp z a b).mapHom2 _), ← hNat, ← B.vcomp_assoc ((T.comp z a b).mapHom2 _),
       ← (T.comp z a b).map_vcomp]
  refine congrArg (fun t => B.vcomp ((T.comp z a b).mapHom2 t) _) ?_
  refine Prod.ext ?_ ?_
  · exact hId.symm
  · change Bz.vcomp (Bz.rightUnitorInv α) (Bz.leftUnitorHom α) =
      Bz.vcomp (Bz.vcomp (Bz.rightUnitorInv α) (Bz.leftUnitorHom α)) (Bz.hcomp (Bz.id₂ (T.id₂ y)) (Bz.id₂ α))
    rw [Bz.hcomp_id, Bz.vcomp_id]

/-- Untransported pointwise modification at `z`. -/
private def γFwdRawApp0 (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod
      ((((lUnitRaw T b).app z).whiskerR ((y₁ T f).app z)).vcomp ((binCompRaw T (T.id₁ b) f).app z))
      ((y₂ T (T.leftUnitor₂ f)).app z) :=
  Strict2Mod.mkBicatPath
    (fun x => lift21 (T.hom z b) (T.lamHom f x))
    (fun {x y} α => by
      let S := strictifyBicat (T.hom z b)
      let B := T.hom z b
      let sIso : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α)
                        (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ f)) α) :=
        gpsBinSrcIsoHom T z (T.id₁ b) f α
      have hTgt :
          ((y₂ T (T.leftUnitor₂ f)).app z).natHom (.cons α .nil) =
          lift2 B ((gpsCompL₂ T z a b (T.leftUnitor₂ f)).natHom α) :=
        strictifyPsNat_natHom_single (gpsCompL₂ T z a b (T.leftUnitor₂ f)) α
      have hSrc :
          ((((lUnitRaw T b).app z).whiskerR ((y₁ T f).app z)).vcomp ((binCompRaw T (T.id₁ b) f).app z)).natHom (.cons α .nil) =
          (S.vcomp
            (S.hcomp (lift2 B (T.leftUnitorNat (T.comp₂ (T.id₂ f) α)))
              (S.id₂ (.cons (T.assoc₂ (T.id₁ b) f x) .nil)))
            (S.hcomp (S.id₂ (.cons (T.leftUnitor₂ (T.comp₁ f y)) .nil))
              (lift2 B ((gpsBinAssocPsNat T z (T.id₁ b) f).natHom α))) :
            S.Hom2
              (.cons (T.leftUnitor₂ (T.comp₁ f y)) (.cons (T.assoc₂ (T.id₁ b) f y)
                (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α) .nil)))
              (.cons (T.comp₂ (T.id₂ f) α) (.cons (T.leftUnitor₂ (T.comp₁ f x))
                (.cons (T.assoc₂ (T.id₁ b) f x) .nil)))) := by
        rw [s2_psnat_vcomp_natHom (((lUnitRaw T b).app z).whiskerR ((y₁ T f).app z))
            ((binCompRaw T (T.id₁ b) f).app z) (.cons α .nil)]
        dsimp only [Strict2PsNat.whiskerR]
        have hLU := lUnitApp_natHom_single T b z (T.comp₂ (T.id₂ f) α)
        have hBC := binCompApp_natHom_single T (T.id₁ b) f z α
        erw [hLU, hBC, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S,
            S.vcomp_id, S.id_vcomp, S.id_vcomp]
        rfl
      have hBicat :
          B.vcomp ((gpsCompL₂ T z a b (T.leftUnitor₂ f)).natHom α)
            (B.hcomp (T.lamHom f y) (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α))) =
          B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) α)) (T.lamHom f x))
            (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) α) (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
              (B.vcomp (B.hcomp (T.leftUnitorNat (T.comp₂ (T.id₂ f) α)) (B.id₂ (T.assoc₂ (T.id₁ b) f x)))
                (B.vcomp (B.assocInv (T.leftUnitor₂ (T.comp₁ f y)) (T.comp₂ (T.id₂ (T.id₁ b)) (T.comp₂ (T.id₂ f) α)) (T.assoc₂ (T.id₁ b) f x))
                  (B.vcomp (B.hcomp (B.id₂ (T.leftUnitor₂ (T.comp₁ f y))) ((gpsBinAssocPsNat T z (T.id₁ b) f).natHom α))
                    (B.assocHom (T.leftUnitor₂ (T.comp₁ f y)) (T.assoc₂ (T.id₁ b) f y) (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α)))))) := by
        let natLU : B.Hom2 (B.comp₁ (T.lamTgt f y) (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α))
                           (B.comp₁ (T.comp₂ (T.id₂ f) α) (T.lamTgt f x)) :=
          (gpsCompL₂ T z a b (T.leftUnitor₂ f)).natHom α
        let natBin : B.Hom2 (B.comp₁ (T.assoc₂ (T.id₁ b) f y) (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α))
                            (B.comp₁ (T.comp₂ (T.id₂ (T.id₁ b)) (T.comp₂ (T.id₂ f) α)) (T.assoc₂ (T.id₁ b) f x)) :=
          (gpsBinAssocPsNat T z (T.id₁ b) f).natHom α
        have hLU_nat : natLU =
            B.vcomp (T.lamTgtNat (T.id₂ f) α) (B.hcomp (B.id₂ (T.lamTgt f y)) sIso) :=
          gpsCompL2_natHom_leftUnitor T z a b f α
        have hSwap : B.vcomp (B.hcomp (B.id₂ (T.lamTgt f y)) sIso)
            (B.hcomp (T.lamHom f y) (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α))) =
            B.vcomp (B.hcomp (T.lamHom f y) (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ f)) α)))
              (B.hcomp (B.id₂ (T.lamSrc f y)) sIso) := by
          rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
        have hLamNat : B.vcomp (T.lamTgtNat (T.id₂ f) α)
            (B.hcomp (T.lamHom f y) (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ f)) α))) =
            B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) α)) (T.lamHom f x))
              (T.lamSrcNat (T.id₂ f) α) :=
          (T.lam_nat (T.id₂ f) α).symm
        have hNatBin : natBin =
            B.vcomp ((T.assoc z a b b).toFun.natHom (a := ((T.id₁ b, f), x)) (b := ((T.id₁ b, f), y)) ((T.id₂ (T.id₁ b), T.id₂ f), α))
              (B.hcomp (B.id₂ (T.assoc₂ (T.id₁ b) f y)) sIso) := rfl
        change B.vcomp natLU (B.hcomp (T.lamHom f y) (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α))) =
          B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) α)) (T.lamHom f x))
            (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) α) (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x))
              (B.vcomp (B.hcomp (T.leftUnitorNat (T.comp₂ (T.id₂ f) α)) (B.id₂ (T.assoc₂ (T.id₁ b) f x)))
                (B.vcomp (B.assocInv (T.leftUnitor₂ (T.comp₁ f y)) (T.comp₂ (T.id₂ (T.id₁ b)) (T.comp₂ (T.id₂ f) α)) (T.assoc₂ (T.id₁ b) f x))
                  (B.vcomp (B.hcomp (B.id₂ (T.leftUnitor₂ (T.comp₁ f y))) natBin)
                    (B.assocHom (T.leftUnitor₂ (T.comp₁ f y)) (T.assoc₂ (T.id₁ b) f y) (T.comp₂ (T.id₂ (T.comp₁ (T.id₁ b) f)) α)))))) 
        rw [hLU_nat, B.vcomp_assoc, hSwap, ← B.vcomp_assoc, hLamNat, hNatBin]
        dsimp only [GPSTricategoryData.lamSrcNat, GPSTricategoryData.lamSrc,
          GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
        dsimp only [B]
        simp only [(T.hom z b).vcomp_assoc]
        refine congrArg ((T.hom z b).vcomp _) (congrArg ((T.hom z b).vcomp _) (congrArg ((T.hom z b).vcomp _) (congrArg ((T.hom z b).vcomp _) ?_)))
        have hDist :
            B.hcomp (B.id₂ (T.leftUnitor₂ (T.comp₁ f y)))
              (B.vcomp ((T.assoc z a b b).toFun.natHom (a := ((T.id₁ b, f), x)) (b := ((T.id₁ b, f), y)) ((T.id₂ (T.id₁ b), T.id₂ f), α))
                (B.hcomp (B.id₂ (T.assoc₂ (T.id₁ b) f y)) sIso)) =
            B.vcomp
              (B.hcomp (B.id₂ (T.leftUnitor₂ (T.comp₁ f y)))
                ((T.assoc z a b b).toFun.natHom (a := ((T.id₁ b, f), x)) (b := ((T.id₁ b, f), y)) ((T.id₂ (T.id₁ b), T.id₂ f), α)))
              (B.hcomp (B.id₂ (T.leftUnitor₂ (T.comp₁ f y)))
                (B.hcomp (B.id₂ (T.assoc₂ (T.id₁ b) f y)) sIso)) :=
          ((B.interchange (B.id₂ (T.leftUnitor₂ (T.comp₁ f y))) (B.id₂ (T.leftUnitor₂ (T.comp₁ f y)))
              ((T.assoc z a b b).toFun.natHom (a := ((T.id₁ b, f), x)) (b := ((T.id₁ b, f), y)) ((T.id₂ (T.id₁ b), T.id₂ f), α))
              (B.hcomp (B.id₂ (T.assoc₂ (T.id₁ b) f y)) sIso)).trans
            (congrArg (fun u => B.hcomp u _) (B.id_vcomp _))).symm
        rw [hDist, B.vcomp_assoc]
        have hAN := (B.assoc_natural (B.id₂ (T.leftUnitor₂ (T.comp₁ f y))) (B.id₂ (T.assoc₂ (T.id₁ b) f y)) sIso).symm
        rw [B.hcomp_id] at hAN
        exact congrArg (B.vcomp _) hAN
      have hMain := s2_lift21_nat_of_bicat B (T.lamHom f x) (T.lamHom f y)
        ((gpsCompL₂ T z a b (T.leftUnitor₂ f)).natHom α)
        ((gpsBinAssocPsNat T z (T.id₁ b) f).natHom α)
        (T.leftUnitorNat (T.comp₂ (T.id₂ f) α))
        hBicat
      erw [hTgt, hSrc]
      exact hMain)

/-- Pointwise modification `(γFwdRaw T f).app z : (γFwdRawSrc T f).app z ⇛ (y₂ T (T.leftUnitor₂ f)).app z`. -/
def γFwdRawApp (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((γFwdRawSrc T f).app z) ((y₂ T (T.leftUnitor₂ f)).app z) :=
  s2Mod_of_srcEq
    (diag2_transportR_app_eq (Diag1Cell.id_comp (y₁ T f)).symm
      ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)) z rfl)
    (γFwdRawApp0 T f z)

set_option maxHeartbeats 800000 in
/-- Raw 3-cell `γFwdRaw T f : γFwdRawSrc T f ⇛ y₂ T (T.leftUnitor₂ f)` in `diagramGray (gpsDiagData T)`,
with perturbation coherence proved from `T.ta2_leftNorm`. -/
def γFwdRaw (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (γFwdRawSrc T f) (y₂ T (T.leftUnitor₂ f)) :=
  diag3_of_transportSrc (Diag1Cell.id_comp (y₁ T f)).symm
    ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f))
    (y₂ T (T.leftUnitor₂ f))
    (γFwdRawApp T f)
    (fun {z' z} k x => by
      let S := strictifyBicat (T.hom z' b)
      let B := T.hom z' b
      let u1 := T.leftUnitor₂ (T.comp₁ f (T.comp₁ x k))
      let u2 := T.comp₂ (T.id₂ (T.id₁ b)) (T.assoc₂ f x k)
      let u3 := T.assoc₂ (T.id₁ b) (T.comp₁ f x) k
      let u4 := T.comp₂ (T.assoc₂ (T.id₁ b) f x) (T.id₂ k)
      let v1 := T.assoc₂ f x k
      let v2 := T.comp₂ (T.comp₂ (T.leftUnitor₂ f) (T.id₂ x)) (T.id₂ k)
      let w1 := T.leftUnitor₂ (T.comp₁ (T.comp₁ f x) k)
      let a1 := T.assoc₂ (T.id₁ b) f (T.comp₁ x k)
      let a2 := T.assoc₂ (T.comp₁ (T.id₁ b) f) x k
      let lTgt := T.comp₂ (T.leftUnitor₂ f) (T.id₂ (T.comp₁ x k))
      let t1 := T.comp₂ (T.leftUnitor₂ (T.comp₁ f x)) (T.id₂ k)
      let m3 : B.Hom2 (B.comp₁ t1 u4) v2 :=
        B.vcomp (T.comp₃ (T.lamHom f x) (T.id₃ (T.id₂ k)))
          (T.comp2R_merge (T.leftUnitor₂ (T.comp₁ f x)) (T.assoc₂ (T.id₁ b) f x) k)
      let p1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons u1 (.cons a1 (.cons a2 .nil))) :=
        S.hcomp (S.id₂ (.cons u1 .nil)) (lift32 B (T.pentHom (T.id₁ b) f x k))
      let p2S : S.Hom2 (.cons u1 (.cons a1 (.cons a2 .nil))) (.cons lTgt (.cons a2 .nil)) :=
        S.hcomp (lift21 B (T.lamHom f (T.comp₁ x k))) (S.id₂ (.cons a2 .nil))
      let p3S : S.Hom2 (.cons lTgt (.cons a2 .nil)) (.cons v1 (.cons v2 .nil)) :=
        lift2 B (T.assocNatL (T.leftUnitor₂ f) x k)
      let r1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) :=
        S.hcomp (lift2 B (T.leftUnitorNat (T.assoc₂ f x k))) (S.id₂ (.cons u3 (.cons u4 .nil)))
      let r2S : S.Hom2 (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) (.cons v1 (.cons t1 (.cons u4 .nil))) :=
        S.hcomp (S.id₂ (.cons v1 .nil)) (S.hcomp (lift21 B (T.lamHom (T.comp₁ f x) k)) (S.id₂ (.cons u4 .nil)))
      let r3S : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons v1 (.cons v2 .nil)) :=
        S.hcomp (S.id₂ (.cons v1 .nil)) (lift21 B m3)
      have hLHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
          T.ta2LHS f x k := by
        have hp3 := r2_conj_lift2 B (T.assocNatL (T.leftUnitor₂ f) x k)
        have hp2 := r2_conj_hcomp_lift21_id B (T.lamHom f (T.comp₁ x k)) a2
        have hp1 := r4_conj_hcomp_id_lift32 B u1 (T.pentHom (T.id₁ b) f x k)
        change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) = _
        calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4))
            = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp p3S (r2Inv B lTgt a2)))
                (B.vcomp (B.vcomp (r2Hom B lTgt a2) (B.vcomp p2S (r3Inv B u1 a1 a2)))
                  (B.vcomp (r3Hom B u1 a1 a2) (B.vcomp p1S (r4Inv B u1 u2 u3 u4)))) := by
              simp only [B.vcomp_assoc]
              rw [← B.vcomp_assoc (r2Inv B lTgt a2), r2_inv_hom, B.id_vcomp,
                  ← B.vcomp_assoc (r3Inv B u1 a1 a2), r3_inv_hom, B.id_vcomp]
          _ = T.ta2LHS f x k := by erw [hp3, hp2, hp1]; rfl
      have hRHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) =
          T.ta2RHS f x k := by
        have hr3 := r2_conj_hcomp_id_lift21 B v1 m3
        have hr2 := r4_conj_hcomp_id_hcomp_lift21_id B v1 (T.lamHom (T.comp₁ f x) k) u4
        have hr1 := r4_conj_hcomp_lift2_id2 B u3 u4 (T.leftUnitorNat (T.assoc₂ f x k))
        change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) = _
        calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4))
            = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp r3S (r3Inv B v1 t1 u4)))
                (B.vcomp (B.vcomp (r3Hom B v1 t1 u4) (B.vcomp r2S (r4Inv B v1 w1 u3 u4)))
                  (B.vcomp (r4Hom B v1 w1 u3 u4) (B.vcomp r1S (r4Inv B u1 u2 u3 u4)))) := by
              simp only [B.vcomp_assoc]
              rw [← B.vcomp_assoc (r3Inv B v1 t1 u4), r3_inv_hom, B.id_vcomp,
                  ← B.vcomp_assoc (r4Inv B v1 w1 u3 u4), r4_inv_hom, B.id_vcomp]
          _ = T.ta2RHS f x k := by erw [hr3, hr2, hr1]; rfl
      have hS_eq : S.vcomp p3S (S.vcomp p2S p1S) = S.vcomp r3S (S.vcomp r2S r1S) := by
        have h0 : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
            B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) :=
          hLHS_conj.trans ((T.ta2_leftNorm f x k).trans hRHS_conj.symm)
        have h1 := congrArg (fun t => B.vcomp (r2Inv B v1 v2) (B.vcomp t (r4Hom B u1 u2 u3 u4))) h0
        simp only [B.vcomp_assoc] at h1
        rw [← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
            ← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
            r4_inv_hom, B.vcomp_id, B.vcomp_id] at h1
        exact h1
      let p3InvS : S.Hom2 (.cons v1 (.cons v2 .nil)) (.cons lTgt (.cons a2 .nil)) :=
        lift2 B ((y2NatMod T z' z a b (T.leftUnitor₂ f) k).app x)
      let r1InvS : S.Hom2 (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
        S.hcomp (lift2 B (leftUnitorNatInv T (T.assoc₂ f x k))) (S.id₂ (.cons u3 (.cons u4 .nil)))
      let r2InvS : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) :=
        S.hcomp (S.id₂ (.cons v1 .nil)) (S.hcomp (lift12 B (T.lamInv (T.comp₁ f x) k)) (S.id₂ (.cons u4 .nil)))
      have hp3_inv : S.vcomp p3InvS p3S = S.id₂ (.cons lTgt (.cons a2 .nil)) :=
        lift2_vcomp_id B (T.assocNatL (T.leftUnitor₂ f) x k)
          ((y2NatMod T z' z a b (T.leftUnitor₂ f) k).app x)
          (y2NatMod_inv_assocNatL T z' z a b (T.leftUnitor₂ f) k x)
      have hr2_inv : S.vcomp r2S r2InvS = S.id₂ (.cons v1 (.cons t1 (.cons u4 .nil))) := by
        dsimp only [r2S, r2InvS]
        rw [S.interchange, S.id_vcomp, S.interchange, S.id_vcomp,
            lift21_lift12 B (T.lamHom (T.comp₁ f x) k) (T.lamInv (T.comp₁ f x) k)
              (T.lam_hom_inv (T.comp₁ f x) k), S.hcomp_id, S.hcomp_id]
      have hr1_inv : S.vcomp r1S r1InvS = S.id₂ (.cons v1 (.cons w1 (.cons u3 (.cons u4 .nil)))) := by
        dsimp only [r1S, r1InvS]
        rw [S.interchange, S.id_vcomp,
            lift2_vcomp_id B (leftUnitorNatInv T (T.assoc₂ f x k)) (T.leftUnitorNat (T.assoc₂ f x k))
              (leftUnitorNat_hom_inv T (T.assoc₂ f x k)),
            S.hcomp_id]
      have hPert_core : S.vcomp p2S (S.vcomp p1S (S.vcomp r1InvS r2InvS)) = S.vcomp p3InvS r3S := by
        have h1 := congrArg (fun t => S.vcomp p3InvS (S.vcomp t (S.vcomp r1InvS r2InvS))) hS_eq
        simp only [S.vcomp_assoc] at h1
        rw [← S.vcomp_assoc p3InvS p3S, hp3_inv, S.id_vcomp] at h1
        rw [← S.vcomp_assoc r1S r1InvS, hr1_inv, S.id_vcomp,
            hr2_inv, S.vcomp_id] at h1
        exact h1
      have hAppZ_eq := diag2_transportR_app_eq (Diag1Cell.id_comp (y₁ T f)).symm
        ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)) z rfl
      have hAppZ'_eq := diag2_transportR_app_eq (Diag1Cell.id_comp (y₁ T f)).symm
        ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)) z' rfl
      have hSrc1 : (((y₁ T f).nat k).vcomp (((γFwdRawSrc T f).app z).whiskerL ((gpsDiagData T).D b k))).app x =
          .cons v1 (.cons t1 (.cons u4 .nil)) :=
        congrArg (fun m => (((y₁ T f).nat k).vcomp (m.whiskerL ((gpsDiagData T).D b k))).app x) hAppZ_eq
      have hSrc2 : ((((γFwdRawSrc T f).app z').whiskerR ((gpsDiagData T).D a k)).vcomp
          ((y₁ T (T.comp₁ (T.id₁ b) f)).nat k)).app x =
          .cons u1 (.cons a1 (.cons a2 .nil)) :=
        congrArg (fun m => ((m.whiskerR ((gpsDiagData T).D a k)).vcomp ((y₁ T (T.comp₁ (T.id₁ b) f)).nat k)).app x) hAppZ'_eq
      have hNat0 :
          ((((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)).nat k).app x) =
          S.vcomp p1S (S.vcomp r1InvS r2InvS) := by
        obtain ⟨p1, p2, p3, hV⟩ := diag_vcomp_nat_app (Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)) (binCompRaw T (T.id₁ b) f) k x
        obtain ⟨q1, q2, q3, hW⟩ := diag_whiskerR_nat_app (lUnitRaw T b) (y₁ T f) k x
        let w1S : S.Hom2 (.cons v1 (.cons w1 (.cons u3 .nil))) (.cons u1 (.cons u2 (.cons u3 .nil))) :=
          S.hcomp ((lUnitApp T b z').natInv (.cons (T.assoc₂ f x k) .nil)) (S.id₂ (.cons u3 .nil))
        let w2S : S.Hom2 (.cons v1 (.cons t1 .nil)) (.cons v1 (.cons w1 (.cons u3 .nil))) :=
          S.hcomp (S.id₂ (.cons v1 .nil)) (lift12 B (T.lamInv (T.comp₁ f x) k))
        have hW' : ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).nat k).app x = S.vcomp w1S w2S :=
          hW.trans (s2_five_rfl S q3 w1S q2 w2S q1)
        let v2S : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
          S.hcomp (((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).nat k).app x) (S.id₂ (.cons u4 .nil))
        have hV' : (((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)).nat k).app x =
            S.vcomp p1S v2S :=
          hV.trans (s2_five_rfl S p3 p1S p2 v2S p1)
        let w1S' : S.Hom2 (.cons v1 (.cons w1 (.cons u3 .nil))) (.cons u1 (.cons u2 (.cons u3 .nil))) :=
          S.hcomp (lift2 B (leftUnitorNatInv T (T.assoc₂ f x k))) (S.id₂ (.cons u3 .nil))
        have hw1Eq : w1S = w1S' :=
          congrArg (fun m => S.hcomp m (S.id₂ (.cons u3 .nil))) (lUnitApp_natInv_single T b z' (T.assoc₂ f x k))
        have hW'' : ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).nat k).app x = S.vcomp w1S' w2S :=
          hW'.trans (congrArg (fun m => S.vcomp m w2S) hw1Eq)
        have hV'' : v2S = S.vcomp r1InvS r2InvS := by
          have h0 : v2S = S.hcomp (S.vcomp w1S' w2S) (S.id₂ (.cons u4 .nil)) :=
            congrArg (fun m => S.hcomp m (S.id₂ (.cons u4 .nil))) hW''
          refine h0.trans ((s2_hcomp_vcomp_id_right S w1S' w2S (.cons u4 .nil)).trans ?_)
          refine congr (congrArg S.vcomp ?_) ?_
          · have ha := S.hcomp_assoc (lift2 B (leftUnitorNatInv T (T.assoc₂ f x k))) (S.id₂ (.cons u3 .nil)) (S.id₂ (.cons u4 .nil))
            change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at ha
            rw [S.id_vcomp, S.vcomp_id] at ha
            exact ha.trans (congrArg (S.hcomp _) (S.hcomp_id _ _))
          · have ha := S.hcomp_assoc (S.id₂ (.cons v1 .nil)) (lift12 B (T.lamInv (T.comp₁ f x) k)) (S.id₂ (.cons u4 .nil))
            change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at ha
            rw [S.id_vcomp, S.vcomp_id] at ha
            exact ha
        exact hV'.trans (congrArg (S.vcomp p1S) hV'')
      have hNatSrc : ((γFwdRawSrc T f).nat k).app x =
          S.vcomp (S.eqToHom₂ hSrc2.symm)
            (S.vcomp (S.vcomp p1S (S.vcomp r1InvS r2InvS)) (S.eqToHom₂ hSrc1)) := by
        have hHeq := diag2_transportR_nat_app_heq (Diag1Cell.id_comp (y₁ T f)).symm
          ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)) k x
        have hEq := s2_hom2_eq_of_heq S hSrc1 hSrc2 _ _ hHeq
        exact hEq.trans (congrArg (fun m => S.vcomp (S.eqToHom₂ hSrc2.symm) (S.vcomp m (S.eqToHom₂ hSrc1))) hNat0)
      have hEqZ' : ((γFwdRawSrc T f).app z').app (T.comp₁ x k) =
          .cons u1 (.cons a1 .nil) :=
        congrArg (fun p => p.app (T.comp₁ x k)) hAppZ'_eq
      have hEqZ : ((gpsDiagData T).D b k).mapHom (((γFwdRawSrc T f).app z).app x) =
          .cons t1 (.cons u4 .nil) :=
        congrArg (fun p => ((gpsDiagData T).D b k).mapHom (p.app x)) hAppZ_eq
      have hAppZ' : (γFwdRawApp T f z').app ((gpsDiagData T).D a k |>.mapObj x) =
          S.vcomp (lift21 B (T.lamHom f (T.comp₁ x k))) (S.eqToHom₂ hEqZ') :=
        s2Mod_of_srcEq_app hAppZ'_eq (γFwdRawApp0 T f z') (T.comp₁ x k)
      have hAppZ : ((gpsDiagData T).D b k).mapHom2 ((γFwdRawApp T f z).app x) =
          S.vcomp (lift21 B m3) (S.eqToHom₂ hEqZ) :=
        (congrArg ((gpsDiagData T).D b k).mapHom2
          (s2Mod_of_srcEq_app hAppZ_eq (γFwdRawApp0 T f z) x)).trans
          (s2_functor_map_vcomp_eqToHom₂ ((gpsDiagData T).D b k)
            (congrArg (fun (p : Strict2PsNat _ _) => p.app x) hAppZ_eq)
            ((γFwdRawApp0 T f z).app x)
            (strictifyMap_lift21 (gpsCompR T z' z b k) (T.lamHom f x)))
      have hNatTgt : ((y₂ T (T.leftUnitor₂ f)).nat k).app x = p3InvS :=
        y2_nat_app T z' z a b (T.leftUnitor₂ f) k x
      change S.vcomp (S.hcomp ((γFwdRawApp T f z').app (((gpsDiagData T).D a k).mapObj x))
          (S.id₂ (((y₁ T (T.comp₁ (T.id₁ b) f)).nat k).app x))) (((γFwdRawSrc T f).nat k).app x) =
        S.vcomp (((y₂ T (T.leftUnitor₂ f)).nat k).app x)
          (S.hcomp (S.id₂ (((y₁ T f).nat k).app x)) (((gpsDiagData T).D b k).mapHom2 ((γFwdRawApp T f z).app x)))
      rw [hNatSrc, hNatTgt, hAppZ', hAppZ]
      have hSpL : S.hcomp (S.vcomp (lift21 B (T.lamHom f (T.comp₁ x k))) (S.eqToHom₂ hEqZ'))
          (S.id₂ (((y₁ T (T.comp₁ (T.id₁ b) f)).nat k).app x)) =
          S.vcomp p2S (S.eqToHom₂ hSrc2) :=
        s2_hcomp_vcomp_eqToHom₂_id S hEqZ'
          (lift21 B (T.lamHom f (T.comp₁ x k))) (((y₁ T (T.comp₁ (T.id₁ b) f)).nat k).app x)
      have hSpR : S.hcomp (S.id₂ (((y₁ T f).nat k).app x))
          (S.vcomp (lift21 B m3) (S.eqToHom₂ hEqZ)) =
          S.vcomp r3S (S.eqToHom₂ hSrc1) :=
        s2_hcomp_id_vcomp_eqToHom₂ S (((y₁ T f).nat k).app x) hEqZ (lift21 B m3)
      refine (congrArg (fun t => S.vcomp t (S.vcomp (S.eqToHom₂ hSrc2.symm)
          (S.vcomp (S.vcomp p1S (S.vcomp r1InvS r2InvS)) (S.eqToHom₂ hSrc1)))) hSpL).trans ?_
      refine Eq.trans ?_ (congrArg (S.vcomp p3InvS) hSpR).symm
      exact s2_vcomp_cancel_eqToHom₂_mid S hSrc1 hSrc2
        (S.vcomp p1S (S.vcomp r1InvS r2InvS)) p2S r3S p3InvS hPert_core)

/-- Inverse of `s2Mod_of_srcEq`. -/
def s2Mod_inv_of_srcEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ η : Strict2PsNat F G} (h : θ₁ = θ₂) (mInv : Strict2Mod η θ₂) :
    Strict2Mod η θ₁ :=
  h ▸ mInv

theorem s2Mod_inv_of_srcEq_hom {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ η : Strict2PsNat F G} (h : θ₁ = θ₂)
    (m : Strict2Mod θ₂ η) (mInv : Strict2Mod η θ₂)
    (hInv : (PsNat2Cat A B).vcomp mInv m = (PsNat2Cat A B).id₂ θ₂) :
    (PsNat2Cat A B).vcomp (s2Mod_inv_of_srcEq h mInv) (s2Mod_of_srcEq h m) =
      (PsNat2Cat A B).id₂ θ₁ := by
  cases h; exact hInv

theorem s2Mod_hom_of_srcEq_inv {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ η : Strict2PsNat F G} (h : θ₁ = θ₂)
    (m : Strict2Mod θ₂ η) (mInv : Strict2Mod η θ₂)
    (hHom : (PsNat2Cat A B).vcomp m mInv = (PsNat2Cat A B).id₂ η) :
    (PsNat2Cat A B).vcomp (s2Mod_of_srcEq h m) (s2Mod_inv_of_srcEq h mInv) =
      (PsNat2Cat A B).id₂ η := by
  cases h; exact hHom

/-- Pointwise inverse of `γFwdRawApp0`. -/
private def γFwdRawApp0Inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((y₂ T (T.leftUnitor₂ f)).app z)
      ((((lUnitRaw T b).app z).whiskerR ((y₁ T f).app z)).vcomp ((binCompRaw T (T.id₁ b) f).app z)) :=
  Strict2Mod.invOfPointwise (γFwdRawApp0 T f z)
    (fun x => lift12 (T.hom z b) (T.lamInv f x))
    (fun x => lift12_lift21 (T.hom z b) (T.lamHom f x) (T.lamInv f x) (T.lam_inv_hom f x))
    (fun x => lift21_lift12 (T.hom z b) (T.lamHom f x) (T.lamInv f x) (T.lam_hom_inv f x))

/-- Pointwise inverse of `γFwdRawApp`. -/
def γFwdRawAppInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((y₂ T (T.leftUnitor₂ f)).app z) ((γFwdRawSrc T f).app z) :=
  s2Mod_inv_of_srcEq
    (diag2_transportR_app_eq (Diag1Cell.id_comp (y₁ T f)).symm
      ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)) z rfl)
    (γFwdRawApp0Inv T f z)

private theorem γFwdRawApp_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).vcomp
      (γFwdRawAppInv T f z) (γFwdRawApp T f z) =
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).id₂ ((γFwdRawSrc T f).app z) :=
  s2Mod_inv_of_srcEq_hom _ (γFwdRawApp0 T f z) (γFwdRawApp0Inv T f z)
    (Strict2Mod.ext (fun x => by
      change (strictifyBicat (T.hom z b)).vcomp (lift12 (T.hom z b) (T.lamInv f x)) (lift21 (T.hom z b) (T.lamHom f x)) = _
      exact lift12_lift21 (T.hom z b) (T.lamHom f x) (T.lamInv f x) (T.lam_inv_hom f x)))

private theorem γFwdRawApp_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).vcomp
      (γFwdRawApp T f z) (γFwdRawAppInv T f z) =
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).id₂ ((y₂ T (T.leftUnitor₂ f)).app z) :=
  s2Mod_hom_of_srcEq_inv _ (γFwdRawApp0 T f z) (γFwdRawApp0Inv T f z)
    (Strict2Mod.ext (fun x => by
      change (strictifyBicat (T.hom z b)).vcomp (lift21 (T.hom z b) (T.lamHom f x)) (lift12 (T.hom z b) (T.lamInv f x)) = _
      exact lift21_lift12 (T.hom z b) (T.lamHom f x) (T.lamInv f x) (T.lam_hom_inv f x)))

/-- Inverse raw 3-cell `γFwdRawInv T f : y₂ T (T.leftUnitor₂ f) ⇛ γFwdRawSrc T f`. -/
def γFwdRawInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (y₂ T (T.leftUnitor₂ f)) (γFwdRawSrc T f) :=
  Diag3Cell.invOfPointwise (γFwdRaw T f) (γFwdRawAppInv T f)
    (γFwdRawApp_inv_hom T f) (γFwdRawApp_hom_inv T f)

theorem γFwdRaw_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (γFwdRawInv T f).vcomp (γFwdRaw T f) = Diag3Cell.id (γFwdRawSrc T f) :=
  Diag3Cell.ext (γFwdRawApp_inv_hom T f)

theorem γFwdRaw_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (γFwdRaw T f).vcomp (γFwdRawInv T f) = Diag3Cell.id (y₂ T (T.leftUnitor₂ f)) :=
  Diag3Cell.ext (γFwdRawApp_hom_inv T f)

/-- Lifted source 2-cell in `(st T).hom a b` for `γFwd`. -/
def γFwdSrc (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).Hom (.cons (T.comp₁ (T.id₁ b) f) .nil) (.cons f .nil) :=
  ((st T).hom a b).comp₁ ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil))
    (stBinCompTo' T (T.id₁ b) f)

theorem γFwdSrc_val (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a b).Hom
          (eval1G T (.cons (T.comp₁ (T.id₁ b) f) .nil)) (eval1G T (.cons f .nil)))
      ((γFwdSrc T f).1)
      (Diag2Cell.whiskerR (γFwdRawSrc T f) (Diag1Cell.id (gpsDiagData T) a)) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a b
  let id_a := Diag1Cell.id (gpsDiagData T) a
  let hA := (Diag1Cell.comp_assoc (y₁ T (T.id₁ b)) (y₁ T f) id_a).symm
  let hId : (y₁ T f).comp id_a = ((Diag1Cell.id (gpsDiagData T) b).comp (y₁ T f)).comp id_a :=
    congrArg (fun g => g.comp id_a) (Diag1Cell.id_comp (y₁ T f)).symm
  have hW : @Eq (D.Hom _ _)
      (((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil)).1)
      (s2TransportHom D hA hId
        (Diag2Cell.whiskerR (Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)) id_a)) := by
    refine (st_whiskerR₂_val T (stLeftUnitTo' T b) (.cons f .nil)).trans ?_
    have hTr := gray_whiskerR₂_transport G rfl
      (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) b)).symm
      (Diag2Cell.whiskerR (lUnitRaw T b) (Diag1Cell.id (gpsDiagData T) b))
      (eval1G T (.cons f .nil))
    have hR := gray_whiskerR₂_id_whiskerR₂ G (lUnitRaw T b) (y₁ T f)
    exact (congrArg (s2TransportHom D _ _) (hTr.trans (congrArg (s2TransportHom D _ _) hR))).trans
      ((s2TransportHom_trans D _ _ _ _ _).trans (s2TransportHom_trans D _ _ _ _ _))
  refine (st_comp₁_val T ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f .nil))
    (stBinCompTo' T (T.id₁ b) f)).trans ?_
  refine (congrArg (fun m => D.comp₁ m (stBinCompTo' T (T.id₁ b) f).1) hW).trans ?_
  refine (s2TransportHom_comp₁ D rfl hA hId _ _).trans ?_
  refine (congrArg (s2TransportHom D rfl hId)
    (Diag2Cell.whiskerR_vcomp (Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f))
      (binCompRaw T (T.id₁ b) f) id_a).symm).trans ?_
  exact (gray_whiskerR₂_transport G rfl (Diag1Cell.id_comp (y₁ T f)).symm _ id_a).symm

/-- Forward left unit modification `γFwd T f : γFwdSrc T f ⇛ y₂_st T (T.leftUnitor₂ f)` in `(st T).hom a b`. -/
def γFwd (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).Hom2 (γFwdSrc T f) (y₂_st T (T.leftUnitor₂ f)) :=
  let D := (diagramGray (gpsDiagData T)).hom a b
  D.vcomp (Diag3Cell.whiskerR (γFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a))
    (D.eqToHom₂ (γFwdSrc_val T f))

/-- Inverse forward left unit modification `γFwdInv T f : y₂_st T (T.leftUnitor₂ f) ⇛ γFwdSrc T f`. -/
def γFwdInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).Hom2 (y₂_st T (T.leftUnitor₂ f)) (γFwdSrc T f) :=
  let D := (diagramGray (gpsDiagData T)).hom a b
  D.vcomp (D.eqToHom₂ (γFwdSrc_val T f).symm)
    (Diag3Cell.whiskerR (γFwdRawInv T f) (Diag1Cell.id (gpsDiagData T) a))

theorem γFwd_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).vcomp (γFwdInv T f) (γFwd T f) =
      ((st T).hom a b).id₂ (γFwdSrc T f) :=
  (st_vcomp_eq T (γFwdInv T f) (γFwd T f)).trans
    ((s2_vcomp_conj_eq_id_left ((diagramGray (gpsDiagData T)).hom a b) (γFwdSrc_val T f)
      (Diag3Cell.whiskerR (γFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a))
      (Diag3Cell.whiskerR (γFwdRawInv T f) (Diag1Cell.id (gpsDiagData T) a))
      (congrArg (fun m => Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)) (γFwdRaw_inv_hom T f))).trans
      (st_id₂_eq T (γFwdSrc T f)).symm)

theorem γFwd_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).vcomp (γFwd T f) (γFwdInv T f) =
      ((st T).hom a b).id₂ (y₂_st T (T.leftUnitor₂ f)) :=
  (st_vcomp_eq T (γFwd T f) (γFwdInv T f)).trans
    ((s2_vcomp_conj_eq_id_right ((diagramGray (gpsDiagData T)).hom a b) (γFwdSrc_val T f)
      (Diag3Cell.whiskerR (γFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a))
      (Diag3Cell.whiskerR (γFwdRawInv T f) (Diag1Cell.id (gpsDiagData T) a))
      (congrArg (fun m => Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)) (γFwdRaw_hom_inv T f))).trans
      (st_id₂_eq T (y₂_st T (T.leftUnitor₂ f))).symm)

/-- Target naturality 3-cell for `γFwd` along `α : f₁ ⇒ f₂`. -/
def γFwdTgtNat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a b).Hom2
      (((st T).hom a b).comp₁ (y₂_st T (T.leftUnitor₂ f₂)) (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α)))
      (((st T).hom a b).comp₁ (y₂_st T α) (y₂_st T (T.leftUnitor₂ f₁))) :=
  let C := (st T).hom a b
  C.vcomp ((stToFun T a b).mapCompInv α (T.leftUnitor₂ f₁))
    (C.vcomp (y₃_path T (T.leftUnitorNat α))
      ((stToFun T a b).mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)))

/-- Source naturality 3-cell for `γFwd` along `α : f₁ ⇒ f₂`. -/
def γFwdSrcNat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a b).Hom2
      (((st T).hom a b).comp₁ (γFwdSrc T f₂) (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α)))
      (((st T).hom a b).comp₁ (y₂_st T α) (γFwdSrc T f₁)) :=
  let C := (st T).hom a b
  let h1 : C.comp₁ (γFwdSrc T f₂) (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α)) =
      C.comp₁ ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil))
        (C.comp₁ (stBinCompTo' T (T.id₁ b) f₂) (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α))) :=
    C.assoc₁ _ _ _
  let s1 := C.hcomp (C.id₂ ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil)))
    (yonedaCompNatHom' T (T.id₂ (T.id₁ b)) α)
  let s2 := C.hcomp (C.id₂ ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil)))
    (C.hcomp
      (C.hcomp ((st T).whiskerR₃ (stMapIdInv T (T.id₁ b)) (.cons f₂ .nil))
        (C.id₂ ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α))))
      (C.id₂ (stBinCompTo' T (T.id₁ b) f₁)))
  let h2 : C.comp₁ ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil))
        (C.comp₁ (C.comp₁ ((st T).whiskerR₂ (((st T).hom b b).id₁ (.cons (T.id₁ b) .nil)) (.cons f₂ .nil))
            ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α)))
          (stBinCompTo' T (T.id₁ b) f₁)) =
      C.comp₁ ((st T).interSrc (stLeftUnitTo' T b) (y₂_st T α))
        (stBinCompTo' T (T.id₁ b) f₁) :=
    (congrArg (C.comp₁ _)
      (congrArg (fun m => C.comp₁ m (stBinCompTo' T (T.id₁ b) f₁))
        ((congrArg (fun m => C.comp₁ m _) ((st T).whiskerR₂_id (.cons (T.id₁ b) .nil) (.cons f₂ .nil))).trans
          (C.id_comp₁ _)))).trans (C.assoc₁ _ _ _).symm
  let s3 := C.hcomp ((st T).inter (stLeftUnitTo' T b) (y₂_st T α))
    (C.id₂ (stBinCompTo' T (T.id₁ b) f₁))
  let h3 : C.comp₁ ((st T).interTgt (stLeftUnitTo' T b) (y₂_st T α)) (stBinCompTo' T (T.id₁ b) f₁) =
      C.comp₁ (y₂_st T α) (γFwdSrc T f₁) :=
    (congrArg (fun m => C.comp₁ (C.comp₁ m _) (stBinCompTo' T (T.id₁ b) f₁))
      (st_id_whiskerL₂ T (y₂_st T α))).trans (C.assoc₁ _ _ _)
  C.vcomp (C.eqToHom₂ h3)
    (C.vcomp s3 (C.vcomp (C.eqToHom₂ h2) (C.vcomp s2 (C.vcomp s1 (C.eqToHom₂ h1)))))

end GammaFwd

theorem γFwdSrc_app_app_eq (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    (((γFwdSrc T f).1.app z).app x) =
      .cons (T.leftUnitor₂ (T.comp₁ f x)) (.cons (T.assoc₂ (T.id₁ b) f x) .nil) := by
  have h1 : (((γFwdSrc T f).1.app z).app x) = (((γFwdRawSrc T f).app z).app x) :=
    congrArg (fun m => (m.app z).app x) (γFwdSrc_val T f)
  have h2 : (((γFwdRawSrc T f).app z).app x) =
      .cons (T.leftUnitor₂ (T.comp₁ f x)) (.cons (T.assoc₂ (T.id₁ b) f x) .nil) :=
    congrFun (congrArg Strict2PsNat.app
      (diag2_transportR_app_eq (Diag1Cell.id_comp (y₁ T f)).symm
        ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)) z rfl)) x
  exact h1.trans h2

theorem γFwd_app_app_heq (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((γFwd T f).app z).app x) (lift21 (T.hom z b) (T.lamHom f x)) := by
  let S := strictifyBicat (T.hom z b)
  have h0 : HEq (((γFwd T f).app z).app x) ((γFwdRawApp T f z).app x) :=
    st_eq_diag_vcomp_right_app_app_heq T (γFwd T f) (γFwdSrc_val T f)
      (Diag3Cell.whiskerR (γFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a)) rfl z x
  refine h0.trans ?_
  have h1 := s2Mod_of_srcEq_app
    (diag2_transportR_app_eq (Diag1Cell.id_comp (y₁ T f)).symm
      ((Diag2Cell.whiskerR (lUnitRaw T b) (y₁ T f)).vcomp (binCompRaw T (T.id₁ b) f)) z rfl)
    (γFwdRawApp0 T f z) x
  exact (heq_of_eq h1).trans (s2_vcomp_eqToHom₂_right_heq S _ _)

set_option maxHeartbeats 1200000 in
private theorem γFwdSrcNat_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z b
    let S := strictifyBicat B
    let u₂ := T.leftUnitor₂ (T.comp₁ f₂ x)
    let v₂ := T.assoc₂ (T.id₁ b) f₂ x
    let w := T.comp₂ (T.comp₂ (T.id₂ (T.id₁ b)) α) (T.id₂ x)
    let u₁ := T.leftUnitor₂ (T.comp₁ f₁ x)
    let v₁ := T.assoc₂ (T.id₁ b) f₁ x
    let e := T.comp₂ α (T.id₂ x)
    let e' := T.comp₂ (T.id₂ (T.id₁ b)) (T.comp₂ α (T.id₂ x))
    let k := T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ (T.comp₁ f₂ x))
    let d := (T.comp z b b).mapIdInv (T.id₁ b, T.comp₁ f₂ x)
    let d' : S.Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ (T.id₁ b) (T.comp₁ f₂ x))))
        (B.hcomp d (B.id₂ (B.id₁ (T.comp₁ (T.id₁ b) (T.comp₁ f₂ x)))))
    let m1 : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil)))
        (.cons u₂ (.cons k (.cons e' (.cons v₁ .nil)))) :=
      S.hcomp (S.id₂ (.cons u₂ .nil))
        (lift23 B (yonedaCompNatBicat T z (T.id₂ (T.id₁ b)) α x))
    let m2 : S.Hom2 (.cons u₂ (.cons k (.cons e' (.cons v₁ .nil))))
        (.cons u₂ (.cons e' (.cons v₁ .nil))) :=
      S.hcomp (S.id₂ (.cons u₂ .nil))
        (S.hcomp (S.hcomp d' (S.id₂ (.cons e' .nil))) (S.id₂ (.cons v₁ .nil)))
    let m3 : S.Hom2 (.cons u₂ (.cons e' (.cons v₁ .nil)))
        (.cons e (.cons u₁ (.cons v₁ .nil))) :=
      S.hcomp (lift2 B (T.leftUnitorNat e)) (S.id₂ (.cons v₁ .nil))
    HEq (((γFwdSrcNat T α).app z).app x) (S.vcomp m3 (S.vcomp m2 m1)) := by
  intro B S u₂ v₂ w u₁ v₁ e e' k d d' m1 m2 m3
  let C := (st T).hom a b
  dsimp only [γFwdSrcNat]
  have hu₂ : ((((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil)).1.app z).app x) = .cons u₂ .nil :=
    (eq_of_heq (st_whiskerR₂_app_app_heq T (stLeftUnitTo' T b) (.cons f₂ .nil) z x)).trans
      (congrFun (congrArg Strict2PsNat.app
        (diag2_transportR_app_eq (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) b)).symm
          (Diag2Cell.whiskerR (lUnitRaw T b) (Diag1Cell.id (gpsDiagData T) b)) z rfl)) (T.comp₁ f₂ x))
  have hv₁ : (((stBinCompTo' T (T.id₁ b) f₁).1.app z).app x) = .cons v₁ .nil :=
    stBinCompTo'_app_app_eq T (T.id₁ b) f₁ z x
  have he' : ((((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α)).1.app z).app x) = .cons e' .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons (T.id₁ b) .nil) (y₂_st T α) z x)
  have hk : ((((st T).whiskerR₂ (y₂_st T (T.id₂ (T.id₁ b))) (.cons f₂ .nil)).1.app z).app x) = .cons k .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq T (y₂_st T (T.id₂ (T.id₁ b))) (.cons f₂ .nil) z x)
  have hid₂ : ((((st T).whiskerR₂ (((st T).hom b b).id₁ (.cons (T.id₁ b) .nil)) (.cons f₂ .nil)).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq T (((st T).hom b b).id₁ (.cons (T.id₁ b) .nil)) (.cons f₂ .nil) z x)
  have hv₂ : (((stBinCompTo' T (T.id₁ b) f₂).1.app z).app x) = .cons v₂ .nil :=
    stBinCompTo'_app_app_eq T (T.id₁ b) f₂ z x
  have hInterSrc : ((((st T).interSrc (stLeftUnitTo' T b) (y₂_st T α)).1.app z).app x) =
      .cons u₂ (.cons e' .nil) :=
    (st_interSrc_app_app T (stLeftUnitTo' T b) (y₂_st T α) z x).trans (s2_comp₁_eq S hu₂ he')
  have hInterTgt : ((((st T).interTgt (stLeftUnitTo' T b) (y₂_st T α)).1.app z).app x) =
      .cons e (.cons u₁ .nil) := by
    have hWL : ((((st T).whiskerL₂ ((st T).id₁ b) (y₂_st T α)).1.app z).app x) = .cons e .nil :=
      eq_of_heq (st_whiskerL₂_app_app_heq T .nil (y₂_st T α) z x)
    have hWR : ((((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₁ .nil)).1.app z).app x) = .cons u₁ .nil :=
      (eq_of_heq (st_whiskerR₂_app_app_heq T (stLeftUnitTo' T b) (.cons f₁ .nil) z x)).trans
        (congrFun (congrArg Strict2PsNat.app
          (diag2_transportR_app_eq (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) b)).symm
            (Diag2Cell.whiskerR (lUnitRaw T b) (Diag1Cell.id (gpsDiagData T) b)) z rfl)) (T.comp₁ f₁ x))
    exact (st_interTgt_app_app T (stLeftUnitTo' T b) (y₂_st T α) z x).trans (s2_comp₁_eq S hWL hWR)
  have hke' : ((((C.comp₁ ((st T).whiskerR₂ (y₂_st T (T.id₂ (T.id₁ b))) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α)))).1.app z).app x) =
      .cons k (.cons e' .nil) :=
    st_comp₁_app_app_eq T _ _ z x hk he'
  have hke'v₁ : ((((C.comp₁ (C.comp₁ ((st T).whiskerR₂ (y₂_st T (T.id₂ (T.id₁ b))) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α)))
      (stBinCompTo' T (T.id₁ b) f₁))).1.app z).app x) =
      .cons k (.cons e' (.cons v₁ .nil)) :=
    st_comp₁_app_app_eq T _ _ z x hke' hv₁
  have hide' : ((((C.comp₁ ((st T).whiskerR₂ (((st T).hom b b).id₁ (.cons (T.id₁ b) .nil)) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α)))).1.app z).app x) =
      .cons e' .nil :=
    st_comp₁_app_app_eq T _ _ z x hid₂ he'
  have hide'v₁ : ((((C.comp₁ (C.comp₁ ((st T).whiskerR₂ (((st T).hom b b).id₁ (.cons (T.id₁ b) .nil)) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α)))
      (stBinCompTo' T (T.id₁ b) f₁))).1.app z).app x) =
      .cons e' (.cons v₁ .nil) :=
    st_comp₁_app_app_eq T _ _ z x hide' hv₁
  have hs3 : HEq (((C.hcomp ((st T).inter (stLeftUnitTo' T b) (y₂_st T α))
      (C.id₂ (stBinCompTo' T (T.id₁ b) f₁))).app z).app x)
      (S.hcomp (lift2 B (T.leftUnitorNat e)) (S.id₂ (.cons v₁ .nil))) := by
    refine st_hcomp_idR_app_app_heq T ((st T).inter (stLeftUnitTo' T b) (y₂_st T α))
      (stBinCompTo' T (T.id₁ b) f₁) z x rfl rfl rfl
      (heq_of_eq hInterSrc) (heq_of_eq hInterTgt) (heq_of_eq hv₁) ?_
    refine (st_inter_app_app_heq T (stLeftUnitTo' T b) (y₂_st T α) z x).trans ?_
    have hAppEq : ((stLeftUnitTo' T b).1.app z) = ((lUnitRaw T b).app z) :=
      diag2_transportR_app_eq (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) b)).symm
        (Diag2Cell.whiskerR (lUnitRaw T b) (Diag1Cell.id (gpsDiagData T) b)) z rfl
    have hnat : HEq (((stLeftUnitTo' T b).1.app z).natHom (((y₂_st T α).1.app z).app x))
        (((lUnitRaw T b).app z).natHom (((y₂_st T α).1.app z).app x)) := by
      rw [hAppEq]; exact HEq.rfl
    exact hnat.trans (heq_of_eq (lUnitApp_natHom_single T b z e))
  have hs2 : HEq (((C.hcomp (C.id₂ ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil)))
      (C.hcomp (C.hcomp ((st T).whiskerR₃ (stMapIdInv T (T.id₁ b)) (.cons f₂ .nil))
        (C.id₂ ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α))))
        (C.id₂ (stBinCompTo' T (T.id₁ b) f₁)))).app z).app x)
      (S.hcomp (S.id₂ (.cons u₂ .nil))
        (S.hcomp (S.hcomp d' (S.id₂ (.cons e' .nil))) (S.id₂ (.cons v₁ .nil)))) := by
    have hΦ₁ : HEq (((((st T).whiskerR₃ (stMapIdInv T (T.id₁ b)) (.cons f₂ .nil)).app z).app x)) d' :=
      (st_whiskerR₃_app_app_heq T (stMapIdInv T (T.id₁ b)) (.cons f₂ .nil) z x).trans
        (heq_of_eq (stMapIdInv_app_fwd T (T.id₁ b) z (T.comp₁ f₂ x)))
    have hΦ₂ := st_hcomp_idR_app_app_heq T
      ((st T).whiskerR₃ (stMapIdInv T (T.id₁ b)) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α)) z x
      rfl rfl rfl (heq_of_eq hk) (heq_of_eq hid₂) (heq_of_eq he') hΦ₁
    have hΦ₃ := st_hcomp_idR_app_app_heq T
      (C.hcomp ((st T).whiskerR₃ (stMapIdInv T (T.id₁ b)) (.cons f₂ .nil))
        (C.id₂ ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α))))
      (stBinCompTo' T (T.id₁ b) f₁) z x
      rfl rfl rfl (heq_of_eq hke') (heq_of_eq hide') (heq_of_eq hv₁) hΦ₂
    exact st_hcomp_idL_app_app_heq T
      ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil))
      (C.hcomp (C.hcomp ((st T).whiskerR₃ (stMapIdInv T (T.id₁ b)) (.cons f₂ .nil))
        (C.id₂ ((st T).whiskerL₂ (.cons (T.id₁ b) .nil) (y₂_st T α))))
        (C.id₂ (stBinCompTo' T (T.id₁ b) f₁))) z x
      rfl rfl rfl (heq_of_eq hu₂) (heq_of_eq hke'v₁) (heq_of_eq hide'v₁) hΦ₃
  have hs1 : HEq (((C.hcomp (C.id₂ ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil)))
      (yonedaCompNatHom' T (T.id₂ (T.id₁ b)) α)).app z).app x)
      (S.hcomp (S.id₂ (.cons u₂ .nil))
        (lift23 B (yonedaCompNatBicat T z (T.id₂ (T.id₁ b)) α x))) :=
    st_hcomp_idL_app_app_heq T ((st T).whiskerR₂ (stLeftUnitTo' T b) (.cons f₂ .nil))
      (yonedaCompNatHom' T (T.id₂ (T.id₁ b)) α) z x rfl rfl rfl
      (heq_of_eq hu₂) (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hv₂ rfl)) (heq_of_eq hke'v₁)
      (yonedaCompNatHom'_app_app_heq T (T.id₂ (T.id₁ b)) α z x)
  exact st_vcomp_3steps_heq T _ _ _ _ _ _ z x rfl rfl
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hu₂ (st_comp₁_app_app_eq T _ _ z x hv₂ rfl)))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hu₂ hke'v₁))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hu₂ hide'v₁))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hInterTgt hv₁))
    hs1 hs2 hs3

set_option maxHeartbeats 800000 in
/-- Modification naturality of `γFwd` along any 2-cell `α : f₁ ⇒ f₂`. -/
theorem γFwd_nat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    let C := (st T).hom a b
    C.vcomp (C.hcomp (C.id₂ (y₂_st T α)) (γFwd T f₁)) (γFwdSrcNat T α) =
      C.vcomp (γFwdTgtNat T α)
        (C.hcomp (γFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α)))) := by
  intro C
  apply bicat_cancel_left_inv (Bicategory.ofStrict2Cat C)
    ((stToFun T a b).mapCompInv α (T.leftUnitor₂ f₁))
    ((stToFun T a b).mapCompHom α (T.leftUnitor₂ f₁))
    ((stToFun T a b).mapComp_inv_hom α (T.leftUnitor₂ f₁))
  have hR : C.vcomp ((stToFun T a b).mapCompHom α (T.leftUnitor₂ f₁))
      (C.vcomp (γFwdTgtNat T α)
        (C.hcomp (γFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α))))) =
      C.vcomp (y₃_path T (T.leftUnitorNat α))
        (C.vcomp ((stToFun T a b).mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α))
          (C.hcomp (γFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α))))) := by
    dsimp only [γFwdTgtNat]
    have h1 := C.vcomp_assoc ((stToFun T a b).mapCompHom α (T.leftUnitor₂ f₁))
      ((stToFun T a b).mapCompInv α (T.leftUnitor₂ f₁))
      (C.vcomp (y₃_path T (T.leftUnitorNat α))
        ((stToFun T a b).mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)))
    have h2 := C.vcomp_assoc ((stToFun T a b).mapCompHom α (T.leftUnitor₂ f₁))
      (C.vcomp ((stToFun T a b).mapCompInv α (T.leftUnitor₂ f₁))
        (C.vcomp (y₃_path T (T.leftUnitorNat α))
          ((stToFun T a b).mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α))))
      (C.hcomp (γFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α))))
    have h3 : C.vcomp ((stToFun T a b).mapCompHom α (T.leftUnitor₂ f₁))
        (C.vcomp ((stToFun T a b).mapCompInv α (T.leftUnitor₂ f₁))
          (C.vcomp (y₃_path T (T.leftUnitorNat α))
            ((stToFun T a b).mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)))) =
        C.vcomp (y₃_path T (T.leftUnitorNat α))
          ((stToFun T a b).mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)) := by
      exact h1.symm.trans ((congrArg (fun m => C.vcomp m _)
        ((stToFun T a b).mapComp_hom_inv α (T.leftUnitor₂ f₁))).trans (C.id_vcomp _))
    exact h2.symm.trans ((congrArg (fun m => C.vcomp m _) h3).trans (C.vcomp_assoc _ _ _))
  refine Eq.trans ?_ hR.symm
  apply st_hom2_ext_fwd T _ _
  intro z x
  let B := T.hom z b
  let S := strictifyBicat B
  let u₂ := T.leftUnitor₂ (T.comp₁ f₂ x)
  let v₂ := T.assoc₂ (T.id₁ b) f₂ x
  let w := T.comp₂ (T.comp₂ (T.id₂ (T.id₁ b)) α) (T.id₂ x)
  let u₁ := T.leftUnitor₂ (T.comp₁ f₁ x)
  let v₁ := T.assoc₂ (T.id₁ b) f₁ x
  let e := T.comp₂ α (T.id₂ x)
  let e' := T.comp₂ (T.id₂ (T.id₁ b)) (T.comp₂ α (T.id₂ x))
  let k := T.comp₂ (T.id₂ (T.id₁ b)) (T.id₂ (T.comp₁ f₂ x))
  let l₁ := T.comp₂ (T.leftUnitor₂ f₁) (T.id₂ x)
  let l₂ := T.comp₂ (T.leftUnitor₂ f₂) (T.id₂ x)
  let t := T.comp₂ (T.vcomp₂ α (T.leftUnitor₂ f₁)) (T.id₂ x)
  let d := (T.comp z b b).mapIdInv (T.id₁ b, T.comp₁ f₂ x)
  let d' : S.Hom2 (.cons k .nil) .nil :=
    B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ (T.id₁ b) (T.comp₁ f₂ x))))
      (B.hcomp d (B.id₂ (B.id₁ (T.comp₁ (T.id₁ b) (T.comp₁ f₂ x)))))
  have hSrc : (((C.comp₁ (γFwdSrc T f₂) (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α))).1.app z).app x) =
      .cons u₂ (.cons v₂ (.cons w .nil)) :=
    st_comp₁_app_app_eq T _ _ z x (γFwdSrc_app_app_eq T f₂ z x) rfl
  have hL1 : (((C.comp₁ (y₂_st T α) (γFwdSrc T f₁)).1.app z).app x) =
      .cons e (.cons u₁ (.cons v₁ .nil)) :=
    st_comp₁_app_app_eq T _ _ z x rfl (γFwdSrc_app_app_eq T f₁ z x)
  -- Clean RHS term in `S.Hom2 [u₂, v₂, w] [t]`
  let rhsClean : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil))) (.cons t .nil) :=
    S.vcomp (lift1 B (T.comp₃ (T.leftUnitorNat α) ((T.hom z a).id₂ (T.id₂ x))))
      (S.vcomp (lift21 B ((gpsCompL₂_vcomp_hom T z a b (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)).app x))
        (S.hcomp (lift21 B (T.lamHom f₂ x)) (S.id₂ (.cons w .nil))))
  -- Clean LHS term in `S.Hom2 [u₂, v₂, w] [t]`
  let m1 : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil)))
      (.cons u₂ (.cons k (.cons e' (.cons v₁ .nil)))) :=
    S.hcomp (S.id₂ (.cons u₂ .nil))
      (lift23 B (yonedaCompNatBicat T z (T.id₂ (T.id₁ b)) α x))
  let m2 : S.Hom2 (.cons u₂ (.cons k (.cons e' (.cons v₁ .nil))))
      (.cons u₂ (.cons e' (.cons v₁ .nil))) :=
    S.hcomp (S.id₂ (.cons u₂ .nil))
      (S.hcomp (S.hcomp d' (S.id₂ (.cons e' .nil))) (S.id₂ (.cons v₁ .nil)))
  let m3 : S.Hom2 (.cons u₂ (.cons e' (.cons v₁ .nil)))
      (.cons e (.cons u₁ (.cons v₁ .nil))) :=
    S.hcomp (lift2 B (T.leftUnitorNat e)) (S.id₂ (.cons v₁ .nil))
  let lhsClean : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil))) (.cons t .nil) :=
    S.vcomp (lift21 B ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x))
      (S.vcomp (S.hcomp (S.id₂ (.cons e .nil)) (lift21 B (T.lamHom f₁ x)))
        (S.vcomp m3 (S.vcomp m2 m1)))
  -- HEq for RHS
  have hRHS : HEq
      ((((C.vcomp (y₃_path T (T.leftUnitorNat α))
        (C.vcomp ((stToFun T a b).mapCompHom (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α))
          (C.hcomp (γFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α)))))).app z).app x))
      rhsClean := by
    refine (heq_of_eq (st_vcomp_app_app T _ _ z x)).trans ?_
    refine s2_vcomp_heq S hSrc rfl rfl HEq.rfl ?_
    refine (heq_of_eq (st_vcomp_app_app T _ _ z x)).trans ?_
    refine s2_vcomp_heq S hSrc rfl rfl ?_ ?_
    · exact heq_of_eq (stToFun_compHom_app_fwd T (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α) z x)
    · refine (st_hcomp_app_app_heq T (γFwd T f₂)
        (C.id₂ (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α))) z x).trans ?_
      exact s2_hcomp_heq S
        (g₁ := ((γFwdSrc T f₂).1.app z).app x) (g₂ := .cons u₂ (.cons v₂ .nil))
        (g₁' := .cons l₂ .nil) (g₂' := .cons l₂ .nil)
        (f₁ := .cons w .nil) (f₂ := .cons w .nil)
        (f₁' := .cons w .nil) (f₂' := .cons w .nil)
        (γFwdSrc_app_app_eq T f₂ z x) rfl rfl rfl
        (γFwd_app_app_heq T f₂ z x)
        (heq_of_eq (st_id₂_app_app T (y₂_st T (T.comp₂ (T.id₂ (T.id₁ b)) α)) z x))
  -- HEq for `γFwdSrcNat T α`
  have hSrcNat : HEq (((γFwdSrcNat T α).app z).app x) (S.vcomp m3 (S.vcomp m2 m1)) :=
    γFwdSrcNat_app_app_heq T α z x
  -- HEq for LHS
  have hLHS : HEq
      ((((C.vcomp ((stToFun T a b).mapCompHom α (T.leftUnitor₂ f₁))
        (C.vcomp (C.hcomp (C.id₂ (y₂_st T α)) (γFwd T f₁)) (γFwdSrcNat T α))).app z).app x))
      lhsClean := by
    refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
    refine s2_vcomp_heq S hSrc rfl rfl
      (heq_of_eq (stToFun_compHom_app_fwd T α (T.leftUnitor₂ f₁) z x)) ?_
    refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
    refine s2_vcomp_heq S hSrc hL1 rfl ?_ hSrcNat
    refine (st_hcomp_app_app_heq T (C.id₂ (y₂_st T α)) (γFwd T f₁) z x).trans ?_
    exact s2_hcomp_heq S rfl rfl (γFwdSrc_app_app_eq T f₁ z x) rfl
      (heq_of_eq (st_id₂_app_app T (y₂_st T α) z x))
      (γFwd_app_app_heq T f₁ z x)
  -- Reduce to `lhsClean = rhsClean`
  apply eq_of_heq
  refine hLHS.trans ?_
  suffices hClean : lhsClean = rhsClean by rw [hClean]; exact hRHS.symm
  -- Conjugate both sides by `B.rightUnitorHom t ∘ · ∘ r3Inv B u₂ v₂ w`
  apply bicat_cancel_left_inv B (B.rightUnitorInv t) (B.rightUnitorHom t) (B.rightUnitor_inv_hom t)
  apply bicat_cancel_right_inv B (r3Inv B u₂ v₂ w) (r3Hom B u₂ v₂ w) (r3_inv_hom B u₂ v₂ w)
  have hR_eval :
      B.vcomp (B.rightUnitorHom t) (B.vcomp rhsClean (r3Inv B u₂ v₂ w)) =
      B.vcomp (T.comp₃ (T.leftUnitorNat α) ((T.hom z a).id₂ (T.id₂ x)))
        (B.vcomp ((gpsCompL₂_vcomp_hom T z a b (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)).app x)
          (B.vcomp (B.hcomp (T.lamHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w))) := by
    let t' := T.comp₂ (T.vcomp₂ (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)) (T.id₂ x)
    let rA : S.Hom2 (.cons t' .nil) (.cons t .nil) :=
      lift1 B (T.comp₃ (T.leftUnitorNat α) ((T.hom z a).id₂ (T.id₂ x)))
    let rB : S.Hom2 (.cons l₂ (.cons w .nil)) (.cons t' .nil) :=
      lift21 B ((gpsCompL₂_vcomp_hom T z a b (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)).app x)
    let rC : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil))) (.cons l₂ (.cons w .nil)) :=
      S.hcomp (lift21 B (T.lamHom f₂ x)) (S.id₂ (.cons w .nil))
    have hsplitR :
        B.vcomp (B.rightUnitorHom t) (B.vcomp rhsClean (r3Inv B u₂ v₂ w)) =
        B.vcomp (B.vcomp (B.rightUnitorHom t) (B.vcomp rA (B.rightUnitorInv t')))
          (B.vcomp (B.vcomp (B.rightUnitorHom t') (B.vcomp rB (r2Inv B l₂ w)))
            (B.vcomp (r2Hom B l₂ w) (B.vcomp rC (r3Inv B u₂ v₂ w)))) := by
      change B.vcomp (B.rightUnitorHom t) (B.vcomp (B.vcomp rA (B.vcomp rB rC)) (r3Inv B u₂ v₂ w)) = _
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.rightUnitorInv t'), B.rightUnitor_inv_hom t', B.id_vcomp,
          ← B.vcomp_assoc (r2Inv B l₂ w), r2_inv_hom B l₂ w, B.id_vcomp]
    rw [hsplitR]
    dsimp only [rA, rB, rC]
    erw [r1_conj_lift1, r1_conj_lift21, r2_conj_hcomp_lift21_id]
    rfl
  have hL_eval :
      B.vcomp (B.rightUnitorHom t) (B.vcomp lhsClean (r3Inv B u₂ v₂ w)) =
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
        (B.vcomp (B.hcomp (B.id₂ e) (T.lamHom f₁ x))
          (B.vcomp (T.lamSrcNat α (T.id₂ x)) (B.assocInv u₂ v₂ w))) := by
    let lA : S.Hom2 (.cons e (.cons l₁ .nil)) (.cons t .nil) :=
      lift21 B ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
    let lB : S.Hom2 (.cons e (.cons u₁ (.cons v₁ .nil))) (.cons e (.cons l₁ .nil)) :=
      S.hcomp (S.id₂ (.cons e .nil)) (lift21 B (T.lamHom f₁ x))
    have hsplit :
        B.vcomp (B.rightUnitorHom t) (B.vcomp lhsClean (r3Inv B u₂ v₂ w)) =
        B.vcomp (B.vcomp (B.rightUnitorHom t) (B.vcomp lA (r2Inv B e l₁)))
          (B.vcomp (B.vcomp (r2Hom B e l₁) (B.vcomp lB (r3Inv B e u₁ v₁)))
            (B.vcomp (B.vcomp (r3Hom B e u₁ v₁) (B.vcomp m3 (r3Inv B u₂ e' v₁)))
              (B.vcomp (B.vcomp (r3Hom B u₂ e' v₁) (B.vcomp m2 (r4Inv B u₂ k e' v₁)))
                (B.vcomp (r4Hom B u₂ k e' v₁) (B.vcomp m1 (r3Inv B u₂ v₂ w)))))) := by
      change B.vcomp (B.rightUnitorHom t)
        (B.vcomp (B.vcomp lA (B.vcomp lB (B.vcomp m3 (B.vcomp m2 m1)))) (r3Inv B u₂ v₂ w)) = _
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r2Inv B e l₁), r2_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r3Inv B e u₁ v₁), r3_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r3Inv B u₂ e' v₁), r3_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r4Inv B u₂ k e' v₁), r4_inv_hom, B.id_vcomp]
    rw [hsplit]
    dsimp only [lA, lB, m1, m2, m3]
    erw [r1_conj_lift21, r2_conj_hcomp_id_lift21, r3_conj_hcomp_lift2_id,
        r4_conj_hcomp_id_idInv, r4_conj_hcomp_id_lift23]
    have hbot :
        B.vcomp
          (B.hcomp (B.id₂ u₂)
            (B.vcomp (B.hcomp (B.vcomp (B.leftUnitorHom e') (B.hcomp d (B.id₂ e'))) (B.id₂ v₁))
              (B.assocInv k e' v₁)))
          (B.hcomp (B.id₂ u₂) (yonedaCompNatBicat T z (T.id₂ (T.id₁ b)) α x)) =
        B.hcomp (B.id₂ u₂)
          ((T.assoc z a b b).toFun.natHom (a := ((T.id₁ b, f₁), x)) (b := ((T.id₁ b, f₂), x))
            ((T.id₂ (T.id₁ b), α), T.id₂ x)) := by
      rw [B.interchange, B.id_vcomp]
      apply congrArg (B.hcomp (B.id₂ u₂))
      dsimp only [yonedaCompNatBicat]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv k e' v₁), B.assoc_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc, B.interchange, B.id_vcomp,
          B.vcomp_assoc, gpsComp2Split_cancel_left T (T.id₁ b) (T.comp₂ α (T.id₂ x)), B.hcomp_id, B.id_vcomp]
    rw [hbot]
    apply congrArg (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x))
    apply congrArg (B.vcomp (B.hcomp (B.id₂ e) (T.lamHom f₁ x)))
    dsimp only [GPSTricategoryData.lamSrcNat, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
      GPSTricategoryData.id₃, B]
    have hR' :
        (T.hom z b).vcomp
          ((T.hom z b).vcomp ((T.hom z b).assocHom e u₁ v₁)
            ((T.hom z b).vcomp ((T.hom z b).hcomp (T.leftUnitorNat e) ((T.hom z b).id₂ v₁))
              ((T.hom z b).vcomp ((T.hom z b).assocInv u₂ e' v₁)
                ((T.hom z b).vcomp ((T.hom z b).hcomp ((T.hom z b).id₂ u₂)
                  ((T.assoc z a b b).toFun.natHom (a := ((T.id₁ b, f₁), x)) (b := ((T.id₁ b, f₂), x)) ((T.id₂ (T.id₁ b), α), T.id₂ x)))
                  ((T.hom z b).assocHom u₂ v₂ w)))))
          ((T.hom z b).assocInv u₂ v₂ w) =
        (T.hom z b).vcomp
          ((T.hom z b).vcomp ((T.hom z b).assocHom e u₁ v₁)
            ((T.hom z b).vcomp ((T.hom z b).hcomp (T.leftUnitorNat e) ((T.hom z b).id₂ v₁))
              ((T.hom z b).assocInv u₂ e' v₁)))
          ((T.hom z b).hcomp ((T.hom z b).id₂ u₂)
            ((T.assoc z a b b).toFun.natHom (a := ((T.id₁ b, f₁), x)) (b := ((T.id₁ b, f₂), x)) ((T.id₂ (T.id₁ b), α), T.id₂ x))) := by
      simp only [(T.hom z b).vcomp_assoc]
      rw [(T.hom z b).assoc_hom_inv u₂ v₂ w, (T.hom z b).vcomp_id]
    exact hR'.symm
  refine (B.vcomp_assoc (B.rightUnitorHom t) lhsClean (r3Inv B u₂ v₂ w)).trans
    ((hL_eval.trans ?_).trans
      ((B.vcomp_assoc (B.rightUnitorHom t) rhsClean (r3Inv B u₂ v₂ w)).trans hR_eval).symm)
  have hc1 :
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
        (B.vcomp (B.hcomp (B.id₂ e) (T.lamHom f₁ x)) (B.vcomp (T.lamSrcNat α (T.id₂ x)) (B.assocInv u₂ v₂ w))) =
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (B.hcomp (B.id₂ e) (T.lamHom f₁ x)) (T.lamSrcNat α (T.id₂ x))) (B.assocInv u₂ v₂ w)) :=
    congrArg (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x))
      (B.vcomp_assoc (B.hcomp (B.id₂ e) (T.lamHom f₁ x)) (T.lamSrcNat α (T.id₂ x)) (B.assocInv u₂ v₂ w)).symm
  have hc2 :
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (B.hcomp (B.id₂ e) (T.lamHom f₁ x)) (T.lamSrcNat α (T.id₂ x))) (B.assocInv u₂ v₂ w)) =
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (T.lamTgtNat α (T.id₂ x)) (B.hcomp (T.lamHom f₂ x) (B.id₂ w))) (B.assocInv u₂ v₂ w)) :=
    congrArg (fun m => B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
      (B.vcomp m (B.assocInv u₂ v₂ w))) (T.lam_nat α (T.id₂ x))
  have hc3 :
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (T.lamTgtNat α (T.id₂ x)) (B.hcomp (T.lamHom f₂ x) (B.id₂ w))) (B.assocInv u₂ v₂ w)) =
      B.vcomp (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x) (T.lamTgtNat α (T.id₂ x)))
        (B.vcomp (B.hcomp (T.lamHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)) :=
    (congrArg (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x))
      (B.vcomp_assoc (T.lamTgtNat α (T.id₂ x)) (B.hcomp (T.lamHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w))).trans
      (B.vcomp_assoc ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x)
        (T.lamTgtNat α (T.id₂ x)) (B.vcomp (B.hcomp (T.lamHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w))).symm
  have hc4 :
      B.vcomp (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.leftUnitor₂ f₁)).app x) (T.lamTgtNat α (T.id₂ x)))
        (B.vcomp (B.hcomp (T.lamHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)) =
      B.vcomp (B.vcomp (T.comp₃ (T.leftUnitorNat α) ((T.hom z a).id₂ (T.id₂ x)))
          ((gpsCompL₂_vcomp_hom T z a b (T.leftUnitor₂ f₂) (T.comp₂ (T.id₂ (T.id₁ b)) α)).app x))
        (B.vcomp (B.hcomp (T.lamHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)) :=
    congrArg (fun m => B.vcomp m (B.vcomp (B.hcomp (T.lamHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)))
      (gpsCompL2_vcomp_comp2NatR_eq T z (T.leftUnitor₂ f₁) (T.leftUnitor₂ f₂)
        (T.comp₂ (T.id₂ (T.id₁ b)) α) α x (T.leftUnitorNat α))
  exact hc1.trans (hc2.trans (hc3.trans (hc4.trans (B.vcomp_assoc _ _ _))))

/-! ## Section 2: Right Unit Forward Modification `δFwd` -/

section DeltaHelpers

theorem pullbackGray_interInv_eq_fwd (G : GrayCategory) (D : GrayPullbackData G) {a b c : G.Obj}
    {q₁ q₂ : D.Hom₁ b c} {p₁ p₂ : D.Hom₁ a b}
    (β : (pullbackGray G D).Hom₂ q₁ q₂) (α : (pullbackGray G D).Hom₂ p₁ p₂) :
    let K := G.hom a c
    @Eq (K.Hom2
          (K.comp₁ (s2TransportHom K (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂) (G.whiskerL₂ (D.eval q₂) α))
                   (s2TransportHom K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (G.whiskerR₂ β (D.eval p₁))))
          (K.comp₁ (s2TransportHom K (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂) (G.whiskerR₂ β (D.eval p₂)))
                   (s2TransportHom K (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (G.whiskerL₂ (D.eval q₁) α))))
      ((pullbackGray G D).interInv β α)
      (K.vcomp (K.eqToHom₂ (s2TransportHom_comp₁ K (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂)
          (G.whiskerR₂ β (D.eval p₂)) (G.whiskerL₂ (D.eval q₁) α)).symm)
        (K.vcomp (s2TransportHom2 K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.interInv β α))
          (K.eqToHom₂ (s2TransportHom_comp₁ K (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂)
            (G.whiskerL₂ (D.eval q₂) α) (G.whiskerR₂ β (D.eval p₁)))))) := by
  intro K
  dsimp only [pullbackGray]
  generalize h00 : D.eval_comp q₁ p₁ = e00
  generalize h01 : D.eval_comp q₁ p₂ = e01
  generalize h10 : D.eval_comp q₂ p₁ = e10
  generalize h11 : D.eval_comp q₂ p₂ = e11
  clear h00 h01 h10 h11
  generalize D.eval (D.comp₁ q₁ p₁) = gf at e00 ⊢
  generalize D.eval (D.comp₁ q₁ p₂) = gf' at e01 ⊢
  generalize D.eval (D.comp₁ q₂ p₁) = g'f at e10 ⊢
  generalize D.eval (D.comp₁ q₂ p₂) = g'f' at e11 ⊢
  subst e00; subst e01; subst e10; subst e11
  change G.interInv β α = K.vcomp (K.id₂ _) (K.vcomp (G.interInv β α) (K.id₂ _))
  rw [K.id_vcomp, K.vcomp_id]

set_option maxHeartbeats 400000 in
theorem st_interInv_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {p₁ p₂ : (st T).Hom₁ a b}
    (β : ((st T).hom b c).Hom q₁ q₂) (α : ((st T).hom a b).Hom p₁ p₂)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq ((((st T).interInv β α).app z).app x)
      ((β.1.app z).natInv ((α.1.app z).app x)) := by
  let G := diagramGray (gpsDiagData T)
  let D := gpsPullbackData T
  let hL := (s2TransportHom_comp₁ (G.hom a c)
    (D.eval_comp q₁ p₁) (D.eval_comp q₁ p₂) (D.eval_comp q₂ p₂)
    (G.whiskerR₂ β.1 (D.eval p₂)) (G.whiskerL₂ (D.eval q₁) α.1)).symm
  let hR := s2TransportHom_comp₁ (G.hom a c)
    (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₁) (D.eval_comp q₂ p₂)
    (G.whiskerL₂ (D.eval q₂) α.1) (G.whiskerR₂ β.1 (D.eval p₁))
  let M := s2TransportHom2 (G.hom a c) (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂) (G.interInv β.1 α.1)
  have hEq : ((st T).interInv β α) =
      (G.hom a c).vcomp ((G.hom a c).eqToHom₂ hL)
        ((G.hom a c).vcomp M ((G.hom a c).eqToHom₂ hR)) :=
    pullbackGray_interInv_eq_fwd G D β.1 α.1
  refine (heq_of_eq (congrArg (fun m : Diag3Cell _ _ => (m.app z).app x) hEq)).trans ?_
  refine (diag_vcomp_eqToHom₂_left_app_heq T hL ((G.hom a c).vcomp M ((G.hom a c).eqToHom₂ hR)) z x).trans ?_
  refine (diag_vcomp_eqToHom₂_right_app_heq T M hR z x).trans ?_
  exact s2TransportHom2_app_app_heq T (D.eval_comp q₁ p₁) (D.eval_comp q₂ p₂)
    (G.interInv β.1 α.1) z x

theorem st_whiskerR₂_id_right (T : GPSTricategory) {a b : T.Obj}
    {f₁ f₂ : T.Hom₁ a b} (β : (st T).Hom₂ (.cons f₁ .nil) (.cons f₂ .nil)) :
    (st T).whiskerR₂ β ((st T).id₁ a) = β := by
  let C := (st T).hom a b
  have h := (st T).whiskerR_id₂ β
  change C.comp₁ (C.id₁ (.cons f₂ .nil)) ((st T).whiskerR₂ β ((st T).id₁ a)) =
    C.comp₁ β (C.id₁ (.cons f₁ .nil)) at h
  exact (C.id_comp₁ _).symm.trans (h.trans (C.comp₁_id _))

theorem strictifyMap_idInv_app {A B : Bicategory} (P : Pseudofunctor A B)
    {x : A.Obj} {k : A.Hom x x} (d : A.Hom2 k (A.id₁ x)) :
    let d' : (strictifyBicat A).Hom2 (.cons k .nil) .nil :=
      A.vcomp (A.leftUnitorHom (A.id₁ x)) (A.hcomp d (A.id₂ (A.id₁ x)))
    let d'' : (strictifyBicat B).Hom2 (.cons (P.mapHom k) .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (P.mapObj x)))
        (B.hcomp (B.vcomp (P.mapIdInv x) (P.mapHom2 d)) (B.id₂ (B.id₁ (P.mapObj x))))
    (strictifyMap P).mapHom2 d' = d'' := by
  intro d' d''
  have hd' : d' = A.vcomp d (A.rightUnitorHom k) := by
    dsimp only [d']
    rw [A.leftUnitor_id_eq_rightUnitor_id x, ← A.rightUnitor_natural]
  have hd'' : d'' = B.vcomp (B.vcomp (P.mapIdInv x) (P.mapHom2 d)) (B.rightUnitorHom (P.mapHom k)) := by
    dsimp only [d'']
    rw [B.leftUnitor_id_eq_rightUnitor_id (P.mapObj x), ← B.rightUnitor_natural]
  change B.vcomp (P.mapIdInv x)
    (B.vcomp (P.mapHom2 d')
      (B.vcomp (P.mapCompHom k (A.id₁ x)) (B.hcomp (B.id₂ (P.mapHom k)) (P.mapIdHom x)))) = d''
  rw [hd', P.map_vcomp, B.vcomp_assoc (P.mapHom2 d), P.map_rightUnitor k,
      ← B.vcomp_assoc (P.mapIdInv x), hd'']

theorem strictifyBicat_hcomp_lift21_id (B : Bicategory) {x0 x2 x3 x4 : B.Obj}
    {u : B.Hom x3 x4} {v : B.Hom x2 x3} {w : B.Hom x2 x4}
    (m : B.Hom2 (B.comp₁ u v) w) (q : BicatPath1 B x0 x2) :
    (strictifyBicat B).hcomp (lift21 B m) ((strictifyBicat B).id₂ q) =
      B.vcomp (B.hcomp m (B.id₂ q.eval₁)) (B.assocInv u v q.eval₁) := by
  change B.vcomp (B.vcomp (B.hcomp (B.id₂ w) (B.leftUnitorHom q.eval₁)) (B.assocHom w (B.id₁ x2) q.eval₁))
    (B.vcomp (B.hcomp (B.vcomp (B.hcomp m (B.id₂ (B.id₁ x2))) (B.assocInv u v (B.id₁ x2))) (B.id₂ q.eval₁))
      (B.vcomp (B.assocInv u (B.comp₁ v (B.id₁ x2)) q.eval₁)
        (B.hcomp (B.id₂ u) (B.vcomp (B.assocInv v (B.id₁ x2) q.eval₁) (B.hcomp (B.id₂ v) (B.leftUnitorInv q.eval₁)))))) = _
  have hsplit : B.hcomp (B.vcomp (B.hcomp m (B.id₂ (B.id₁ x2))) (B.assocInv u v (B.id₁ x2))) (B.id₂ q.eval₁) =
      B.vcomp (B.hcomp (B.hcomp m (B.id₂ (B.id₁ x2))) (B.id₂ q.eval₁))
        (B.hcomp (B.assocInv u v (B.id₁ x2)) (B.id₂ q.eval₁)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hsplit]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocHom w (B.id₁ x2) q.eval₁),
      ← B.assoc_natural m (B.id₂ (B.id₁ x2)) (B.id₂ q.eval₁),
      B.hcomp_id (B.id₁ x2) q.eval₁,
      B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ w) (B.leftUnitorHom q.eval₁)),
      B.interchange, B.id_vcomp, B.vcomp_id]
  have hSwapM : B.hcomp m (B.leftUnitorHom q.eval₁) =
      B.vcomp (B.hcomp m (B.id₂ q.eval₁)) (B.hcomp (B.id₂ (B.comp₁ u v)) (B.leftUnitorHom q.eval₁)) := by
    rw [B.interchange, B.vcomp_id, B.id_vcomp]
  rw [hSwapM, B.vcomp_assoc]
  apply congrArg (B.vcomp (B.hcomp m (B.id₂ q.eval₁)))
  have hPent :
      B.vcomp (B.assocHom (B.comp₁ u v) (B.id₁ x2) q.eval₁)
        (B.vcomp (B.hcomp (B.assocInv u v (B.id₁ x2)) (B.id₂ q.eval₁))
          (B.assocInv u (B.comp₁ v (B.id₁ x2)) q.eval₁)) =
      B.vcomp (B.assocInv u v (B.comp₁ (B.id₁ x2) q.eval₁))
        (B.hcomp (B.id₂ u) (B.assocHom v (B.id₁ x2) q.eval₁)) := by
    apply bicat_cancel_left_inv B (B.assocInv u v (B.comp₁ (B.id₁ x2) q.eval₁))
      (B.assocHom u v (B.comp₁ (B.id₁ x2) q.eval₁)) (B.assoc_inv_hom _ _ _)
    rw [← B.vcomp_assoc (B.assocHom u v (B.comp₁ (B.id₁ x2) q.eval₁)) (B.assocInv u v _),
        B.assoc_hom_inv, B.id_vcomp,
        ← B.vcomp_assoc (B.assocHom u v _), ← B.pentagon u v (B.id₁ x2) q.eval₁,
        B.vcomp_assoc, B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (B.assocHom u v (B.id₁ x2)) _),
        B.interchange, B.assoc_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        B.assoc_hom_inv, B.vcomp_id]
  rw [← B.vcomp_assoc (B.hcomp (B.assocInv u v (B.id₁ x2)) (B.id₂ q.eval₁)) (B.assocInv u (B.comp₁ v (B.id₁ x2)) q.eval₁),
      ← B.vcomp_assoc (B.assocHom (B.comp₁ u v) (B.id₁ x2) q.eval₁),
      hPent, B.vcomp_assoc,
      B.interchange, B.id_vcomp, ← B.vcomp_assoc (B.assocHom v (B.id₁ x2) q.eval₁),
      B.assoc_hom_inv, B.id_vcomp,
      ← B.assocInv_natural (B.id₂ u) (B.id₂ v) (B.leftUnitorInv q.eval₁),
      B.hcomp_id u v, ← B.vcomp_assoc, B.interchange, B.id_vcomp,
      B.leftUnitor_hom_inv, B.hcomp_id, B.id_vcomp]

theorem r4_conj_hcomp_lift21_id2 (B : Bicategory) {x0 x1 x2 x3 x4 : B.Obj}
    {u : B.Hom x3 x4} {v : B.Hom x2 x3} {w : B.Hom x2 x4}
    (m : B.Hom2 (B.comp₁ u v) w) (a : B.Hom x1 x2) (b : B.Hom x0 x1) :
    B.vcomp (r3Hom B w a b)
      (B.vcomp ((strictifyBicat B).hcomp (lift21 B m) ((strictifyBicat B).id₂ (.cons a (.cons b .nil))))
        (r4Inv B u v a b)) =
      B.vcomp (B.hcomp m (B.id₂ (B.comp₁ a b))) (B.assocInv u v (B.comp₁ a b)) := by
  rw [strictifyBicat_hcomp_lift21_id B m (.cons a (.cons b .nil))]
  change B.vcomp (B.hcomp (B.id₂ w) (r2Hom B a b))
    (B.vcomp (B.vcomp (B.hcomp m (B.id₂ (B.comp₁ a (B.comp₁ b (B.id₁ x0)))))
        (B.assocInv u v (B.comp₁ a (B.comp₁ b (B.id₁ x0)))))
      (B.hcomp (B.id₂ u) (B.hcomp (B.id₂ v) (r2Inv B a b)))) = _
  rw [B.vcomp_assoc (B.hcomp m _),
      ← B.assocInv_natural (B.id₂ u) (B.id₂ v) (r2Inv B a b),
      B.hcomp_id u v,
      ← B.vcomp_assoc (B.hcomp m _), ← B.vcomp_assoc (B.hcomp (B.id₂ w) _),
      B.interchange, B.id_vcomp, B.vcomp_id,
      B.interchange, B.id_vcomp, r2_hom_inv B a b]

theorem r4_conj_hcomp_id_idInvR (B : Bicategory) {x y z w : B.Obj}
    (u : B.Hom z w) (e : B.Hom y z) {k : B.Hom y y} (v₁ : B.Hom x y)
    (d : B.Hom2 k (B.id₁ y)) :
    let d' : (strictifyBicat B).Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ y)) (B.hcomp d (B.id₂ (B.id₁ y)))
    B.vcomp (r3Hom B u e v₁)
      (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons u .nil))
        ((strictifyBicat B).hcomp
          ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) d')
          ((strictifyBicat B).id₂ (.cons v₁ .nil))))
        (r4Inv B u e k v₁)) =
      B.hcomp (B.id₂ u)
        (B.vcomp
          (B.hcomp (B.vcomp (B.rightUnitorHom e) (B.hcomp (B.id₂ e) d)) (B.id₂ v₁))
          (B.assocInv e k v₁)) := by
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
  let inner2 : (strictifyBicat B).Hom2 (.cons e (.cons k (.cons v₁ .nil))) (.cons e (.cons v₁ .nil)) :=
    B.hcomp (B.id₂ e) inner1
  have hid_e : (strictifyBicat B).id₂ (.cons e .nil) = lift1 B (B.id₂ e) :=
    (B.hcomp_id e (B.id₁ y)).symm
  have hcons_e : (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) inner1 = inner2 := by
    rw [hid_e]
    exact strictifyBicat_hcomp_cons1_left B (B.id₂ e) inner1
  change B.vcomp (r3Hom B u e v₁)
    (B.vcomp ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons u .nil))
      ((strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) inner1))
      (r4Inv B u e k v₁)) = _
  rw [hcons_e]
  have hid_u : (strictifyBicat B).id₂ (.cons u .nil) = lift1 B (B.id₂ u) :=
    (B.hcomp_id u (B.id₁ z)).symm
  have hcons_u : (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons u .nil)) inner2 =
      B.hcomp (B.id₂ u) inner2 := by
    rw [hid_u]
    exact strictifyBicat_hcomp_cons1_left B (B.id₂ u) inner2
  rw [hcons_u]
  dsimp only [inner2, inner1]
  change B.vcomp (B.hcomp (B.id₂ u) (r2Hom B e v₁))
    (B.vcomp (B.hcomp (B.id₂ u) _) (B.hcomp (B.id₂ u) (r3Inv B e k v₁))) = _
  rw [B.interchange, B.interchange, B.id_vcomp, B.id_vcomp]
  apply congrArg (B.hcomp (B.id₂ u))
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

end DeltaHelpers

section DeltaFwd

/-- Raw source 2-cell in `diagramGray (gpsDiagData T)` for `δFwd`:
`(y₁ T f ◁ lUnitRaw T a) • binCompRaw T f (T.id₁ a)`, transported to codomain `y₁ T f`. -/
def δFwdRawSrc (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag2Cell (y₁ T (T.comp₁ f (T.id₁ a))) (y₁ T f) :=
  s2TransportHom ((diagramGray (gpsDiagData T)).hom a b)
    rfl (Diag1Cell.comp_id (y₁ T f)).symm
    ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a)))

/-- Relating `(gpsCompL₂ T z a b (T.rightUnitor₂ f)).natHom α` to `T.muTgtNat (T.id₂ f) α`
precomposed with `gpsBinSrcIsoHom T z f (T.id₁ a) α`. -/
private theorem gpsCompL2_natHom_rightUnitor (T : GPSTricategory) (z a b : T.Obj)
    (f : T.Hom₁ a b) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (gpsCompL₂ T z a b (T.rightUnitor₂ f)).natHom α =
      (T.hom z b).vcomp (T.muTgtNat (T.id₂ f) α)
        ((T.hom z b).hcomp ((T.hom z b).id₂ (T.muTgt f y))
          (gpsBinSrcIsoHom T z f (T.id₁ a) α)) := by
  let B := T.hom z b
  let Ba := T.hom a b
  let Bz := T.hom z a
  have hId : Ba.vcomp (T.rightUnitorNat (T.id₂ f))
      (Ba.hcomp (Ba.id₂ (T.rightUnitor₂ f)) ((T.comp a a b).mapIdHom (f, T.id₁ a))) =
      Ba.vcomp (Ba.leftUnitorInv (T.rightUnitor₂ f)) (Ba.rightUnitorHom (T.rightUnitor₂ f)) := by
    have h0 := (T.rightUnitor a b).toFun.nat_id f
    have h1 : Ba.vcomp (T.rightUnitorNat (T.id₂ f))
        (Ba.hcomp (Ba.id₂ (T.rightUnitor₂ f)) ((T.comp a a b).mapIdHom (f, T.id₁ a))) =
        Ba.vcomp ((T.rightUnitor a b).toFun.natHom (T.id₂ f))
          (Ba.hcomp (Ba.id₂ (T.rightUnitor₂ f))
            (Ba.vcomp (T.comp₃ (Ba.id₂ (T.id₂ f)) ((T.unit a).mapIdHom ()))
              ((T.comp a a b).mapIdHom (f, T.id₁ a)))) := by
      dsimp only [GPSTricategoryData.rightUnitorNat, GPSTricategoryData.vcomp₃,
        GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
      rw [Ba.vcomp_assoc, Ba.interchange, Ba.id_vcomp]
    rw [h1]
    have hMapId :
        (((T.comp a a b).comp
            (((Pseudofunctor.id (T.hom a b)).prod (T.unit a)).comp
              (Pseudofunctor.rightUnitInsert (T.hom a b)))).mapIdHom f) =
        Ba.vcomp (T.comp₃ (Ba.id₂ (T.id₂ f)) ((T.unit a).mapIdHom ()))
          ((T.comp a a b).mapIdHom (f, T.id₁ a)) := by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
        Pseudofunctor.rightUnitInsert, GPSTricategoryData.comp₃]
      rw [(T.unit a).map_id₂, (T.hom a a).id_vcomp, Ba.id_vcomp]
    rw [← hMapId]
    have h' := h0.symm
    dsimp only [Pseudofunctor.id] at h'
    rw [(T.hom a b).hcomp_id] at h'
    exact h'.trans ((T.hom a b).id_vcomp _)
  dsimp only [gpsCompL₂, psNatWhiskerL, fixLeft₂, GPSTricategoryData.muTgtNat,
    GPSTricategoryData.comp2NatR, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃, GPSTricategoryData.muTgt, gpsBinSrcIsoHom]
  rw [(T.hom z b).vcomp_assoc]
  refine congrArg ((T.hom z b).vcomp _) ?_
  let P := (T.hom a b).prod (T.hom z a)
  let g₀ : P.Hom (T.comp₁ f (T.id₁ a), y) (f, y) := (T.rightUnitor₂ f, T.id₂ y)
  let f₁₀ : P.Hom (T.comp₁ f (T.id₁ a), x) (T.comp₁ f (T.id₁ a), y) := (T.id₂ (T.comp₁ f (T.id₁ a)), α)
  let f₂₀ : P.Hom (T.comp₁ f (T.id₁ a), x) (T.comp₁ f (T.id₁ a), y) := (T.comp₂ (T.id₂ f) (T.id₂ (T.id₁ a)), α)
  have hNat := (T.comp z a b).mapComp_natural (P.id₂ g₀)
    (((T.comp a a b).mapIdHom (f, T.id₁ a), (T.hom z a).id₂ α) : P.Hom2 f₁₀ f₂₀)
  have hIdR : (T.comp z a b).mapHom2 (P.id₂ g₀) = B.id₂ ((T.comp z a b).mapHom g₀) :=
    (T.comp z a b).map_id₂ g₀
  rw [hIdR] at hNat
  erw [B.vcomp_assoc ((T.comp z a b).mapHom2 _), ← hNat, ← B.vcomp_assoc ((T.comp z a b).mapHom2 _),
       ← (T.comp z a b).map_vcomp]
  refine congrArg (fun t => B.vcomp ((T.comp z a b).mapHom2 t) _) ?_
  refine Prod.ext ?_ ?_
  · exact hId.symm
  · change Bz.vcomp (Bz.rightUnitorInv α) (Bz.leftUnitorHom α) =
      Bz.vcomp (Bz.vcomp (Bz.rightUnitorInv α) (Bz.leftUnitorHom α)) (Bz.hcomp (Bz.id₂ (T.id₂ y)) (Bz.id₂ α))
    rw [Bz.hcomp_id, Bz.vcomp_id]

/-- Untransported pointwise modification at `z` for `δFwd`. -/
private def δFwdRawApp0 (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod
      ((((lUnitRaw T a).app z).whiskerL ((y₁ T f).app z)).vcomp ((binCompRaw T f (T.id₁ a)).app z))
      ((y₂ T (T.rightUnitor₂ f)).app z) :=
  Strict2Mod.mkBicatPath
    (fun x => lift21 (T.hom z b) (T.muHom f x))
    (fun {x y} α => by
      let S := strictifyBicat (T.hom z b)
      let B := T.hom z b
      let sIso : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α)
                        (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ (T.id₁ a))) α) :=
        gpsBinSrcIsoHom T z f (T.id₁ a) α
      have hTgt :
          ((y₂ T (T.rightUnitor₂ f)).app z).natHom (.cons α .nil) =
          lift2 B ((gpsCompL₂ T z a b (T.rightUnitor₂ f)).natHom α) :=
        strictifyPsNat_natHom_single (gpsCompL₂ T z a b (T.rightUnitor₂ f)) α
      have hLU_L :
          (((lUnitRaw T a).app z).whiskerL ((y₁ T f).app z)).natHom (.cons α .nil) =
          lift2 B (T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ y) (T.id₂ f)
            (T.comp₂ (T.id₂ (T.id₁ a)) α) α (T.leftUnitorNat α)) := by
        dsimp only [Strict2PsNat.whiskerL]
        have hLU := lUnitApp_natHom_single T a z α
        have hMap := strictifyMap_gpsCompL_lift2 T (z := z) f
          (T.leftUnitor₂ x) (T.leftUnitor₂ y) (T.comp₂ (T.id₂ (T.id₁ a)) α) α (T.leftUnitorNat α)
        erw [s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S, S.id_vcomp, S.vcomp_id]
        change ((strictifyMap (gpsCompL T z a b f)).mapHom2 ((lUnitApp T a z).natHom (.cons α .nil))) = _
        rw [hLU]
        exact hMap
      have hSrc :
          ((((lUnitRaw T a).app z).whiskerL ((y₁ T f).app z)).vcomp ((binCompRaw T f (T.id₁ a)).app z)).natHom (.cons α .nil) =
          (S.vcomp
            (S.hcomp (lift2 B (T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ y) (T.id₂ f)
                (T.comp₂ (T.id₂ (T.id₁ a)) α) α (T.leftUnitorNat α)))
              (S.id₂ (.cons (T.assoc₂ f (T.id₁ a) x) .nil)))
            (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)) .nil))
              (lift2 B ((gpsBinAssocPsNat T z f (T.id₁ a)).natHom α))) :
            S.Hom2
              (.cons (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)) (.cons (T.assoc₂ f (T.id₁ a) y)
                (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α) .nil)))
              (.cons (T.comp₂ (T.id₂ f) α) (.cons (T.comp₂ (T.id₂ f) (T.leftUnitor₂ x))
                (.cons (T.assoc₂ f (T.id₁ a) x) .nil)))) := by
        rw [s2_psnat_vcomp_natHom (((lUnitRaw T a).app z).whiskerL ((y₁ T f).app z))
            ((binCompRaw T f (T.id₁ a)).app z) (.cons α .nil)]
        have hBC := binCompApp_natHom_single T f (T.id₁ a) z α
        erw [hLU_L, hBC, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S, s2_eqToHom₂_id_fwd S,
            S.vcomp_id, S.id_vcomp, S.id_vcomp]
        rfl
      have hBicat :
          B.vcomp ((gpsCompL₂ T z a b (T.rightUnitor₂ f)).natHom α)
            (B.hcomp (T.muHom f y) (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α))) =
          B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) α)) (T.muHom f x))
            (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) α) (T.comp₂ (T.id₂ f) (T.leftUnitor₂ x)) (T.assoc₂ f (T.id₁ a) x))
              (B.vcomp (B.hcomp (T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ y) (T.id₂ f)
                  (T.comp₂ (T.id₂ (T.id₁ a)) α) α (T.leftUnitorNat α)) (B.id₂ (T.assoc₂ f (T.id₁ a) x)))
                (B.vcomp (B.assocInv (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.id₁ a)) α)) (T.assoc₂ f (T.id₁ a) x))
                  (B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y))) ((gpsBinAssocPsNat T z f (T.id₁ a)).natHom α))
                    (B.assocHom (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)) (T.assoc₂ f (T.id₁ a) y) (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α)))))) := by
        let natRU : B.Hom2 (B.comp₁ (T.muTgt f y) (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α))
                           (B.comp₁ (T.comp₂ (T.id₂ f) α) (T.muTgt f x)) :=
          (gpsCompL₂ T z a b (T.rightUnitor₂ f)).natHom α
        let natBin : B.Hom2 (B.comp₁ (T.assoc₂ f (T.id₁ a) y) (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α))
                            (B.comp₁ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.id₁ a)) α)) (T.assoc₂ f (T.id₁ a) x)) :=
          (gpsBinAssocPsNat T z f (T.id₁ a)).natHom α
        have hRU_nat : natRU =
            B.vcomp (T.muTgtNat (T.id₂ f) α) (B.hcomp (B.id₂ (T.muTgt f y)) sIso) :=
          gpsCompL2_natHom_rightUnitor T z a b f α
        have hSwap : B.vcomp (B.hcomp (B.id₂ (T.muTgt f y)) sIso)
            (B.hcomp (T.muHom f y) (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α))) =
            B.vcomp (B.hcomp (T.muHom f y) (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ (T.id₁ a))) α)))
              (B.hcomp (B.id₂ (T.muSrc f y)) sIso) := by
          rw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]
        have hMuNat : B.vcomp (T.muTgtNat (T.id₂ f) α)
            (B.hcomp (T.muHom f y) (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ (T.id₁ a))) α))) =
            B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) α)) (T.muHom f x))
              (T.muSrcNat (T.id₂ f) α) :=
          (T.mu_nat (T.id₂ f) α).symm
        have hNatBin : natBin =
            B.vcomp ((T.assoc z a a b).toFun.natHom (a := ((f, T.id₁ a), x)) (b := ((f, T.id₁ a), y)) ((T.id₂ f, T.id₂ (T.id₁ a)), α))
              (B.hcomp (B.id₂ (T.assoc₂ f (T.id₁ a) y)) sIso) := rfl
        change B.vcomp natRU (B.hcomp (T.muHom f y) (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α))) =
          B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) α)) (T.muHom f x))
            (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) α) (T.comp₂ (T.id₂ f) (T.leftUnitor₂ x)) (T.assoc₂ f (T.id₁ a) x))
              (B.vcomp (B.hcomp (T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ y) (T.id₂ f)
                  (T.comp₂ (T.id₂ (T.id₁ a)) α) α (T.leftUnitorNat α)) (B.id₂ (T.assoc₂ f (T.id₁ a) x)))
                (B.vcomp (B.assocInv (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.id₁ a)) α)) (T.assoc₂ f (T.id₁ a) x))
                  (B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y))) natBin)
                    (B.assocHom (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)) (T.assoc₂ f (T.id₁ a) y) (T.comp₂ (T.id₂ (T.comp₁ f (T.id₁ a))) α))))))
        rw [hRU_nat, B.vcomp_assoc, hSwap, ← B.vcomp_assoc, hMuNat, hNatBin]
        dsimp only [GPSTricategoryData.muSrcNat, GPSTricategoryData.muSrc,
          GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
        dsimp only [B]
        simp only [(T.hom z b).vcomp_assoc]
        refine congrArg ((T.hom z b).vcomp _) (congrArg ((T.hom z b).vcomp _) (congrArg ((T.hom z b).vcomp _) (congrArg ((T.hom z b).vcomp _) ?_)))
        have hDist :
            B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)))
              (B.vcomp ((T.assoc z a a b).toFun.natHom (a := ((f, T.id₁ a), x)) (b := ((f, T.id₁ a), y)) ((T.id₂ f, T.id₂ (T.id₁ a)), α))
                (B.hcomp (B.id₂ (T.assoc₂ f (T.id₁ a) y)) sIso)) =
            B.vcomp
              (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)))
                ((T.assoc z a a b).toFun.natHom (a := ((f, T.id₁ a), x)) (b := ((f, T.id₁ a), y)) ((T.id₂ f, T.id₂ (T.id₁ a)), α)))
              (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)))
                (B.hcomp (B.id₂ (T.assoc₂ f (T.id₁ a) y)) sIso)) :=
          ((B.interchange (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y))) (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y)))
              ((T.assoc z a a b).toFun.natHom (a := ((f, T.id₁ a), x)) (b := ((f, T.id₁ a), y)) ((T.id₂ f, T.id₂ (T.id₁ a)), α))
              (B.hcomp (B.id₂ (T.assoc₂ f (T.id₁ a) y)) sIso)).trans
            (congrArg (fun u => B.hcomp u _) (B.id_vcomp _))).symm
        rw [hDist, B.vcomp_assoc]
        have hAN := (B.assoc_natural (B.id₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ y))) (B.id₂ (T.assoc₂ f (T.id₁ a) y)) sIso).symm
        rw [B.hcomp_id] at hAN
        exact congrArg (B.vcomp _) hAN
      have hMain := s2_lift21_nat_of_bicat B (T.muHom f x) (T.muHom f y)
        ((gpsCompL₂ T z a b (T.rightUnitor₂ f)).natHom α)
        ((gpsBinAssocPsNat T z f (T.id₁ a)).natHom α)
        (T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ y) (T.id₂ f)
          (T.comp₂ (T.id₂ (T.id₁ a)) α) α (T.leftUnitorNat α))
        hBicat
      erw [hTgt, hSrc]
      exact hMain)

/-- Pointwise modification `(δFwdRaw T f).app z : (δFwdRawSrc T f).app z ⇛ (y₂ T (T.rightUnitor₂ f)).app z`. -/
def δFwdRawApp (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((δFwdRawSrc T f).app z) ((y₂ T (T.rightUnitor₂ f)).app z) :=
  s2Mod_of_srcEq
    (diag2_transportR_app_eq (Diag1Cell.comp_id (y₁ T f)).symm
      ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))) z rfl)
    (δFwdRawApp0 T f z)

private theorem δFwd_m1_hom_inv (T : GPSTricategory) {z' z a b : T.Obj}
    (f : T.Hom₁ a b) (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    (T.hom z' b).vcomp
      ((T.hom z' b).vcomp (T.comp₃ (T.id₃ (T.id₂ f)) (T.lamHom x k))
        (T.comp2L_merge f (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k)))
      ((T.hom z' b).vcomp (T.comp2L_split f (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k))
        (T.comp₃ (T.id₃ (T.id₂ f)) (T.lamInv x k))) =
    (T.hom z' b).id₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.leftUnitor₂ x) (T.id₂ k))) := by
  dsimp only [GPSTricategoryPre.comp2L_merge, GPSTricategoryPre.comp2L_split,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  simp only [(T.hom z' b).vcomp_assoc]
  rw [← (T.hom z' b).vcomp_assoc ((T.comp z' a b).mapCompHom _ _),
      (T.comp z' a b).mapComp_hom_inv, (T.hom z' b).id_vcomp,
      ← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp]
  have hP : ((T.hom a b).vcomp ((T.hom a b).id₂ (T.id₂ f))
        ((T.hom a b).vcomp ((T.hom a b).leftUnitorHom (T.id₂ f))
          ((T.hom a b).vcomp ((T.hom a b).leftUnitorInv (T.id₂ f)) ((T.hom a b).id₂ (T.id₂ f)))),
      (T.hom z' a).vcomp (T.lamHom x k)
        ((T.hom z' a).vcomp ((T.hom z' a).id₂ (T.lamSrc x k))
          ((T.hom z' a).vcomp ((T.hom z' a).id₂ (T.lamSrc x k)) (T.lamInv x k)))) =
      ((T.hom a b).id₂ (T.id₂ f), (T.hom z' a).id₂ (T.lamTgt x k)) := by
    apply Prod.ext
    · rw [(T.hom a b).id_vcomp, (T.hom a b).vcomp_id, (T.hom a b).leftUnitor_hom_inv]
    · rw [(T.hom z' a).id_vcomp, (T.hom z' a).id_vcomp]
      exact T.lam_hom_inv x k
  exact (congrArg (T.comp z' a b).mapHom2 hP).trans ((T.comp z' a b).map_id₂ _)

set_option maxHeartbeats 1600000 in
/-- Raw 3-cell `δFwdRaw T f : δFwdRawSrc T f ⇛ y₂ T (T.rightUnitor₂ f)` in `diagramGray (gpsDiagData T)`,
with perturbation coherence proved from `T.ta3_midNorm`. -/
def δFwdRaw (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (δFwdRawSrc T f) (y₂ T (T.rightUnitor₂ f)) :=
  diag3_of_transportSrc (Diag1Cell.comp_id (y₁ T f)).symm
    ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a)))
    (y₂ T (T.rightUnitor₂ f))
    (δFwdRawApp T f)
    (fun {z' z} k x => by
      let S := strictifyBicat (T.hom z' b)
      let B := T.hom z' b
      let u1 := T.comp₂ (T.id₂ f) (T.leftUnitor₂ (T.comp₁ x k))
      let u2 := T.comp₂ (T.id₂ f) (T.assoc₂ (T.id₁ a) x k)
      let u3 := T.assoc₂ f (T.comp₁ (T.id₁ a) x) k
      let u4 := T.comp₂ (T.assoc₂ f (T.id₁ a) x) (T.id₂ k)
      let v1 := T.assoc₂ f x k
      let v2 := T.comp₂ (T.comp₂ (T.rightUnitor₂ f) (T.id₂ x)) (T.id₂ k)
      let w1 := T.comp₂ (T.id₂ f) (T.comp₂ (T.leftUnitor₂ x) (T.id₂ k))
      let a1 := T.assoc₂ f (T.id₁ a) (T.comp₁ x k)
      let a2 := T.assoc₂ (T.comp₁ f (T.id₁ a)) x k
      let rTgt := T.comp₂ (T.rightUnitor₂ f) (T.id₂ (T.comp₁ x k))
      let t1 := T.comp₂ (T.comp₂ (T.id₂ f) (T.leftUnitor₂ x)) (T.id₂ k)
      let m1 : B.Hom2 (B.comp₁ u1 u2) w1 :=
        B.vcomp (T.comp₃ (T.id₃ (T.id₂ f)) (T.lamHom x k))
          (T.comp2L_merge f (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k))
      let m1Inv : B.Hom2 w1 (B.comp₁ u1 u2) :=
        B.vcomp (T.comp2L_split f (T.leftUnitor₂ (T.comp₁ x k)) (T.assoc₂ (T.id₁ a) x k))
          (T.comp₃ (T.id₃ (T.id₂ f)) (T.lamInv x k))
      let m3 : B.Hom2 (B.comp₁ t1 u4) v2 :=
        B.vcomp (T.comp₃ (T.muHom f x) (T.id₃ (T.id₂ k)))
          (T.comp2R_merge (T.comp₂ (T.id₂ f) (T.leftUnitor₂ x)) (T.assoc₂ f (T.id₁ a) x) k)
      let p1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons u1 (.cons a1 (.cons a2 .nil))) :=
        S.hcomp (S.id₂ (.cons u1 .nil)) (lift32 B (T.pentHom f (T.id₁ a) x k))
      let p2S : S.Hom2 (.cons u1 (.cons a1 (.cons a2 .nil))) (.cons rTgt (.cons a2 .nil)) :=
        S.hcomp (lift21 B (T.muHom f (T.comp₁ x k))) (S.id₂ (.cons a2 .nil))
      let p3S : S.Hom2 (.cons rTgt (.cons a2 .nil)) (.cons v1 (.cons v2 .nil)) :=
        lift2 B (T.assocNatL (T.rightUnitor₂ f) x k)
      let r1S : S.Hom2 (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) (.cons w1 (.cons u3 (.cons u4 .nil))) :=
        S.hcomp (lift21 B m1) (S.id₂ (.cons u3 (.cons u4 .nil)))
      let r2S : S.Hom2 (.cons w1 (.cons u3 (.cons u4 .nil))) (.cons v1 (.cons t1 (.cons u4 .nil))) :=
        S.hcomp (lift2 B (T.assocNatM f (T.leftUnitor₂ x) k)) (S.id₂ (.cons u4 .nil))
      let r3S : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons v1 (.cons v2 .nil)) :=
        S.hcomp (S.id₂ (.cons v1 .nil)) (lift21 B m3)
      have hLHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
          T.ta3LHS f x k := by
        have hp3 := r2_conj_lift2 B (T.assocNatL (T.rightUnitor₂ f) x k)
        have hp2 := r2_conj_hcomp_lift21_id B (T.muHom f (T.comp₁ x k)) a2
        have hp1 := r4_conj_hcomp_id_lift32 B u1 (T.pentHom f (T.id₁ a) x k)
        change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) = _
        calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp p3S (B.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4))
            = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp p3S (r2Inv B rTgt a2)))
                (B.vcomp (B.vcomp (r2Hom B rTgt a2) (B.vcomp p2S (r3Inv B u1 a1 a2)))
                  (B.vcomp (r3Hom B u1 a1 a2) (B.vcomp p1S (r4Inv B u1 u2 u3 u4)))) := by
              simp only [B.vcomp_assoc]
              rw [← B.vcomp_assoc (r2Inv B rTgt a2), r2_inv_hom, B.id_vcomp,
                  ← B.vcomp_assoc (r3Inv B u1 a1 a2), r3_inv_hom, B.id_vcomp]
          _ = T.ta3LHS f x k := by erw [hp3, hp2, hp1]; rfl
      have hRHS_conj : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) =
          T.ta3RHS f x k := by
        have hr3 := r2_conj_hcomp_id_lift21 B v1 m3
        have hr2 := r3_conj_hcomp_lift2_id B u4 (T.assocNatM f (T.leftUnitor₂ x) k)
        have hr1 := r4_conj_hcomp_lift21_id2 B m1 u3 u4
        change B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) = _
        calc B.vcomp (r2Hom B v1 v2) (B.vcomp (B.vcomp r3S (B.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4))
            = B.vcomp (B.vcomp (r2Hom B v1 v2) (B.vcomp r3S (r3Inv B v1 t1 u4)))
                (B.vcomp (B.vcomp (r3Hom B v1 t1 u4) (B.vcomp r2S (r3Inv B w1 u3 u4)))
                  (B.vcomp (r3Hom B w1 u3 u4) (B.vcomp r1S (r4Inv B u1 u2 u3 u4)))) := by
              simp only [B.vcomp_assoc]
              rw [← B.vcomp_assoc (r3Inv B v1 t1 u4), r3_inv_hom, B.id_vcomp,
                  ← B.vcomp_assoc (r3Inv B w1 u3 u4), r3_inv_hom, B.id_vcomp]
          _ = T.ta3RHS f x k := by erw [hr3, hr2, hr1]; rfl
      have hS_eq : S.vcomp p3S (S.vcomp p2S p1S) = S.vcomp r3S (S.vcomp r2S r1S) := by
        have h0 : B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp p3S (S.vcomp p2S p1S)) (r4Inv B u1 u2 u3 u4)) =
            B.vcomp (r2Hom B v1 v2) (B.vcomp (S.vcomp r3S (S.vcomp r2S r1S)) (r4Inv B u1 u2 u3 u4)) :=
          hLHS_conj.trans ((T.ta3_midNorm f x k).trans hRHS_conj.symm)
        have h1 := congrArg (fun t => B.vcomp (r2Inv B v1 v2) (B.vcomp t (r4Hom B u1 u2 u3 u4))) h0
        simp only [B.vcomp_assoc] at h1
        rw [← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
            ← B.vcomp_assoc (r2Inv B v1 v2), r2_inv_hom, B.id_vcomp,
            r4_inv_hom, B.vcomp_id, B.vcomp_id] at h1
        exact h1
      let p3InvS : S.Hom2 (.cons v1 (.cons v2 .nil)) (.cons rTgt (.cons a2 .nil)) :=
        lift2 B ((y2NatMod T z' z a b (T.rightUnitor₂ f) k).app x)
      let r1InvS : S.Hom2 (.cons w1 (.cons u3 (.cons u4 .nil))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
        S.hcomp (lift12 B m1Inv) (S.id₂ (.cons u3 (.cons u4 .nil)))
      let r2InvS : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons w1 (.cons u3 (.cons u4 .nil))) :=
        S.hcomp (lift2 B ((T.assoc z' z a b).toFun.natHom
          (a := ((f, T.comp₁ (T.id₁ a) x), k)) (b := ((f, x), k)) ((T.id₂ f, T.leftUnitor₂ x), T.id₂ k)))
          (S.id₂ (.cons u4 .nil))
      have hp3_inv : S.vcomp p3InvS p3S = S.id₂ (.cons rTgt (.cons a2 .nil)) :=
        lift2_vcomp_id B (T.assocNatL (T.rightUnitor₂ f) x k)
          ((y2NatMod T z' z a b (T.rightUnitor₂ f) k).app x)
          (y2NatMod_inv_assocNatL T z' z a b (T.rightUnitor₂ f) k x)
      have hm1_hom_inv : B.vcomp m1 m1Inv = B.id₂ w1 := δFwd_m1_hom_inv T f x k
      have hr1_inv : S.vcomp r1S r1InvS = S.id₂ (.cons w1 (.cons u3 (.cons u4 .nil))) := by
        dsimp only [r1S, r1InvS]
        rw [S.interchange, S.id_vcomp, lift21_lift12 B m1 m1Inv hm1_hom_inv, S.hcomp_id]
      have hr2_inv : S.vcomp r2S r2InvS = S.id₂ (.cons v1 (.cons t1 (.cons u4 .nil))) := by
        dsimp only [r2S, r2InvS]
        rw [S.interchange, S.id_vcomp,
            lift2_vcomp_id B _ (T.assocNatM f (T.leftUnitor₂ x) k)
              ((T.assoc z' z a b).toFun.nat_inv_hom
                (a := ((f, T.comp₁ (T.id₁ a) x), k)) (b := ((f, x), k)) ((T.id₂ f, T.leftUnitor₂ x), T.id₂ k)),
            S.hcomp_id]
      have hPert_core : S.vcomp p2S (S.vcomp p1S (S.vcomp r1InvS r2InvS)) = S.vcomp p3InvS r3S := by
        have h1 := congrArg (fun t => S.vcomp p3InvS (S.vcomp t (S.vcomp r1InvS r2InvS))) hS_eq
        simp only [S.vcomp_assoc] at h1
        rw [← S.vcomp_assoc p3InvS p3S, hp3_inv, S.id_vcomp] at h1
        rw [← S.vcomp_assoc r1S r1InvS, hr1_inv, S.id_vcomp,
            hr2_inv, S.vcomp_id] at h1
        exact h1
      have hAppZ_eq := diag2_transportR_app_eq (Diag1Cell.comp_id (y₁ T f)).symm
        ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))) z rfl
      have hAppZ'_eq := diag2_transportR_app_eq (Diag1Cell.comp_id (y₁ T f)).symm
        ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))) z' rfl
      have hSrc1 : (((y₁ T f).nat k).vcomp (((δFwdRawSrc T f).app z).whiskerL ((gpsDiagData T).D b k))).app x =
          .cons v1 (.cons t1 (.cons u4 .nil)) :=
        congrArg (fun m => (((y₁ T f).nat k).vcomp (m.whiskerL ((gpsDiagData T).D b k))).app x) hAppZ_eq
      have hSrc2 : ((((δFwdRawSrc T f).app z').whiskerR ((gpsDiagData T).D a k)).vcomp
          ((y₁ T (T.comp₁ f (T.id₁ a))).nat k)).app x =
          .cons u1 (.cons a1 (.cons a2 .nil)) :=
        congrArg (fun m => ((m.whiskerR ((gpsDiagData T).D a k)).vcomp ((y₁ T (T.comp₁ f (T.id₁ a))).nat k)).app x) hAppZ'_eq
      have hNat0 :
          ((((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))).nat k).app x) =
          S.vcomp p1S (S.vcomp r1InvS r2InvS) := by
        obtain ⟨p1, p2, p3, hV⟩ := diag_vcomp_nat_app (Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)) (binCompRaw T f (T.id₁ a)) k x
        obtain ⟨q1, q2, q3, hW⟩ := diag_whiskerL_nat_app (y₁ T f) (lUnitRaw T a) k x
        let w1S : S.Hom2 (.cons w1 (.cons u3 .nil)) (.cons u1 (.cons u2 (.cons u3 .nil))) :=
          S.hcomp (((y₁ T f).app z').mapHom2 (((lUnitRaw T a).nat k).app x)) (S.id₂ (.cons u3 .nil))
        let w2S : S.Hom2 (.cons v1 (.cons t1 .nil)) (.cons w1 (.cons u3 .nil)) :=
          S.hcomp (S.id₂ (.nil)) (((y₁ T f).nat k).natHom (((lUnitRaw T a).app z).app x))
        have hW' : ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).nat k).app x = S.vcomp w1S w2S :=
          hW.trans (s2_five_rfl S q3 w1S q2 w2S q1)
        let v2S : S.Hom2 (.cons v1 (.cons t1 (.cons u4 .nil))) (.cons u1 (.cons u2 (.cons u3 (.cons u4 .nil)))) :=
          S.hcomp (((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).nat k).app x) (S.id₂ (.cons u4 .nil))
        have hV' : (((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))).nat k).app x =
            S.vcomp p1S v2S :=
          hV.trans (s2_five_rfl S p3 p1S p2 v2S p1)
        let w1S' : S.Hom2 (.cons w1 (.cons u3 .nil)) (.cons u1 (.cons u2 (.cons u3 .nil))) :=
          S.hcomp (lift12 B m1Inv) (S.id₂ (.cons u3 .nil))
        let w2S' : S.Hom2 (.cons v1 (.cons t1 .nil)) (.cons w1 (.cons u3 .nil)) :=
          lift2 B ((T.assoc z' z a b).toFun.natHom
            (a := ((f, T.comp₁ (T.id₁ a) x), k)) (b := ((f, x), k)) ((T.id₂ f, T.leftUnitor₂ x), T.id₂ k))
        have hw1Eq : w1S = w1S' :=
          congrArg (fun m => S.hcomp m (S.id₂ (.cons u3 .nil)))
            (strictifyMap_lift12 (gpsCompL T z' a b f) (T.lamInv x k))
        have hw2Eq : w2S = w2S' := by
          dsimp only [w2S]
          have hy1 := y1_nat_natHom_single T f k (T.leftUnitor₂ x)
          change S.hcomp (S.id₂ (.nil)) (((y₁ T f).nat k).natHom (.cons (T.leftUnitor₂ x) .nil)) = w2S'
          rw [hy1]
          have hid := S.id_hcomp w2S'
          change S.vcomp (S.id₂ _) (S.hcomp (S.id₂ .nil) w2S') = S.vcomp w2S' (S.id₂ _) at hid
          rw [S.id_vcomp, S.vcomp_id] at hid
          exact hid
        have hW'' : ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).nat k).app x = S.vcomp w1S' w2S' :=
          hW'.trans (congr (congrArg S.vcomp hw1Eq) hw2Eq)
        have hV'' : v2S = S.vcomp r1InvS r2InvS := by
          have h0 : v2S = S.hcomp (S.vcomp w1S' w2S') (S.id₂ (.cons u4 .nil)) :=
            congrArg (fun m => S.hcomp m (S.id₂ (.cons u4 .nil))) hW''
          refine h0.trans ((s2_hcomp_vcomp_id_right S w1S' w2S' (.cons u4 .nil)).trans ?_)
          refine congr (congrArg S.vcomp ?_) rfl
          have ha := S.hcomp_assoc (lift12 B m1Inv) (S.id₂ (.cons u3 .nil)) (S.id₂ (.cons u4 .nil))
          change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at ha
          rw [S.id_vcomp, S.vcomp_id] at ha
          exact ha.trans (congrArg (S.hcomp _) (S.hcomp_id _ _))
        exact hV'.trans (congrArg (S.vcomp p1S) hV'')
      have hNatSrc : ((δFwdRawSrc T f).nat k).app x =
          S.vcomp (S.eqToHom₂ hSrc2.symm)
            (S.vcomp (S.vcomp p1S (S.vcomp r1InvS r2InvS)) (S.eqToHom₂ hSrc1)) := by
        have hHeq := diag2_transportR_nat_app_heq (Diag1Cell.comp_id (y₁ T f)).symm
          ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))) k x
        have hEq := s2_hom2_eq_of_heq S hSrc1 hSrc2 _ _ hHeq
        exact hEq.trans (congrArg (fun m => S.vcomp (S.eqToHom₂ hSrc2.symm) (S.vcomp m (S.eqToHom₂ hSrc1))) hNat0)
      have hEqZ' : ((δFwdRawSrc T f).app z').app (T.comp₁ x k) =
          .cons u1 (.cons a1 .nil) :=
        congrArg (fun p => p.app (T.comp₁ x k)) hAppZ'_eq
      have hEqZ : ((gpsDiagData T).D b k).mapHom (((δFwdRawSrc T f).app z).app x) =
          .cons t1 (.cons u4 .nil) :=
        congrArg (fun p => ((gpsDiagData T).D b k).mapHom (p.app x)) hAppZ_eq
      have hAppZ' : (δFwdRawApp T f z').app ((gpsDiagData T).D a k |>.mapObj x) =
          S.vcomp (lift21 B (T.muHom f (T.comp₁ x k))) (S.eqToHom₂ hEqZ') :=
        s2Mod_of_srcEq_app hAppZ'_eq (δFwdRawApp0 T f z') (T.comp₁ x k)
      have hAppZ : ((gpsDiagData T).D b k).mapHom2 ((δFwdRawApp T f z).app x) =
          S.vcomp (lift21 B m3) (S.eqToHom₂ hEqZ) :=
        (congrArg ((gpsDiagData T).D b k).mapHom2
          (s2Mod_of_srcEq_app hAppZ_eq (δFwdRawApp0 T f z) x)).trans
          (s2_functor_map_vcomp_eqToHom₂ ((gpsDiagData T).D b k)
            (congrArg (fun (p : Strict2PsNat _ _) => p.app x) hAppZ_eq)
            ((δFwdRawApp0 T f z).app x)
            (strictifyMap_lift21 (gpsCompR T z' z b k) (T.muHom f x)))
      have hNatTgt : ((y₂ T (T.rightUnitor₂ f)).nat k).app x = p3InvS :=
        y2_nat_app T z' z a b (T.rightUnitor₂ f) k x
      change S.vcomp (S.hcomp ((δFwdRawApp T f z').app (((gpsDiagData T).D a k).mapObj x))
          (S.id₂ (((y₁ T (T.comp₁ f (T.id₁ a))).nat k).app x))) (((δFwdRawSrc T f).nat k).app x) =
        S.vcomp (((y₂ T (T.rightUnitor₂ f)).nat k).app x)
          (S.hcomp (S.id₂ (((y₁ T f).nat k).app x)) (((gpsDiagData T).D b k).mapHom2 ((δFwdRawApp T f z).app x)))
      rw [hNatSrc, hNatTgt, hAppZ', hAppZ]
      have hSpL : S.hcomp (S.vcomp (lift21 B (T.muHom f (T.comp₁ x k))) (S.eqToHom₂ hEqZ'))
          (S.id₂ (((y₁ T (T.comp₁ f (T.id₁ a))).nat k).app x)) =
          S.vcomp p2S (S.eqToHom₂ hSrc2) :=
        s2_hcomp_vcomp_eqToHom₂_id S hEqZ'
          (lift21 B (T.muHom f (T.comp₁ x k))) (((y₁ T (T.comp₁ f (T.id₁ a))).nat k).app x)
      have hSpR : S.hcomp (S.id₂ (((y₁ T f).nat k).app x))
          (S.vcomp (lift21 B m3) (S.eqToHom₂ hEqZ)) =
          S.vcomp r3S (S.eqToHom₂ hSrc1) :=
        s2_hcomp_id_vcomp_eqToHom₂ S (((y₁ T f).nat k).app x) hEqZ (lift21 B m3)
      refine (congrArg (fun t => S.vcomp t (S.vcomp (S.eqToHom₂ hSrc2.symm)
          (S.vcomp (S.vcomp p1S (S.vcomp r1InvS r2InvS)) (S.eqToHom₂ hSrc1)))) hSpL).trans ?_
      refine Eq.trans ?_ (congrArg (S.vcomp p3InvS) hSpR).symm
      exact s2_vcomp_cancel_eqToHom₂_mid S hSrc1 hSrc2
        (S.vcomp p1S (S.vcomp r1InvS r2InvS)) p2S r3S p3InvS hPert_core)

/-- Pointwise inverse of `δFwdRawApp0`. -/
private def δFwdRawApp0Inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((y₂ T (T.rightUnitor₂ f)).app z)
      ((((lUnitRaw T a).app z).whiskerL ((y₁ T f).app z)).vcomp ((binCompRaw T f (T.id₁ a)).app z)) :=
  Strict2Mod.invOfPointwise (δFwdRawApp0 T f z)
    (fun x => lift12 (T.hom z b) (T.muInv f x))
    (fun x => lift12_lift21 (T.hom z b) (T.muHom f x) (T.muInv f x) (T.mu_inv_hom f x))
    (fun x => lift21_lift12 (T.hom z b) (T.muHom f x) (T.muInv f x) (T.mu_hom_inv f x))

/-- Pointwise inverse of `δFwdRawApp`. -/
def δFwdRawAppInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((y₂ T (T.rightUnitor₂ f)).app z) ((δFwdRawSrc T f).app z) :=
  s2Mod_inv_of_srcEq
    (diag2_transportR_app_eq (Diag1Cell.comp_id (y₁ T f)).symm
      ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))) z rfl)
    (δFwdRawApp0Inv T f z)

private theorem δFwdRawApp_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).vcomp
      (δFwdRawAppInv T f z) (δFwdRawApp T f z) =
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).id₂ ((δFwdRawSrc T f).app z) :=
  s2Mod_inv_of_srcEq_hom _ (δFwdRawApp0 T f z) (δFwdRawApp0Inv T f z)
    (Strict2Mod.ext (fun x => by
      change (strictifyBicat (T.hom z b)).vcomp (lift12 (T.hom z b) (T.muInv f x)) (lift21 (T.hom z b) (T.muHom f x)) = _
      exact lift12_lift21 (T.hom z b) (T.muHom f x) (T.muInv f x) (T.mu_inv_hom f x)))

private theorem δFwdRawApp_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) (z : T.Obj) :
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).vcomp
      (δFwdRawApp T f z) (δFwdRawAppInv T f z) =
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K b z)).id₂ ((y₂ T (T.rightUnitor₂ f)).app z) :=
  s2Mod_hom_of_srcEq_inv _ (δFwdRawApp0 T f z) (δFwdRawApp0Inv T f z)
    (Strict2Mod.ext (fun x => by
      change (strictifyBicat (T.hom z b)).vcomp (lift21 (T.hom z b) (T.muHom f x)) (lift12 (T.hom z b) (T.muInv f x)) = _
      exact lift21_lift12 (T.hom z b) (T.muHom f x) (T.muInv f x) (T.mu_hom_inv f x)))

/-- Inverse raw 3-cell `δFwdRawInv T f : y₂ T (T.rightUnitor₂ f) ⇛ δFwdRawSrc T f`. -/
def δFwdRawInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    Diag3Cell (y₂ T (T.rightUnitor₂ f)) (δFwdRawSrc T f) :=
  Diag3Cell.invOfPointwise (δFwdRaw T f) (δFwdRawAppInv T f)
    (δFwdRawApp_inv_hom T f) (δFwdRawApp_hom_inv T f)

set_option maxHeartbeats 600000 in
theorem δFwdRaw_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (δFwdRawInv T f).vcomp (δFwdRaw T f) = Diag3Cell.id (δFwdRawSrc T f) :=
  Diag3Cell.ext (δFwdRawApp_inv_hom T f)

set_option maxHeartbeats 600000 in
theorem δFwdRaw_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (δFwdRaw T f).vcomp (δFwdRawInv T f) = Diag3Cell.id (y₂ T (T.rightUnitor₂ f)) :=
  Diag3Cell.ext (δFwdRawApp_hom_inv T f)

/-- Lifted source 2-cell in `(st T).hom a b` for `δFwd`. -/
def δFwdSrc (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).Hom (.cons (T.comp₁ f (T.id₁ a)) .nil) (.cons f .nil) :=
  ((st T).hom a b).comp₁ ((st T).whiskerL₂ (.cons f .nil) (stLeftUnitTo' T a))
    (stBinCompTo' T f (T.id₁ a))

theorem δFwdSrc_val (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a b).Hom
          (eval1G T (.cons (T.comp₁ f (T.id₁ a)) .nil)) (eval1G T (.cons f .nil)))
      ((δFwdSrc T f).1)
      (Diag2Cell.whiskerR (δFwdRawSrc T f) (Diag1Cell.id (gpsDiagData T) a)) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a b
  let id_a := Diag1Cell.id (gpsDiagData T) a
  let hA := (Diag1Cell.comp_assoc (y₁ T f) (y₁ T (T.id₁ a)) id_a).symm
  let hId : (y₁ T f).comp id_a = ((y₁ T f).comp id_a).comp id_a :=
    congrArg (fun g => g.comp id_a) (Diag1Cell.comp_id (y₁ T f)).symm
  have hW : @Eq (D.Hom _ _)
      (((st T).whiskerL₂ (.cons f .nil) (stLeftUnitTo' T a)).1)
      (s2TransportHom D hA hId
        (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)) id_a)) := by
    refine (st_whiskerL₂_val T (.cons f .nil) (stLeftUnitTo' T a)).trans ?_
    have hTr := gray_whiskerL₂_transport G (eval1G T (.cons f .nil)) rfl
      (Diag1Cell.id_comp id_a).symm
      (Diag2Cell.whiskerR (lUnitRaw T a) id_a)
    have hL := gray_whiskerL₂_id_whiskerR₂ G (y₁ T f) (lUnitRaw T a)
    exact (congrArg (s2TransportHom D _ _) (hTr.trans (congrArg (s2TransportHom D _ _) hL))).trans
      ((s2TransportHom_trans D _ _ _ _ _).trans (s2TransportHom_trans D _ _ _ _ _))
  refine (st_comp₁_val T ((st T).whiskerL₂ (.cons f .nil) (stLeftUnitTo' T a))
    (stBinCompTo' T f (T.id₁ a))).trans ?_
  refine (congrArg (fun m => D.comp₁ m (stBinCompTo' T f (T.id₁ a)).1) hW).trans ?_
  refine (s2TransportHom_comp₁ D rfl hA hId _ _).trans ?_
  refine (congrArg (s2TransportHom D rfl hId)
    (Diag2Cell.whiskerR_vcomp (Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a))
      (binCompRaw T f (T.id₁ a)) id_a).symm).trans ?_
  exact (gray_whiskerR₂_transport G rfl (Diag1Cell.comp_id (y₁ T f)).symm _ id_a).symm

/-- Forward right unit modification `δFwd T f : δFwdSrc T f ⇛ y₂_st T (T.rightUnitor₂ f)` in `(st T).hom a b`. -/
def δFwd (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).Hom2 (δFwdSrc T f) (y₂_st T (T.rightUnitor₂ f)) :=
  let D := (diagramGray (gpsDiagData T)).hom a b
  D.vcomp (Diag3Cell.whiskerR (δFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a))
    (D.eqToHom₂ (δFwdSrc_val T f))

/-- Inverse forward right unit modification `δFwdInv T f : y₂_st T (T.rightUnitor₂ f) ⇛ δFwdSrc T f`. -/
def δFwdInv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).Hom2 (y₂_st T (T.rightUnitor₂ f)) (δFwdSrc T f) :=
  let D := (diagramGray (gpsDiagData T)).hom a b
  D.vcomp (D.eqToHom₂ (δFwdSrc_val T f).symm)
    (Diag3Cell.whiskerR (δFwdRawInv T f) (Diag1Cell.id (gpsDiagData T) a))

theorem δFwd_inv_hom (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).vcomp (δFwdInv T f) (δFwd T f) =
      ((st T).hom a b).id₂ (δFwdSrc T f) :=
  (st_vcomp_eq T (δFwdInv T f) (δFwd T f)).trans
    ((s2_vcomp_conj_eq_id_left ((diagramGray (gpsDiagData T)).hom a b) (δFwdSrc_val T f)
      (Diag3Cell.whiskerR (δFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a))
      (Diag3Cell.whiskerR (δFwdRawInv T f) (Diag1Cell.id (gpsDiagData T) a))
      (congrArg (fun m => Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)) (δFwdRaw_inv_hom T f))).trans
      (st_id₂_eq T (δFwdSrc T f)).symm)

theorem δFwd_hom_inv (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    ((st T).hom a b).vcomp (δFwd T f) (δFwdInv T f) =
      ((st T).hom a b).id₂ (y₂_st T (T.rightUnitor₂ f)) :=
  (st_vcomp_eq T (δFwd T f) (δFwdInv T f)).trans
    ((s2_vcomp_conj_eq_id_right ((diagramGray (gpsDiagData T)).hom a b) (δFwdSrc_val T f)
      (Diag3Cell.whiskerR (δFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a))
      (Diag3Cell.whiskerR (δFwdRawInv T f) (Diag1Cell.id (gpsDiagData T) a))
      (congrArg (fun m => Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)) (δFwdRaw_hom_inv T f))).trans
      (st_id₂_eq T (y₂_st T (T.rightUnitor₂ f))).symm)

/-- Target naturality 3-cell for `δFwd` along `α : f₁ ⇒ f₂`. -/
def δFwdTgtNat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a b).Hom2
      (((st T).hom a b).comp₁ (y₂_st T (T.rightUnitor₂ f₂)) (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a)))))
      (((st T).hom a b).comp₁ (y₂_st T α) (y₂_st T (T.rightUnitor₂ f₁))) :=
  let C := (st T).hom a b
  C.vcomp ((stToFun T a b).mapCompInv α (T.rightUnitor₂ f₁))
    (C.vcomp (y₃_path T (T.rightUnitorNat α))
      ((stToFun T a b).mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))))

/-- Source naturality 3-cell for `δFwd` along `α : f₁ ⇒ f₂`. -/
def δFwdSrcNat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a b).Hom2
      (((st T).hom a b).comp₁ (δFwdSrc T f₂) (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a)))))
      (((st T).hom a b).comp₁ (y₂_st T α) (δFwdSrc T f₁)) :=
  let C := (st T).hom a b
  let h1 : C.comp₁ (δFwdSrc T f₂) (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a)))) =
      C.comp₁ ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a))
        (C.comp₁ (stBinCompTo' T f₂ (T.id₁ a)) (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a))))) :=
    C.assoc₁ _ _ _
  let s1 := C.hcomp (C.id₂ ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a)))
    (yonedaCompNatHom' T α (T.id₂ (T.id₁ a)))
  let s2 := C.hcomp (C.id₂ ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a)))
    (C.hcomp
      (C.hcomp (C.id₂ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil)))
        ((st T).whiskerL₃ (.cons f₁ .nil) (stMapIdInv T (T.id₁ a))))
      (C.id₂ (stBinCompTo' T f₁ (T.id₁ a))))
  let h2 : C.comp₁ ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a))
        (C.comp₁ (C.comp₁ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil))
            ((st T).whiskerL₂ (.cons f₁ .nil) (((st T).hom a a).id₁ (.cons (T.id₁ a) .nil))))
          (stBinCompTo' T f₁ (T.id₁ a))) =
      C.comp₁ ((st T).interTgt (y₂_st T α) (stLeftUnitTo' T a))
        (stBinCompTo' T f₁ (T.id₁ a)) :=
    (congrArg (C.comp₁ _)
      (congrArg (fun m => C.comp₁ m (stBinCompTo' T f₁ (T.id₁ a)))
        ((congrArg (C.comp₁ _) ((st T).whiskerL₂_id (.cons f₁ .nil) (.cons (T.id₁ a) .nil))).trans
          (C.comp₁_id _)))).trans (C.assoc₁ _ _ _).symm
  let s3 := C.hcomp ((st T).interInv (y₂_st T α) (stLeftUnitTo' T a))
    (C.id₂ (stBinCompTo' T f₁ (T.id₁ a)))
  let h3 : C.comp₁ ((st T).interSrc (y₂_st T α) (stLeftUnitTo' T a)) (stBinCompTo' T f₁ (T.id₁ a)) =
      C.comp₁ (y₂_st T α) (δFwdSrc T f₁) :=
    (congrArg (fun m => C.comp₁ (C.comp₁ m _) (stBinCompTo' T f₁ (T.id₁ a)))
      (st_whiskerR₂_id_right T (y₂_st T α))).trans (C.assoc₁ _ _ _)
  C.vcomp (C.eqToHom₂ h3)
    (C.vcomp s3 (C.vcomp (C.eqToHom₂ h2) (C.vcomp s2 (C.vcomp s1 (C.eqToHom₂ h1)))))

end DeltaFwd

theorem δFwdSrc_app_app_eq (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    (((δFwdSrc T f).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ f) (T.leftUnitor₂ x)) (.cons (T.assoc₂ f (T.id₁ a) x) .nil) := by
  have h1 : (((δFwdSrc T f).1.app z).app x) = (((δFwdRawSrc T f).app z).app x) :=
    congrArg (fun m => (m.app z).app x) (δFwdSrc_val T f)
  have h2 : (((δFwdRawSrc T f).app z).app x) =
      .cons (T.comp₂ (T.id₂ f) (T.leftUnitor₂ x)) (.cons (T.assoc₂ f (T.id₁ a) x) .nil) :=
    congrFun (congrArg Strict2PsNat.app
      (diag2_transportR_app_eq (Diag1Cell.comp_id (y₁ T f)).symm
        ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))) z rfl)) x
  exact h1.trans h2

set_option maxHeartbeats 600000 in
theorem δFwd_app_app_heq (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((δFwd T f).app z).app x) (lift21 (T.hom z b) (T.muHom f x)) := by
  let S := strictifyBicat (T.hom z b)
  have h0 : HEq (((δFwd T f).app z).app x) ((δFwdRawApp T f z).app x) :=
    st_eq_diag_vcomp_right_app_app_heq T (δFwd T f) (δFwdSrc_val T f)
      (Diag3Cell.whiskerR (δFwdRaw T f) (Diag1Cell.id (gpsDiagData T) a)) rfl z x
  refine h0.trans ?_
  have h1 := s2Mod_of_srcEq_app
    (diag2_transportR_app_eq (Diag1Cell.comp_id (y₁ T f)).symm
      ((Diag2Cell.whiskerL (y₁ T f) (lUnitRaw T a)).vcomp (binCompRaw T f (T.id₁ a))) z rfl)
    (δFwdRawApp0 T f z) x
  exact (heq_of_eq h1).trans (s2_vcomp_eqToHom₂_right_heq S _ _)

set_option maxHeartbeats 1200000 in
private theorem δFwdSrcNat_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z b
    let S := strictifyBicat B
    let u₂ := T.comp₂ (T.id₂ f₂) (T.leftUnitor₂ x)
    let v₂ := T.assoc₂ f₂ (T.id₁ a) x
    let w := T.comp₂ (T.comp₂ α (T.id₂ (T.id₁ a))) (T.id₂ x)
    let u₁ := T.comp₂ (T.id₂ f₁) (T.leftUnitor₂ x)
    let v₁ := T.assoc₂ f₁ (T.id₁ a) x
    let e := T.comp₂ α (T.id₂ x)
    let e_a := T.comp₂ α (T.id₂ (T.comp₁ (T.id₁ a) x))
    let k := T.comp₂ (T.id₂ f₁) (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x))
    let d_a := (T.comp z a a).mapIdInv (T.id₁ a, x)
    let d_tot := B.vcomp ((T.comp z a b).mapIdInv (f₁, T.comp₁ (T.id₁ a) x))
      (T.comp₃ (T.id₃ (T.id₂ f₁)) d_a)
    let d_tot' : S.Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ f₁ (T.comp₁ (T.id₁ a) x))))
        (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ f₁ (T.comp₁ (T.id₁ a) x)))))
    let m1 : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil)))
        (.cons u₂ (.cons e_a (.cons k (.cons v₁ .nil)))) :=
      S.hcomp (S.id₂ (.cons u₂ .nil))
        (lift23 B (yonedaCompNatBicat T z α (T.id₂ (T.id₁ a)) x))
    let m2 : S.Hom2 (.cons u₂ (.cons e_a (.cons k (.cons v₁ .nil))))
        (.cons u₂ (.cons e_a (.cons v₁ .nil))) :=
      S.hcomp (S.id₂ (.cons u₂ .nil))
        (S.hcomp (S.hcomp (S.id₂ (.cons e_a .nil)) d_tot') (S.id₂ (.cons v₁ .nil)))
    let m3 : S.Hom2 (.cons u₂ (.cons e_a (.cons v₁ .nil)))
        (.cons e (.cons u₁ (.cons v₁ .nil))) :=
      S.hcomp (lift2 B ((gpsCompL₂ T z a b α).natInv (T.leftUnitor₂ x))) (S.id₂ (.cons v₁ .nil))
    HEq (((δFwdSrcNat T α).app z).app x) (S.vcomp m3 (S.vcomp m2 m1)) := by
  intro B S u₂ v₂ w u₁ v₁ e e_a k d_a d_tot d_tot' m1 m2 m3
  let C := (st T).hom a b
  dsimp only [δFwdSrcNat]
  have hLUapp : (((stLeftUnitTo' T a).1.app z).app x) = .cons (T.leftUnitor₂ x) .nil :=
    congrFun (congrArg Strict2PsNat.app
      (diag2_transportR_app_eq (Diag1Cell.id_comp (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (lUnitRaw T a) (Diag1Cell.id (gpsDiagData T) a)) z rfl)) x
  have hu₂ : ((((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a)).1.app z).app x) = .cons u₂ .nil :=
    (eq_of_heq (st_whiskerL₂_app_app_heq T (.cons f₂ .nil) (stLeftUnitTo' T a) z x)).trans
      (congrArg ((eval1G T (.cons f₂ .nil)).app z).mapHom hLUapp)
  have hu₁ : ((((st T).whiskerL₂ (.cons f₁ .nil) (stLeftUnitTo' T a)).1.app z).app x) = .cons u₁ .nil :=
    (eq_of_heq (st_whiskerL₂_app_app_heq T (.cons f₁ .nil) (stLeftUnitTo' T a) z x)).trans
      (congrArg ((eval1G T (.cons f₁ .nil)).app z).mapHom hLUapp)
  have hv₁ : (((stBinCompTo' T f₁ (T.id₁ a)).1.app z).app x) = .cons v₁ .nil :=
    stBinCompTo'_app_app_eq T f₁ (T.id₁ a) z x
  have hv₂ : (((stBinCompTo' T f₂ (T.id₁ a)).1.app z).app x) = .cons v₂ .nil :=
    stBinCompTo'_app_app_eq T f₂ (T.id₁ a) z x
  have he_a : ((((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil)).1.app z).app x) = .cons e_a .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq T (y₂_st T α) (.cons (T.id₁ a) .nil) z x)
  have hk : ((((st T).whiskerL₂ (.cons f₁ .nil) (y₂_st T (T.id₂ (T.id₁ a)))).1.app z).app x) = .cons k .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons f₁ .nil) (y₂_st T (T.id₂ (T.id₁ a))) z x)
  have hid₂ : ((((st T).whiskerL₂ (.cons f₁ .nil) (((st T).hom a a).id₁ (.cons (T.id₁ a) .nil))).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons f₁ .nil) (((st T).hom a a).id₁ (.cons (T.id₁ a) .nil)) z x)
  have hInterTgt : ((((st T).interTgt (y₂_st T α) (stLeftUnitTo' T a)).1.app z).app x) =
      .cons u₂ (.cons e_a .nil) :=
    (st_interTgt_app_app T (y₂_st T α) (stLeftUnitTo' T a) z x).trans (s2_comp₁_eq S hu₂ he_a)
  have hInterSrc : ((((st T).interSrc (y₂_st T α) (stLeftUnitTo' T a)).1.app z).app x) =
      .cons e (.cons u₁ .nil) := by
    have hWR : ((((st T).whiskerR₂ (y₂_st T α) ((st T).id₁ a)).1.app z).app x) = .cons e .nil :=
      eq_of_heq (st_whiskerR₂_app_app_heq T (y₂_st T α) .nil z x)
    exact (st_interSrc_app_app T (y₂_st T α) (stLeftUnitTo' T a) z x).trans (s2_comp₁_eq S hWR hu₁)
  have he_ak : ((((C.comp₁ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil))
      ((st T).whiskerL₂ (.cons f₁ .nil) (y₂_st T (T.id₂ (T.id₁ a)))))).1.app z).app x) =
      .cons e_a (.cons k .nil) :=
    st_comp₁_app_app_eq T _ _ z x he_a hk
  have he_akv₁ : ((((C.comp₁ (C.comp₁ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil))
      ((st T).whiskerL₂ (.cons f₁ .nil) (y₂_st T (T.id₂ (T.id₁ a)))))
      (stBinCompTo' T f₁ (T.id₁ a)))).1.app z).app x) =
      .cons e_a (.cons k (.cons v₁ .nil)) :=
    st_comp₁_app_app_eq T _ _ z x he_ak hv₁
  have he_aid : ((((C.comp₁ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil))
      ((st T).whiskerL₂ (.cons f₁ .nil) (((st T).hom a a).id₁ (.cons (T.id₁ a) .nil))))).1.app z).app x) =
      .cons e_a .nil :=
    st_comp₁_app_app_eq T _ _ z x he_a hid₂
  have he_aidv₁ : ((((C.comp₁ (C.comp₁ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil))
      ((st T).whiskerL₂ (.cons f₁ .nil) (((st T).hom a a).id₁ (.cons (T.id₁ a) .nil))))
      (stBinCompTo' T f₁ (T.id₁ a)))).1.app z).app x) =
      .cons e_a (.cons v₁ .nil) :=
    st_comp₁_app_app_eq T _ _ z x he_aid hv₁
  have hs3 : HEq (((C.hcomp ((st T).interInv (y₂_st T α) (stLeftUnitTo' T a))
      (C.id₂ (stBinCompTo' T f₁ (T.id₁ a)))).app z).app x) m3 := by
    refine st_hcomp_idR_app_app_heq T ((st T).interInv (y₂_st T α) (stLeftUnitTo' T a))
      (stBinCompTo' T f₁ (T.id₁ a)) z x rfl rfl rfl
      (heq_of_eq hInterTgt) (heq_of_eq hInterSrc) (heq_of_eq hv₁) ?_
    refine (st_interInv_app_app_heq T (y₂_st T α) (stLeftUnitTo' T a) z x).trans ?_
    have hnat : HEq (((y₂_st T α).1.app z).natInv (((stLeftUnitTo' T a).1.app z).app x))
        (((y₂_st T α).1.app z).natInv (.cons (T.leftUnitor₂ x) .nil)) := by
      rw [hLUapp]; exact HEq.rfl
    exact hnat.trans (heq_of_eq (strictifyPsNat_natInv_single' (gpsCompL₂ T z a b α) (T.leftUnitor₂ x)))
  have hs2 : HEq (((C.hcomp (C.id₂ ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a)))
      (C.hcomp (C.hcomp (C.id₂ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil)))
        ((st T).whiskerL₃ (.cons f₁ .nil) (stMapIdInv T (T.id₁ a))))
        (C.id₂ (stBinCompTo' T f₁ (T.id₁ a))))).app z).app x) m2 := by
    have hΦ₁ : HEq (((((st T).whiskerL₃ (.cons f₁ .nil) (stMapIdInv T (T.id₁ a))).app z).app x)) d_tot' := by
      refine (st_whiskerL₃_app_app_heq T (.cons f₁ .nil) (stMapIdInv T (T.id₁ a)) z x).trans ?_
      have h0 := congrArg (strictifyMap (gpsCompL T z a b f₁)).mapHom2 (stMapIdInv_app_fwd T (T.id₁ a) z x)
      have h1 := strictifyMap_idInv_app (gpsCompL T z a b f₁) d_a
      have hMapId : (gpsCompL T z a b f₁).mapIdInv (T.comp₁ (T.id₁ a) x) =
          (T.comp z a b).mapIdInv (f₁, T.comp₁ (T.id₁ a) x) := by
        dsimp only [gpsCompL, Pseudofunctor.comp, Pseudofunctor.fixLeft]
        rw [(T.comp z a b).map_id₂]
        first | exact (T.hom z b).id_vcomp _ | exact (T.hom z b).vcomp_id _
      rw [hMapId] at h1
      erw [h0]
      exact heq_of_eq h1
    have hΦ₂ := st_hcomp_idL_app_app_heq T
      ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil))
      ((st T).whiskerL₃ (.cons f₁ .nil) (stMapIdInv T (T.id₁ a))) z x
      rfl rfl rfl (heq_of_eq he_a) (heq_of_eq hk) (heq_of_eq hid₂) hΦ₁
    have hΦ₃ := st_hcomp_idR_app_app_heq T
      (C.hcomp (C.id₂ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil)))
        ((st T).whiskerL₃ (.cons f₁ .nil) (stMapIdInv T (T.id₁ a))))
      (stBinCompTo' T f₁ (T.id₁ a)) z x
      rfl rfl rfl (heq_of_eq he_ak) (heq_of_eq he_aid) (heq_of_eq hv₁) hΦ₂
    exact st_hcomp_idL_app_app_heq T
      ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a))
      (C.hcomp (C.hcomp (C.id₂ ((st T).whiskerR₂ (y₂_st T α) (.cons (T.id₁ a) .nil)))
        ((st T).whiskerL₃ (.cons f₁ .nil) (stMapIdInv T (T.id₁ a))))
        (C.id₂ (stBinCompTo' T f₁ (T.id₁ a)))) z x
      rfl rfl rfl (heq_of_eq hu₂) (heq_of_eq he_akv₁) (heq_of_eq he_aidv₁) hΦ₃
  have hs1 : HEq (((C.hcomp (C.id₂ ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a)))
      (yonedaCompNatHom' T α (T.id₂ (T.id₁ a)))).app z).app x) m1 :=
    st_hcomp_idL_app_app_heq T ((st T).whiskerL₂ (.cons f₂ .nil) (stLeftUnitTo' T a))
      (yonedaCompNatHom' T α (T.id₂ (T.id₁ a))) z x rfl rfl rfl
      (heq_of_eq hu₂) (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hv₂ rfl)) (heq_of_eq he_akv₁)
      (yonedaCompNatHom'_app_app_heq T α (T.id₂ (T.id₁ a)) z x)
  exact st_vcomp_3steps_heq T _ _ _ _ _ _ z x rfl rfl
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hu₂ (st_comp₁_app_app_eq T _ _ z x hv₂ rfl)))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hu₂ he_akv₁))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hu₂ he_aidv₁))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hInterSrc hv₁))
    hs1 hs2 hs3

private theorem gpsCompL2_natInv_leftUnitor_comp (T : GPSTricategory) (z a b : T.Obj)
    {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z b
    let u₂ := T.comp₂ (T.id₂ f₂) (T.leftUnitor₂ x)
    let d_a := (T.comp z a a).mapIdInv (T.id₁ a, x)
    B.vcomp ((gpsCompL₂ T z a b α).natInv (T.leftUnitor₂ x))
      (B.hcomp (B.id₂ u₂) (T.comp₃ (T.id₃ α) d_a)) =
    T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ x) α
      (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x)) (T.id₂ x) (T.leftUnitorNat (T.id₂ x)) := by
  intro B u₂ d_a
  let Ba := T.hom z a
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
  have hLNat : T.leftUnitorNat (T.id₂ x) =
      Ba.vcomp (Ba.vcomp (Ba.leftUnitorInv (T.leftUnitor₂ x)) (Ba.rightUnitorHom (T.leftUnitor₂ x)))
        (Ba.hcomp (Ba.id₂ (T.leftUnitor₂ x)) d_a) := by
    rw [← hId, Ba.vcomp_assoc, Ba.interchange, Ba.id_vcomp,
        (T.comp z a a).mapId_hom_inv (T.id₁ a, x), Ba.hcomp_id, Ba.vcomp_id]
  dsimp only [gpsCompL₂, psNatWhiskerL, fixLeft₂, GPSTricategoryData.comp2NatL,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  erw [B.vcomp_assoc, B.vcomp_assoc]
  refine congrArg (B.vcomp _) ?_
  let P := (T.hom a b).prod (T.hom z a)
  let g₀ : P.Hom (f₂, T.comp₁ (T.id₁ a) x) (f₂, x) := (T.id₂ f₂, T.leftUnitor₂ x)
  let f₁₀ : P.Hom (f₁, T.comp₁ (T.id₁ a) x) (f₂, T.comp₁ (T.id₁ a) x) :=
    (α, T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x))
  let f₂₀ : P.Hom (f₁, T.comp₁ (T.id₁ a) x) (f₂, T.comp₁ (T.id₁ a) x) :=
    (α, T.id₂ (T.comp₁ (T.id₁ a) x))
  have hNat := (T.comp z a b).mapComp_natural (P.id₂ g₀)
    (((T.hom a b).id₂ α, d_a) : P.Hom2 f₁₀ f₂₀)
  have hIdR : (T.comp z a b).mapHom2 (P.id₂ g₀) = B.id₂ ((T.comp z a b).mapHom g₀) :=
    (T.comp z a b).map_id₂ g₀
  rw [hIdR] at hNat
  erw [← hNat, ← B.vcomp_assoc ((T.comp z a b).mapHom2 _), ← (T.comp z a b).map_vcomp]
  refine congrArg (fun t => B.vcomp ((T.comp z a b).mapHom2 t) _) ?_
  refine Prod.ext ?_ ?_
  · change (T.hom a b).vcomp
      ((T.hom a b).vcomp ((T.hom a b).rightUnitorInv α) ((T.hom a b).leftUnitorHom α))
      ((T.hom a b).hcomp ((T.hom a b).id₂ (T.id₂ f₂)) ((T.hom a b).id₂ α)) =
      (T.hom a b).vcomp ((T.hom a b).rightUnitorInv α) ((T.hom a b).leftUnitorHom α)
    rw [(T.hom a b).hcomp_id, (T.hom a b).vcomp_id]
  · exact hLNat.symm

set_option maxHeartbeats 800000 in
/-- Modification naturality of `δFwd` along any 2-cell `α : f₁ ⇒ f₂`. -/
theorem δFwd_nat (T : GPSTricategory) {a b : T.Obj} {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) :
    let C := (st T).hom a b
    C.vcomp (C.hcomp (C.id₂ (y₂_st T α)) (δFwd T f₁)) (δFwdSrcNat T α) =
      C.vcomp (δFwdTgtNat T α)
        (C.hcomp (δFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a)))))) := by
  intro C
  apply bicat_cancel_left_inv (Bicategory.ofStrict2Cat C)
    ((stToFun T a b).mapCompInv α (T.rightUnitor₂ f₁))
    ((stToFun T a b).mapCompHom α (T.rightUnitor₂ f₁))
    ((stToFun T a b).mapComp_inv_hom α (T.rightUnitor₂ f₁))
  have hR : C.vcomp ((stToFun T a b).mapCompHom α (T.rightUnitor₂ f₁))
      (C.vcomp (δFwdTgtNat T α)
        (C.hcomp (δFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a))))))) =
      C.vcomp (y₃_path T (T.rightUnitorNat α))
        (C.vcomp ((stToFun T a b).mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a))))
          (C.hcomp (δFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a))))))) := by
    dsimp only [δFwdTgtNat]
    have h1 := C.vcomp_assoc ((stToFun T a b).mapCompHom α (T.rightUnitor₂ f₁))
      ((stToFun T a b).mapCompInv α (T.rightUnitor₂ f₁))
      (C.vcomp (y₃_path T (T.rightUnitorNat α))
        ((stToFun T a b).mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))))
    have h2 := C.vcomp_assoc ((stToFun T a b).mapCompHom α (T.rightUnitor₂ f₁))
      (C.vcomp ((stToFun T a b).mapCompInv α (T.rightUnitor₂ f₁))
        (C.vcomp (y₃_path T (T.rightUnitorNat α))
          ((stToFun T a b).mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a))))))
      (C.hcomp (δFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a))))))
    have h3 : C.vcomp ((stToFun T a b).mapCompHom α (T.rightUnitor₂ f₁))
        (C.vcomp ((stToFun T a b).mapCompInv α (T.rightUnitor₂ f₁))
          (C.vcomp (y₃_path T (T.rightUnitorNat α))
            ((stToFun T a b).mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))))) =
        C.vcomp (y₃_path T (T.rightUnitorNat α))
          ((stToFun T a b).mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))) :=
      h1.symm.trans ((congrArg (fun m => C.vcomp m _)
        ((stToFun T a b).mapComp_hom_inv α (T.rightUnitor₂ f₁))).trans (C.id_vcomp _))
    exact h2.symm.trans ((congrArg (fun m => C.vcomp m _) h3).trans (C.vcomp_assoc _ _ _))
  refine Eq.trans ?_ hR.symm
  apply st_hom2_ext_fwd T _ _
  intro z x
  let B := T.hom z b
  let S := strictifyBicat B
  let u₂ := T.comp₂ (T.id₂ f₂) (T.leftUnitor₂ x)
  let v₂ := T.assoc₂ f₂ (T.id₁ a) x
  let w := T.comp₂ (T.comp₂ α (T.id₂ (T.id₁ a))) (T.id₂ x)
  let u₁ := T.comp₂ (T.id₂ f₁) (T.leftUnitor₂ x)
  let v₁ := T.assoc₂ f₁ (T.id₁ a) x
  let e := T.comp₂ α (T.id₂ x)
  let e_a := T.comp₂ α (T.id₂ (T.comp₁ (T.id₁ a) x))
  let k := T.comp₂ (T.id₂ f₁) (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x))
  let r₁ := T.comp₂ (T.rightUnitor₂ f₁) (T.id₂ x)
  let r₂ := T.comp₂ (T.rightUnitor₂ f₂) (T.id₂ x)
  let t := T.comp₂ (T.vcomp₂ α (T.rightUnitor₂ f₁)) (T.id₂ x)
  let d_a := (T.comp z a a).mapIdInv (T.id₁ a, x)
  let d_k := (T.comp z a b).mapIdInv (f₁, T.comp₁ (T.id₁ a) x)
  let d_f := T.comp₃ (T.id₃ (T.id₂ f₁)) d_a
  let d_tot := B.vcomp d_k d_f
  let d_tot' : S.Hom2 (.cons k .nil) .nil :=
    B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ f₁ (T.comp₁ (T.id₁ a) x))))
      (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ f₁ (T.comp₁ (T.id₁ a) x)))))
  have hSrc : (((C.comp₁ (δFwdSrc T f₂) (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a))))).1.app z).app x) =
      .cons u₂ (.cons v₂ (.cons w .nil)) :=
    st_comp₁_app_app_eq T _ _ z x (δFwdSrc_app_app_eq T f₂ z x) rfl
  have hL1 : (((C.comp₁ (y₂_st T α) (δFwdSrc T f₁)).1.app z).app x) =
      .cons e (.cons u₁ (.cons v₁ .nil)) :=
    st_comp₁_app_app_eq T _ _ z x rfl (δFwdSrc_app_app_eq T f₁ z x)
  let rhsClean : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil))) (.cons t .nil) :=
    S.vcomp (lift1 B (T.comp₃ (T.rightUnitorNat α) ((T.hom z a).id₂ (T.id₂ x))))
      (S.vcomp (lift21 B ((gpsCompL₂_vcomp_hom T z a b (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))).app x))
        (S.hcomp (lift21 B (T.muHom f₂ x)) (S.id₂ (.cons w .nil))))
  let m1 : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil)))
      (.cons u₂ (.cons e_a (.cons k (.cons v₁ .nil)))) :=
    S.hcomp (S.id₂ (.cons u₂ .nil))
      (lift23 B (yonedaCompNatBicat T z α (T.id₂ (T.id₁ a)) x))
  let m2 : S.Hom2 (.cons u₂ (.cons e_a (.cons k (.cons v₁ .nil))))
      (.cons u₂ (.cons e_a (.cons v₁ .nil))) :=
    S.hcomp (S.id₂ (.cons u₂ .nil))
      (S.hcomp (S.hcomp (S.id₂ (.cons e_a .nil)) d_tot') (S.id₂ (.cons v₁ .nil)))
  let m3 : S.Hom2 (.cons u₂ (.cons e_a (.cons v₁ .nil)))
      (.cons e (.cons u₁ (.cons v₁ .nil))) :=
    S.hcomp (lift2 B ((gpsCompL₂ T z a b α).natInv (T.leftUnitor₂ x))) (S.id₂ (.cons v₁ .nil))
  let lhsClean : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil))) (.cons t .nil) :=
    S.vcomp (lift21 B ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x))
      (S.vcomp (S.hcomp (S.id₂ (.cons e .nil)) (lift21 B (T.muHom f₁ x)))
        (S.vcomp m3 (S.vcomp m2 m1)))
  have hRHS : HEq
      ((((C.vcomp (y₃_path T (T.rightUnitorNat α))
        (C.vcomp ((stToFun T a b).mapCompHom (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a))))
          (C.hcomp (δFwd T f₂) (C.id₂ (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a)))))))).app z).app x))
      rhsClean := by
    refine (heq_of_eq (st_vcomp_app_app T _ _ z x)).trans ?_
    refine s2_vcomp_heq S hSrc rfl rfl HEq.rfl ?_
    refine (heq_of_eq (st_vcomp_app_app T _ _ z x)).trans ?_
    refine s2_vcomp_heq S hSrc rfl rfl ?_ ?_
    · exact heq_of_eq (stToFun_compHom_app_fwd T (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a))) z x)
    · refine (st_hcomp_app_app_heq T (δFwd T f₂)
        (C.id₂ (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a))))) z x).trans ?_
      exact s2_hcomp_heq S
        (g₁ := ((δFwdSrc T f₂).1.app z).app x) (g₂ := .cons u₂ (.cons v₂ .nil))
        (g₁' := .cons r₂ .nil) (g₂' := .cons r₂ .nil)
        (f₁ := .cons w .nil) (f₂ := .cons w .nil)
        (f₁' := .cons w .nil) (f₂' := .cons w .nil)
        (δFwdSrc_app_app_eq T f₂ z x) rfl rfl rfl
        (δFwd_app_app_heq T f₂ z x)
        (heq_of_eq (st_id₂_app_app T (y₂_st T (T.comp₂ α (T.id₂ (T.id₁ a)))) z x))
  have hSrcNat : HEq (((δFwdSrcNat T α).app z).app x) (S.vcomp m3 (S.vcomp m2 m1)) :=
    δFwdSrcNat_app_app_heq T α z x
  have hLHS : HEq
      ((((C.vcomp ((stToFun T a b).mapCompHom α (T.rightUnitor₂ f₁))
        (C.vcomp (C.hcomp (C.id₂ (y₂_st T α)) (δFwd T f₁)) (δFwdSrcNat T α))).app z).app x))
      lhsClean := by
    refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
    refine s2_vcomp_heq S hSrc rfl rfl
      (heq_of_eq (stToFun_compHom_app_fwd T α (T.rightUnitor₂ f₁) z x)) ?_
    refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
    refine s2_vcomp_heq S hSrc hL1 rfl ?_ hSrcNat
    refine (st_hcomp_app_app_heq T (C.id₂ (y₂_st T α)) (δFwd T f₁) z x).trans ?_
    exact s2_hcomp_heq S rfl rfl (δFwdSrc_app_app_eq T f₁ z x) rfl
      (heq_of_eq (st_id₂_app_app T (y₂_st T α) z x))
      (δFwd_app_app_heq T f₁ z x)
  apply eq_of_heq
  refine hLHS.trans ?_
  suffices hClean : lhsClean = rhsClean by rw [hClean]; exact hRHS.symm
  apply bicat_cancel_left_inv B (B.rightUnitorInv t) (B.rightUnitorHom t) (B.rightUnitor_inv_hom t)
  apply bicat_cancel_right_inv B (r3Inv B u₂ v₂ w) (r3Hom B u₂ v₂ w) (r3_inv_hom B u₂ v₂ w)
  have hR_eval :
      B.vcomp (B.rightUnitorHom t) (B.vcomp rhsClean (r3Inv B u₂ v₂ w)) =
      B.vcomp (T.comp₃ (T.rightUnitorNat α) ((T.hom z a).id₂ (T.id₂ x)))
        (B.vcomp ((gpsCompL₂_vcomp_hom T z a b (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))).app x)
          (B.vcomp (B.hcomp (T.muHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w))) := by
    let t' := T.comp₂ (T.vcomp₂ (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))) (T.id₂ x)
    let rA : S.Hom2 (.cons t' .nil) (.cons t .nil) :=
      lift1 B (T.comp₃ (T.rightUnitorNat α) ((T.hom z a).id₂ (T.id₂ x)))
    let rB : S.Hom2 (.cons r₂ (.cons w .nil)) (.cons t' .nil) :=
      lift21 B ((gpsCompL₂_vcomp_hom T z a b (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))).app x)
    let rC : S.Hom2 (.cons u₂ (.cons v₂ (.cons w .nil))) (.cons r₂ (.cons w .nil)) :=
      S.hcomp (lift21 B (T.muHom f₂ x)) (S.id₂ (.cons w .nil))
    have hsplitR :
        B.vcomp (B.rightUnitorHom t) (B.vcomp rhsClean (r3Inv B u₂ v₂ w)) =
        B.vcomp (B.vcomp (B.rightUnitorHom t) (B.vcomp rA (B.rightUnitorInv t')))
          (B.vcomp (B.vcomp (B.rightUnitorHom t') (B.vcomp rB (r2Inv B r₂ w)))
            (B.vcomp (r2Hom B r₂ w) (B.vcomp rC (r3Inv B u₂ v₂ w)))) := by
      change B.vcomp (B.rightUnitorHom t) (B.vcomp (B.vcomp rA (B.vcomp rB rC)) (r3Inv B u₂ v₂ w)) = _
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.rightUnitorInv t'), B.rightUnitor_inv_hom t', B.id_vcomp,
          ← B.vcomp_assoc (r2Inv B r₂ w), r2_inv_hom B r₂ w, B.id_vcomp]
    rw [hsplitR]
    dsimp only [rA, rB, rC]
    erw [r1_conj_lift1, r1_conj_lift21, r2_conj_hcomp_lift21_id]
    rfl
  have hL_eval :
      B.vcomp (B.rightUnitorHom t) (B.vcomp lhsClean (r3Inv B u₂ v₂ w)) =
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
        (B.vcomp (B.hcomp (B.id₂ e) (T.muHom f₁ x))
          (B.vcomp (T.muSrcNat α (T.id₂ x)) (B.assocInv u₂ v₂ w))) := by
    let lA : S.Hom2 (.cons e (.cons r₁ .nil)) (.cons t .nil) :=
      lift21 B ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
    let lB : S.Hom2 (.cons e (.cons u₁ (.cons v₁ .nil))) (.cons e (.cons r₁ .nil)) :=
      S.hcomp (S.id₂ (.cons e .nil)) (lift21 B (T.muHom f₁ x))
    have hsplit :
        B.vcomp (B.rightUnitorHom t) (B.vcomp lhsClean (r3Inv B u₂ v₂ w)) =
        B.vcomp (B.vcomp (B.rightUnitorHom t) (B.vcomp lA (r2Inv B e r₁)))
          (B.vcomp (B.vcomp (r2Hom B e r₁) (B.vcomp lB (r3Inv B e u₁ v₁)))
            (B.vcomp (B.vcomp (r3Hom B e u₁ v₁) (B.vcomp m3 (r3Inv B u₂ e_a v₁)))
              (B.vcomp (B.vcomp (r3Hom B u₂ e_a v₁) (B.vcomp m2 (r4Inv B u₂ e_a k v₁)))
                (B.vcomp (r4Hom B u₂ e_a k v₁) (B.vcomp m1 (r3Inv B u₂ v₂ w)))))) := by
      change B.vcomp (B.rightUnitorHom t)
        (B.vcomp (B.vcomp lA (B.vcomp lB (B.vcomp m3 (B.vcomp m2 m1)))) (r3Inv B u₂ v₂ w)) = _
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r2Inv B e r₁), r2_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r3Inv B e u₁ v₁), r3_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r3Inv B u₂ e_a v₁), r3_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r4Inv B u₂ e_a k v₁), r4_inv_hom, B.id_vcomp]
    rw [hsplit]
    dsimp only [lA, lB, m1, m2, m3]
    erw [r1_conj_lift21, r2_conj_hcomp_id_lift21, r3_conj_hcomp_lift2_id,
        r4_conj_hcomp_id_idInvR, r4_conj_hcomp_id_lift23]
    have hSplitNat :
        B.vcomp (B.hcomp (B.id₂ e_a) d_f) (gpsComp2Split T α (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x))) =
        B.vcomp (gpsComp2Split T α (T.id₂ (T.comp₁ (T.id₁ a) x))) (T.comp₃ (T.id₃ α) d_a) := by
      dsimp only [B, gpsComp2Split, d_f, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
      let P := (T.hom a b).prod (T.hom z a)
      let u₀ : P.Hom (f₁, T.comp₁ (T.id₁ a) x) (f₂, T.comp₁ (T.id₁ a) x) :=
        (α, T.id₂ (T.comp₁ (T.id₁ a) x))
      have hNat := (T.comp z a b).mapCompInv_natural
        (a := (f₁, T.comp₁ (T.id₁ a) x)) (b := (f₁, T.comp₁ (T.id₁ a) x)) (c := (f₂, T.comp₁ (T.id₁ a) x))
        (P.id₂ u₀)
        (((T.hom a b).id₂ (T.id₂ f₁), d_a) : P.Hom2 (T.id₂ f₁, T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x)) (T.id₂ f₁, T.id₂ (T.comp₁ (T.id₁ a) x)))
      have hIdL : (T.comp z a b).mapHom2 (P.id₂ u₀) = (T.hom z b).id₂ e_a :=
        (T.comp z a b).map_id₂ u₀
      erw [hIdL] at hNat
      rw [← (T.hom z b).vcomp_assoc, hNat, (T.hom z b).vcomp_assoc, (T.hom z b).vcomp_assoc,
          ← (T.comp z a b).map_vcomp, ← (T.comp z a b).map_vcomp]
      congr 1
      apply congrArg (T.comp z a b).mapHom2
      apply Prod.ext
      · dsimp only [Bicategory.prod]
        rw [(T.hom a b).hcomp_id, (T.hom a b).id_vcomp, (T.hom a b).vcomp_id]
      · dsimp only [Bicategory.prod]
        exact (T.hom z a).leftUnitorInv_natural d_a
    have hbot :
        B.vcomp
          (B.hcomp (B.id₂ u₂)
            (B.vcomp (B.hcomp (B.vcomp (B.rightUnitorHom e_a) (B.hcomp (B.id₂ e_a) d_tot)) (B.id₂ v₁))
              (B.assocInv e_a k v₁)))
          (B.hcomp (B.id₂ u₂) (yonedaCompNatBicat T z α (T.id₂ (T.id₁ a)) x)) =
        B.hcomp (B.id₂ u₂)
          (B.vcomp (B.hcomp (T.comp₃ (T.id₃ α) d_a) (B.id₂ v₁))
            ((T.assoc z a a b).toFun.natHom (a := ((f₁, T.id₁ a), x)) (b := ((f₂, T.id₁ a), x))
              ((α, T.id₂ (T.id₁ a)), T.id₂ x))) := by
      rw [B.interchange, B.id_vcomp]
      apply congrArg (B.hcomp (B.id₂ u₂))
      dsimp only [yonedaCompNatBicat]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv e_a k v₁), B.assoc_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc, B.interchange, B.id_vcomp]
      apply congrArg (fun m => B.vcomp (B.hcomp m (B.id₂ v₁)) _)
      have hdtot : B.hcomp (B.id₂ e_a) d_tot = B.vcomp (B.hcomp (B.id₂ e_a) d_k) (B.hcomp (B.id₂ e_a) d_f) := by
        dsimp only [d_tot]; rw [B.interchange, B.id_vcomp]
      rw [hdtot, B.vcomp_assoc (B.rightUnitorHom e_a), B.vcomp_assoc (B.hcomp (B.id₂ e_a) d_k),
          hSplitNat, ← B.vcomp_assoc (B.hcomp (B.id₂ e_a) d_k), ← B.vcomp_assoc (B.rightUnitorHom e_a),
          gpsComp2Split_cancel_right T α (T.comp₁ (T.id₁ a) x), B.id_vcomp]
    rw [hbot]
    apply congrArg (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x))
    apply congrArg (B.vcomp (B.hcomp (B.id₂ e) (T.muHom f₁ x)))
    have hDist :
        B.hcomp (B.id₂ u₂)
          (B.vcomp (B.hcomp (T.comp₃ (T.id₃ α) d_a) (B.id₂ v₁))
            ((T.assoc z a a b).toFun.natHom (a := ((f₁, T.id₁ a), x)) (b := ((f₂, T.id₁ a), x))
              ((α, T.id₂ (T.id₁ a)), T.id₂ x))) =
        B.vcomp (B.hcomp (B.id₂ u₂) (B.hcomp (T.comp₃ (T.id₃ α) d_a) (B.id₂ v₁)))
          (B.hcomp (B.id₂ u₂)
            ((T.assoc z a a b).toFun.natHom (a := ((f₁, T.id₁ a), x)) (b := ((f₂, T.id₁ a), x))
              ((α, T.id₂ (T.id₁ a)), T.id₂ x))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hDist]
    erw [B.vcomp_assoc, B.vcomp_assoc,
        ← B.vcomp_assoc (B.assocInv u₂ e_a v₁),
        ← B.assocInv_natural (B.id₂ u₂) (T.comp₃ (T.id₃ α) d_a) (B.id₂ v₁),
        B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp ((gpsCompL₂ T z a b α).natInv (T.leftUnitor₂ x)) (B.id₂ v₁)),
        B.interchange, B.id_vcomp,
        gpsCompL2_natInv_leftUnitor_comp T z a b α x]
    dsimp only [GPSTricategoryData.muSrcNat, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
      GPSTricategoryData.id₃, B]
    have hR' :
        (T.hom z b).vcomp
          ((T.hom z b).vcomp ((T.hom z b).assocHom e u₁ v₁)
            ((T.hom z b).vcomp ((T.hom z b).hcomp (T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ x) α
                (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x)) (T.id₂ x) (T.leftUnitorNat (T.id₂ x))) ((T.hom z b).id₂ v₁))
              ((T.hom z b).vcomp ((T.hom z b).assocInv u₂ (T.comp₂ α (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x))) v₁)
                ((T.hom z b).vcomp ((T.hom z b).hcomp ((T.hom z b).id₂ u₂)
                  ((T.assoc z a a b).toFun.natHom (a := ((f₁, T.id₁ a), x)) (b := ((f₂, T.id₁ a), x)) ((α, T.id₂ (T.id₁ a)), T.id₂ x)))
                  ((T.hom z b).assocHom u₂ v₂ w)))))
          ((T.hom z b).assocInv u₂ v₂ w) =
        (T.hom z b).vcomp ((T.hom z b).assocHom e u₁ v₁)
          ((T.hom z b).vcomp ((T.hom z b).hcomp (T.comp2NatL (T.leftUnitor₂ x) (T.leftUnitor₂ x) α
              (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x)) (T.id₂ x) (T.leftUnitorNat (T.id₂ x))) ((T.hom z b).id₂ v₁))
            ((T.hom z b).vcomp ((T.hom z b).assocInv u₂ (T.comp₂ α (T.comp₂ (T.id₂ (T.id₁ a)) (T.id₂ x))) v₁)
              ((T.hom z b).hcomp ((T.hom z b).id₂ u₂)
                ((T.assoc z a a b).toFun.natHom (a := ((f₁, T.id₁ a), x)) (b := ((f₂, T.id₁ a), x)) ((α, T.id₂ (T.id₁ a)), T.id₂ x))))) := by
      simp only [(T.hom z b).vcomp_assoc]
      rw [(T.hom z b).assoc_hom_inv u₂ v₂ w, (T.hom z b).vcomp_id]
    exact hR'.symm
  refine (B.vcomp_assoc (B.rightUnitorHom t) lhsClean (r3Inv B u₂ v₂ w)).trans
    ((hL_eval.trans ?_).trans
      ((B.vcomp_assoc (B.rightUnitorHom t) rhsClean (r3Inv B u₂ v₂ w)).trans hR_eval).symm)
  have hc1 :
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
        (B.vcomp (B.hcomp (B.id₂ e) (T.muHom f₁ x)) (B.vcomp (T.muSrcNat α (T.id₂ x)) (B.assocInv u₂ v₂ w))) =
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (B.hcomp (B.id₂ e) (T.muHom f₁ x)) (T.muSrcNat α (T.id₂ x))) (B.assocInv u₂ v₂ w)) :=
    congrArg (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x))
      (B.vcomp_assoc (B.hcomp (B.id₂ e) (T.muHom f₁ x)) (T.muSrcNat α (T.id₂ x)) (B.assocInv u₂ v₂ w)).symm
  have hc2 :
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (B.hcomp (B.id₂ e) (T.muHom f₁ x)) (T.muSrcNat α (T.id₂ x))) (B.assocInv u₂ v₂ w)) =
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (T.muTgtNat α (T.id₂ x)) (B.hcomp (T.muHom f₂ x) (B.id₂ w))) (B.assocInv u₂ v₂ w)) :=
    congrArg (fun m => B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
      (B.vcomp m (B.assocInv u₂ v₂ w))) (T.mu_nat α (T.id₂ x))
  have hc3 :
      B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
        (B.vcomp (B.vcomp (T.muTgtNat α (T.id₂ x)) (B.hcomp (T.muHom f₂ x) (B.id₂ w))) (B.assocInv u₂ v₂ w)) =
      B.vcomp (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x) (T.muTgtNat α (T.id₂ x)))
        (B.vcomp (B.hcomp (T.muHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)) :=
    (congrArg (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x))
      (B.vcomp_assoc (T.muTgtNat α (T.id₂ x)) (B.hcomp (T.muHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w))).trans
      (B.vcomp_assoc ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x)
        (T.muTgtNat α (T.id₂ x)) (B.vcomp (B.hcomp (T.muHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w))).symm
  have hc4 :
      B.vcomp (B.vcomp ((gpsCompL₂_vcomp_hom T z a b α (T.rightUnitor₂ f₁)).app x) (T.muTgtNat α (T.id₂ x)))
        (B.vcomp (B.hcomp (T.muHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)) =
      B.vcomp (B.vcomp (T.comp₃ (T.rightUnitorNat α) ((T.hom z a).id₂ (T.id₂ x)))
          ((gpsCompL₂_vcomp_hom T z a b (T.rightUnitor₂ f₂) (T.comp₂ α (T.id₂ (T.id₁ a)))).app x))
        (B.vcomp (B.hcomp (T.muHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)) :=
    congrArg (fun m => B.vcomp m (B.vcomp (B.hcomp (T.muHom f₂ x) (B.id₂ w)) (B.assocInv u₂ v₂ w)))
      (gpsCompL2_vcomp_comp2NatR_eq T z (T.rightUnitor₂ f₁) (T.rightUnitor₂ f₂)
        (T.comp₂ α (T.id₂ (T.id₁ a))) α x (T.rightUnitorNat α))
  exact hc1.trans (hc2.trans (hc3.trans (hc4.trans (B.vcomp_assoc _ _ _))))

end TriDHTT
