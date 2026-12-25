import TriDHTT.Coherence.GPSCoherenceFwdW

namespace TriDHTT

/-! ### Section 2B: `ωFwdRawInv`, `ωFwdRaw`, and raw inverse laws -/

/-- `Eq.rec`-free transport of a `Strict2Mod` along an equality of target `Strict2PsNat`s. -/
def s2ModOfTgtEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η₁ η₂ : Strict2PsNat F G} (h : η₁ = η₂) (m : Strict2Mod θ η₁) :
    Strict2Mod θ η₂ where
  app x := B.vcomp (B.eqToHom₂ (congrArg (fun p => p.app x) h)) (m.app x)
  naturality α := by
    cases h
    simpa only [B.eqToHom₂_refl, B.id_vcomp] using m.naturality α

/-- `Eq.rec`-free transport of a `Strict2Mod` along an equality of source `Strict2PsNat`s. -/
def s2ModOfSrcEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ η : Strict2PsNat F G} (h : θ₁ = θ₂) (m : Strict2Mod θ₂ η) :
    Strict2Mod θ₁ η where
  app x := B.vcomp (m.app x) (B.eqToHom₂ (congrArg (fun p => p.app x) h))
  naturality α := by
    cases h
    simpa only [B.eqToHom₂_refl, B.vcomp_id] using m.naturality α

private theorem s2ModOfSrcEq_vcomp_s2ModOfTgtEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η₁ η₂ : Strict2PsNat F G} (h : η₂ = η₁)
    (m : Strict2Mod θ η₁) (mInv : Strict2Mod η₁ θ)
    (hm : (PsNat2Cat A B).vcomp mInv m = (PsNat2Cat A B).id₂ θ) :
    (PsNat2Cat A B).vcomp (s2ModOfSrcEq h mInv) (s2ModOfTgtEq h.symm m) =
      (PsNat2Cat A B).id₂ θ := by
  cases h
  have h1 : s2ModOfSrcEq rfl mInv = mInv := Strict2Mod.ext fun x => B.vcomp_id (mInv.app x)
  have h2 : s2ModOfTgtEq rfl m = m := Strict2Mod.ext fun x => B.id_vcomp (m.app x)
  rw [h1, h2]; exact hm

private theorem s2ModOfTgtEq_vcomp_s2ModOfSrcEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η₁ η₂ : Strict2PsNat F G} (h : η₂ = η₁)
    (m : Strict2Mod θ η₁) (mInv : Strict2Mod η₁ θ)
    (hm : (PsNat2Cat A B).vcomp m mInv = (PsNat2Cat A B).id₂ η₁) :
    (PsNat2Cat A B).vcomp (s2ModOfTgtEq h.symm m) (s2ModOfSrcEq h mInv) =
      (PsNat2Cat A B).id₂ η₂ := by
  cases h
  have h1 : s2ModOfTgtEq rfl m = m := Strict2Mod.ext fun x => B.id_vcomp (m.app x)
  have h2 : s2ModOfSrcEq rfl mInv = mInv := Strict2Mod.ext fun x => B.vcomp_id (mInv.app x)
  rw [h1, h2]; exact hm

private theorem diag2_nat_app_heq_of_eq {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {d₁ d₂ : Diag2Cell F G} (h : d₁ = d₂) {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj) :
    (d₁.nat k).app x ≍ (d₂.nat k).app x := by
  cases h; exact HEq.rfl

/-- Abstract perturbation builder: proves `Diag3Cell.pert` purely from raw component `HEq`s,
avoiding `isDefEq` reductions on nested `Diag1Cell.comp` or `s2TransportHom` terms. -/
private theorem diag3_pert_of_raw_heq {Δ : DiagData} {a b : Δ.Obj} {F G : Diag1Cell Δ a b}
    {θ η : Diag2Cell F G} (Φ : ∀ z, Strict2Mod (θ.app z) (η.app z))
    {z' z : Δ.I} (k : Δ.E z' z)
    (hRaw : ∀ (x : (Δ.K a z).Obj),
      let S := Δ.K b z'
      ∃ (pF : S.Hom ((Δ.D b k).mapObj ((F.app z).mapObj x)) ((F.app z').mapObj ((Δ.D a k).mapObj x)))
        (pG : S.Hom ((Δ.D b k).mapObj ((G.app z).mapObj x)) ((G.app z').mapObj ((Δ.D a k).mapObj x)))
        (qθz' qηz' : S.Hom ((F.app z').mapObj ((Δ.D a k).mapObj x)) ((G.app z').mapObj ((Δ.D a k).mapObj x)))
        (qθz qηz : S.Hom ((Δ.D b k).mapObj ((F.app z).mapObj x)) ((Δ.D b k).mapObj ((G.app z).mapObj x)))
        (mΦz' : S.Hom2 qθz' qηz') (mθ : S.Hom2 (S.comp₁ pG qθz) (S.comp₁ qθz' pF))
        (mη : S.Hom2 (S.comp₁ pG qηz) (S.comp₁ qηz' pF)) (mΦz : S.Hom2 qθz qηz),
        ((F.nat k).app x = pF) ∧ ((G.nat k).app x = pG) ∧
        ((θ.app z').app ((Δ.D a k).mapObj x) = qθz') ∧ ((η.app z').app ((Δ.D a k).mapObj x) = qηz') ∧
        ((Δ.D b k).mapHom ((θ.app z).app x) = qθz) ∧ ((Δ.D b k).mapHom ((η.app z).app x) = qηz) ∧
        ((Φ z').app ((Δ.D a k).mapObj x) ≍ mΦz') ∧
        (((θ.nat k).app x) ≍ mθ) ∧
        (((η.nat k).app x) ≍ mη) ∧
        ((Δ.D b k).mapHom2 ((Φ z).app x) ≍ mΦz) ∧
        (S.vcomp (S.hcomp mΦz' (S.id₂ pF)) mθ = S.vcomp mη (S.hcomp (S.id₂ pG) mΦz))) :
    let C := PsNat2Cat (Δ.K a z) (Δ.K b z')
    C.vcomp (C.hcomp ((Φ z').whiskerR (Δ.D a k)) (Strict2Mod.id (F.nat k))) (θ.nat k) =
    C.vcomp (η.nat k) (C.hcomp (Strict2Mod.id (G.nat k)) ((Φ z).whiskerL (Δ.D b k))) := by
  refine Strict2Mod.ext fun x => ?_
  obtain ⟨pF, pG, qθz', qηz', qθz, qηz, mΦz', mθ, mη, mΦz,
    hpF, hpG, hqθz', hqηz', hqθz, hqηz, hΦz', hθ, hη, hΦz, hEq⟩ := hRaw x
  subst hpF; subst hpG; subst hqθz'; subst hqηz'; subst hqθz; subst hqηz
  cases eq_of_heq hΦz'; cases eq_of_heq hθ; cases eq_of_heq hη; cases eq_of_heq hΦz
  exact hEq

private theorem ωFwdRawSrc_eq_s2Transport (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    ωFwdRawSrc T h g f =
    s2TransportHom ((diagramGray (gpsDiagData T)).hom a d) rfl
      (Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) (y₁ T f)).symm
      ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp (binCompRaw T (T.comp₁ h g) f)) :=
  rfl

private theorem ωFwdRawSrc_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    (ωFwdRawSrc T h g f).app z =
      ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp (binCompRaw T (T.comp₁ h g) f)).app z :=
  (congrArg (fun d => d.app z) (ωFwdRawSrc_eq_s2Transport T h g f)).trans
    (diag2_transportR_app_eq (Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) (y₁ T f)).symm
      ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp (binCompRaw T (T.comp₁ h g) f)) z rfl)

/-- Pointwise inverse modification `(ωFwdRawInv T h g f).app z : (ωFwdRawTgt T h g f).app z ⇛ (ωFwdRawSrc T h g f).app z`
without `Eq.rec` in `.app`. -/
def ωFwdRawAppInv2 (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((ωFwdRawTgt T h g f).app z) ((ωFwdRawSrc T h g f).app z) :=
  s2ModOfTgtEq (ωFwdRawSrc_app_eq T h g f z).symm (ωFwdRawAppInv0 T h g f z)

theorem ωFwdRawAppInv2_app_heq (T : GPSTricategory) {a b c d z' : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (y : T.Hom₁ z' a) :
    (ωFwdRawAppInv2 T h g f z').app y ≍
      lift32 (T.hom z' d) (T.pentHom h g f y) :=
  s2_vcomp_eqToHom₂_left_heq ((gpsDiagData T).K d z') _ ((ωFwdRawAppInv0 T h g f z').app y)

private theorem ωFwdRawAppInv2_mapHom2_heq (T : GPSTricategory) {a b c d z' z : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z' d
    let e3 := T.comp₂ (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)) (T.id₂ k)
    let e2 := T.comp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.id₂ k)
    let e1 := T.comp₂ (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) (T.id₂ k)
    let q2 := T.comp₂ (T.assoc₂ h g (T.comp₁ f x)) (T.id₂ k)
    let q1 := T.comp₂ (T.assoc₂ (T.comp₁ h g) f x) (T.id₂ k)
    let s1 : B.Hom2 (B.comp₁ e3 (B.comp₁ e2 e1)) (B.comp₁ q2 q1) :=
      B.vcomp (T.comp2R_split (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x) k)
        (B.vcomp (T.comp₃ (T.pentHom h g f x) (T.id₃ (T.id₂ k)))
          (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
              (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))) k)
            (B.hcomp (B.id₂ e3)
              (T.comp2R_merge (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) k))))
    ((gpsDiagData T).D d k).mapHom2 ((ωFwdRawAppInv2 T h g f z).app x) ≍ lift32 B s1 := by
  have hMapHeq : ∀ {u v₁ v₂ : ((gpsDiagData T).K d z).Hom
      (((y₁ T (T.comp₁ (T.comp₁ h g) f)).app z).mapObj x)
      ((((y₁ T h).comp ((y₁ T g).comp (y₁ T f))).app z).mapObj x)}
      (hv : v₁ = v₂) (m₁ : ((gpsDiagData T).K d z).Hom2 u v₁)
      (m₂ : ((gpsDiagData T).K d z).Hom2 u v₂),
      m₁ ≍ m₂ → ((gpsDiagData T).D d k).mapHom2 m₁ ≍ ((gpsDiagData T).D d k).mapHom2 m₂ := by
    intro _ _ _ hv _ _ hm; cases hv; cases eq_of_heq hm; exact HEq.rfl
  have hv : ((ωFwdRawSrc T h g f).app z).app x =
      .cons (T.assoc₂ h g (T.comp₁ f x)) (.cons (T.assoc₂ (T.comp₁ h g) f x) .nil) :=
    congrArg (fun p => p.app x) (ωFwdRawSrc_app_eq T h g f z)
  exact (hMapHeq hv _ _ (ωFwdRawAppInv2_app_heq T h g f x)).trans
    (heq_of_eq (strictifyMap_lift32 (gpsCompR T z' z d k) (T.pentHom h g f x)))

/-- Raw inverse associativity 3-cell `ωFwdRawInv T h g f : ωFwdRawTgt T h g f ⇛ ωFwdRawSrc T h g f`
in `diagramGray (gpsDiagData T)`, built directly from `T.ta1_K5` with zero inversions. -/
def ωFwdRawInv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    Diag3Cell (ωFwdRawTgt T h g f) (ωFwdRawSrc T h g f) where
  app := ωFwdRawAppInv2 T h g f
  pert {z' z} k := diag3_pert_of_raw_heq (ωFwdRawAppInv2 T h g f) k fun x => by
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
    refine ⟨.cons t1 .nil, .cons e6 (.cons e5 (.cons e4 .nil)),
      .cons b1 (.cons d2 (.cons d4 .nil)), .cons t3 (.cons t2 .nil),
      .cons e3 (.cons e2 (.cons e1 .nil)), .cons q2 (.cons q1 .nil),
      lift32 B (T.pentHom h g f (T.comp₁ x k)),
      S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)),
      S.vcomp P4 (S.vcomp P3 P2),
      lift32 B s1,
      rfl, rfl, rfl,
      congrArg (fun p => p.app (((gpsDiagData T).D a k).mapObj x)) (ωFwdRawSrc_app_eq T h g f z'),
      rfl,
      congrArg ((gpsDiagData T).D d k).mapHom (congrArg (fun p => p.app x) (ωFwdRawSrc_app_eq T h g f z)),
      ωFwdRawAppInv2_app_heq T h g f (((gpsDiagData T).D a k).mapObj x),
      ωFwdRawInv_tgt_nat T h g f k x,
      (diag2_nat_app_heq_of_eq (ωFwdRawSrc_eq_s2Transport T h g f) k x).trans (ωFwdRawInv_src_nat T h g f k x),
      ωFwdRawAppInv2_mapHom2_heq T h g f k x,
      ?_⟩
    exact (ωFwdRaw_ta1_core T h g f k x).symm.trans
      ((congrArg (S.vcomp P4) (S.vcomp_assoc P3 P2 _).symm).trans
        (S.vcomp_assoc P4 (S.vcomp P3 P2) _).symm)

/-- Un-transported pointwise forward modification `(G₂).app z ⇛ (ωFwdRawTgt T h g f).app z`
given by `x ↦ lift23 (T.hom z d) (T.pentInv h g f x)`. -/
def ωFwdRawApp0 (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod
      ((((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp
          (binCompRaw T (T.comp₁ h g) f)).app z))
      ((ωFwdRawTgt T h g f).app z) :=
  Strict2Mod.invOfPointwise (ωFwdRawAppInv0 T h g f z)
    (fun x => lift23 (T.hom z d) (T.pentInv h g f x))
    (fun x => lift23_lift32 (T.hom z d) (T.pentHom h g f x) (T.pentInv h g f x) (T.pent_inv_hom h g f x))
    (fun x => lift32_lift23 (T.hom z d) (T.pentHom h g f x) (T.pentInv h g f x) (T.pent_hom_inv h g f x))

/-- Pointwise forward modification `(ωFwdRaw T h g f).app z : (ωFwdRawSrc T h g f).app z ⇛ (ωFwdRawTgt T h g f).app z`. -/
def ωFwdRawApp2 (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    Strict2Mod ((ωFwdRawSrc T h g f).app z) ((ωFwdRawTgt T h g f).app z) :=
  s2ModOfSrcEq (ωFwdRawSrc_app_eq T h g f z) (ωFwdRawApp0 T h g f z)

theorem ωFwdRawApp2_app_heq (T : GPSTricategory) {a b c d z' : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (y : T.Hom₁ z' a) :
    (ωFwdRawApp2 T h g f z').app y ≍
      lift23 (T.hom z' d) (T.pentInv h g f y) :=
  s2_vcomp_eqToHom₂_right_heq ((gpsDiagData T).K d z') ((ωFwdRawApp0 T h g f z').app y) _

private theorem ωFwdRawApp2_inv_hom (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K d z)).vcomp
      (ωFwdRawApp2 T h g f z) (ωFwdRawAppInv2 T h g f z) =
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K d z)).id₂ ((ωFwdRawTgt T h g f).app z) :=
  s2ModOfSrcEq_vcomp_s2ModOfTgtEq (ωFwdRawSrc_app_eq T h g f z)
    (ωFwdRawAppInv0 T h g f z) (ωFwdRawApp0 T h g f z)
    (Strict2Mod.ext fun x => by
      change (strictifyBicat (T.hom z d)).vcomp
        (lift23 (T.hom z d) (T.pentInv h g f x)) (lift32 (T.hom z d) (T.pentHom h g f x)) = _
      exact lift23_lift32 (T.hom z d) (T.pentHom h g f x) (T.pentInv h g f x) (T.pent_inv_hom h g f x))

private theorem ωFwdRawApp2_hom_inv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K d z)).vcomp
      (ωFwdRawAppInv2 T h g f z) (ωFwdRawApp2 T h g f z) =
    (PsNat2Cat ((gpsDiagData T).K a z) ((gpsDiagData T).K d z)).id₂ ((ωFwdRawSrc T h g f).app z) :=
  s2ModOfTgtEq_vcomp_s2ModOfSrcEq (ωFwdRawSrc_app_eq T h g f z)
    (ωFwdRawAppInv0 T h g f z) (ωFwdRawApp0 T h g f z)
    (Strict2Mod.ext fun x => by
      change (strictifyBicat (T.hom z d)).vcomp
        (lift32 (T.hom z d) (T.pentHom h g f x)) (lift23 (T.hom z d) (T.pentInv h g f x)) = _
      exact lift32_lift23 (T.hom z d) (T.pentHom h g f x) (T.pentInv h g f x) (T.pent_hom_inv h g f x))

/-- Forward raw associativity 3-cell `ωFwdRaw T h g f : ωFwdRawSrc T h g f ⇛ ωFwdRawTgt T h g f`. -/
def ωFwdRaw (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    Diag3Cell (ωFwdRawSrc T h g f) (ωFwdRawTgt T h g f) :=
  Diag3Cell.invOfPointwise (ωFwdRawInv T h g f) (ωFwdRawApp2 T h g f)
    (ωFwdRawApp2_inv_hom T h g f) (ωFwdRawApp2_hom_inv T h g f)

theorem ωFwdRaw_inv_hom (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (ωFwdRawInv T h g f).vcomp (ωFwdRaw T h g f) = Diag3Cell.id (ωFwdRawSrc T h g f) :=
  Diag3Cell.ext (ωFwdRawApp2_hom_inv T h g f)

theorem ωFwdRaw_hom_inv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (ωFwdRaw T h g f).vcomp (ωFwdRawInv T h g f) = Diag3Cell.id (ωFwdRawTgt T h g f) :=
  Diag3Cell.ext (ωFwdRawApp2_inv_hom T h g f)

/-! ### Section 3: Lifted `ωFwd`, `ωFwdInv`, inverse laws, and component `HEq` lemmas -/

/-- Codomain 1-cell equality linking `eval1G [h, g, f]` to `((y₁ h • (y₁ g • y₁ f)) • id_a)`. -/
theorem ωFwdCodEq (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    eval1G T (.cons h (.cons g (.cons f .nil))) =
      ((y₁ T h).comp ((y₁ T g).comp (y₁ T f))).comp (Diag1Cell.id (gpsDiagData T) a) :=
  ((Diag1Cell.comp_assoc (y₁ T h) ((y₁ T g).comp (y₁ T f)) (Diag1Cell.id (gpsDiagData T) a)).trans
    (congrArg (Diag1Cell.comp (y₁ T h))
      (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) (Diag1Cell.id (gpsDiagData T) a)))).symm

/-- Lifted source 2-cell in `(st T).hom a d` for `ωFwd`. -/
def ωFwdSrc (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    ((st T).hom a d).Hom (.cons (T.comp₁ (T.comp₁ h g) f) .nil)
      (.cons h (.cons g (.cons f .nil))) :=
  ((st T).hom a d).comp₁
    ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil))
    (stBinCompTo' T (T.comp₁ h g) f)

/-- Lifted target 2-cell in `(st T).hom a d` for `ωFwd`. -/
def ωFwdTgt (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    ((st T).hom a d).Hom (.cons (T.comp₁ (T.comp₁ h g) f) .nil)
      (.cons h (.cons g (.cons f .nil))) :=
  ((st T).hom a d).comp₁
    ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
    (((st T).hom a d).comp₁
      (stBinCompTo' T h (T.comp₁ g f))
      (y₂_st T (T.assoc₂ h g f)))

private theorem stBinCompTo'_val (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
          (eval1G T (.cons (T.comp₁ f g) .nil))
          (eval1G T (.cons f (.cons g .nil))))
      ((stBinCompTo' T f g).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
        (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a))) := by
  dsimp only [stBinCompTo', stBinCompTo]

private theorem y2_st_val (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    @Eq (((diagramGray (gpsDiagData T)).hom a b).Hom
          (eval1G T (.cons f .nil)) (eval1G T (.cons g .nil)))
      ((y₂_st T α).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) rfl rfl
        (Diag2Cell.whiskerR (y₂ T α) (Diag1Cell.id (gpsDiagData T) a))) := by
  dsimp only [y₂_st, y₂_path, s2TransportHom]
  rfl

theorem ωFwdSrc_val (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a d).Hom
          (eval1G T (.cons (T.comp₁ (T.comp₁ h g) f) .nil))
          (eval1G T (.cons h (.cons g (.cons f .nil)))))
      ((ωFwdSrc T h g f).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a d) rfl (ωFwdCodEq T h g f)
        (Diag2Cell.whiskerR (ωFwdRawSrc T h g f) (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a d
  let id_a := Diag1Cell.id (gpsDiagData T) a
  let id_b := Diag1Cell.id (gpsDiagData T) b
  let hMid : eval1G T (.cons (T.comp₁ h g) (.cons f .nil)) =
      ((y₁ T (T.comp₁ h g)).comp (y₁ T f)).comp id_a :=
    (Diag1Cell.comp_assoc (y₁ T (T.comp₁ h g)) (y₁ T f) id_a).symm
  let hAssoc := Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) (y₁ T f)
  let hR : eval1G T (.cons h (.cons g (.cons f .nil))) =
      (((y₁ T h).comp (y₁ T g)).comp (y₁ T f)).comp id_a :=
    (ωFwdCodEq T h g f).trans (congrArg (fun p => p.comp id_a) hAssoc.symm)
  have hW : @Eq (D.Hom _ _)
      (((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil)).1)
      (s2TransportHom D hMid hR
        (Diag2Cell.whiskerR (Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)) id_a)) := by
    refine (st_whiskerR₂_val T (stBinCompTo' T h g) (.cons f .nil)).trans ?_
    refine (congrArg (fun m => s2TransportHom D _ _ (G.whiskerR₂ m (eval1G T (.cons f .nil))))
      (stBinCompTo'_val T h g)).trans ?_
    have hTr := gray_whiskerR₂_transport G rfl (Diag1Cell.comp_assoc (y₁ T h) (y₁ T g) id_b).symm
      (Diag2Cell.whiskerR (binCompRaw T h g) id_b) (eval1G T (.cons f .nil))
    have hR2 := gray_whiskerR₂_id_whiskerR₂ G (binCompRaw T h g) (y₁ T f)
    exact (congrArg (s2TransportHom D _ _) (hTr.trans (congrArg (s2TransportHom D _ _) hR2))).trans
      ((s2TransportHom_trans D _ _ _ _ _).trans (s2TransportHom_trans D _ _ _ _ _))
  refine (st_comp₁_val T ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil))
    (stBinCompTo' T (T.comp₁ h g) f)).trans ?_
  refine (congrArg (fun m => D.comp₁ m (stBinCompTo' T (T.comp₁ h g) f).1) hW).trans ?_
  refine (congrArg (fun m => D.comp₁ _ m) (stBinCompTo'_val T (T.comp₁ h g) f)).trans ?_
  refine (s2TransportHom_comp₁ D rfl hMid hR
    (Diag2Cell.whiskerR (Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)) id_a)
    (Diag2Cell.whiskerR (binCompRaw T (T.comp₁ h g) f) id_a)).trans ?_
  refine (congrArg (s2TransportHom D rfl hR)
    (Diag2Cell.whiskerR_vcomp (Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f))
      (binCompRaw T (T.comp₁ h g) f) id_a).symm).trans ?_
  have hRaw := gray_whiskerR₂_transport G rfl hAssoc.symm
    ((Diag2Cell.whiskerR (binCompRaw T h g) (y₁ T f)).vcomp (binCompRaw T (T.comp₁ h g) f)) id_a
  refine ((congrArg (s2TransportHom D rfl (ωFwdCodEq T h g f)) hRaw).trans
    (s2TransportHom_trans D _ _ _ _ _)).symm.trans ?_
  exact congrArg (fun d => s2TransportHom D rfl (ωFwdCodEq T h g f) (Diag2Cell.whiskerR d id_a))
    (ωFwdRawSrc_eq_s2Transport T h g f).symm

theorem ωFwdTgt_val (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    @Eq (((diagramGray (gpsDiagData T)).hom a d).Hom
          (eval1G T (.cons (T.comp₁ (T.comp₁ h g) f) .nil))
          (eval1G T (.cons h (.cons g (.cons f .nil)))))
      ((ωFwdTgt T h g f).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a d) rfl (ωFwdCodEq T h g f)
        (Diag2Cell.whiskerR (ωFwdRawTgt T h g f) (Diag1Cell.id (gpsDiagData T) a))) := by
  let G := diagramGray (gpsDiagData T)
  let D := G.hom a d
  let id_a := Diag1Cell.id (gpsDiagData T) a
  let hMid : eval1G T (.cons h (.cons (T.comp₁ g f) .nil)) =
      ((y₁ T h).comp (y₁ T (T.comp₁ g f))).comp id_a :=
    (Diag1Cell.comp_assoc (y₁ T h) (y₁ T (T.comp₁ g f)) id_a).symm
  have hW : @Eq (D.Hom _ _)
      (((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f)).1)
      (s2TransportHom D hMid (ωFwdCodEq T h g f)
        (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)) id_a)) := by
    refine (st_whiskerL₂_val T (.cons h .nil) (stBinCompTo' T g f)).trans ?_
    refine (congrArg (fun m => s2TransportHom D _ _ (G.whiskerL₂ (eval1G T (.cons h .nil)) m))
      (stBinCompTo'_val T g f)).trans ?_
    have hTr := gray_whiskerL₂_transport G (eval1G T (.cons h .nil)) rfl
      (Diag1Cell.comp_assoc (y₁ T g) (y₁ T f) id_a).symm
      (Diag2Cell.whiskerR (binCompRaw T g f) id_a)
    have hL2 := gray_whiskerL₂_id_whiskerR₂ G (y₁ T h) (binCompRaw T g f)
    exact (congrArg (s2TransportHom D _ _) (hTr.trans (congrArg (s2TransportHom D _ _) hL2))).trans
      ((s2TransportHom_trans D _ _ _ _ _).trans (s2TransportHom_trans D _ _ _ _ _))
  have hRight : @Eq (D.Hom _ _)
      ((((st T).hom a d).comp₁ (stBinCompTo' T h (T.comp₁ g f)) (y₂_st T (T.assoc₂ h g f))).1)
      (s2TransportHom D rfl hMid
        (Diag2Cell.whiskerR ((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))) id_a)) := by
    refine (st_comp₁_val T (stBinCompTo' T h (T.comp₁ g f)) (y₂_st T (T.assoc₂ h g f))).trans ?_
    refine (congrArg (fun m => D.comp₁ m (y₂_st T (T.assoc₂ h g f)).1)
      (stBinCompTo'_val T h (T.comp₁ g f))).trans ?_
    refine (congrArg (fun m => D.comp₁ _ m) (y2_st_val T (T.assoc₂ h g f))).trans ?_
    refine (s2TransportHom_comp₁ D rfl rfl hMid
      (Diag2Cell.whiskerR (binCompRaw T h (T.comp₁ g f)) id_a)
      (Diag2Cell.whiskerR (y₂ T (T.assoc₂ h g f)) id_a)).trans ?_
    exact congrArg (s2TransportHom D rfl hMid)
      (Diag2Cell.whiskerR_vcomp (binCompRaw T h (T.comp₁ g f)) (y₂ T (T.assoc₂ h g f)) id_a).symm
  refine (st_comp₁_val T ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
    (((st T).hom a d).comp₁ (stBinCompTo' T h (T.comp₁ g f)) (y₂_st T (T.assoc₂ h g f)))).trans ?_
  refine (congrArg (fun m => D.comp₁ m
    ((((st T).hom a d).comp₁ (stBinCompTo' T h (T.comp₁ g f)) (y₂_st T (T.assoc₂ h g f))).1)) hW).trans ?_
  refine (congrArg (fun m => D.comp₁ (s2TransportHom D hMid (ωFwdCodEq T h g f)
    (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)) id_a)) m) hRight).trans ?_
  refine (s2TransportHom_comp₁ D rfl hMid (ωFwdCodEq T h g f)
    (Diag2Cell.whiskerR (Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)) id_a)
    (Diag2Cell.whiskerR ((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))) id_a)).trans ?_
  refine (congrArg (s2TransportHom D rfl (ωFwdCodEq T h g f))
    (Diag2Cell.whiskerR_vcomp (Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f))
      ((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))) id_a).symm).trans ?_
  have hTgt : ωFwdRawTgt T h g f =
      (Diag2Cell.whiskerL (y₁ T h) (binCompRaw T g f)).vcomp
        ((binCompRaw T h (T.comp₁ g f)).vcomp (y₂ T (T.assoc₂ h g f))) := rfl
  exact congrArg (fun d => s2TransportHom D rfl (ωFwdCodEq T h g f) (Diag2Cell.whiskerR d id_a)) hTgt.symm

/-- Forward associativity modification `ωFwd T h g f : ωFwdSrc T h g f ⇛ ωFwdTgt T h g f`
in `(st T).hom a d`. -/
def ωFwd (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    ((st T).hom a d).Hom2 (ωFwdSrc T h g f) (ωFwdTgt T h g f) :=
  let D := (diagramGray (gpsDiagData T)).hom a d
  D.vcomp (D.eqToHom₂ (ωFwdTgt_val T h g f).symm)
    (D.vcomp (s2TransportHom2 D rfl (ωFwdCodEq T h g f)
        (Diag3Cell.whiskerR (ωFwdRaw T h g f) (Diag1Cell.id (gpsDiagData T) a)))
      (D.eqToHom₂ (ωFwdSrc_val T h g f)))

/-- Inverse forward associativity modification `ωFwdInv T h g f : ωFwdTgt T h g f ⇛ ωFwdSrc T h g f`
in `(st T).hom a d`. -/
def ωFwdInv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    ((st T).hom a d).Hom2 (ωFwdTgt T h g f) (ωFwdSrc T h g f) :=
  let D := (diagramGray (gpsDiagData T)).hom a d
  D.vcomp (D.eqToHom₂ (ωFwdSrc_val T h g f).symm)
    (D.vcomp (s2TransportHom2 D rfl (ωFwdCodEq T h g f)
        (Diag3Cell.whiskerR (ωFwdRawInv T h g f) (Diag1Cell.id (gpsDiagData T) a)))
      (D.eqToHom₂ (ωFwdTgt_val T h g f)))

private theorem s2_conj2_vcomp_left (C : Strict2Cat) {a b : C.Obj}
    {f₁ f₂ g₁ g₂ : C.Hom a b} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (α : C.Hom2 f₂ g₂) (β : C.Hom2 g₂ f₂) (hβα : C.vcomp β α = C.id₂ f₂) :
    C.vcomp (C.vcomp (C.eqToHom₂ hf.symm) (C.vcomp β (C.eqToHom₂ hg)))
            (C.vcomp (C.eqToHom₂ hg.symm) (C.vcomp α (C.eqToHom₂ hf))) = C.id₂ f₁ := by
  cases hf; cases hg
  simpa only [C.eqToHom₂_refl, C.id_vcomp, C.vcomp_id] using hβα

theorem ωFwd_inv_hom (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    ((st T).hom a d).vcomp (ωFwdInv T h g f) (ωFwd T h g f) =
      ((st T).hom a d).id₂ (ωFwdSrc T h g f) := by
  let D := (diagramGray (gpsDiagData T)).hom a d
  let id_a := Diag1Cell.id (gpsDiagData T) a
  have hW : D.vcomp (Diag3Cell.whiskerR (ωFwdRawInv T h g f) id_a)
      (Diag3Cell.whiskerR (ωFwdRaw T h g f) id_a) =
      D.id₂ (Diag2Cell.whiskerR (ωFwdRawSrc T h g f) id_a) :=
    congrArg (fun m => Diag3Cell.whiskerR m id_a) (ωFwdRaw_inv_hom T h g f)
  have hMid : D.vcomp
      (s2TransportHom2 D rfl (ωFwdCodEq T h g f) (Diag3Cell.whiskerR (ωFwdRawInv T h g f) id_a))
      (s2TransportHom2 D rfl (ωFwdCodEq T h g f) (Diag3Cell.whiskerR (ωFwdRaw T h g f) id_a)) =
      D.id₂ (s2TransportHom D rfl (ωFwdCodEq T h g f) (Diag2Cell.whiskerR (ωFwdRawSrc T h g f) id_a)) :=
    (s2TransportHom2_vcomp D rfl (ωFwdCodEq T h g f)
        (Diag3Cell.whiskerR (ωFwdRawInv T h g f) id_a)
        (Diag3Cell.whiskerR (ωFwdRaw T h g f) id_a)).trans
      ((congrArg (s2TransportHom2 D rfl (ωFwdCodEq T h g f)) hW).trans
        (s2TransportHom2_id D rfl (ωFwdCodEq T h g f) (Diag2Cell.whiskerR (ωFwdRawSrc T h g f) id_a)))
  exact (st_vcomp_eq T (ωFwdInv T h g f) (ωFwd T h g f)).trans
    ((s2_conj2_vcomp_left D (ωFwdSrc_val T h g f) (ωFwdTgt_val T h g f) _ _ hMid).trans
      (st_id₂_eq T (ωFwdSrc T h g f)).symm)

theorem ωFwd_hom_inv (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    ((st T).hom a d).vcomp (ωFwd T h g f) (ωFwdInv T h g f) =
      ((st T).hom a d).id₂ (ωFwdTgt T h g f) := by
  let D := (diagramGray (gpsDiagData T)).hom a d
  let id_a := Diag1Cell.id (gpsDiagData T) a
  have hW : D.vcomp (Diag3Cell.whiskerR (ωFwdRaw T h g f) id_a)
      (Diag3Cell.whiskerR (ωFwdRawInv T h g f) id_a) =
      D.id₂ (Diag2Cell.whiskerR (ωFwdRawTgt T h g f) id_a) :=
    congrArg (fun m => Diag3Cell.whiskerR m id_a) (ωFwdRaw_hom_inv T h g f)
  have hMid : D.vcomp
      (s2TransportHom2 D rfl (ωFwdCodEq T h g f) (Diag3Cell.whiskerR (ωFwdRaw T h g f) id_a))
      (s2TransportHom2 D rfl (ωFwdCodEq T h g f) (Diag3Cell.whiskerR (ωFwdRawInv T h g f) id_a)) =
      D.id₂ (s2TransportHom D rfl (ωFwdCodEq T h g f) (Diag2Cell.whiskerR (ωFwdRawTgt T h g f) id_a)) :=
    (s2TransportHom2_vcomp D rfl (ωFwdCodEq T h g f)
        (Diag3Cell.whiskerR (ωFwdRaw T h g f) id_a)
        (Diag3Cell.whiskerR (ωFwdRawInv T h g f) id_a)).trans
      ((congrArg (s2TransportHom2 D rfl (ωFwdCodEq T h g f)) hW).trans
        (s2TransportHom2_id D rfl (ωFwdCodEq T h g f) (Diag2Cell.whiskerR (ωFwdRawTgt T h g f) id_a)))
  exact (st_vcomp_eq T (ωFwd T h g f) (ωFwdInv T h g f)).trans
    ((s2_conj2_vcomp_left D (ωFwdTgt_val T h g f) (ωFwdSrc_val T h g f) _ _ hMid).trans
      (st_id₂_eq T (ωFwdTgt T h g f)).symm)

theorem ωFwdSrc_app_app_eq (T : GPSTricategory) {a b c d z : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (((ωFwdSrc T h g f).1.app z).app x) =
      .cons (T.assoc₂ h g (T.comp₁ f x)) (.cons (T.assoc₂ (T.comp₁ h g) f x) .nil) := by
  refine eq_of_heq ((heq_of_eq (congrArg (fun d => (d.app z).app x) (ωFwdSrc_val T h g f))).trans ?_)
  refine (s2TransportHom_app_app_heq T rfl (ωFwdCodEq T h g f) _ z x).trans ?_
  exact heq_of_eq (congrArg (fun p => p.app x) (ωFwdRawSrc_app_eq T h g f z))

theorem ωFwdTgt_app_app_eq (T : GPSTricategory) {a b c d z : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (((ωFwdTgt T h g f).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
        (.cons (T.assoc₂ h (T.comp₁ g f) x)
          (.cons (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) .nil)) := by
  refine eq_of_heq ((heq_of_eq (congrArg (fun d => (d.app z).app x) (ωFwdTgt_val T h g f))).trans ?_)
  exact s2TransportHom_app_app_heq T rfl (ωFwdCodEq T h g f) _ z x

private theorem st_eq_diag_conj2_whiskerR_id_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b}
    {α₁ β₁ : ((diagramGray (gpsDiagData T)).hom a b).Hom (eval1G T p) (eval1G T q)}
    {p₀ q₀ : Diag1Cell (gpsDiagData T) a b}
    {α₀ β₀ : Diag2Cell p₀ q₀}
    (hp : eval1G T p = p₀.comp (Diag1Cell.id (gpsDiagData T) a))
    (hq : eval1G T q = q₀.comp (Diag1Cell.id (gpsDiagData T) a))
    (Φ : ((diagramGray (gpsDiagData T)).hom a b).Hom2 α₁ β₁)
    (hα : α₁ = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) hp hq
      (Diag2Cell.whiskerR α₀ (Diag1Cell.id (gpsDiagData T) a)))
    (hβ : β₁ = s2TransportHom ((diagramGray (gpsDiagData T)).hom a b) hp hq
      (Diag2Cell.whiskerR β₀ (Diag1Cell.id (gpsDiagData T) a)))
    (m : Diag3Cell α₀ β₀)
    (hΦ : Φ =
      (((diagramGray (gpsDiagData T)).hom a b).vcomp
        (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hβ.symm)
        (((diagramGray (gpsDiagData T)).hom a b).vcomp
          (s2TransportHom2 ((diagramGray (gpsDiagData T)).hom a b) hp hq
            (Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)))
          (((diagramGray (gpsDiagData T)).hom a b).eqToHom₂ hα))))
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((Φ.app z).app x) ≍ ((m.app z).app x) := by
  subst hΦ; cases hα; cases hβ
  let D := (diagramGray (gpsDiagData T)).hom a b
  have h1 : D.vcomp (D.eqToHom₂ (rfl : _ = _))
      (D.vcomp (s2TransportHom2 D hp hq (Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)))
        (D.eqToHom₂ (rfl : _ = _))) =
      s2TransportHom2 D hp hq (Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)) :=
    (congrArg (D.vcomp (D.eqToHom₂ (rfl : _ = _)))
      ((congrArg (D.vcomp _) (D.eqToHom₂_refl _)).trans (D.vcomp_id _))).trans
      ((congrArg (fun k => D.vcomp k _) (D.eqToHom₂_refl _)).trans (D.id_vcomp _))
  exact (heq_of_eq (congrArg (fun d => (d.app z).app x) h1)).trans
    (s2TransportHom2_app_app_heq T hp hq (Diag3Cell.whiskerR m (Diag1Cell.id (gpsDiagData T) a)) z x)

private theorem ωFwdRawInv_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    (ωFwdRawInv T h g f).app z = ωFwdRawAppInv2 T h g f z := rfl

private theorem ωFwdRaw_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) :
    (ωFwdRaw T h g f).app z = ωFwdRawApp2 T h g f z := rfl

theorem ωFwdInv_app_app_heq (T : GPSTricategory) {a b c d z : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((ωFwdInv T h g f).app z).app x ≍ lift32 (T.hom z d) (T.pentHom h g f x) :=
  (st_eq_diag_conj2_whiskerR_id_app_app_heq T rfl (ωFwdCodEq T h g f) (ωFwdInv T h g f)
    (ωFwdTgt_val T h g f) (ωFwdSrc_val T h g f) (ωFwdRawInv T h g f) rfl z x).trans
    ((heq_of_eq (congrArg (fun p => p.app x) (ωFwdRawInv_app_eq T h g f z))).trans
      (ωFwdRawAppInv2_app_heq T h g f x))

theorem ωFwd_app_app_heq (T : GPSTricategory) {a b c d z : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((ωFwd T h g f).app z).app x ≍ lift23 (T.hom z d) (T.pentInv h g f x) :=
  (st_eq_diag_conj2_whiskerR_id_app_app_heq T rfl (ωFwdCodEq T h g f) (ωFwd T h g f)
    (ωFwdSrc_val T h g f) (ωFwdTgt_val T h g f) (ωFwdRaw T h g f) rfl z x).trans
    ((heq_of_eq (congrArg (fun p => p.app x) (ωFwdRaw_app_eq T h g f z))).trans
      (ωFwdRawApp2_app_heq T h g f x))

end TriDHTT
