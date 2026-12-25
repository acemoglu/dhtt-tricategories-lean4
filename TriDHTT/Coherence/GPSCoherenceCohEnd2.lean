import TriDHTT.Coherence.GPSCoherenceAssoc
import TriDHTT.Coherence.GPSCoherenceYonedaUnit
import TriDHTT.Coherence.GPSLocalBiequivWrap

set_option autoImplicit false

namespace TriDHTT

/-! Pointwise pentagon paths in the strictified hom. The argument order
matches ωFwdRaw_ta1_core, with k the evaluation arrow. -/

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

private theorem assocNatInvTransport {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ φ : Strict2PsNat F G} (h : θ = φ) {x y : A.Obj} {u v : A.Hom x y} (p : u = v) :
    HEq (θ.natInv u) (φ.natInv v) := by
  cases h
  cases p
  exact HEq.rfl

/-- The central interchanger on the left contributes the third K5 face. -/
theorem yonedaAssocInterInv (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (x : T.Hom₁ z a) :
    HEq ((((st T).interInv (stBinCompTo' T k h) (stBinCompTo' T g f)).app z).app x)
      (lift2 (T.hom z e) (T.assocNatR k h (T.assoc₂ g f x))) :=
  (st_interInv_app_app_heq T (stBinCompTo' T k h) (stBinCompTo' T g f) z x).trans
    ((assocNatInvTransport (stBinCompTo'_app_eq T k h z) (stBinCompTo'_app_app_eq T g f z x)).trans
      (heq_of_eq (binCompApp_natInv_single T k h z (T.assoc₂ g f x))))

def yonedaK5L (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {z' z : T.Obj} (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :=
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
    let s1 : B.Hom2 (B.comp₁ e3 (B.comp₁ e2 e1)) (B.comp₁ q2 q1) :=
      B.vcomp (T.comp2R_split (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x) k)
        (B.vcomp (T.comp₃ (T.pentHom h g f x) (T.id₃ (T.id₂ k)))
          (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
              (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))) k)
            (B.hcomp (B.id₂ e3)
              (T.comp2R_merge (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) k))))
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
    S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1))

def yonedaK5R (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {z' z : T.Obj} (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :=
    let B := T.hom z' d
    let S := strictifyBicat B
    let e1 := T.comp₂ (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)) (T.id₂ k)
    let e2 := T.comp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.id₂ k)
    let e3 := T.comp₂ (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)) (T.id₂ k)
    let e4 := T.assoc₂ h (T.comp₁ g (T.comp₁ f x)) k
    let e5 := T.comp₂ (T.id₂ h) (T.assoc₂ g (T.comp₁ f x) k)
    let e6 := T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) (T.assoc₂ f x k))
    let t3 := T.assoc₂ h g (T.comp₁ f (T.comp₁ x k))
    let t2 := T.assoc₂ (T.comp₁ h g) f (T.comp₁ x k)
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
    let R5 : S.Hom2 (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil))))
        (.cons t3 (.cons t2 (.cons t1 .nil))) :=
      S.hcomp (lift32 B (T.pentHom h g f (T.comp₁ x k))) (S.id₂ (.cons t1 .nil))
    S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)))

theorem yonedaK5_paths (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {z' z : T.Obj} (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    yonedaK5L T h g f k x = yonedaK5R T h g f k x :=
  ωFwdRaw_ta1_core T h g f k x

def yonedaOmegaBackward (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :=
  ((st T).hom a d).vcomp (((st T).hom a d).eqToHom₂ (((st T).hom a d).id_comp₁ (ωFwdSrc T h g f)).symm)
    (((st T).hom a d).vcomp (ωFwdInv T h g f)
      (((st T).hom a d).eqToHom₂ (((st T).hom a d).assoc₁
        ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
        (stBinCompTo' T h (T.comp₁ g f)) (y₂_st T (T.assoc₂ h g f)))))

/-- A relation on parallel three-cells, tested on the two reduced pentagon paths. -/
def GrayAssocCompare (S : GPSTricategory) (G : GrayCategory)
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
    (P : ∀ {x y : (G.hom (F.mapObj a) (F.mapObj e)).Obj}
      {u v : (G.hom (F.mapObj a) (F.mapObj e)).Hom x y},
      (G.hom (F.mapObj a) (F.mapObj e)).Hom2 u v →
      (G.hom (F.mapObj a) (F.mapObj e)).Hom2 u v → Prop) : Prop :=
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
    ∀ h1 h2 h3 h4, P
      (C.vcomp (C.vcomp (C.eqToHom₂ h1)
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
        (C.hcomp (C.id₂ eR.inv) (grayAssocMergePent S G F k h g f)))
      (s2UnmateNat eL.toS2Equiv eR.toS2Equiv
        (C.vcomp t (C.vcomp (grayAssocRHS_body S G F k h g f) u)))

theorem gray_assoc_coh_of_compare (S : GPSTricategory) (G : GrayCategory)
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
    (P : ∀ {x y : (G.hom (F.mapObj a) (F.mapObj e)).Obj}
      {u v : (G.hom (F.mapObj a) (F.mapObj e)).Hom x y},
      (G.hom (F.mapObj a) (F.mapObj e)).Hom2 u v →
      (G.hom (F.mapObj a) (F.mapObj e)).Hom2 u v → Prop)
    (close : ∀ {x y : (G.hom (F.mapObj a) (F.mapObj e)).Obj}
      {u v : (G.hom (F.mapObj a) (F.mapObj e)).Hom x y}
      (l r : (G.hom (F.mapObj a) (F.mapObj e)).Hom2 u v), P l r → l = r)
    (hP : GrayAssocCompare S G F k h g f ωInv1 ωInv2 P) :
    F.assocCohLHS k h g f = F.assocCohRHS k h g f :=
  gray_assoc_coh S G F k h g f ωInv1 hω1 ωInv2 hω2
    (fun h1 h2 h3 h4 => close _ _ (hP h1 h2 h3 h4))

/-- Two remaining pointwise evaluation identities, for the left and right pastings. -/
def YonedaAssocEval (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) : Prop :=
  GrayAssocCompare T (st T) (yonedaTrihomPre T) k h g f
    (yonedaOmegaBackward T (T.comp₁ k h) g f) (yonedaOmegaBackward T k h (T.comp₁ g f))
    (fun l r => (∀ z (x : T.Hom₁ z a), HEq ((l.app z).app x) (yonedaK5L T k h g x f)) ∧
      (∀ z (x : T.Hom₁ z a), HEq ((r.app z).app x) (yonedaK5R T k h g x f)))

private theorem yonedaAssocExt (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    {p q : (st T).Hom₁ a e} {u v : ((st T).hom a e).Hom p q}
    (l r : ((st T).hom a e).Hom2 u v)
    (hl : ∀ z (x : T.Hom₁ z a), HEq ((l.app z).app x) (yonedaK5L T k h g x f))
    (hr : ∀ z (x : T.Hom₁ z a), HEq ((r.app z).app x) (yonedaK5R T k h g x f)) :
    l = r :=
  st_hom2_ext_fwd T l r (fun z x => eq_of_heq
    ((hl z x).trans ((heq_of_eq (yonedaK5_paths T k h g x f)).trans (hr z x).symm)))

theorem yoneda_assoc_coh_of_eval (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (hEval : YonedaAssocEval T k h g f) :
    (yonedaTrihomPre T).assocCohLHS k h g f = (yonedaTrihomPre T).assocCohRHS k h g f :=
  gray_assoc_coh_of_compare T (st T) (yonedaTrihomPre T) k h g f
    (yonedaOmegaBackward T (T.comp₁ k h) g f) (yonedaωHom_unmate T (T.comp₁ k h) g f)
    (yonedaOmegaBackward T k h (T.comp₁ g f)) (yonedaωHom_unmate T k h (T.comp₁ g f))
    (fun l r => (∀ z (x : T.Hom₁ z a), HEq ((l.app z).app x) (yonedaK5L T k h g x f)) ∧
      (∀ z (x : T.Hom₁ z a), HEq ((r.app z).app x) (yonedaK5R T k h g x f)))
    (fun l r he => yonedaAssocExt T k h g f l r he.1 he.2) hEval

/-- Evaluation of the last right-hand K5 face. -/
theorem yonedaAssocWhiskerR (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₃ (ωFwdInv T k h g) (.cons f .nil)).app z).app x)
      (lift32 (T.hom z e) (T.pentHom k h g (T.comp₁ f x))) :=
  st_whiskerR₃_app_app_heq_of T (ωFwdInv T k h g) (.cons f .nil) z x (T.comp₁ f x) rfl
    (ωFwdInv_app_app_heq T k h g (T.comp₁ f x))

/-- Left whiskering acts by the strictification of composition with k. -/
theorem yonedaAssocWhiskerL (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (x : T.Hom₁ z a) :
    let B := T.hom z e
    let s := B.vcomp (T.comp2L_split k (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x))
      (B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) (T.pentHom h g f x))
        (B.vcomp (T.comp2L_merge k (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
          (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))
          (B.hcomp (B.id₂ (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))))
            (T.comp2L_merge k (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))))
    HEq ((((st T).whiskerL₃ (.cons k .nil) (ωFwdInv T h g f)).app z).app x)
      (lift32 B s) := by
  intro B s
  refine (st_whiskerL₃_app_app_heq T (.cons k .nil) (ωFwdInv T h g f) z x).trans ?_
  exact (s2_mapHom2_heq ((eval1G T (.cons k .nil)).app z)
    (ωFwdTgt_app_app_eq T h g f x) (ωFwdSrc_app_app_eq T h g f x)
    (ωFwdInv_app_app_heq T h g f x)).trans
      (heq_of_eq (strictifyMap_lift32 (gpsCompL T z d e k) (T.pentHom h g f x)))

/-- Comparison for a three-edge path followed by a 2-cell and a binary split. -/
theorem yonedaAssocLift32 (B : Bicategory) {x y z t u : B.Obj}
    {a : B.Hom z t} {b : B.Hom y z} {c : B.Hom x y}
    {d : B.Hom u t} {e : B.Hom x u} {m : B.Hom x z} {p q : B.Hom x t}
    (μ : B.Hom2 (B.comp₁ b c) m) (ν : B.Hom2 (B.comp₁ a m) p)
    (θ : B.Hom2 p q) (δ : B.Hom2 q (B.comp₁ d e)) :
    let S := strictifyBicat B
    S.vcomp (S.vcomp (lift12 B δ) (lift1 B θ))
      (S.vcomp (lift21 B ν) (S.hcomp (S.id₂ (.cons a .nil)) (lift21 B μ))) =
      lift32 B (B.vcomp δ (B.vcomp θ (B.vcomp ν (B.hcomp (B.id₂ a) μ)))) := by
  intro S
  let w := S.hcomp (S.id₂ (.cons a .nil)) (lift21 B μ)
  have hw : B.vcomp (r2Hom B a m) w =
      B.vcomp (B.hcomp (B.id₂ a) μ) (r3Hom B a b c) := by
    rw [← r2_conj_hcomp_id_lift21 B a μ, B.vcomp_assoc, B.vcomp_assoc,
      r3_inv_hom, B.vcomp_id]
  change B.vcomp (B.vcomp (lift12 B δ) (lift1 B θ)) (B.vcomp (lift21 B ν) w) =
    B.vcomp (r2Inv B d e) (B.vcomp _ (r3Hom B a b c))
  rw [lift12_eq_rightUnitor, lift21_eq_rightUnitor]
  simp only [B.vcomp_assoc]
  rw [hw, ← B.vcomp_assoc (lift1 B θ), ← B.vcomp_assoc (B.rightUnitorHom q),
    r1_conj_lift1]


/-- Evaluate the compositor corrections around a 3-cell from three edges to two. -/
theorem yonedaAssocMap32 (T : GPSTricategory) {a e z : T.Obj}
    {A B C D E : T.Hom₁ a e}
    (u : T.Hom₂ A B) (v : T.Hom₂ B C) (w : T.Hom₂ C D)
    (s : T.Hom₂ A E) (t : T.Hom₂ E D)
    (θ : T.Hom₃ (T.vcomp₂ w (T.vcomp₂ v u)) (T.vcomp₂ t s)) (x : T.Hom₁ z a) :
    let H := (st T).hom a e
    let M := stToFun T a e
    let δ := H.vcomp (M.mapCompInv t s) (M.mapHom2 θ)
    let μ := H.vcomp (M.mapCompHom w (T.vcomp₂ v u))
      (H.hcomp (H.id₂ (M.mapHom w)) (M.mapCompHom v u))
    (((H.vcomp δ μ).app z).app x) =
      lift32 (T.hom z e)
        (T.vcomp₃ (T.comp2R_split t s x)
          (T.vcomp₃ (T.comp₃ θ (T.id₃ (T.id₂ x)))
            (T.vcomp₃ (T.comp2R_merge w (T.vcomp₂ v u) x)
              (T.hcomp₃ (T.id₃ (T.comp₂ w (T.id₂ x))) (T.comp2R_merge v u x))))) := by
  intro H M δ μ
  let S := strictifyBicat (T.hom z e)
  change S.vcomp
    (S.vcomp ((((stToFun T a e).mapCompInv t s).app z).app x)
      (lift1 (T.hom z e) (T.comp₃ θ (T.id₃ (T.id₂ x)))))
    (S.vcomp ((((stToFun T a e).mapCompHom w (T.vcomp₂ v u)).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.comp₂ w (T.id₂ x)) .nil))
        ((((stToFun T a e).mapCompHom v u).app z).app x))) = _
  have h₁ := stToFun_compHom_app_fwd T v u z x
  have h₂ := stToFun_compHom_app_fwd T w (T.vcomp₂ v u) z x
  rw [stToFun_compInv_app_fwd T t s z x, h₁, h₂]
  exact yonedaAssocLift32 (T.hom z e) (T.comp2R_merge v u x)
    (T.comp2R_merge w (T.vcomp₂ v u) x) (T.comp₃ θ (T.id₃ (T.id₂ x))) (T.comp2R_split t s x)

set_option maxHeartbeats 500000 in
/-- The two compositor corrections combine before evaluating at the test arrow. -/
theorem yonedaAssocP1 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (x : T.Hom₁ z a) :
    let H := (st T).hom a e
    let M := stToFun T a e
    let u := T.comp₂ (T.assoc₂ k h g) (T.id₂ f)
    let v := T.assoc₂ k (T.comp₁ h g) f
    let w := T.comp₂ (T.id₂ k) (T.assoc₂ h g f)
    let s := T.assoc₂ (T.comp₁ k h) g f
    let t := T.assoc₂ k h (T.comp₁ g f)
    let δ := H.vcomp (M.mapCompInv t s) (M.mapHom2 (T.pentHom k h g f))
    let μ := grayAssocMergePent T (st T) (yonedaTrihomPre T) k h g f
    (((H.vcomp δ μ).app z).app x) =
      lift32 (T.hom z e)
        (T.vcomp₃ (T.comp2R_split t s x)
          (T.vcomp₃ (T.comp₃ (T.pentHom k h g f) (T.id₃ (T.id₂ x)))
            (T.vcomp₃ (T.comp2R_merge w (T.vcomp₂ v u) x)
              (T.hcomp₃ (T.id₃ (T.comp₂ w (T.id₂ x))) (T.comp2R_merge v u x))))) := by
  intro H M u v w s t δ μ
  have hm : μ = H.vcomp (M.mapCompHom w (T.vcomp₂ v u))
      (H.hcomp (H.id₂ (M.mapHom w)) (M.mapCompHom v u)) := rfl
  refine Eq.trans (congrArg (fun q => (((H.vcomp δ q).app z).app x)) hm) ?_
  exact yonedaAssocMap32 T u v w s t (T.pentHom k h g f) x

/-! ## Pointwise Evaluation of Unmated LHS (4 faces) and RHS (5 faces) -/

private theorem s2_hcomp_idR_idR_heq (C : Strict2Cat) {w x y z : C.Obj}
    {u₁ u₂ : C.Hom y z} (α : C.Hom2 u₁ u₂) (v : C.Hom x y) (p : C.Hom w x) :
    HEq (C.hcomp (C.hcomp α (C.id₂ v)) (C.id₂ p)) (C.hcomp α (C.id₂ (C.comp₁ v p))) := by
  have h := C.hcomp_assoc α (C.id₂ v) (C.id₂ p)
  rw [C.hcomp_id v p] at h
  have hL : ∀ {a b c : C.Hom w z} (e : b = c) (f : C.Hom2 a b), HEq (C.vcomp (C.eqToHom₂ e) f) f := by
    intro _ _ _ e f; cases e; exact heq_of_eq (C.id_vcomp f)
  have hR : ∀ {a b c : C.Hom w z} (e : a = b) (f : C.Hom2 b c), HEq (C.vcomp f (C.eqToHom₂ e)) f := by
    intro _ _ _ e f; cases e; exact heq_of_eq (C.vcomp_id f)
  exact (hL _ _).symm.trans ((heq_of_eq h).trans (hR _ _))

private theorem s2_hcomp_idL_idR_swap_heq (C : Strict2Cat) {w x y z : C.Obj}
    (u : C.Hom y z) {v₁ v₂ : C.Hom x y} (α : C.Hom2 v₁ v₂) (p : C.Hom w x) :
    HEq (C.hcomp (C.hcomp (C.id₂ u) α) (C.id₂ p)) (C.hcomp (C.id₂ u) (C.hcomp α (C.id₂ p))) := by
  have h := C.hcomp_assoc (C.id₂ u) α (C.id₂ p)
  have hL : ∀ {a b c : C.Hom w z} (e : b = c) (f : C.Hom2 a b), HEq (C.vcomp (C.eqToHom₂ e) f) f := by
    intro _ _ _ e f; cases e; exact heq_of_eq (C.id_vcomp f)
  have hR : ∀ {a b c : C.Hom w z} (e : a = b) (f : C.Hom2 b c), HEq (C.vcomp f (C.eqToHom₂ e)) f := by
    intro _ _ _ e f; cases e; exact heq_of_eq (C.vcomp_id f)
  exact (hL _ _).symm.trans ((heq_of_eq h).trans (hR _ _))

private theorem s2_assocLHS_merge_push {C : Strict2Cat} {x y z : C.Obj}
    {u₂ u₃ u₄ u₅ u₆ u₇ u₈ : C.Hom x z}
    (eR : C.Hom y z) {a b c : C.Hom x y}
    (h1 : u₇ = u₈) (f4 : C.Hom2 u₆ u₇) (h2 : u₅ = u₆) (f3 : C.Hom2 u₄ u₅)
    (h3 : u₃ = u₄) (f2 : C.Hom2 u₂ u₃) (h4 : C.comp₁ eR c = u₂)
    (δ : C.Hom2 b c) (μ : C.Hom2 a b) :
    C.vcomp (C.vcomp (C.eqToHom₂ h1)
      (C.vcomp f4 (C.vcomp (C.eqToHom₂ h2) (C.vcomp f3 (C.vcomp (C.eqToHom₂ h3) (C.vcomp f2
        (C.vcomp (C.eqToHom₂ h4) (C.hcomp (C.id₂ eR) δ))))))))
      (C.hcomp (C.id₂ eR) μ) =
    C.vcomp (C.eqToHom₂ h1)
      (C.vcomp f4 (C.vcomp (C.eqToHom₂ h2) (C.vcomp f3 (C.vcomp (C.eqToHom₂ h3) (C.vcomp f2
        (C.vcomp (C.eqToHom₂ h4) (C.hcomp (C.id₂ eR) (C.vcomp δ μ)))))))) := by
  simp only [C.vcomp_assoc, C.interchange, C.id_vcomp]

private theorem r3_conj_lift23_e2 (B : Bicategory) {x0 x1 x2 x3 x4 : B.Obj}
    {f : B.Hom x2 x4} {g : B.Hom x0 x2}
    {a : B.Hom x3 x4} {b : B.Hom x1 x3} {c : B.Hom x0 x1}
    (m : B.Hom2 (B.comp₁ f g) (B.comp₁ a (B.comp₁ b c))) :
    B.vcomp (r3Hom B a b c) (B.vcomp (lift23 B m) (r2Inv B f g)) = m := by
  dsimp only [lift23]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (r3Hom B a b c), r3_hom_inv, B.id_vcomp, r2_hom_inv, B.vcomp_id]

private theorem r3_conj_hcomp_idInv_id_e2 (B : Bicategory) {x y z : B.Obj}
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
  rw [eq_of_heq (s2_hcomp_idR_idR_heq (strictifyBicat B) d' (.cons e' .nil) (.cons v₁ .nil)),
      strictifyBicat_hcomp_idInv_id B d (.cons e' (.cons v₁ .nil))]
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

private theorem r3_conj_hcomp_id_idInvR_e2 (B : Bicategory) {x y z : B.Obj}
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
  rw [eq_of_heq (s2_hcomp_idL_idR_swap_heq (strictifyBicat B) (.cons e .nil) d' (.cons v₁ .nil)),
      strictifyBicat_hcomp_idInv_id B d (.cons v₁ .nil)]
  let inner1 : (strictifyBicat B).Hom2 (.cons k (.cons v₁ .nil)) (.cons v₁ .nil) :=
    B.vcomp (B.leftUnitorHom (B.comp₁ v₁ (B.id₁ x)))
      (B.hcomp d (B.id₂ (B.comp₁ v₁ (B.id₁ x))))
  have hid_e : (strictifyBicat B).id₂ (.cons e .nil) = lift1 B (B.id₂ e) :=
    (B.hcomp_id e (B.id₁ y)).symm
  have hcons_e : (strictifyBicat B).hcomp ((strictifyBicat B).id₂ (.cons e .nil)) inner1 =
      B.hcomp (B.id₂ e) inner1 := by
    rw [hid_e]; exact strictifyBicat_hcomp_cons1_left B (B.id₂ e) inner1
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

/-- Algebraic simplification of `χInvR` at `(z, x)` for any 2-cell `β : g₁ ⇛ g₂` and 1-cell `f`. -/
private theorem yonedaAssocChiInvR_alg (T : GPSTricategory) {z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} (β : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let rTgt := T.comp₂ β (T.id₂ (T.comp₁ f x))
    let a2 := T.assoc₂ g₁ f x
    let k := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f) (T.id₂ x))
    let d_f := (T.comp z a b).mapIdInv (f, x)
    let d_k := (T.comp z b c).mapIdInv (g₁, T.comp₁ f x)
    let d_tot := B.vcomp d_k (T.comp₃ (T.id₃ (T.id₂ g₁)) d_f)
    let d_tot' : S.Hom2 (.cons k .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ g₁ (T.comp₁ f x))))
        (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ g₁ (T.comp₁ f x)))))
    S.vcomp
      (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil)))
      (lift23 B (yonedaCompNatBicat T z β (T.id₂ f) x)) =
    lift2 B ((y2NatMod T z a b c β x).app f) := by
  intro B S rTgt a2 k d_f d_k d_tot d_tot'
  let v1 := T.assoc₂ g₂ f x
  let v2 := T.comp₂ (T.comp₂ β (T.id₂ f)) (T.id₂ x)
  let m : B.Hom2 (B.comp₁ v1 v2) (B.comp₁ rTgt a2) := (y2NatMod T z a b c β x).app f
  change _ = lift2 B m
  apply bicat_cancel_left_inv B (r2Inv B rTgt a2) (r2Hom B rTgt a2) (r2_inv_hom B rTgt a2)
  apply bicat_cancel_right_inv B (r2Inv B v1 v2) (r2Hom B v1 v2) (r2_inv_hom B v1 v2)
  rw [B.vcomp_assoc, B.vcomp_assoc (r2Hom B rTgt a2) (lift2 B m), r2_conj_lift2 B m]
  have hSplit :
      B.vcomp (r2Hom B rTgt a2)
        (B.vcomp (S.vcomp (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil)))
          (lift23 B (yonedaCompNatBicat T z β (T.id₂ f) x))) (r2Inv B v1 v2)) =
      B.vcomp
        (B.vcomp (r2Hom B rTgt a2)
          (B.vcomp (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil)))
            (r3Inv B rTgt k a2)))
        (B.vcomp (r3Hom B rTgt k a2)
          (B.vcomp (lift23 B (yonedaCompNatBicat T z β (T.id₂ f) x)) (r2Inv B v1 v2))) := by
    change B.vcomp (r2Hom B rTgt a2) (B.vcomp (B.vcomp _ _) (r2Inv B v1 v2)) = _
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (r3Inv B rTgt k a2), r3_inv_hom, B.id_vcomp]
  rw [hSplit, r3_conj_hcomp_id_idInvR_e2 B rTgt a2 d_tot,
      r3_conj_lift23_e2 B (yonedaCompNatBicat T z β (T.id₂ f) x)]
  dsimp only [yonedaCompNatBicat]
  rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv rTgt k a2), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc, B.interchange, B.id_vcomp]
  have hSplitNat :
      B.vcomp (B.hcomp (B.id₂ rTgt) (T.comp₃ (T.id₃ (T.id₂ g₁)) d_f))
        (gpsComp2Split T β (T.comp₂ (T.id₂ f) (T.id₂ x))) =
      B.vcomp (gpsComp2Split T β (T.id₂ (T.comp₁ f x)))
        (T.comp₃ (T.id₃ β) d_f) := by
    dsimp only [B, gpsComp2Split, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    let P := (T.hom b c).prod (T.hom z b)
    let u₀ : P.Hom (g₁, T.comp₁ f x) (g₂, T.comp₁ f x) := (β, T.id₂ (T.comp₁ f x))
    have hNat := (T.comp z b c).mapCompInv_natural
      (a := (g₁, T.comp₁ f x)) (b := (g₁, T.comp₁ f x)) (c := (g₂, T.comp₁ f x))
      (P.id₂ u₀)
      (((T.hom b c).id₂ (T.id₂ g₁), d_f) :
        P.Hom2 (T.id₂ g₁, T.comp₂ (T.id₂ f) (T.id₂ x)) (T.id₂ g₁, T.id₂ (T.comp₁ f x)))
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
        (B.hcomp (B.id₂ rTgt) (T.comp₃ (T.id₃ (T.id₂ g₁)) d_f)) := by
    dsimp only [d_tot]; rw [B.interchange, B.id_vcomp]
  rw [hdtot, B.vcomp_assoc (B.rightUnitorHom rTgt), B.vcomp_assoc (B.hcomp (B.id₂ rTgt) d_k),
      hSplitNat, ← B.vcomp_assoc (B.hcomp (B.id₂ rTgt) d_k), ← B.vcomp_assoc (B.rightUnitorHom rTgt),
      gpsComp2Split_cancel_right T β (T.comp₁ f x), B.id_vcomp]
  rfl

/-- Algebraic simplification of `χInvL` at `(z, x)` for any 1-cell `k` and 2-cell `α : f₁ ⇛ f₂`. -/
private theorem yonedaAssocChiInvL_alg (T : GPSTricategory) {z a b c : T.Obj}
    (k : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z c
    let S := strictifyBicat B
    let w1 := T.comp₂ (T.id₂ k) (T.comp₂ α (T.id₂ x))
    let u3 := T.assoc₂ k f₁ x
    let k0 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ f₂ x))
    let d := (T.comp z b c).mapIdInv (k, T.comp₁ f₂ x)
    let d' : S.Hom2 (.cons k0 .nil) .nil :=
      B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ k (T.comp₁ f₂ x))))
        (B.hcomp d (B.id₂ (B.id₁ (T.comp₁ k (T.comp₁ f₂ x)))))
    S.vcomp
      (S.hcomp (S.hcomp d' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil)))
      (lift23 B (yonedaCompNatBicat T z (T.id₂ k) α x)) =
    lift2 B ((T.assoc z a b c).toFun.natHom
      (a := ((k, f₁), x)) (b := ((k, f₂), x)) ((T.id₂ k, α), T.id₂ x)) := by
  intro B S w1 u3 k0 d d'
  let v1 := T.assoc₂ k f₂ x
  let t1 := T.comp₂ (T.comp₂ (T.id₂ k) α) (T.id₂ x)
  apply bicat_cancel_left_inv B (r2Inv B w1 u3) (r2Hom B w1 u3) (r2_inv_hom B w1 u3)
  apply bicat_cancel_right_inv B (r2Inv B v1 t1) (r2Hom B v1 t1) (r2_inv_hom B v1 t1)
  rw [B.vcomp_assoc (r2Hom B w1 u3), B.vcomp_assoc (r2Hom B w1 u3)]
  erw [r2_conj_lift2 B ((T.assoc z a b c).toFun.natHom
        (a := ((k, f₁), x)) (b := ((k, f₂), x)) ((T.id₂ k, α), T.id₂ x))]
  have hSplit :
      B.vcomp (r2Hom B w1 u3)
        (B.vcomp (S.vcomp (S.hcomp (S.hcomp d' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil)))
          (lift23 B (yonedaCompNatBicat T z (T.id₂ k) α x))) (r2Inv B v1 t1)) =
      B.vcomp
        (B.vcomp (r2Hom B w1 u3)
          (B.vcomp (S.hcomp (S.hcomp d' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil)))
            (r3Inv B k0 w1 u3)))
        (B.vcomp (r3Hom B k0 w1 u3)
          (B.vcomp (lift23 B (yonedaCompNatBicat T z (T.id₂ k) α x)) (r2Inv B v1 t1))) := by
    change B.vcomp (r2Hom B w1 u3) (B.vcomp (B.vcomp _ _) (r2Inv B v1 t1)) = _
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (r3Inv B k0 w1 u3), r3_inv_hom, B.id_vcomp]
  rw [hSplit, r3_conj_hcomp_idInv_id_e2 B w1 u3 d,
      r3_conj_lift23_e2 B (yonedaCompNatBicat T z (T.id₂ k) α x)]
  dsimp only [yonedaCompNatBicat]
  rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv k0 w1 u3), B.assoc_inv_hom, B.id_vcomp,
      ← B.vcomp_assoc, B.interchange, B.id_vcomp, B.vcomp_assoc,
      gpsComp2Split_cancel_left T k (T.comp₂ α (T.id₂ x)),
      B.hcomp_id, B.id_vcomp]

/-- Pointwise evaluation of `χInvR` (using `yonedaCompNatHom'`) at `(z, x)`. -/
private theorem yonedaAssocChiInvR_prime_heq (T : GPSTricategory) {z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} (β : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    (hIdR : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil))
        ((st T).whiskerL₂ (.cons g₁ .nil) (((st T).hom a b).id₁ (.cons f .nil))) =
        (st T).whiskerR₂ (y₂_st T β) (.cons f .nil)) :
    HEq
      (((((st T).hom a c).vcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdR)
            (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)))
              ((st T).whiskerL₃ (.cons g₁ .nil) (stMapIdInv T f))))
          (((st T).hom a c).id₂ (stBinCompTo' T g₁ f)))
        (yonedaCompNatHom' T β (T.id₂ f))).app z).app x)
      (lift2 (T.hom z c) ((y2NatMod T z a b c β x).app f)) := by
  let B := T.hom z c
  let S := strictifyBicat B
  let rTgt := T.comp₂ β (T.id₂ (T.comp₁ f x))
  let a2 := T.assoc₂ g₁ f x
  let k_p := T.comp₂ (T.id₂ g₁) (T.comp₂ (T.id₂ f) (T.id₂ x))
  let d_f := (T.comp z a b).mapIdInv (f, x)
  let d_k := (T.comp z b c).mapIdInv (g₁, T.comp₁ f x)
  let d_tot := B.vcomp d_k (T.comp₃ (T.id₃ (T.id₂ g₁)) d_f)
  let d_tot' : S.Hom2 (.cons k_p .nil) .nil :=
    B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ g₁ (T.comp₁ f x))))
      (B.hcomp d_tot (B.id₂ (B.id₁ (T.comp₁ g₁ (T.comp₁ f x)))))
  have hMapId_f : HEq ((((st T).whiskerL₃ (.cons g₁ .nil) (stMapIdInv T f)).app z).app x) d_tot' := by
    refine (st_whiskerL₃_app_app_heq T (.cons g₁ .nil) (stMapIdInv T f) z x).trans ?_
    have h0 := congrArg (strictifyMap (gpsCompL T z b c g₁)).mapHom2 (stMapIdInv_app_fwd T f z x)
    have h1 := strictifyMap_idInv_app (gpsCompL T z b c g₁) d_f
    have hMapId : (gpsCompL T z b c g₁).mapIdInv (T.comp₁ f x) = d_k := by
      dsimp only [gpsCompL, Pseudofunctor.comp, Pseudofunctor.fixLeft, d_k]
      rw [(T.comp z b c).map_id₂]
      first | exact (T.hom z c).id_vcomp _ | exact (T.hom z c).vcomp_id _
    rw [hMapId] at h1
    erw [h0]
    exact heq_of_eq h1
  have hrTgt_w : ((((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)).1.app z).app x) = .cons rTgt .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T β) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl)
  have hkp_w : ((((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T (T.id₂ f))).1.app z).app x) = .cons k_p .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons g₁ .nil) (y₂_st T (T.id₂ f)) z x)
  have hid_f_w : ((((st T).whiskerL₂ (.cons g₁ .nil) (((st T).hom a b).id₁ (.cons f .nil))).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons g₁ .nil) (((st T).hom a b).id₁ (.cons f .nil)) z x)
  have hIn : HEq
      (((((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)))
        ((st T).whiskerL₃ (.cons g₁ .nil) (stMapIdInv T f))).app z).app x)
      (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') :=
    st_hcomp_idL_app_app_heq T _ _ z x rfl rfl rfl
      (heq_of_eq hrTgt_w) (heq_of_eq hkp_w) (heq_of_eq hid_f_w) hMapId_f
  have hTop_eq : HEq
      (((((st T).hom a c).hcomp
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdR)
          (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)))
            ((st T).whiskerL₃ (.cons g₁ .nil) (stMapIdInv T f))))
        (((st T).hom a c).id₂ (stBinCompTo' T g₁ f))).app z).app x)
      (S.hcomp (S.hcomp (S.id₂ (.cons rTgt .nil)) d_tot') (S.id₂ (.cons a2 .nil))) :=
    st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl
      (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hrTgt_w hkp_w))
      (heq_of_eq hrTgt_w)
      (heq_of_eq (stBinCompTo'_app_app_eq T g₁ f z x))
      ((st_eqToHom₂_vcomp_left_heq T hIdR _ z x).trans hIn)
  have hSrc : (((((st T).hom a c).comp₁ (stBinCompTo' T g₂ f) (y₂_st T (T.comp₂ β (T.id₂ f)))).1.app z).app x) =
      .cons (T.assoc₂ g₂ f x) (.cons (T.comp₂ (T.comp₂ β (T.id₂ f)) (T.id₂ x)) .nil) :=
    st_comp₁_app_app_eq T _ _ z x (stBinCompTo'_app_app_eq T g₂ f z x) rfl
  have hMid : (((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T (T.id₂ f))) (stBinCompTo' T g₁ f)).1.app z).app x) =
      .cons rTgt (.cons k_p (.cons a2 .nil)) :=
    st_comp₁_app_app_eq T _ _ z x (st_comp₁_app_app_eq T _ _ z x hrTgt_w hkp_w) (stBinCompTo'_app_app_eq T g₁ f z x)
  have hTgt : (((((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)) (stBinCompTo' T g₁ f)).1.app z).app x) =
      .cons rTgt (.cons a2 .nil) :=
    st_comp₁_app_app_eq T _ _ z x hrTgt_w (stBinCompTo'_app_app_eq T g₁ f z x)
  exact (st_vcomp_app_app_heq_gen T _ _ z x rfl rfl
    (heq_of_eq hSrc) (heq_of_eq hMid) (heq_of_eq hTgt)
    hTop_eq (yonedaCompNatHom'_app_app_heq T β (T.id₂ f) z x)).trans
    (heq_of_eq (yonedaAssocChiInvR_alg T β f x))

/-- Pointwise evaluation of `χInvL` (using `yonedaCompNatHom'`) at `(z, x)`. -/
private theorem yonedaAssocChiInvL_prime_heq (T : GPSTricategory) {z a b c : T.Obj}
    (k : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a)
    (hIdL : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (((st T).hom b c).id₁ (.cons k .nil)) (.cons f₂ .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)) =
        (st T).whiskerL₂ (.cons k .nil) (y₂_st T α)) :
    HEq
      (((((st T).hom a c).vcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdL)
            (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons f₂ .nil))
              (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)))))
          (((st T).hom a c).id₂ (stBinCompTo' T k f₁)))
        (yonedaCompNatHom' T (T.id₂ k) α)).app z).app x)
      (lift2 (T.hom z c) ((T.assoc z a b c).toFun.natHom
        (a := ((k, f₁), x)) (b := ((k, f₂), x)) ((T.id₂ k, α), T.id₂ x))) := by
  let B := T.hom z c
  let S := strictifyBicat B
  let w1 := T.comp₂ (T.id₂ k) (T.comp₂ α (T.id₂ x))
  let u3 := T.assoc₂ k f₁ x
  let k0 := T.comp₂ (T.id₂ k) (T.id₂ (T.comp₁ f₂ x))
  let d := (T.comp z b c).mapIdInv (k, T.comp₁ f₂ x)
  let d' : S.Hom2 (.cons k0 .nil) .nil :=
    B.vcomp (B.leftUnitorHom (B.id₁ (T.comp₁ k (T.comp₁ f₂ x))))
      (B.hcomp d (B.id₂ (B.id₁ (T.comp₁ k (T.comp₁ f₂ x)))))
  have hMapId_k : HEq ((((st T).whiskerR₃ (stMapIdInv T k) (.cons f₂ .nil)).app z).app x) d' :=
    st_whiskerR₃_app_app_heq_of T (stMapIdInv T k) (.cons f₂ .nil) z x (T.comp₁ f₂ x) rfl
      (heq_of_eq (stMapIdInv_app_fwd T k z (T.comp₁ f₂ x)))
  have hk0_w : ((((st T).whiskerR₂ (y₂_st T (T.id₂ k)) (.cons f₂ .nil)).1.app z).app x) = .cons k0 .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.id₂ k)) (.cons f₂ .nil) z x (T.comp₁ f₂ x) rfl HEq.rfl)
  have hid_k_w : ((((st T).whiskerR₂ (((st T).hom b c).id₁ (.cons k .nil)) (.cons f₂ .nil)).1.app z).app x) = .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (((st T).hom b c).id₁ (.cons k .nil)) (.cons f₂ .nil) z x (T.comp₁ f₂ x) rfl HEq.rfl)
  have hw1_w : ((((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)).1.app z).app x) = .cons w1 .nil :=
    eq_of_heq (st_whiskerL₂_app_app_heq T (.cons k .nil) (y₂_st T α) z x)
  have hIn : HEq
      (((((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons f₂ .nil))
        (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)))).app z).app x)
      (S.hcomp d' (S.id₂ (.cons w1 .nil))) :=
    st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl
      (heq_of_eq hk0_w) (heq_of_eq hid_k_w) (heq_of_eq hw1_w) hMapId_k
  have hTop_eq : HEq
      (((((st T).hom a c).hcomp
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdL)
          (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons f₂ .nil))
            (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)))))
        (((st T).hom a c).id₂ (stBinCompTo' T k f₁))).app z).app x)
      (S.hcomp (S.hcomp d' (S.id₂ (.cons w1 .nil))) (S.id₂ (.cons u3 .nil))) :=
    st_hcomp_idR_app_app_heq T _ _ z x rfl rfl rfl
      (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hk0_w hw1_w))
      (heq_of_eq hw1_w)
      (heq_of_eq (stBinCompTo'_app_app_eq T k f₁ z x))
      ((st_eqToHom₂_vcomp_left_heq T hIdL _ z x).trans hIn)
  have hSrc : (((((st T).hom a c).comp₁ (stBinCompTo' T k f₂) (y₂_st T (T.comp₂ (T.id₂ k) α))).1.app z).app x) =
      .cons (T.assoc₂ k f₂ x) (.cons (T.comp₂ (T.comp₂ (T.id₂ k) α) (T.id₂ x)) .nil) :=
    st_comp₁_app_app_eq T _ _ z x (stBinCompTo'_app_app_eq T k f₂ z x) rfl
  have hMid : (((((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T (T.id₂ k)) (y₂_st T α)) (stBinCompTo' T k f₁)).1.app z).app x) =
      .cons k0 (.cons w1 (.cons u3 .nil)) :=
    st_comp₁_app_app_eq T _ _ z x (st_comp₁_app_app_eq T _ _ z x hk0_w hw1_w) (stBinCompTo'_app_app_eq T k f₁ z x)
  have hTgt : (((((st T).hom a c).comp₁ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)) (stBinCompTo' T k f₁)).1.app z).app x) =
      .cons w1 (.cons u3 .nil) :=
    st_comp₁_app_app_eq T _ _ z x hw1_w (stBinCompTo'_app_app_eq T k f₁ z x)
  exact (st_vcomp_app_app_heq_gen T _ _ z x rfl rfl
    (heq_of_eq hSrc) (heq_of_eq hMid) (heq_of_eq hTgt)
    hTop_eq (yonedaCompNatHom'_app_app_heq T (T.id₂ k) α z x)).trans
    (heq_of_eq (yonedaAssocChiInvL_alg T k α x))

private theorem yonedaCompNatHom_raw_eq_prime (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    yonedaCompNatHom T β α = yonedaCompNatHom' T β α := by
  have h := yonedaCompNatHom_eq_prime T β α
  dsimp only [S2EquivNat.ofPsNatAdjEquiv, yonedaTrihomData, yonedaCompAdj,
    PseudonaturalAdjointEquiv.symm, yonedaCompAdjFwd, psNatAdjointEquivOfPointwise, yonedaCompInv] at h
  exact h

private theorem yonedaAssocChiInvR_eq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} (β : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b)
    (hIdR : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil))
        ((st T).whiskerL₂ (.cons g₁ .nil) (((st T).hom a b).id₁ (.cons f .nil))) =
        (st T).whiskerR₂ (y₂_st T β) (.cons f .nil)) :
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdR)
          (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)))
            ((st T).whiskerL₃ (.cons g₁ .nil) (stMapIdInv T f))))
        (((st T).hom a c).id₂ (stBinCompTo' T g₁ f)))
      (yonedaCompNatHom T β (T.id₂ f)) =
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdR)
          (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)))
            ((st T).whiskerL₃ (.cons g₁ .nil) (stMapIdInv T f))))
        (((st T).hom a c).id₂ (stBinCompTo' T g₁ f)))
      (yonedaCompNatHom' T β (T.id₂ f)) :=
  congrArg (((st T).hom a c).vcomp _) (yonedaCompNatHom_raw_eq_prime T β (T.id₂ f))

private theorem yonedaAssocChiInvL_eq (T : GPSTricategory) {a b c : T.Obj}
    (k : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂)
    (hIdL : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (((st T).hom b c).id₁ (.cons k .nil)) (.cons f₂ .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)) =
        (st T).whiskerL₂ (.cons k .nil) (y₂_st T α)) :
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdL)
          (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons f₂ .nil))
            (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)))))
        (((st T).hom a c).id₂ (stBinCompTo' T k f₁)))
      (yonedaCompNatHom T (T.id₂ k) α) =
    ((st T).hom a c).vcomp
      (((st T).hom a c).hcomp
        (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdL)
          (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons f₂ .nil))
            (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)))))
        (((st T).hom a c).id₂ (stBinCompTo' T k f₁)))
      (yonedaCompNatHom' T (T.id₂ k) α) :=
  congrArg (((st T).hom a c).vcomp _) (yonedaCompNatHom_raw_eq_prime T (T.id₂ k) α)

private theorem yonedaAssocChiInvR_heq (T : GPSTricategory) {z a b c : T.Obj}
    {g₁ g₂ : T.Hom₁ b c} (β : T.Hom₂ g₁ g₂) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    (hIdR : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil))
        ((st T).whiskerL₂ (.cons g₁ .nil) (((st T).hom a b).id₁ (.cons f .nil))) =
        (st T).whiskerR₂ (y₂_st T β) (.cons f .nil)) :
    HEq
      (((((st T).hom a c).vcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdR)
            (((st T).hom a c).hcomp (((st T).hom a c).id₂ ((st T).whiskerR₂ (y₂_st T β) (.cons f .nil)))
              ((st T).whiskerL₃ (.cons g₁ .nil) (stMapIdInv T f))))
          (((st T).hom a c).id₂ (stBinCompTo' T g₁ f)))
        (yonedaCompNatHom T β (T.id₂ f))).app z).app x)
      (lift2 (T.hom z c) ((y2NatMod T z a b c β x).app f)) :=
  (heq_of_eq (congrArg (fun m => (m.app z).app x) (yonedaAssocChiInvR_eq T β f hIdR))).trans
    (yonedaAssocChiInvR_prime_heq T β f x hIdR)

private theorem yonedaAssocChiInvL_heq (T : GPSTricategory) {z a b c : T.Obj}
    (k : T.Hom₁ b c) {f₁ f₂ : T.Hom₁ a b} (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a)
    (hIdL : ((st T).hom a c).comp₁ ((st T).whiskerR₂ (((st T).hom b c).id₁ (.cons k .nil)) (.cons f₂ .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)) =
        (st T).whiskerL₂ (.cons k .nil) (y₂_st T α)) :
    HEq
      (((((st T).hom a c).vcomp
        (((st T).hom a c).hcomp
          (((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ hIdL)
            (((st T).hom a c).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons f₂ .nil))
              (((st T).hom a c).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T α)))))
          (((st T).hom a c).id₂ (stBinCompTo' T k f₁)))
        (yonedaCompNatHom T (T.id₂ k) α)).app z).app x)
      (lift2 (T.hom z c) ((T.assoc z a b c).toFun.natHom
        (a := ((k, f₁), x)) (b := ((k, f₂), x)) ((T.id₂ k, α), T.id₂ x))) :=
  (heq_of_eq (congrArg (fun m => (m.app z).app x) (yonedaAssocChiInvL_eq T k α hIdL))).trans
    (yonedaAssocChiInvL_prime_heq T k α x hIdL)

/-! ### Shared Pointwise 1-Cell Evaluation Helpers (Pure `st T` Terms) -/

private theorem st_whiskerL₂_binComp_app (T : GPSTricategory) {z a b c d : T.Obj}
    (k : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T g f)).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.assoc₂ g f x)) .nil :=
  eq_of_heq ((st_whiskerL₂_app_app_heq T (.cons k .nil) (stBinCompTo' T g f) z x).trans
    (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (stBinCompTo'_app_app_eq T g f z x))))

private theorem st_whiskerR₂_binComp_app (T : GPSTricategory) {z a b c d : T.Obj}
    (k : T.Hom₁ c d) (h : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).whiskerR₂ (stBinCompTo' T k h) (.cons f .nil)).1.app z).app x) =
      .cons (T.assoc₂ k h (T.comp₁ f x)) .nil :=
  eq_of_heq (st_whiskerR₂_app_app_heq_of T (stBinCompTo' T k h) (.cons f .nil) z x (T.comp₁ f x) rfl
    (heq_of_eq (stBinCompTo'_app_app_eq T k h z (T.comp₁ f x))))

private theorem st_omegaR_inv_app (T : GPSTricategory) {z a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).hom a d).comp₁
      ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
      (stBinCompTo' T h (T.comp₁ g f))).1.app z).app x =
      .cons (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)) (.cons (T.assoc₂ h (T.comp₁ g f) x) .nil) :=
  st_comp₁_app_app_eq T _ _ z x (st_whiskerL₂_binComp_app T h g f x)
    (stBinCompTo'_app_app_eq T h (T.comp₁ g f) z x)

private theorem st_omegaBwd_src_app (T : GPSTricategory) {z a b c d : T.Obj}
    (k : T.Hom₁ c d) (h : T.Hom₁ b c) (g : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).hom a d).comp₁
      (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T h g))
        (stBinCompTo' T k (T.comp₁ h g)))
      (y₂_st T (T.assoc₂ k h g))).1.app z).app x =
      .cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g x))
        (.cons (T.assoc₂ k (T.comp₁ h g) x) (.cons (T.comp₂ (T.assoc₂ k h g) (T.id₂ x)) .nil)) :=
  st_comp₁_app_app_eq T _ _ z x (st_omegaR_inv_app T k h g x) rfl

private theorem st_omegaBwd_tgt_app (T : GPSTricategory) {z a b c d : T.Obj}
    (k : T.Hom₁ c d) (h : T.Hom₁ b c) (g : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).hom a d).comp₁
      (((st T).hom a d).id₁ (.cons k (.cons h (.cons g .nil))))
      (ωFwdSrc T k h g)).1.app z).app x =
      .cons (T.assoc₂ k h (T.comp₁ g x)) (.cons (T.assoc₂ (T.comp₁ k h) g x) .nil) :=
  (congrArg (fun m => (m.1.app z).app x) (((st T).hom a d).id_comp₁ (ωFwdSrc T k h g))).trans
    (ωFwdSrc_app_app_eq T k h g x)

private theorem st_omegaR_inv_L_app (T : GPSTricategory) {z a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).whiskerL₂ (.cons k .nil)
      (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
        (stBinCompTo' T h (T.comp₁ g f)))).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
        (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x)) .nil) :=
  eq_of_heq ((st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
    (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_omegaR_inv_app T h g f x))))

private theorem st_assocRR_inv_app (T : GPSTricategory) {z a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).hom a e).comp₁
      ((st T).whiskerL₂ (.cons k .nil)
        (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
          (stBinCompTo' T h (T.comp₁ g f))))
      (stBinCompTo' T k (T.comp₁ h (T.comp₁ g f)))).1.app z).app x =
      .cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
        (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x))
          (.cons (T.assoc₂ k (T.comp₁ h (T.comp₁ g f)) x) .nil)) :=
  st_comp₁_app_app_eq T _ _ z x (st_omegaR_inv_L_app T k h g f x)
    (stBinCompTo'_app_app_eq T k (T.comp₁ h (T.comp₁ g f)) z x)

private theorem st_whiskerL₂_whiskerL₂_binComp_app (T : GPSTricategory) {z a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))) .nil :=
  eq_of_heq ((st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
    (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_whiskerL₂_binComp_app T h g f x))))

private theorem gray_whiskerL₃_vcomp_both {G : GrayCategory} {a b c : G.Obj}
    (q : G.Hom₁ b c) {p₁ p₂ : G.Hom₁ a b}
    {α α' β γ : (G.hom a b).Hom p₁ p₂}
    (h1 : β = γ) (h2 : α' = α) (Φ : (G.hom a b).Hom2 α β) :
    G.whiskerL₃ q ((G.hom a b).vcomp ((G.hom a b).eqToHom₂ h1)
      ((G.hom a b).vcomp Φ ((G.hom a b).eqToHom₂ h2))) =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (G.whiskerL₂ q) h1))
      ((G.hom a c).vcomp (G.whiskerL₃ q Φ)
        ((G.hom a c).eqToHom₂ (congrArg (G.whiskerL₂ q) h2))) := by
  rw [G.whiskerL₃_vcomp, G.whiskerL₃_vcomp, G.whiskerL₃_eqToHom₂, G.whiskerL₃_eqToHom₂]

private theorem gray_whiskerR₃_vcomp_both {G : GrayCategory} {a b c : G.Obj}
    {q₁ q₂ : G.Hom₁ b c} {α α' β γ : (G.hom b c).Hom q₁ q₂}
    (h1 : β = γ) (h2 : α' = α) (Φ : (G.hom b c).Hom2 α β) (p : G.Hom₁ a b) :
    G.whiskerR₃ ((G.hom b c).vcomp ((G.hom b c).eqToHom₂ h1)
      ((G.hom b c).vcomp Φ ((G.hom b c).eqToHom₂ h2))) p =
    (G.hom a c).vcomp ((G.hom a c).eqToHom₂ (congrArg (fun u => G.whiskerR₂ u p) h1))
      ((G.hom a c).vcomp (G.whiskerR₃ Φ p)
        ((G.hom a c).eqToHom₂ (congrArg (fun u => G.whiskerR₂ u p) h2))) := by
  rw [G.whiskerR₃_vcomp, G.whiskerR₃_vcomp, G.whiskerR₃_eqToHom₂, G.whiskerR₃_eqToHom₂]

private theorem st_whiskerL₃_vcomp_both (T : GPSTricategory) {a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b}
    {α α' β γ : ((st T).hom a b).Hom p₁ p₂}
    (h1 : β = γ) (h2 : α' = α) (Φ : ((st T).hom a b).Hom2 α β) :
    (st T).whiskerL₃ q (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h1)
      (((st T).hom a b).vcomp Φ (((st T).hom a b).eqToHom₂ h2))) =
    ((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ (congrArg ((st T).whiskerL₂ q) h1))
      (((st T).hom a c).vcomp ((st T).whiskerL₃ q Φ)
        (((st T).hom a c).eqToHom₂ (congrArg ((st T).whiskerL₂ q) h2))) :=
  gray_whiskerL₃_vcomp_both (G := st T) q h1 h2 Φ

private theorem st_whiskerR₃_vcomp_both (T : GPSTricategory) {a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {α α' β γ : ((st T).hom b c).Hom q₁ q₂}
    (h1 : β = γ) (h2 : α' = α) (Φ : ((st T).hom b c).Hom2 α β) (p : (st T).Hom₁ a b) :
    (st T).whiskerR₃ (((st T).hom b c).vcomp (((st T).hom b c).eqToHom₂ h1)
      (((st T).hom b c).vcomp Φ (((st T).hom b c).eqToHom₂ h2))) p =
    ((st T).hom a c).vcomp (((st T).hom a c).eqToHom₂ (congrArg (fun u => (st T).whiskerR₂ u p) h1))
      (((st T).hom a c).vcomp ((st T).whiskerR₃ Φ p)
        (((st T).hom a c).eqToHom₂ (congrArg (fun u => (st T).whiskerR₂ u p) h2))) :=
  gray_whiskerR₃_vcomp_both (G := st T) h1 h2 Φ p

private theorem st_whiskerL₃_vcomp_both_heq (T : GPSTricategory) {z a b c : T.Obj}
    (q : (st T).Hom₁ b c) {p₁ p₂ : (st T).Hom₁ a b}
    {α α' β γ : ((st T).hom a b).Hom p₁ p₂}
    (h1 : β = γ) (h2 : α' = α) (Φ : ((st T).hom a b).Hom2 α β) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerL₃ q (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h1)
      (((st T).hom a b).vcomp Φ (((st T).hom a b).eqToHom₂ h2)))).app z).app x)
      ((((st T).whiskerL₃ q Φ).app z).app x) := by
  subst h1; subst h2
  exact (heq_of_eq (congrArg (fun m => (m.app z).app x) (st_whiskerL₃_vcomp_both T q rfl rfl Φ))).trans
    (st_eqToHom₂_vcomp_both_heq T _ _ ((st T).whiskerL₃ q Φ) x)

private theorem st_whiskerR₃_vcomp_both_heq (T : GPSTricategory) {z a b c : T.Obj}
    {q₁ q₂ : (st T).Hom₁ b c} {α α' β γ : ((st T).hom b c).Hom q₁ q₂}
    (h1 : β = γ) (h2 : α' = α) (Φ : ((st T).hom b c).Hom2 α β) (p : (st T).Hom₁ a b) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₃ (((st T).hom b c).vcomp (((st T).hom b c).eqToHom₂ h1)
      (((st T).hom b c).vcomp Φ (((st T).hom b c).eqToHom₂ h2))) p).app z).app x)
      ((((st T).whiskerR₃ Φ p).app z).app x) := by
  subst h1; subst h2
  exact (heq_of_eq (congrArg (fun m => (m.app z).app x) (st_whiskerR₃_vcomp_both T rfl rfl Φ p))).trans
    (st_eqToHom₂_vcomp_both_heq T _ _ ((st T).whiskerR₃ Φ p) x)

private theorem yonedaOmegaBackward_app_app_heq (T : GPSTricategory) {z a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq (((yonedaOmegaBackward T h g f).app z).app x)
      (lift32 (T.hom z d) (T.pentHom h g f x)) :=
  (st_eqToHom₂_vcomp_both_heq T _ _ (ωFwdInv T h g f) x).trans (ωFwdInv_app_app_heq T h g f x)

private theorem yonedaOmegaBackward_whiskerL₃_heq (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    HEq ((((st T).whiskerL₃ (.cons k .nil) (yonedaOmegaBackward T h g f)).app z).app x)
      (lift32 B
        (B.vcomp (T.comp2L_split k (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x))
          (B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) (T.pentHom h g f x))
            (B.vcomp (T.comp2L_merge k (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
                (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))
              (B.hcomp (B.id₂ (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))))
                (T.comp2L_merge k (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x)))))))) := by
  intro B
  dsimp only [yonedaOmegaBackward]
  exact (st_whiskerL₃_vcomp_both_heq T (.cons k .nil) _ _ (ωFwdInv T h g f) x).trans
    (yonedaAssocWhiskerL T k h g f x)

private theorem yonedaOmegaBackward_whiskerR₃_heq (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq ((((st T).whiskerR₃ (yonedaOmegaBackward T k h g) (.cons f .nil)).app z).app x)
      (lift32 (T.hom z e) (T.pentHom k h g (T.comp₁ f x))) := by
  dsimp only [yonedaOmegaBackward]
  exact (st_whiskerR₃_vcomp_both_heq T _ _ (ωFwdInv T k h g) (.cons f .nil) x).trans
    (yonedaAssocWhiskerR T k h g f x)

private theorem yonedaOmegaBackward_unmate (T : GPSTricategory) {a b c d : T.Obj}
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
      yonedaOmegaBackward T h g f :=
  yonedaωHom_unmate T h g f

attribute [irreducible] yonedaOmegaBackward

private theorem st_comp₁_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r) (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z b)).Obj}
    (hp : (((gpsPullbackData T).eval p).app z).mapObj x = u)
    (hq : (((gpsPullbackData T).eval q).app z).mapObj x = v)
    (hr : (((gpsPullbackData T).eval r).app z).mapObj x = w)
    {g : (strictifyBicat (T.hom z b)).Hom v w}
    {f : (strictifyBicat (T.hom z b)).Hom u v}
    (hβ : HEq ((β.1.app z).app x) g) (hα : HEq ((α.1.app z).app x) f) :
    HEq (((((st T).hom a b).comp₁ β α).1.app z).app x)
      ((strictifyBicat (T.hom z b)).comp₁ g f) := by
  subst hp; subst hq; subst hr
  exact heq_of_eq (st_comp₁_app_app_eq T β α z x (eq_of_heq hβ) (eq_of_heq hα))

private theorem st_app_heq_of_eq {T : GPSTricategory} {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {m₁ m₂ : ((st T).hom a b).Hom p q}
    (h : m₁ = m₂) (z : T.Obj) (x : T.Hom₁ z a)
    {γ : Type} {v : γ} (hv : HEq ((m₂.1.app z).app x) v) :
    HEq ((m₁.1.app z).app x) v := by
  subst h; exact hv

private theorem stToFun_mapIdInv_eq' (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (stToFun T a b).mapIdInv f = stMapIdInv T f := rfl

private theorem st_vcomp4_app_app_heq (T : GPSTricategory) {a b z : T.Obj}
    {p q : (st T).Hom₁ a b}
    {u0 u1 u1' u2 u2' u3 u3' u4 u4' : ((st T).hom a b).Hom p q}
    (h1 : u4' = u4) (F4 : ((st T).hom a b).Hom2 u3 u4')
    (h2 : u3' = u3) (F3 : ((st T).hom a b).Hom2 u2 u3')
    (h3 : u2' = u2) (F2 : ((st T).hom a b).Hom2 u1 u2')
    (h4 : u1' = u1) (F1 : ((st T).hom a b).Hom2 u0 u1')
    (x : T.Hom₁ z a)
    {u v : (strictifyBicat (T.hom z b)).Obj}
    (hp : (((gpsPullbackData T).eval p).app z).mapObj x = u)
    (hq : (((gpsPullbackData T).eval q).app z).mapObj x = v)
    {n0 n1 n2 n3 n4 : (strictifyBicat (T.hom z b)).Hom u v}
    (hN0 : HEq ((u0.1.app z).app x) n0)
    (hN1 : HEq ((u1'.1.app z).app x) n1)
    (hN2 : HEq ((u2'.1.app z).app x) n2)
    (hN3 : HEq ((u3.1.app z).app x) n3)
    (hN4 : HEq ((u4'.1.app z).app x) n4)
    {v1 : (strictifyBicat (T.hom z b)).Hom2 n0 n1}
    {v2 : (strictifyBicat (T.hom z b)).Hom2 n1 n2}
    {v3 : (strictifyBicat (T.hom z b)).Hom2 n2 n3}
    {v4 : (strictifyBicat (T.hom z b)).Hom2 n3 n4}
    (hF4 : HEq ((F4.app z).app x) v4)
    (hF3 : HEq ((F3.app z).app x) v3)
    (hF2 : HEq ((F2.app z).app x) v2)
    (hF1 : HEq ((F1.app z).app x) v1) :
    HEq (((((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h1)
      (((st T).hom a b).vcomp F4
        (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h2)
          (((st T).hom a b).vcomp F3
            (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h3)
              (((st T).hom a b).vcomp F2
                (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h4) F1))))))).app z).app x)
      ((strictifyBicat (T.hom z b)).vcomp v4
        ((strictifyBicat (T.hom z b)).vcomp v3
          ((strictifyBicat (T.hom z b)).vcomp v2 v1))) := by
  subst h1; subst h2; subst h3; subst h4; subst hp; subst hq
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl hN0 hN3 hN4 hF4 ?_
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl hN0 hN2 hN3 hF3 ?_
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl hN0 hN1 hN2 hF2 ?_
  exact (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans hF1

private theorem st_vcomp5_app_app_heq (T : GPSTricategory) {a b z : T.Obj}
    {p q : (st T).Hom₁ a b}
    {u0 u0' u1 u1' u2 u2' u3 u3' u4 u4' u5 u5' : ((st T).hom a b).Hom p q}
    (h1 : u5' = u5) (F5 : ((st T).hom a b).Hom2 u4 u5')
    (h2 : u4' = u4) (F4 : ((st T).hom a b).Hom2 u3 u4')
    (h3 : u3' = u3) (F3 : ((st T).hom a b).Hom2 u2 u3')
    (h4 : u2' = u2) (F2 : ((st T).hom a b).Hom2 u1 u2')
    (h5 : u1' = u1) (F1 : ((st T).hom a b).Hom2 u0' u1')
    (h6 : u0 = u0')
    (x : T.Hom₁ z a)
    {u v : (strictifyBicat (T.hom z b)).Obj}
    (hp : (((gpsPullbackData T).eval p).app z).mapObj x = u)
    (hq : (((gpsPullbackData T).eval q).app z).mapObj x = v)
    {n0 n1 n2 n3 n4 n5 : (strictifyBicat (T.hom z b)).Hom u v}
    (hN0 : HEq ((u0'.1.app z).app x) n0)
    (hN1 : HEq ((u1'.1.app z).app x) n1)
    (hN2 : HEq ((u2'.1.app z).app x) n2)
    (hN3 : HEq ((u3'.1.app z).app x) n3)
    (hN4 : HEq ((u4'.1.app z).app x) n4)
    (hN5 : HEq ((u5'.1.app z).app x) n5)
    {v1 : (strictifyBicat (T.hom z b)).Hom2 n0 n1}
    {v2 : (strictifyBicat (T.hom z b)).Hom2 n1 n2}
    {v3 : (strictifyBicat (T.hom z b)).Hom2 n2 n3}
    {v4 : (strictifyBicat (T.hom z b)).Hom2 n3 n4}
    {v5 : (strictifyBicat (T.hom z b)).Hom2 n4 n5}
    (hF5 : HEq ((F5.app z).app x) v5)
    (hF4 : HEq ((F4.app z).app x) v4)
    (hF3 : HEq ((F3.app z).app x) v3)
    (hF2 : HEq ((F2.app z).app x) v2)
    (hF1 : HEq ((F1.app z).app x) v1) :
    HEq (((((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h1)
      (((st T).hom a b).vcomp F5
        (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h2)
          (((st T).hom a b).vcomp F4
            (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h3)
              (((st T).hom a b).vcomp F3
                (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h4)
                  (((st T).hom a b).vcomp F2
                    (((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h5)
                      (((st T).hom a b).vcomp F1 (((st T).hom a b).eqToHom₂ h6))))))))))).app z).app x)
      ((strictifyBicat (T.hom z b)).vcomp v5
        ((strictifyBicat (T.hom z b)).vcomp v4
          ((strictifyBicat (T.hom z b)).vcomp v3
            ((strictifyBicat (T.hom z b)).vcomp v2 v1)))) := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst hp; subst hq
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl hN0 hN4 hN5 hF5 ?_
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl hN0 hN3 hN4 hF4 ?_
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl hN0 hN2 hN3 hF3 ?_
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl hN0 hN1 hN2 hF2 ?_
  refine (st_eqToHom₂_vcomp_left_heq T rfl _ z x).trans ?_
  exact (st_eqToHom₂_vcomp_right_heq T _ rfl z x).trans hF1

/-! ### Per-Face LHS Evaluation Helpers (P1..P4, Pure `st T` Terms) -/

private theorem yonedaAssocLHS_face1 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp (((st T).hom a e).id₂
        (((st T).hom a e).comp₁
          ((st T).whiskerL₂ (.cons k .nil)
            (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
              (stBinCompTo' T h (T.comp₁ g f))))
          (stBinCompTo' T k (T.comp₁ h (T.comp₁ g f)))))
        (((st T).hom a e).vcomp
          (((st T).hom a e).vcomp ((stToFun T a e).mapCompInv (T.assoc₂ k h (T.comp₁ g f)) (T.assoc₂ (T.comp₁ k h) g f))
            ((stToFun T a e).mapHom2 (T.pentHom k h g f)))
          (((st T).hom a e).vcomp ((stToFun T a e).mapCompHom (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
              (T.vcomp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))
            (((st T).hom a e).hcomp (((st T).hom a e).id₂ (y₂_st T (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))))
              ((stToFun T a e).mapCompHom (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
          (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x))
            (.cons (T.assoc₂ k (T.comp₁ h (T.comp₁ g f)) x) .nil))))
        (lift32 B
          (B.vcomp (T.comp2R_split (T.assoc₂ k h (T.comp₁ g f)) (T.assoc₂ (T.comp₁ k h) g f) x)
            (B.vcomp (T.comp₃ (T.pentHom k h g f) (T.id₃ (T.id₂ x)))
              (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
                  (T.vcomp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) x)
                (B.hcomp (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ k) (T.assoc₂ h g f)) (T.id₂ x)))
                  (T.comp2R_merge (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) x))))))) :=
  st_hcomp_idL_app_app_heq T _ _ z x rfl rfl rfl
    (heq_of_eq (st_assocRR_inv_app T k h g f x)) HEq.rfl HEq.rfl
    (heq_of_eq (yonedaAssocP1 T k h g f x))

private theorem yonedaAssocLHS_face2 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))))
          (yonedaOmegaBackward T k h (T.comp₁ g f)))
        (((st T).hom a e).id₂ (y₂_st T (T.assoc₂ (T.comp₁ k h) g f)))).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))) .nil))
        (S.hcomp (lift32 B (T.pentHom k h (T.comp₁ g f) x))
          (S.id₂ (.cons (T.comp₂ (T.assoc₂ (T.comp₁ k h) g f) (T.id₂ x)) .nil)))) := by
  intro B S
  have hLL := st_whiskerL₂_whiskerL₂_binComp_app T k h g f x
  have hS := st_omegaBwd_src_app T k h (T.comp₁ g f) x
  have hT := st_omegaBwd_tgt_app T k h (T.comp₁ g f) x
  have hIn := st_hcomp_idL_app_app_heq T
    ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f)))
    (yonedaOmegaBackward T k h (T.comp₁ g f)) z x rfl rfl rfl
    (heq_of_eq hLL) (heq_of_eq hS) (heq_of_eq hT) (yonedaOmegaBackward_app_app_heq T k h (T.comp₁ g f) x)
  exact (st_hcomp_idR_app_app_heq T
    (((st T).hom a e).hcomp (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))))
      (yonedaOmegaBackward T k h (T.comp₁ g f)))
    (y₂_st T (T.assoc₂ (T.comp₁ k h) g f)) z x rfl rfl rfl
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hLL hS))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x hLL hT))
    HEq.rfl hIn).trans
    (s2_hcomp_idL_idR_swap_heq S (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))) .nil)
      (lift32 B (T.pentHom k h (T.comp₁ g f) x))
      (.cons (T.comp₂ (T.assoc₂ (T.comp₁ k h) g f) (T.id₂ x)) .nil))

private theorem yonedaAssocLHS_face3 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil)))))
          (((st T).hom a e).hcomp ((st T).interInv (stBinCompTo' T k h) (stBinCompTo' T g f))
            (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ k h) (T.comp₁ g f)))))
        (((st T).hom a e).id₂ (y₂_st T (T.assoc₂ (T.comp₁ k h) g f)))).app z).app x)
      (S.hcomp (lift2 B (T.assocNatR k h (T.assoc₂ g f x)))
        (S.id₂ (.cons (T.assoc₂ (T.comp₁ k h) (T.comp₁ g f) x)
          (.cons (T.comp₂ (T.assoc₂ (T.comp₁ k h) g f) (T.id₂ x)) .nil)))) := by
  intro B S
  have hLL_kh : ((((st T).whiskerL₂ ((st T).comp₁ (.cons k .nil) (.cons h .nil)) (stBinCompTo' T g f)).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))) .nil :=
    eq_of_heq ((st_whiskerL₂_app_app_heq T ((st T).comp₁ (.cons k .nil) (.cons h .nil)) (stBinCompTo' T g f) z x).trans
      (heq_of_eq (congrArg ((eval1G T ((st T).comp₁ (.cons k .nil) (.cons h .nil))).app z).mapHom
        (stBinCompTo'_app_app_eq T g f z x))))
  have heKH_Rg := st_whiskerR₂_binComp_app T k h (T.comp₁ g f) x
  have heKH_R : ((((st T).whiskerR₂ (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil))).1.app z).app x) =
      .cons (T.assoc₂ k h (T.comp₁ g (T.comp₁ f x))) .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil)) z x
      (T.comp₁ g (T.comp₁ f x)) rfl (heq_of_eq (stBinCompTo'_app_app_eq T k h z (T.comp₁ g (T.comp₁ f x)))))
  have heGF_Lk := st_whiskerL₂_binComp_app T (T.comp₁ k h) g f x
  have hLR := stBinCompTo'_app_app_eq T (T.comp₁ k h) (T.comp₁ g f) z x
  have hInterSrc := st_comp₁_app_app_eq T
    ((st T).whiskerL₂ ((st T).comp₁ (.cons k .nil) (.cons h .nil)) (stBinCompTo' T g f))
    ((st T).whiskerR₂ (stBinCompTo' T k h) (.cons (T.comp₁ g f) .nil)) z x hLL_kh heKH_Rg
  have hInterTgt := st_comp₁_app_app_eq T
    ((st T).whiskerR₂ (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil)))
    ((st T).whiskerL₂ (.cons (T.comp₁ k h) .nil) (stBinCompTo' T g f)) z x heKH_R heGF_Lk
  have hIn := st_hcomp_idR_app_app_heq T
    ((st T).interInv (stBinCompTo' T k h) (stBinCompTo' T g f))
    (stBinCompTo' T (T.comp₁ k h) (T.comp₁ g f)) z x rfl rfl rfl
    (heq_of_eq hInterSrc) (heq_of_eq hInterTgt)
    (heq_of_eq hLR) (yonedaAssocInterInv T k h g f x)
  have ha2_eq := (st T).assoc₁ (.cons k .nil) (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))
  exact (st_hcomp_idR_app_app_heq T
    (((st T).hom a e).hcomp
      (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ha2_eq))
      (((st T).hom a e).hcomp ((st T).interInv (stBinCompTo' T k h) (stBinCompTo' T g f))
        (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ k h) (T.comp₁ g f)))))
    (y₂_st T (T.assoc₂ (T.comp₁ k h) g f)) z x rfl rfl rfl
    (heq_of_eq ((eq_of_heq (st_comp₁_eqToHom₁_left_app_app_heq T ha2_eq rfl _ z x)).trans
      (st_comp₁_app_app_eq T _ _ z x hInterSrc hLR)))
    (heq_of_eq ((eq_of_heq (st_comp₁_eqToHom₁_left_app_app_heq T ha2_eq rfl _ z x)).trans
      (st_comp₁_app_app_eq T _ _ z x hInterTgt hLR)))
    HEq.rfl ((st_hcomp_idL_eqToHom₁_app_app_heq T ha2_eq rfl _ z x).trans hIn)).trans
    (s2_hcomp_idR_idR_heq S (lift2 B (T.assocNatR k h (T.assoc₂ g f x)))
      (.cons (T.assoc₂ (T.comp₁ k h) (T.comp₁ g f) x) .nil)
      (.cons (T.comp₂ (T.assoc₂ (T.comp₁ k h) g f) (T.id₂ x)) .nil))

private theorem yonedaAssocLHS_face4 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp
        (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil)))))
        (((st T).hom a e).hcomp (((st T).hom a e).id₂ ((st T).whiskerR₂ (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil))))
          (yonedaOmegaBackward T (T.comp₁ k h) g f))).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.assoc₂ k h (T.comp₁ g (T.comp₁ f x))) .nil))
        (lift32 B (T.pentHom (T.comp₁ k h) g f x))) := by
  intro B S
  have ha2_eq := (st T).assoc₁ (.cons k .nil) (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))
  have heKH_R : ((((st T).whiskerR₂ (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil))).1.app z).app x) =
      .cons (T.assoc₂ k h (T.comp₁ g (T.comp₁ f x))) .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil)) z x
      (T.comp₁ g (T.comp₁ f x)) rfl (heq_of_eq (stBinCompTo'_app_app_eq T k h z (T.comp₁ g (T.comp₁ f x)))))
  exact (st_hcomp_idL_eqToHom₁_app_app_heq T ha2_eq rfl _ z x).trans
    (st_hcomp_idL_app_app_heq T
      ((st T).whiskerR₂ (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil)))
      (yonedaOmegaBackward T (T.comp₁ k h) g f) z x rfl rfl rfl
      (heq_of_eq heKH_R)
      (heq_of_eq (st_omegaBwd_src_app T (T.comp₁ k h) g f x))
      (heq_of_eq (st_omegaBwd_tgt_app T (T.comp₁ k h) g f x))
      (yonedaOmegaBackward_app_app_heq T (T.comp₁ k h) g f x))

private theorem st_app_app_heq_of_hom2_heq {T : GPSTricategory} {a b z : T.Obj}
    {p₁ q₁ p₂ q₂ : (st T).Hom₁ a b}
    {u₁ v₁ : ((st T).hom a b).Hom p₁ q₁} {u₂ v₂ : ((st T).hom a b).Hom p₂ q₂}
    {Φ₁ : ((st T).hom a b).Hom2 u₁ v₁} {Φ₂ : ((st T).hom a b).Hom2 u₂ v₂}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) (hΦ : HEq Φ₁ Φ₂)
    (x : T.Hom₁ z a) {γ : Type} {w : γ}
    (h2 : HEq ((Φ₂.app z).app x) w) :
    HEq ((Φ₁.app z).app x) w := by
  subst hp; subst hq; subst hu; subst hv; subst hΦ; exact h2

private theorem yonedaAssocEval_lhs_core (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    {u4 : ((st T).hom a e).Hom (.cons (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f) .nil)
      ((st T).comp₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))))}
    (h1 : _ = u4) (h2 : _ = _) (h3 : _ = _) (h4 : _ = _) :
    HEq
      (((((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h1)
        (((st T).hom a e).vcomp
          (((st T).hom a e).hcomp
            (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil)))))
            (((st T).hom a e).hcomp (((st T).hom a e).id₂ ((st T).whiskerR₂ (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil))))
              (yonedaOmegaBackward T (T.comp₁ k h) g f)))
          (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h2)
            (((st T).hom a e).vcomp
              (((st T).hom a e).hcomp (((st T).hom a e).hcomp
                  (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil)))))
                  (((st T).hom a e).hcomp ((st T).interInv (stBinCompTo' T k h) (stBinCompTo' T g f))
                    (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ k h) (T.comp₁ g f)))))
                (((st T).hom a e).id₂ (y₂_st T (T.assoc₂ (T.comp₁ k h) g f))))
              (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h3)
                (((st T).hom a e).vcomp
                  (((st T).hom a e).hcomp (((st T).hom a e).hcomp
                      (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))))
                      (yonedaOmegaBackward T k h (T.comp₁ g f)))
                    (((st T).hom a e).id₂ (y₂_st T (T.assoc₂ (T.comp₁ k h) g f))))
                  (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h4)
                    (((st T).hom a e).hcomp (((st T).hom a e).id₂
                        (((st T).hom a e).comp₁
                          ((st T).whiskerL₂ (.cons k .nil)
                            (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
                              (stBinCompTo' T h (T.comp₁ g f))))
                          (stBinCompTo' T k (T.comp₁ h (T.comp₁ g f)))))
                      (((st T).hom a e).vcomp
                        (((st T).hom a e).vcomp ((stToFun T a e).mapCompInv (T.assoc₂ k h (T.comp₁ g f)) (T.assoc₂ (T.comp₁ k h) g f))
                          ((stToFun T a e).mapHom2 (T.pentHom k h g f)))
                        (((st T).hom a e).vcomp ((stToFun T a e).mapCompHom (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))
                            (T.vcomp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))
                          (((st T).hom a e).hcomp (((st T).hom a e).id₂ (y₂_st T (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))))
                            ((stToFun T a e).mapCompHom (T.assoc₂ k (T.comp₁ h g) f) (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)))))))))))))).app z).app x)
      (yonedaK5L T k h g x f) := by
  have ha2_eq := (st T).assoc₁ (.cons k .nil) (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))
  have heR_inv := st_assocRR_inv_app T k h g f x
  have heGF_LL := st_whiskerL₂_whiskerL₂_binComp_app T k h g f x
  have heKH_R : ((((st T).whiskerR₂ (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil))).1.app z).app x) =
      .cons (T.assoc₂ k h (T.comp₁ g (T.comp₁ f x))) .nil :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T (stBinCompTo' T k h) ((st T).comp₁ (.cons g .nil) (.cons f .nil)) z x
      (T.comp₁ g (T.comp₁ f x)) rfl (heq_of_eq (stBinCompTo'_app_app_eq T k h z (T.comp₁ g (T.comp₁ f x)))))
  have hNode0 := st_comp₁_app_app_eq T _
    (((st T).hom a e).comp₁ (y₂_st T (T.comp₂ (T.id₂ k) (T.assoc₂ h g f)))
      (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f)) (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)))))
    z x heR_inv (st_comp₁_app_app_eq T _ _ z x rfl (st_comp₁_app_app_eq T _ _ z x rfl rfl))
  have hNode1 := st_comp₁_app_app_eq T _
    (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k h (T.comp₁ g f))) (y₂_st T (T.assoc₂ (T.comp₁ k h) g f)))
    z x heR_inv (st_comp₁_app_app_eq T _ _ z x rfl rfl)
  have hNode2 := st_comp₁_app_app_eq T _ (y₂_st T (T.assoc₂ (T.comp₁ k h) g f)) z x
    (st_comp₁_app_app_eq T _ _ z x heGF_LL (st_omegaBwd_tgt_app T k h (T.comp₁ g f) x)) rfl
  have hNode3 := (eq_of_heq (st_comp₁_eqToHom₁_left_app_app_heq T ha2_eq rfl _ z x)).trans
    (st_comp₁_app_app_eq T _ _ z x heKH_R (st_omegaBwd_src_app T (T.comp₁ k h) g f x))
  have hNode4 := (eq_of_heq (st_comp₁_eqToHom₁_left_app_app_heq T ha2_eq rfl _ z x)).trans
    (st_comp₁_app_app_eq T _ _ z x heKH_R (st_omegaBwd_tgt_app T (T.comp₁ k h) g f x))
  exact st_vcomp4_app_app_heq T h1 _ h2 _ h3 _ h4 _ x rfl rfl
    (heq_of_eq hNode0) (heq_of_eq hNode1) (heq_of_eq hNode2) (heq_of_eq hNode3) (heq_of_eq hNode4)
    (yonedaAssocLHS_face4 T k h g f x)
    (yonedaAssocLHS_face3 T k h g f x)
    (yonedaAssocLHS_face2 T k h g f x)
    (yonedaAssocLHS_face1 T k h g f x)

/-- Left-hand side evaluation: the 4 unmated LHS factors evaluate at `(z, x)` to `yonedaK5L`. -/
private theorem yonedaAssocEval_lhs (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    GrayAssocCompare T (st T) (yonedaTrihomPre T) k h g f
      (yonedaOmegaBackward T (T.comp₁ k h) g f) (yonedaOmegaBackward T k h (T.comp₁ g f))
      (fun l _ => ∀ z (x : T.Hom₁ z a), HEq ((l.app z).app x) (yonedaK5L T k h g x f)) := by
  intro h1 h2 h3 h4 z x
  rw [s2_assocLHS_merge_push _ h1 _ h2 _ h3 _ h4 _ _]
  refine st_app_app_heq_of_hom2_heq rfl rfl ?_ ?_ ?_ x
    (yonedaAssocEval_lhs_core T k h g f x h1 h2 h3 h4)
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

/-! ### Per-Face RHS Evaluation Helpers (R1..R5, Pure `st T` Terms) -/

private theorem yonedaAssocRHS_face1_in (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    (hIdL : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (((st T).hom d e).id₁ (.cons k .nil)) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) =
        (st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp
          (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil)
            (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
              (stBinCompTo' T h (T.comp₁ g f)))))
          (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdL)
              (((st T).hom a e).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
                (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))))))
              (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
            (yonedaCompNatHom T (T.id₂ k) (T.assoc₂ h g f)))).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
          (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x)) .nil)))
        (lift2 B ((T.assoc z a d e).toFun.natHom
          (a := ((k, T.comp₁ (T.comp₁ h g) f), x)) (b := ((k, T.comp₁ h (T.comp₁ g f)), x))
          ((T.id₂ k, T.assoc₂ h g f), T.id₂ x)))) := by
  intro B S
  have heOmR_hgf_L := st_omegaR_inv_L_app T k h g f x
  have hχL_src := st_comp₁_app_app_eq T (stBinCompTo' T k (T.comp₁ h (T.comp₁ g f)))
    (y₂_st T (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))) z x
    (stBinCompTo'_app_app_eq T k (T.comp₁ h (T.comp₁ g f)) z x) rfl
  have hχL_tgt := st_comp₁_app_app_eq T
    ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f)))
    (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f)) z x
    (eq_of_heq (st_whiskerL₂_app_app_heq T (.cons k .nil) (y₂_st T (T.assoc₂ h g f)) z x))
    (stBinCompTo'_app_app_eq T k (T.comp₁ (T.comp₁ h g) f) z x)
  exact st_hcomp_idL_app_app_heq T
    ((st T).whiskerL₂ (.cons k .nil)
      (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
        (stBinCompTo' T h (T.comp₁ g f)))) _ z x rfl rfl rfl
    (heq_of_eq heOmR_hgf_L) (heq_of_eq hχL_src) (heq_of_eq hχL_tgt)
    (yonedaAssocChiInvL_heq T k (T.assoc₂ h g f) x hIdL)

private theorem yonedaAssocRHS_face1 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    (hIdL : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (((st T).hom d e).id₁ (.cons k .nil)) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) =
        (st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil)
            (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
              (stBinCompTo' T h (T.comp₁ g f)))))
          (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdL)
              (((st T).hom a e).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
                (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))))))
              (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
            (yonedaCompNatHom T (T.id₂ k) (T.assoc₂ h g f))))
        (((st T).hom a e).id₂ (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)))))).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
          (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x)) .nil)))
        (S.hcomp (lift2 B ((T.assoc z a d e).toFun.natHom
          (a := ((k, T.comp₁ (T.comp₁ h g) f), x)) (b := ((k, T.comp₁ h (T.comp₁ g f)), x))
          ((T.id₂ k, T.assoc₂ h g f), T.id₂ x)))
          (S.id₂ (.cons (T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x))
            (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil))))) := by
  intro B S
  have heOmR_hgf_L := st_omegaR_inv_L_app T k h g f x
  have hχL_src := st_comp₁_app_app_eq T (stBinCompTo' T k (T.comp₁ h (T.comp₁ g f)))
    (y₂_st T (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))) z x
    (stBinCompTo'_app_app_eq T k (T.comp₁ h (T.comp₁ g f)) z x) rfl
  have hχL_tgt := st_comp₁_app_app_eq T
    ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f)))
    (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f)) z x
    (eq_of_heq (st_whiskerL₂_app_app_heq T (.cons k .nil) (y₂_st T (T.assoc₂ h g f)) z x))
    (stBinCompTo'_app_app_eq T k (T.comp₁ (T.comp₁ h g) f) z x)
  have hs21 := st_comp₁_app_app_eq T (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
    (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x rfl rfl
  exact (st_hcomp_idR_app_app_heq T
    (((st T).hom a e).hcomp
      (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil)
        (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
          (stBinCompTo' T h (T.comp₁ g f)))))
      (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdL)
          (((st T).hom a e).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
            (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))))))
          (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
        (yonedaCompNatHom T (T.id₂ k) (T.assoc₂ h g f))))
    (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f)) (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))
    z x rfl rfl rfl
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x heOmR_hgf_L hχL_src))
    (heq_of_eq (st_comp₁_app_app_eq T _ _ z x heOmR_hgf_L hχL_tgt))
    (heq_of_eq hs21) (yonedaAssocRHS_face1_in T k h g f x hIdL)).trans
    (s2_hcomp_idL_idR_swap_heq S
      (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
        (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x)) .nil))
      _ (.cons (T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x))
        (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil)))

private theorem yonedaAssocRHS_face2_in (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp ((st T).whiskerL₃ (.cons k .nil) (yonedaOmegaBackward T h g f))
          (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f)))).app z).app x)
      (S.hcomp (lift32 B
        (B.vcomp (T.comp2L_split k (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x))
          (B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) (T.pentHom h g f x))
            (B.vcomp (T.comp2L_merge k (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
                (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))
              (B.hcomp (B.id₂ (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))))
                (T.comp2L_merge k (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))))))
        (S.id₂ (.cons (T.assoc₂ k (T.comp₁ (T.comp₁ h g) f) x) .nil))) := by
  intro B S
  refine st_hcomp_idR_app_app_heq T ((st T).whiskerL₃ (.cons k .nil) (yonedaOmegaBackward T h g f))
    (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f)) z x rfl rfl rfl ?_ ?_
    (heq_of_eq (stBinCompTo'_app_app_eq T k (T.comp₁ (T.comp₁ h g) f) z x))
    (yonedaOmegaBackward_whiskerL₃_heq T k h g f x)
  · exact (st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
      (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_omegaBwd_src_app T h g f x)))
  · exact (st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
      (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_omegaBwd_tgt_app T h g f x)))

private theorem yonedaAssocRHS_face2 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp (((st T).hom a e).hcomp ((st T).whiskerL₃ (.cons k .nil) (yonedaOmegaBackward T h g f))
          (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
        (((st T).hom a e).id₂ (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)))))).app z).app x)
      (S.hcomp (lift32 B
        (B.vcomp (T.comp2L_split k (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x))
          (B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) (T.pentHom h g f x))
            (B.vcomp (T.comp2L_merge k (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
                (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))
              (B.hcomp (B.id₂ (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))))
                (T.comp2L_merge k (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))))))
        (S.id₂ (.cons (T.assoc₂ k (T.comp₁ (T.comp₁ h g) f) x)
          (.cons (T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x))
            (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil))))) := by
  intro B S
  have hK := stBinCompTo'_app_app_eq T k (T.comp₁ (T.comp₁ h g) f) z x
  have hs21 := st_comp₁_app_app_eq T (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
    (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x rfl rfl
  refine (st_hcomp_idR_app_app_heq T
    (((st T).hom a e).hcomp ((st T).whiskerL₃ (.cons k .nil) (yonedaOmegaBackward T h g f))
      (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
    (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f)) (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))
    z x rfl rfl rfl ?_ ?_ (heq_of_eq hs21) (yonedaAssocRHS_face2_in T k h g f x)).trans
    (s2_hcomp_idR_idR_heq S _ (.cons (T.assoc₂ k (T.comp₁ (T.comp₁ h g) f) x) .nil)
      (.cons (T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x))
        (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil)))
  · exact st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
      ((st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
        (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_omegaBwd_src_app T h g f x))))
      (heq_of_eq hK)
  · exact st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
      ((st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
        (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_omegaBwd_tgt_app T h g f x))))
      (heq_of_eq hK)

private theorem yonedaAssocRHS_face3 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp
        (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
        (((st T).hom a e).hcomp (((st T).hom a e).hcomp
            (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil))))
            (yonedaOmegaBackward T k (T.comp₁ h g) f))
          (((st T).hom a e).id₂ (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)))))).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x))) .nil))
        (S.hcomp (lift32 B (T.pentHom k (T.comp₁ h g) f x))
          (S.id₂ (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil)))) := by
  intro B S
  have hb3_p := congrArg ((st T).comp₁ (.cons k .nil)) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb3_eq := st_whiskerL₂_eqToHom₁_eq T (.cons k .nil) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have heHG_RL : ((((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil))).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x))) .nil :=
    eq_of_heq ((st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
      (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_whiskerR₂_binComp_app T h g f x))))
  have hS := st_omegaBwd_src_app T k (T.comp₁ h g) f x
  have hT := st_omegaBwd_tgt_app T k (T.comp₁ h g) f x
  have hIn := st_hcomp_idL_app_app_heq T ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil)))
    (yonedaOmegaBackward T k (T.comp₁ h g) f) z x rfl rfl rfl
    (heq_of_eq heHG_RL) (heq_of_eq hS) (heq_of_eq hT)
    (yonedaOmegaBackward_app_app_heq T k (T.comp₁ h g) f x)
  exact (st_hcomp_idL_eqToHom₁_app_app_heq T hb3_p hb3_eq _ z x).trans
    ((st_hcomp_idR_app_app_heq T
      (((st T).hom a e).hcomp
        (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil))))
        (yonedaOmegaBackward T k (T.comp₁ h g) f))
      (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x rfl rfl rfl
      (heq_of_eq (st_comp₁_app_app_eq T _ _ z x heHG_RL hS))
      (heq_of_eq (st_comp₁_app_app_eq T _ _ z x heHG_RL hT))
      HEq.rfl hIn).trans
      (s2_hcomp_idL_idR_swap_heq S (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x))) .nil)
        (lift32 B (T.pentHom k (T.comp₁ h g) f x))
        (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil)))

private theorem yonedaAssocRHS_face4 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    (hIdR : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil))
        ((st T).whiskerL₂ (.cons (T.comp₁ (T.comp₁ k h) g) .nil) (((st T).hom a b).id₁ (.cons f .nil))) =
        (st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil)) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp
        (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
        (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil))))
          (((st T).hom a e).hcomp
            (((st T).hom a e).id₂ ((st T).whiskerR₂
              (((st T).hom b e).comp₁ ((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T h g))
                (stBinCompTo' T k (T.comp₁ h g))) (.cons f .nil)))
            (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdR)
                (((st T).hom a e).hcomp (((st T).hom a e).id₂ ((st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil)))
                  ((st T).whiskerL₃ (.cons (T.comp₁ (T.comp₁ k h) g) .nil) (stMapIdInv T f))))
                (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f)))
              (yonedaCompNatHom T (T.assoc₂ k h g) (T.id₂ f)))))).app z).app x)
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x)))
          (.cons (T.assoc₂ k (T.comp₁ h g) (T.comp₁ f x)) .nil)))
        (lift2 B ((y2NatMod T z a b e (T.assoc₂ k h g) x).app f))) := by
  intro B S
  have hb3_p := congrArg ((st T).comp₁ (.cons k .nil)) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb3_eq := st_whiskerL₂_eqToHom₁_eq T (.cons k .nil) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb2_p := (st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil)
  have heOmR_khg_R : ((((st T).whiskerR₂
      (((st T).hom b e).comp₁ ((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T h g))
        (stBinCompTo' T k (T.comp₁ h g))) (.cons f .nil)).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x)))
        (.cons (T.assoc₂ k (T.comp₁ h g) (T.comp₁ f x)) .nil) :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T _ (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (st_omegaR_inv_app T k h g (T.comp₁ f x))))
  have hχR_src := st_comp₁_app_app_eq T _ (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x
    (stBinCompTo'_app_app_eq T (T.comp₁ k (T.comp₁ h g)) f z x) rfl
  have hχR_tgt := st_comp₁_app_app_eq T _ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f) z x
    (eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.assoc₂ k h g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl))
    (stBinCompTo'_app_app_eq T (T.comp₁ (T.comp₁ k h) g) f z x)
  exact (st_hcomp_idL_eqToHom₁_app_app_heq T hb3_p hb3_eq _ z x).trans
    ((st_hcomp_idL_eqToHom₁_app_app_heq T hb2_p rfl _ z x).trans
      (st_hcomp_idL_app_app_heq T _ _ z x rfl rfl rfl
        (heq_of_eq heOmR_khg_R) (heq_of_eq hχR_src) (heq_of_eq hχR_tgt)
        (yonedaAssocChiInvR_heq T (T.assoc₂ k h g) f x hIdR)))

private theorem yonedaAssocRHS_face5_in (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp ((st T).whiskerR₃ (yonedaOmegaBackward T k h g) (.cons f .nil))
        (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f))).app z).app x)
      (S.hcomp (lift32 B (T.pentHom k h g (T.comp₁ f x)))
        (S.id₂ (.cons (T.assoc₂ (T.comp₁ (T.comp₁ k h) g) f x) .nil))) := by
  intro B S
  refine st_hcomp_idR_app_app_heq T ((st T).whiskerR₃ (yonedaOmegaBackward T k h g) (.cons f .nil))
    (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f) z x rfl rfl rfl ?_ ?_
    (heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ (T.comp₁ k h) g) f z x))
    (yonedaOmegaBackward_whiskerR₃_heq T k h g f x)
  · exact st_whiskerR₂_app_app_heq_of T _ (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (st_omegaBwd_src_app T k h g (T.comp₁ f x)))
  · exact st_whiskerR₂_app_app_heq_of T _ (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (st_omegaBwd_tgt_app T k h g (T.comp₁ f x)))

private theorem yonedaAssocRHS_face5_wrap (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    {p q : (st T).Hom₁ a e} {α β : ((st T).hom a e).Hom p q}
    (h2 : q = (st T).comp₁ (.cons k .nil) ((st T).comp₁ ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil)))
    (Φ : ((st T).hom a e).Hom2 α β)
    {γ : Type} {v : γ}
    (hΦ : HEq ((Φ.app z).app x) v) :
    HEq
      (((((st T).hom a e).hcomp
        (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
        (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ h2))
          Φ)).app z).app x) v := by
  have hb3_p := congrArg ((st T).comp₁ (.cons k .nil)) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb3_eq := st_whiskerL₂_eqToHom₁_eq T (.cons k .nil) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  exact (st_hcomp_idL_eqToHom₁_app_app_heq T hb3_p hb3_eq _ z x).trans
    ((st_hcomp_idL_eqToHom₁_app_app_heq T h2 rfl _ z x).trans hΦ)

private theorem st_hom_app_app_heq_of_heq {T : GPSTricategory} {a b z : T.Obj}
    {p₁ q₁ p₂ q₂ : (st T).Hom₁ a b}
    {u₁ : ((st T).hom a b).Hom p₁ q₁} {u₂ : ((st T).hom a b).Hom p₂ q₂}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hu : HEq u₁ u₂)
    (x : T.Hom₁ z a) {γ : Type} {w : γ}
    (h2 : HEq ((u₂.1.app z).app x) w) :
    HEq ((u₁.1.app z).app x) w := by
  subst hp; subst hq; subst hu; exact h2

private theorem yonedaAssocRHS_face5 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    let B := T.hom z e
    let S := strictifyBicat B
    HEq
      (((((st T).hom a e).hcomp
        (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
        (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil))))
          (((st T).hom a e).hcomp ((st T).whiskerR₃ (yonedaOmegaBackward T k h g) (.cons f .nil))
            (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f))))).app z).app x)
      (S.hcomp (lift32 B (T.pentHom k h g (T.comp₁ f x)))
        (S.id₂ (.cons (T.assoc₂ (T.comp₁ (T.comp₁ k h) g) f x) .nil))) := by
  refine yonedaAssocRHS_face5_wrap T k h g f x
    ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil)) _ ?_
  refine st_app_app_heq_of_hom2_heq rfl rfl ?_ ?_ ?_ x (yonedaAssocRHS_face5_in T k h g f x)
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

private theorem yonedaAssocRHS_node0 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      (((((st T).hom a e).comp₁
        (((st T).hom a e).comp₁
          ((st T).whiskerL₂ (.cons k .nil)
            (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
              (stBinCompTo' T h (T.comp₁ g f))))
          (((st T).hom a e).comp₁ (stBinCompTo' T k (T.comp₁ h (T.comp₁ g f)))
            (y₂_st T (T.comp₂ (T.id₂ k) (T.assoc₂ h g f)))))
        (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
            (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x)) .nil))
          ((strictifyBicat (T.hom z e)).comp₁
            (.cons (T.assoc₂ k (T.comp₁ h (T.comp₁ g f)) x) .nil)
            (.cons (T.comp₂ (T.comp₂ (T.id₂ k) (T.assoc₂ h g f)) (T.id₂ x)) .nil)))
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x)) .nil)
          (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil))) :=
  heq_of_eq (st_comp₁_app_app_eq T _ _ z x
    (st_comp₁_app_app_eq T _ _ z x (st_omegaR_inv_L_app T k h g f x)
      (st_comp₁_app_app_eq T _ (y₂_st T (T.comp₂ (T.id₂ k) (T.assoc₂ h g f))) z x
        (stBinCompTo'_app_app_eq T k (T.comp₁ h (T.comp₁ g f)) z x) rfl))
    (st_comp₁_app_app_eq T (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
      (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x rfl rfl))

private theorem yonedaAssocRHS_node1 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      (((((st T).hom a e).comp₁
        (((st T).hom a e).comp₁
          ((st T).whiskerL₂ (.cons k .nil)
            (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
              (stBinCompTo' T h (T.comp₁ g f))))
          (((st T).hom a e).comp₁ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f)))
            (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
        (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x)))
            (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x)) .nil))
          ((strictifyBicat (T.hom z e)).comp₁
            (.cons (T.comp₂ (T.id₂ k) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))) .nil)
            (.cons (T.assoc₂ k (T.comp₁ (T.comp₁ h g) f) x) .nil)))
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x)) .nil)
          (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil))) :=
  heq_of_eq (st_comp₁_app_app_eq T _ _ z x
    (st_comp₁_app_app_eq T _ _ z x (st_omegaR_inv_L_app T k h g f x)
      (st_comp₁_app_app_eq T _ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f)) z x
        (eq_of_heq (st_whiskerL₂_app_app_heq T (.cons k .nil) (y₂_st T (T.assoc₂ h g f)) z x))
        (stBinCompTo'_app_app_eq T k (T.comp₁ (T.comp₁ h g) f) z x)))
    (st_comp₁_app_app_eq T (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
      (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x rfl rfl))

private theorem yonedaAssocRHS_node2 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      (((((st T).hom a e).comp₁
        (((st T).hom a e).comp₁
          ((st T).whiskerL₂ (.cons k .nil)
            (((st T).hom a d).comp₁ (((st T).hom a d).id₁ (.cons h (.cons g (.cons f .nil))))
              (ωFwdSrc T h g f)))
          (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f)))
        (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x)))
            (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ (T.comp₁ h g) f x)) .nil))
          (.cons (T.assoc₂ k (T.comp₁ (T.comp₁ h g) f) x) .nil))
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x)) .nil)
          (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil))) :=
  st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
    (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
      ((st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
        (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_omegaBwd_tgt_app T h g f x))))
      (heq_of_eq (stBinCompTo'_app_app_eq T k (T.comp₁ (T.comp₁ h g) f) z x)))
    (heq_of_eq (st_comp₁_app_app_eq T (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
      (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x rfl rfl))

private theorem yonedaAssocRHS_node3 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      (((((st T).hom a e).comp₁
        ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))))
        (((st T).hom a e).comp₁
          (((st T).hom a e).comp₁ ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil)))
            (((st T).hom a e).comp₁ (((st T).hom a e).id₁ (.cons k (.cons (T.comp₁ h g) (.cons f .nil))))
              (ωFwdSrc T k (T.comp₁ h g) f)))
          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x))) .nil)
          (.cons (T.assoc₂ k (T.comp₁ h g) (T.comp₁ f x)) (.cons (T.assoc₂ (T.comp₁ k (T.comp₁ h g)) f x) .nil)))
        (.cons (T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)) .nil)) := by
  have hb3_p := congrArg ((st T).comp₁ (.cons k .nil)) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb3_eq := st_whiskerL₂_eqToHom₁_eq T (.cons k .nil) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have heHG_RL : ((((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil))).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x))) .nil :=
    eq_of_heq ((st_whiskerL₂_app_app_heq T (.cons k .nil) _ z x).trans
      (heq_of_eq (congrArg ((eval1G T (.cons k .nil)).app z).mapHom (st_whiskerR₂_binComp_app T h g f x))))
  exact heq_of_eq ((eq_of_heq (st_comp₁_eqToHom₁_left_app_app_heq T hb3_p hb3_eq _ z x)).trans
    (st_comp₁_app_app_eq T _ (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))) z x
      (st_comp₁_app_app_eq T _ _ z x heHG_RL (st_omegaBwd_tgt_app T k (T.comp₁ h g) f x)) rfl))

private theorem yonedaAssocRHS_node4 (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      (((((st T).hom a e).comp₁
        ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))))
        (((st T).hom a e).comp₁
          (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil)))
          (((st T).hom a e).comp₁
            ((st T).whiskerR₂ (((st T).hom b e).comp₁ ((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T h g))
              (stBinCompTo' T k (T.comp₁ h g))) (.cons f .nil))
            (((st T).hom a e).comp₁ ((st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil))
              (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f))))).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        (.cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x)))
          (.cons (T.assoc₂ k (T.comp₁ h g) (T.comp₁ f x)) .nil))
        ((strictifyBicat (T.hom z e)).comp₁
          (.cons (T.comp₂ (T.assoc₂ k h g) (T.id₂ (T.comp₁ f x))) .nil)
          (.cons (T.assoc₂ (T.comp₁ (T.comp₁ k h) g) f x) .nil))) := by
  have hb3_p := congrArg ((st T).comp₁ (.cons k .nil)) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb3_eq := st_whiskerL₂_eqToHom₁_eq T (.cons k .nil) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb2_p := (st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil)
  have heOmR_khg_R : ((((st T).whiskerR₂
      (((st T).hom b e).comp₁ ((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T h g))
        (stBinCompTo' T k (T.comp₁ h g))) (.cons f .nil)).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x)))
        (.cons (T.assoc₂ k (T.comp₁ h g) (T.comp₁ f x)) .nil) :=
    eq_of_heq (st_whiskerR₂_app_app_heq_of T _ (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (st_omegaR_inv_app T k h g (T.comp₁ f x))))
  have hχR_tgt := st_comp₁_app_app_eq T _ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f) z x
    (eq_of_heq (st_whiskerR₂_app_app_heq_of T (y₂_st T (T.assoc₂ k h g)) (.cons f .nil) z x (T.comp₁ f x) rfl HEq.rfl))
    (stBinCompTo'_app_app_eq T (T.comp₁ (T.comp₁ k h) g) f z x)
  exact heq_of_eq ((eq_of_heq (st_comp₁_eqToHom₁_left_app_app_heq T hb3_p hb3_eq _ z x)).trans
    ((eq_of_heq (st_comp₁_eqToHom₁_left_app_app_heq T hb2_p rfl _ z x)).trans
      (st_comp₁_app_app_eq T _ _ z x heOmR_khg_R hχR_tgt)))

private theorem yonedaAssocRHS_node5_in (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    HEq
      (((((st T).hom a e).comp₁
        ((st T).whiskerR₂ (((st T).hom b e).comp₁ (((st T).hom b e).id₁
          ((st T).comp₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil))))
          (ωFwdSrc T k h g)) (.cons f .nil))
        (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f)).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        (.cons (T.assoc₂ k h (T.comp₁ g (T.comp₁ f x))) (.cons (T.assoc₂ (T.comp₁ k h) g (T.comp₁ f x)) .nil))
        (.cons (T.assoc₂ (T.comp₁ (T.comp₁ k h) g) f x) .nil)) :=
  st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
    (st_whiskerR₂_app_app_heq_of T _ (.cons f .nil) z x (T.comp₁ f x) rfl
      (heq_of_eq (st_omegaBwd_tgt_app T k h g (T.comp₁ f x))))
    (heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ (T.comp₁ k h) g) f z x))

private theorem yonedaAssocRHS_node5_wrap (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    (β : ((st T).hom b e).Hom (.cons (T.comp₁ (T.comp₁ k h) g) .nil)
      ((st T).comp₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil))))
    (hβ : HEq
      (((((st T).hom a e).comp₁ ((st T).whiskerR₂ β (.cons f .nil))
        (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f)).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        (.cons (T.assoc₂ k h (T.comp₁ g (T.comp₁ f x))) (.cons (T.assoc₂ (T.comp₁ k h) g (T.comp₁ f x)) .nil))
        (.cons (T.assoc₂ (T.comp₁ (T.comp₁ k h) g) f x) .nil))) :
    HEq
      (((((st T).hom a e).comp₁
        ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))))
        (((st T).hom a e).comp₁
          (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil)))
          (((st T).hom a e).comp₁ ((st T).whiskerR₂ β (.cons f .nil))
            (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f)))).1.app z).app x)
      ((strictifyBicat (T.hom z e)).comp₁
        (.cons (T.assoc₂ k h (T.comp₁ g (T.comp₁ f x))) (.cons (T.assoc₂ (T.comp₁ k h) g (T.comp₁ f x)) .nil))
        (.cons (T.assoc₂ (T.comp₁ (T.comp₁ k h) g) f x) .nil)) := by
  have hb3_p := congrArg ((st T).comp₁ (.cons k .nil)) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb3_eq := st_whiskerL₂_eqToHom₁_eq T (.cons k .nil) ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil))
  have hb2_p := (st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil)
  exact (st_comp₁_eqToHom₁_left_app_app_heq T hb3_p hb3_eq _ z x).trans
    ((st_comp₁_eqToHom₁_left_app_app_heq T hb2_p rfl _ z x).trans hβ)

private theorem yonedaAssocEval_rhs_bot (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    {u0 : ((st T).hom a e).Hom (.cons (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f) .nil)
      ((st T).comp₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))))}
    (h5 : _ = _) (h6 : u0 = _)
    (hIdL : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (((st T).hom d e).id₁ (.cons k .nil)) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) =
        (st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) :
    let B := T.hom z e
    let S := strictifyBicat B
    let e1 := T.comp₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)) (T.id₂ x)
    let e2 := T.comp₂ (T.assoc₂ k (T.comp₁ h g) f) (T.id₂ x)
    let e3 := T.comp₂ (T.comp₂ (T.id₂ k) (T.assoc₂ h g f)) (T.id₂ x)
    let e4 := T.assoc₂ k (T.comp₁ h (T.comp₁ g f)) x
    let e5 := T.comp₂ (T.id₂ k) (T.assoc₂ h (T.comp₁ g f) x)
    let e6 := T.comp₂ (T.id₂ k) (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
    let s_mid := T.comp₂ (T.id₂ k) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))
    let a_mid := T.assoc₂ k (T.comp₁ (T.comp₁ h g) f) x
    let b1 := T.comp₂ (T.id₂ k) (T.assoc₂ h g (T.comp₁ f x))
    let b2 := T.comp₂ (T.id₂ k) (T.assoc₂ (T.comp₁ h g) f x)
    let s2 : B.Hom2 (B.comp₁ e6 (B.comp₁ e5 s_mid)) (B.comp₁ b1 b2) :=
      B.vcomp (T.comp2L_split k (T.assoc₂ h g (T.comp₁ f x)) (T.assoc₂ (T.comp₁ h g) f x))
        (B.vcomp (T.comp₃ (T.id₃ (T.id₂ k)) (T.pentHom h g f x))
          (B.vcomp (T.comp2L_merge k (T.comp₂ (T.id₂ h) (T.assoc₂ g f x))
              (T.vcomp₂ (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))
            (B.hcomp (B.id₂ e6)
              (T.comp2L_merge k (T.assoc₂ h (T.comp₁ g f) x) (T.comp₂ (T.assoc₂ h g f) (T.id₂ x))))))
    let natM : B.Hom2 (B.comp₁ e4 e3) (B.comp₁ s_mid a_mid) :=
      (T.assoc z a d e).toFun.natHom
        (a := ((k, T.comp₁ (T.comp₁ h g) f), x))
        (b := ((k, T.comp₁ h (T.comp₁ g f)), x))
        ((T.id₂ k, T.assoc₂ h g f), T.id₂ x)
    let R1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
        (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil)))))) :=
      S.hcomp (S.id₂ (.cons e6 (.cons e5 .nil)))
        (S.hcomp (lift2 B natM) (S.id₂ (.cons e2 (.cons e1 .nil))))
    let R2 : S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))))
        (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) :=
      S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid (.cons e2 (.cons e1 .nil))))
    HEq
      (((((st T).hom a e).vcomp
        (((st T).hom a e).hcomp (((st T).hom a e).hcomp ((st T).whiskerL₃ (.cons k .nil) (yonedaOmegaBackward T h g f))
            (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
          (((st T).hom a e).id₂ (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
            (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))
        (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h5)
          (((st T).hom a e).vcomp
            (((st T).hom a e).hcomp (((st T).hom a e).hcomp
                (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil)
                  (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
                    (stBinCompTo' T h (T.comp₁ g f)))))
                (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdL)
                    (((st T).hom a e).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
                      (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))))))
                    (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
                  (yonedaCompNatHom T (T.id₂ k) (T.assoc₂ h g f))))
              (((st T).hom a e).id₂ (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
                (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))
            (((st T).hom a e).eqToHom₂ h6)))).app z).app x)
      (S.vcomp R2 R1) := by
  subst h6
  refine st_vcomp_app_app_heq_gen T _ _ z x rfl rfl
    ?_ ?_
    (yonedaAssocRHS_node2 T k h g f x)
    (yonedaAssocRHS_face2 T k h g f x)
    ((st_eqToHom₂_vcomp_left_heq T h5 _ z x).trans
      ((st_eqToHom₂_vcomp_right_heq T _ rfl z x).trans ?_))
  · refine st_hom_app_app_heq_of_heq rfl rfl ?_ x (yonedaAssocRHS_node0 T k h g f x)
    exact HEq.rfl
  · refine st_app_heq_of_eq h5.symm z x ?_
    refine st_hom_app_app_heq_of_heq rfl rfl ?_ x (yonedaAssocRHS_node1 T k h g f x)
    exact HEq.rfl
  · refine st_app_app_heq_of_hom2_heq rfl rfl ?_ ?_ ?_ x (yonedaAssocRHS_face1 T k h g f x hIdL)
    · exact HEq.rfl
    · exact HEq.rfl
    · exact HEq.rfl

private theorem yonedaAssocEval_rhs_core (T : GPSTricategory) {a b c d e z : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (x : T.Hom₁ z a)
    {u0 u6 : ((st T).hom a e).Hom (.cons (T.comp₁ (T.comp₁ (T.comp₁ k h) g) f) .nil)
      ((st T).comp₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) ((st T).comp₁ (.cons g .nil) (.cons f .nil))))}
    (h1 : _ = u6) (h2 : _ = _) (h3 : _ = _) (h4 : _ = _) (h5 : _ = _) (h6 : u0 = _)
    (hIdR : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil))
        ((st T).whiskerL₂ (.cons (T.comp₁ (T.comp₁ k h) g) .nil) (((st T).hom a b).id₁ (.cons f .nil))) =
        (st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil))
    (hIdL : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (((st T).hom d e).id₁ (.cons k .nil)) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) =
        (st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) :
    HEq
      (((((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h1)
        (((st T).hom a e).vcomp
          (((st T).hom a e).hcomp
            (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
            (((st T).hom a e).hcomp
              (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil))))
              (((st T).hom a e).hcomp ((st T).whiskerR₃ (yonedaOmegaBackward T k h g) (.cons f .nil))
                (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f)))))
          (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h2)
            (((st T).hom a e).vcomp
              (((st T).hom a e).hcomp
                (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
                (((st T).hom a e).hcomp
                  (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil))))
                  (((st T).hom a e).hcomp
                    (((st T).hom a e).id₂ ((st T).whiskerR₂
                      (((st T).hom b e).comp₁ ((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T h g))
                        (stBinCompTo' T k (T.comp₁ h g))) (.cons f .nil)))
                    (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdR)
                        (((st T).hom a e).hcomp (((st T).hom a e).id₂ ((st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil)))
                          ((st T).whiskerL₃ (.cons (T.comp₁ (T.comp₁ k h) g) .nil) (stMapIdInv T f))))
                        (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f)))
                      (yonedaCompNatHom T (T.assoc₂ k h g) (T.id₂ f))))))
              (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h3)
                (((st T).hom a e).vcomp
                  (((st T).hom a e).hcomp
                    (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
                    (((st T).hom a e).hcomp (((st T).hom a e).hcomp
                        (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) ((st T).whiskerR₂ (stBinCompTo' T h g) (.cons f .nil))))
                        (yonedaOmegaBackward T k (T.comp₁ h g) f))
                      (((st T).hom a e).id₂ (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))
                  (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h4)
                    (((st T).hom a e).vcomp
                      (((st T).hom a e).hcomp (((st T).hom a e).hcomp ((st T).whiskerL₃ (.cons k .nil) (yonedaOmegaBackward T h g f))
                          (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
                        (((st T).hom a e).id₂ (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
                          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))
                      (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ h5)
                        (((st T).hom a e).vcomp
                          (((st T).hom a e).hcomp (((st T).hom a e).hcomp
                              (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil)
                                (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
                                  (stBinCompTo' T h (T.comp₁ g f)))))
                              (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdL)
                                  (((st T).hom a e).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
                                    (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))))))
                                  (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
                                (yonedaCompNatHom T (T.id₂ k) (T.assoc₂ h g f))))
                            (((st T).hom a e).id₂ (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
                              (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))
                          (((st T).hom a e).eqToHom₂ h6))))))))))).app z).app x)
      (yonedaK5R T k h g x f) := by
  refine st_vcomp4_app_app_heq T h1 _ h2 _ h3 _ h4 _ x rfl rfl
    (st_app_heq_of_eq h6 z x (yonedaAssocRHS_node0 T k h g f x))
    ?_
    (yonedaAssocRHS_node3 T k h g f x)
    (st_app_heq_of_eq h2.symm z x (yonedaAssocRHS_node4 T k h g f x))
    ?_
    (yonedaAssocRHS_face5 T k h g f x)
    (yonedaAssocRHS_face4 T k h g f x hIdR)
    (yonedaAssocRHS_face3 T k h g f x)
    ?_
  · refine st_hom_app_app_heq_of_heq rfl rfl ?_ x (yonedaAssocRHS_node2 T k h g f x)
    exact HEq.rfl
  · refine st_hom_app_app_heq_of_heq rfl rfl ?_ x
      (yonedaAssocRHS_node5_wrap T k h g f x
        (((st T).hom b e).comp₁ (((st T).hom b e).id₁
          ((st T).comp₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)))) (ωFwdSrc T k h g))
        (yonedaAssocRHS_node5_in T k h g f x))
    exact HEq.rfl
  · refine st_app_app_heq_of_hom2_heq rfl rfl ?_ ?_ ?_ x (yonedaAssocEval_rhs_bot T k h g f x h5 h6 hIdL)
    · exact HEq.rfl
    · exact HEq.rfl
    · exact HEq.rfl

private theorem s2_vcomp5_heq {C : Strict2Cat} {p₁ q₁ p₂ q₂ : C.Obj}
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    {u0 u0' u1 u1' u2 u2' u3 u3' u4 u4' u5 u5' : C.Hom p₁ q₁}
    {v0 v0' v1 v1' v2 v2' v3 v3' v4 v4' v5 v5' : C.Hom p₂ q₂}
    (h1 : u5' = u5) (F5 : C.Hom2 u4 u5') (h2 : u4' = u4) (F4 : C.Hom2 u3 u4')
    (h3 : u3' = u3) (F3 : C.Hom2 u2 u3') (h4 : u2' = u2) (F2 : C.Hom2 u1 u2')
    (h5 : u1' = u1) (F1 : C.Hom2 u0' u1') (h6 : u0 = u0')
    (k1 : v5' = v5) (G5 : C.Hom2 v4 v5') (k2 : v4' = v4) (G4 : C.Hom2 v3 v4')
    (k3 : v3' = v3) (G3 : C.Hom2 v2 v3') (k4 : v2' = v2) (G2 : C.Hom2 v1 v2')
    (k5 : v1' = v1) (G1 : C.Hom2 v0' v1') (k6 : v0 = v0')
    (eu0 : HEq u0 v0) (eu0' : HEq u0' v0') (eu1 : HEq u1 v1) (eu1' : HEq u1' v1')
    (eu2 : HEq u2 v2) (eu2' : HEq u2' v2') (eu3 : HEq u3 v3) (eu3' : HEq u3' v3')
    (eu4 : HEq u4 v4) (eu4' : HEq u4' v4') (eu5 : HEq u5 v5) (eu5' : HEq u5' v5')
    (e5 : HEq F5 G5) (e4 : HEq F4 G4) (e3 : HEq F3 G3) (e2 : HEq F2 G2) (e1 : HEq F1 G1) :
    HEq
      (C.vcomp (C.eqToHom₂ h1) (C.vcomp F5 (C.vcomp (C.eqToHom₂ h2) (C.vcomp F4
        (C.vcomp (C.eqToHom₂ h3) (C.vcomp F3 (C.vcomp (C.eqToHom₂ h4) (C.vcomp F2
          (C.vcomp (C.eqToHom₂ h5) (C.vcomp F1 (C.eqToHom₂ h6)))))))))))
      (C.vcomp (C.eqToHom₂ k1) (C.vcomp G5 (C.vcomp (C.eqToHom₂ k2) (C.vcomp G4
        (C.vcomp (C.eqToHom₂ k3) (C.vcomp G3 (C.vcomp (C.eqToHom₂ k4) (C.vcomp G2
          (C.vcomp (C.eqToHom₂ k5) (C.vcomp G1 (C.eqToHom₂ k6))))))))))) := by
  subst hp; subst hq; subst eu0; subst eu0'; subst eu1; subst eu1'
  subst eu2; subst eu2'; subst eu3; subst eu3'; subst eu4; subst eu4'; subst eu5; subst eu5'
  subst e5; subst e4; subst e3; subst e2; subst e1; exact HEq.rfl

private theorem gray_whiskerL₂_id_comp₁ {G : GrayCategory} {a b c : G.Obj}
    {g₁ g₂ : G.Hom₁ b c} (β : (G.hom b c).Hom g₁ g₂) (f : G.Hom₁ a b) :
    (G.hom a c).comp₁ (G.whiskerR₂ β f) (G.whiskerL₂ g₁ ((G.hom a b).id₁ f)) = G.whiskerR₂ β f := by
  rw [G.whiskerL₂_id, (G.hom a c).comp₁_id]

private theorem gray_whiskerR₂_id_comp₁ {G : GrayCategory} {a b c : G.Obj}
    (k : G.Hom₁ b c) {f₁ f₂ : G.Hom₁ a b} (α : (G.hom a b).Hom f₁ f₂) :
    (G.hom a c).comp₁ (G.whiskerR₂ ((G.hom b c).id₁ k) f₂) (G.whiskerL₂ k α) = G.whiskerL₂ k α := by
  rw [G.whiskerR₂_id, (G.hom a c).id_comp₁]

private theorem s2_vcomp_heq' {C : Strict2Cat} {p₁ q₁ p₂ q₂ : C.Obj}
    (hp : p₁ = p₂) (hq : q₁ = q₂)
    {α₁ β₁ γ₁ : C.Hom p₁ q₁} {α₂ β₂ γ₂ : C.Hom p₂ q₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) (hγ : HEq γ₁ γ₂)
    {Φ₁ : C.Hom2 β₁ γ₁} {Φ₂ : C.Hom2 β₂ γ₂}
    {Ψ₁ : C.Hom2 α₁ β₁} {Ψ₂ : C.Hom2 α₂ β₂}
    (hΦ : HEq Φ₁ Φ₂) (hΨ : HEq Ψ₁ Ψ₂) :
    HEq (C.vcomp Φ₁ Ψ₁) (C.vcomp Φ₂ Ψ₂) := by
  subst hp; subst hq; subst hα; subst hβ; subst hγ; subst hΦ; subst hΨ; exact HEq.rfl

private theorem s2_hcomp_heq' {C : Strict2Cat} {p₁ q₁ r₁ p₂ q₂ r₂ : C.Obj}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hr : r₁ = r₂)
    {α₁ β₁ : C.Hom q₁ r₁} {α₂ β₂ : C.Hom q₂ r₂}
    {γ₁ δ₁ : C.Hom p₁ q₁} {γ₂ δ₂ : C.Hom p₂ q₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) (hγ : HEq γ₁ γ₂) (hδ : HEq δ₁ δ₂)
    {Φ₁ : C.Hom2 α₁ β₁} {Φ₂ : C.Hom2 α₂ β₂}
    {Ψ₁ : C.Hom2 γ₁ δ₁} {Ψ₂ : C.Hom2 γ₂ δ₂}
    (hΦ : HEq Φ₁ Φ₂) (hΨ : HEq Ψ₁ Ψ₂) :
    HEq (C.hcomp Φ₁ Ψ₁) (C.hcomp Φ₂ Ψ₂) := by
  subst hp; subst hq; subst hr; subst hα; subst hβ; subst hγ; subst hδ; subst hΦ; subst hΨ; exact HEq.rfl

private theorem yonedaAssocRHS_e4_heq (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (hIdR₁ : ((st T).hom a e).comp₁
        ((st T).whiskerR₂ ((yonedaTrihomPre T).F₂ (T.assoc₂ k h g)) ((yonedaTrihomPre T).F₁ f))
        ((st T).whiskerL₂ ((yonedaTrihomPre T).F₁ (T.comp₁ (T.comp₁ k h) g))
          (((st T).hom a b).id₁ ((yonedaTrihomPre T).F₁ f))) =
      (st T).whiskerR₂ ((yonedaTrihomPre T).F₂ (T.assoc₂ k h g)) ((yonedaTrihomPre T).F₁ f))
    (hIdR₂ : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil))
        ((st T).whiskerL₂ (.cons (T.comp₁ (T.comp₁ k h) g) .nil) (((st T).hom a b).id₁ (.cons f .nil))) =
      (st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil)) :
    HEq
      (((st T).hom a e).hcomp
        (((st T).hom a e).id₂ ((st T).whiskerL₂ ((yonedaTrihomPre T).F₁ k)
          (((st T).hom a d).eqToHom₁ ((st T).assoc₁ ((yonedaTrihomPre T).F₁ h) ((yonedaTrihomPre T).F₁ g) ((yonedaTrihomPre T).F₁ f)))))
        (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ ((yonedaTrihomPre T).F₁ k)
            ((st T).comp₁ ((yonedaTrihomPre T).F₁ h) ((yonedaTrihomPre T).F₁ g)) ((yonedaTrihomPre T).F₁ f))))
          (((st T).hom a e).hcomp
            (((st T).hom a e).id₂ ((grayOmegaRAdjEquiv (st T)
              (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData h g)
              (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData k (T.comp₁ h g))).whiskerR_gray
                ((yonedaTrihomPre T).F₁ f)).inv)
            (((st T).hom a e).vcomp
              (((st T).hom a e).hcomp
                (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdR₁)
                  (((st T).hom a e).hcomp
                    (((st T).hom a e).id₂ ((st T).whiskerR₂ ((yonedaTrihomPre T).F₂ (T.assoc₂ k h g)) ((yonedaTrihomPre T).F₁ f)))
                    ((st T).whiskerL₃ ((yonedaTrihomPre T).F₁ (T.comp₁ (T.comp₁ k h) g))
                      (((yonedaTrihomPre T).mapHom (a := a) (b := b)).mapIdInv f))))
                (((st T).hom a e).id₂ (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData (T.comp₁ (T.comp₁ k h) g) f).inv))
              (((yonedaTrihomPre T).χ a b e).invFun.natHom
                (a := (T.comp₁ (T.comp₁ k h) g, f)) (b := (T.comp₁ k (T.comp₁ h g), f)) (T.assoc₂ k h g, T.id₂ f))))))
      (((st T).hom a e).hcomp
        (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (((st T).hom a d).eqToHom₁ ((st T).assoc₁ (.cons h .nil) (.cons g .nil) (.cons f .nil)))))
        (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ (((st T).hom a e).eqToHom₁ ((st T).assoc₁ (.cons k .nil) ((st T).comp₁ (.cons h .nil) (.cons g .nil)) (.cons f .nil))))
          (((st T).hom a e).hcomp
            (((st T).hom a e).id₂ ((st T).whiskerR₂
              (((st T).hom b e).comp₁ ((st T).whiskerL₂ (.cons k .nil) (stBinCompTo' T h g))
                (stBinCompTo' T k (T.comp₁ h g))) (.cons f .nil)))
            (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdR₂)
                (((st T).hom a e).hcomp (((st T).hom a e).id₂ ((st T).whiskerR₂ (y₂_st T (T.assoc₂ k h g)) (.cons f .nil)))
                  ((st T).whiskerL₃ (.cons (T.comp₁ (T.comp₁ k h) g) .nil) (stMapIdInv T f))))
                (((st T).hom a e).id₂ (stBinCompTo' T (T.comp₁ (T.comp₁ k h) g) f)))
              (yonedaCompNatHom T (T.assoc₂ k h g) (T.id₂ f)))))) :=
  s2_hcomp_heq' rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (s2_hcomp_heq' rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (s2_hcomp_heq' rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        (s2_vcomp_heq' rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
          (heq_of_eq ((yonedaCompNatHom_eq_prime T (T.assoc₂ k h g) (T.id₂ f)).trans
            (yonedaCompNatHom_raw_eq_prime T (T.assoc₂ k h g) (T.id₂ f)).symm)))))

private theorem yonedaAssocRHS_e1_heq (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b)
    (hIdL₁ : ((st T).hom a e).comp₁
        ((st T).whiskerR₂ (((st T).hom d e).id₁ ((yonedaTrihomPre T).F₁ k))
          ((yonedaTrihomPre T).F₁ (T.comp₁ h (T.comp₁ g f))))
        ((st T).whiskerL₂ ((yonedaTrihomPre T).F₁ k) ((yonedaTrihomPre T).F₂ (T.assoc₂ h g f))) =
      (st T).whiskerL₂ ((yonedaTrihomPre T).F₁ k) ((yonedaTrihomPre T).F₂ (T.assoc₂ h g f)))
    (hIdL₂ : ((st T).hom a e).comp₁ ((st T).whiskerR₂ (((st T).hom d e).id₁ (.cons k .nil)) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
        ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) =
      (st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))) :
    HEq
      (((st T).hom a e).hcomp
        (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ ((grayOmegaRAdjEquiv (st T)
            (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData g f)
            (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData h (T.comp₁ g f))).whiskerL_gray
              ((yonedaTrihomPre T).F₁ k)).inv)
          (((st T).hom a e).vcomp
            (((st T).hom a e).hcomp
              (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdL₁)
                (((st T).hom a e).hcomp
                  ((st T).whiskerR₃ (((yonedaTrihomPre T).mapHom (a := d) (b := e)).mapIdInv k)
                    ((yonedaTrihomPre T).F₁ (T.comp₁ h (T.comp₁ g f))))
                  (((st T).hom a e).id₂ ((st T).whiskerL₂ ((yonedaTrihomPre T).F₁ k) ((yonedaTrihomPre T).F₂ (T.assoc₂ h g f))))))
              (((st T).hom a e).id₂ (trihomChiAdjEquiv (yonedaTrihomPre T).toTrihomomorphismData k (T.comp₁ (T.comp₁ h g) f)).inv))
            (((yonedaTrihomPre T).χ a d e).invFun.natHom
              (a := (k, T.comp₁ (T.comp₁ h g) f)) (b := (k, T.comp₁ h (T.comp₁ g f))) (T.id₂ k, T.assoc₂ h g f))))
        (((st T).hom a e).id₂ (((st T).hom a e).comp₁ ((yonedaTrihomPre T).F₂ (T.assoc₂ k (T.comp₁ h g) f))
          ((yonedaTrihomPre T).F₂ (T.comp₂ (T.assoc₂ k h g) (T.id₂ f))))))
      (((st T).hom a e).hcomp
        (((st T).hom a e).hcomp
          (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil)
            (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h .nil) (stBinCompTo' T g f))
              (stBinCompTo' T h (T.comp₁ g f)))))
          (((st T).hom a e).vcomp (((st T).hom a e).hcomp (((st T).hom a e).vcomp (((st T).hom a e).eqToHom₂ hIdL₂)
              (((st T).hom a e).hcomp ((st T).whiskerR₃ (stMapIdInv T k) (.cons (T.comp₁ h (T.comp₁ g f)) .nil))
                (((st T).hom a e).id₂ ((st T).whiskerL₂ (.cons k .nil) (y₂_st T (T.assoc₂ h g f))))))
              (((st T).hom a e).id₂ (stBinCompTo' T k (T.comp₁ (T.comp₁ h g) f))))
            (yonedaCompNatHom T (T.id₂ k) (T.assoc₂ h g f))))
        (((st T).hom a e).id₂ (((st T).hom a e).comp₁ (y₂_st T (T.assoc₂ k (T.comp₁ h g) f))
          (y₂_st T (T.comp₂ (T.assoc₂ k h g) (T.id₂ f)))))) :=
  s2_hcomp_heq' rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (s2_hcomp_heq' rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (s2_vcomp_heq' rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        (heq_of_eq ((yonedaCompNatHom_eq_prime T (T.id₂ k) (T.assoc₂ h g f)).trans
          (yonedaCompNatHom_raw_eq_prime T (T.id₂ k) (T.assoc₂ h g f)).symm))))
    HEq.rfl

/-- Right-hand side evaluation: the 5 unmated RHS factors evaluate at `(z, x)` to `yonedaK5R`. -/
private theorem yonedaAssocEval_rhs (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    GrayAssocCompare T (st T) (yonedaTrihomPre T) k h g f
      (yonedaOmegaBackward T (T.comp₁ k h) g f) (yonedaOmegaBackward T k h (T.comp₁ g f))
      (fun _ r => ∀ z (x : T.Hom₁ z a), HEq ((r.app z).app x) (yonedaK5R T k h g x f)) := by
  intro _ _ _ _ z x
  obtain ⟨h1, h2, h3, h4, h5, h6, hUnm⟩ := gray_assocCohRHS_body_unmate T (st T) (yonedaTrihomPre T) k h g f
    (yonedaOmegaBackward T k h g) (yonedaOmegaBackward_unmate T k h g)
    (yonedaOmegaBackward T k (T.comp₁ h g) f) (yonedaOmegaBackward_unmate T k (T.comp₁ h g) f)
    (yonedaOmegaBackward T h g f) (yonedaOmegaBackward_unmate T h g f)
  rw [hUnm]
  have hIdR := gray_whiskerL₂_id_comp₁ (G := st T) (y₂_st T (T.assoc₂ k h g)) (.cons f .nil)
  have hIdL := gray_whiskerR₂_id_comp₁ (G := st T) (.cons k .nil) (y₂_st T (T.assoc₂ h g f))
  refine st_app_app_heq_of_hom2_heq rfl rfl ?_ ?_ ?_ x
    (yonedaAssocEval_rhs_core T k h g f x h1 h2 h3 h4 h5 h6 hIdR hIdL)
  · exact HEq.rfl
  · exact HEq.rfl
  · refine s2_vcomp5_heq rfl rfl h1 _ h2 _ h3 _ h4 _ h5 _ h6 h1 _ h2 _ h3 _ h4 _ h5 _ h6
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      ?_ ?_ ?_ ?_ ?_
    · exact HEq.rfl
    · exact yonedaAssocRHS_e4_heq T k h g f _ hIdR
    · exact HEq.rfl
    · exact HEq.rfl
    · exact yonedaAssocRHS_e1_heq T k h g f _ hIdL

/-- Unconditional discharge of `YonedaAssocEval`: both reduced pentagon pastings evaluate
pointwise to `yonedaK5L` and `yonedaK5R`. -/
theorem yonedaAssocEval (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    YonedaAssocEval T k h g f :=
  fun h1 h2 h3 h4 =>
    ⟨yonedaAssocEval_lhs T k h g f h1 h2 h3 h4,
     yonedaAssocEval_rhs T k h g f h1 h2 h3 h4⟩

/-- Unconditional associativity coherence (`trihom_assoc_coh`) for `yonedaTrihomPre T`. -/
theorem yoneda_assoc_coh (T : GPSTricategory) {a b c d e : T.Obj}
    (k : T.Hom₁ d e) (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) :
    (yonedaTrihomPre T).assocCohLHS k h g f = (yonedaTrihomPre T).assocCohRHS k h g f :=
  yoneda_assoc_coh_of_eval T k h g f (yonedaAssocEval T k h g f)

/-- Assemble the trihomomorphism once the associativity equation is supplied. -/
def yonedaTrihomOfAssoc (T : GPSTricategory)
    (assoc : ∀ {a b c d e : T.Obj} (k : T.Hom₁ d e) (h : T.Hom₁ c d)
      (g : T.Hom₁ b c) (f : T.Hom₁ a b),
      (yonedaTrihomPre T).assocCohLHS k h g f = (yonedaTrihomPre T).assocCohRHS k h g f) :
    Trihomomorphism T (st T).toGPSTricategory where
  toTrihomomorphismPre := yonedaTrihomPre T
  trihom_assoc_coh := assoc
  trihom_unit_coh := yoneda_unit_coh T

/-- Unconditional Yoneda trihomomorphism `T → (st T).toGPSTricategory`. -/
def yonedaTrihom (T : GPSTricategory) : Trihomomorphism T (st T).toGPSTricategory :=
  yonedaTrihomOfAssoc T (fun k h g f => yoneda_assoc_coh T k h g f)

/-- The object map is the identity, so biessential surjectivity uses reflexivity. -/
def gpsCoherenceOfAssoc (T : GPSTricategory)
    (assoc : ∀ {a b c d e : T.Obj} (k : T.Hom₁ d e) (h : T.Hom₁ c d)
      (g : T.Hom₁ b c) (f : T.Hom₁ a b),
      (yonedaTrihomPre T).assocCohLHS k h g f = (yonedaTrihomPre T).assocCohRHS k h g f) :
    Triequivalence T (st T).toGPSTricategory where
  toFun := yonedaTrihomOfAssoc T assoc
  localBiequiv := stLocalBiequiv T
  localBiequiv_eq := fun _ _ => rfl
  invObj := fun a => a
  biessSurj := InternalBiequiv.refl (st T).toGPSTricategory

/-- Remaining pointwise calculations suffice for the triequivalence. -/
def gpsCoherenceOfEval (T : GPSTricategory)
    (ev : ∀ {a b c d e : T.Obj} (k : T.Hom₁ d e) (h : T.Hom₁ c d)
      (g : T.Hom₁ b c) (f : T.Hom₁ a b), YonedaAssocEval T k h g f) :
    Triequivalence T (st T).toGPSTricategory :=
  gpsCoherenceOfAssoc T (fun k h g f => yoneda_assoc_coh_of_eval T k h g f (ev k h g f))

/-- Constructive Converse Gordon–Power–Street Coherence Theorem:
every GPS tricategory `T` is triequivalent to the Gray-category `st T`. -/
def gpsCoherence (T : GPSTricategory) : Triequivalence T (st T).toGPSTricategory :=
  gpsCoherenceOfEval T (fun k h g f => yonedaAssocEval T k h g f)

end TriDHTT
