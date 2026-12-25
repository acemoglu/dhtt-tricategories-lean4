/-
  TriDHTT — GPS Tricategory Local Biequivalence: Binary Composition & Counit (`TriDHTT.stLocalBiequiv`)
  Constructs:
  - Section 1: `strictifyMapCompFrom_adjEquiv`, `gpsBinAssocAdj`, `binCompRaw`, `binCompRaw_adjEquiv`.
  - Section 2: Cube coherence (`binCompRaw_nat2Cell`, `binCompRaw_natComp`), `stBinCompTo`, `stBinComp`.
  - Section 3: `stCounitApp` & `stCounitAdjEquiv` by induction on `Path₁`.
  - Section 4: `stYonedaCounitRaw`, `stCounitIso`, `stYonedaNatHom`, `stCounitTo`, `stCounit`,
    and `TriDHTT.stLocalBiequiv`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSLocalBiequivClose

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 1: `strictifyMapCompFrom_adjEquiv`, `gpsBinAssocAdj`, and `binCompRaw` -/

section StBinComp

/-- `strictifyMapCompFrom Q P` is an adjoint equivalence in `PsNat2Cat` with inverse `strictifyMapCompTo Q P`. -/
def strictifyMapCompFrom_adjEquiv {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    BicatAdjEquiv
      (Bicategory.ofStrict2Cat (PsNat2Cat (strictifyBicat A) (strictifyBicat C)))
      (strictifyMapCompFrom Q P) :=
  let S := strictifyBicat C
  S2PsNatAdj.toBicatAdjEquiv (inv := strictifyMapCompTo Q P) {
    unitHom := strictifyMapComp_to_from_inv Q P
    unitInv := strictifyMapComp_to_from Q P
    unit_inv_hom := Strict2Mod.ext fun _ => C.id_vcomp _
    unit_hom_inv := Strict2Mod.ext fun _ => C.id_vcomp _
    counitHom := strictifyMapComp_from_to Q P
    counitInv := strictifyMapComp_from_to_inv Q P
    counit_inv_hom := Strict2Mod.ext fun _ => C.id_vcomp _
    counit_hom_inv := Strict2Mod.ext fun _ => C.id_vcomp _
    triL := fun x => by
      dsimp only [strictifyMapComp_from_to, strictifyMapComp_to_from_inv, strictifyMapCompFrom,
        Strict2Mod.inv, Strict2PsNat.vcomp, Strict2PsNat.id, strictifyMapCompTo,
        BicatPath1.append, S]
      repeat erw [s2_eqToHom₂_eq_id_close (strictifyBicat C)]
      erw [C.hcomp_id]
      repeat erw [C.id_vcomp]
      erw [BicatPath1.evalComp_hom_inv]
      repeat erw [C.id_vcomp]
      rfl
  }

/-- Generic modification naturality transport for `unit.hom` when precomposing `toFun`/`invFun`
with an invertible 2-cell `isoHom : f' ⇒ f` (inverse `isoInv : f ⇒ f'`). -/
private theorem bicat_adj_preIso_unit_hom (B : Bicategory)
    {x y x' y' : B.Obj} {f f' : B.Hom x y} {g : B.Hom x' y'}
    {tx : B.Hom x x'} {ty : B.Hom y y'} {ix : B.Hom x' x} {iy : B.Hom y' y}
    {ux : B.Hom2 (B.id₁ x) (B.comp₁ ix tx)} {uy : B.Hom2 (B.id₁ y) (B.comp₁ iy ty)}
    (isoHom : B.Hom2 f' f) (isoInv : B.Hom2 f f')
    (hInvHom : B.vcomp isoInv isoHom = B.id₂ f')
    (toNat : B.Hom2 (B.comp₁ ty f) (B.comp₁ g tx))
    (invNat : B.Hom2 (B.comp₁ iy g) (B.comp₁ f ix))
    (hOrig :
      B.vcomp (B.hcomp (B.id₂ f) ux)
        (B.vcomp (B.rightUnitorInv f) (B.leftUnitorHom f)) =
      B.vcomp (B.assocHom f ix tx)
        (B.vcomp (B.hcomp invNat (B.id₂ tx))
          (B.vcomp (B.assocInv iy g tx)
            (B.vcomp (B.hcomp (B.id₂ iy) toNat)
              (B.vcomp (B.assocHom iy ty f)
                (B.hcomp uy (B.id₂ f))))))) :
    B.vcomp (B.hcomp (B.id₂ f') ux)
      (B.vcomp (B.rightUnitorInv f') (B.leftUnitorHom f')) =
    B.vcomp (B.assocHom f' ix tx)
      (B.vcomp (B.hcomp (B.vcomp (B.hcomp isoInv (B.id₂ ix)) invNat) (B.id₂ tx))
        (B.vcomp (B.assocInv iy g tx)
          (B.vcomp (B.hcomp (B.id₂ iy) (B.vcomp toNat (B.hcomp (B.id₂ ty) isoHom)))
            (B.vcomp (B.assocHom iy ty f')
              (B.hcomp uy (B.id₂ f')))))) := by
  have h1 := congrArg (fun m => B.vcomp (B.hcomp isoInv (B.id₂ (B.comp₁ ix tx)))
    (B.vcomp m (B.hcomp (B.id₂ (B.id₁ y)) isoHom))) hOrig
  have hLHS : B.vcomp (B.hcomp isoInv (B.id₂ (B.comp₁ ix tx)))
      (B.vcomp (B.vcomp (B.assocHom f ix tx)
        (B.vcomp (B.hcomp invNat (B.id₂ tx))
          (B.vcomp (B.assocInv iy g tx)
            (B.vcomp (B.hcomp (B.id₂ iy) toNat)
              (B.vcomp (B.assocHom iy ty f) (B.hcomp uy (B.id₂ f)))))))
        (B.hcomp (B.id₂ (B.id₁ y)) isoHom)) =
      B.vcomp (B.assocHom f' ix tx)
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp isoInv (B.id₂ ix)) invNat) (B.id₂ tx))
          (B.vcomp (B.assocInv iy g tx)
            (B.vcomp (B.hcomp (B.id₂ iy) (B.vcomp toNat (B.hcomp (B.id₂ ty) isoHom)))
              (B.vcomp (B.assocHom iy ty f') (B.hcomp uy (B.id₂ f')))))) := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp isoInv _), ← B.hcomp_id ix tx,
        B.assoc_natural isoInv (B.id₂ ix) (B.id₂ tx), B.vcomp_assoc]
    congr 1
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp isoInv _) _), B.interchange, B.id_vcomp]
    congr 1; congr 1
    rw [B.interchange, B.vcomp_id, B.id_vcomp]
    have hA : B.vcomp (B.assocHom iy ty f) (B.hcomp (B.id₂ (B.comp₁ iy ty)) isoHom) =
        B.vcomp (B.hcomp (B.id₂ iy) (B.hcomp (B.id₂ ty) isoHom)) (B.assocHom iy ty f') := by
      rw [← B.hcomp_id iy ty, ← B.assoc_natural (B.id₂ iy) (B.id₂ ty) isoHom]
    have hSplit : B.hcomp uy isoHom =
        B.vcomp (B.hcomp (B.id₂ (B.comp₁ iy ty)) isoHom) (B.hcomp uy (B.id₂ f')) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id]
    rw [hSplit, ← B.vcomp_assoc (B.assocHom iy ty f), hA, B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (B.id₂ iy) _), B.interchange, B.id_vcomp]
  have hRHS : B.vcomp (B.hcomp isoInv (B.id₂ (B.comp₁ ix tx)))
      (B.vcomp (B.vcomp (B.hcomp (B.id₂ f) ux) (B.vcomp (B.rightUnitorInv f) (B.leftUnitorHom f)))
        (B.hcomp (B.id₂ (B.id₁ y)) isoHom)) =
      B.vcomp (B.hcomp (B.id₂ f') ux) (B.vcomp (B.rightUnitorInv f') (B.leftUnitorHom f')) := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp isoInv _), B.interchange, B.vcomp_id, B.id_vcomp]
    have hSplit : B.hcomp isoInv ux =
        B.vcomp (B.hcomp (B.id₂ f') ux) (B.hcomp isoInv (B.id₂ (B.id₁ x))) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id]
    rw [hSplit, B.vcomp_assoc]
    congr 1
    rw [← B.vcomp_assoc (B.hcomp isoInv _), B.rightUnitorInv_natural isoInv, B.vcomp_assoc,
        ← B.leftUnitor_natural isoHom, ← B.vcomp_assoc isoInv isoHom, hInvHom, B.id_vcomp]
  rw [← hRHS, h1, hLHS]

/-- Generic modification naturality transport for `unit.inv` under a pre-isomorphism `isoHom : f' ⇒ f`. -/
private theorem bicat_adj_preIso_unit_inv (B : Bicategory)
    {x y x' y' : B.Obj} {f f' : B.Hom x y} {g : B.Hom x' y'}
    {tx : B.Hom x x'} {ty : B.Hom y y'} {ix : B.Hom x' x} {iy : B.Hom y' y}
    {ux : B.Hom2 (B.comp₁ ix tx) (B.id₁ x)} {uy : B.Hom2 (B.comp₁ iy ty) (B.id₁ y)}
    (isoHom : B.Hom2 f' f) (isoInv : B.Hom2 f f')
    (hInvHom : B.vcomp isoInv isoHom = B.id₂ f')
    (toNat : B.Hom2 (B.comp₁ ty f) (B.comp₁ g tx))
    (invNat : B.Hom2 (B.comp₁ iy g) (B.comp₁ f ix))
    (hOrig :
      B.vcomp (B.hcomp (B.id₂ f) ux)
        (B.vcomp (B.assocHom f ix tx)
          (B.vcomp (B.hcomp invNat (B.id₂ tx))
            (B.vcomp (B.assocInv iy g tx)
              (B.vcomp (B.hcomp (B.id₂ iy) toNat)
                (B.assocHom iy ty f))))) =
      B.vcomp (B.rightUnitorInv f)
        (B.vcomp (B.leftUnitorHom f) (B.hcomp uy (B.id₂ f)))) :
    B.vcomp (B.hcomp (B.id₂ f') ux)
      (B.vcomp (B.assocHom f' ix tx)
        (B.vcomp (B.hcomp (B.vcomp (B.hcomp isoInv (B.id₂ ix)) invNat) (B.id₂ tx))
          (B.vcomp (B.assocInv iy g tx)
            (B.vcomp (B.hcomp (B.id₂ iy) (B.vcomp toNat (B.hcomp (B.id₂ ty) isoHom)))
              (B.assocHom iy ty f'))))) =
    B.vcomp (B.rightUnitorInv f')
      (B.vcomp (B.leftUnitorHom f') (B.hcomp uy (B.id₂ f'))) := by
  have h1 := congrArg (fun m => B.vcomp (B.hcomp isoInv (B.id₂ (B.id₁ x)))
    (B.vcomp m (B.hcomp (B.id₂ (B.comp₁ iy ty)) isoHom))) hOrig
  have hLHS : B.vcomp (B.hcomp isoInv (B.id₂ (B.id₁ x)))
      (B.vcomp (B.vcomp (B.rightUnitorInv f) (B.vcomp (B.leftUnitorHom f) (B.hcomp uy (B.id₂ f))))
        (B.hcomp (B.id₂ (B.comp₁ iy ty)) isoHom)) =
      B.vcomp (B.rightUnitorInv f') (B.vcomp (B.leftUnitorHom f') (B.hcomp uy (B.id₂ f'))) := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp isoInv _), B.rightUnitorInv_natural isoInv, B.vcomp_assoc]
    congr 1
    rw [B.interchange, B.vcomp_id, B.id_vcomp]
    have hSplit : B.hcomp uy isoHom =
        B.vcomp (B.hcomp (B.id₂ (B.id₁ y)) isoHom) (B.hcomp uy (B.id₂ f')) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id]
    rw [hSplit, ← B.vcomp_assoc (B.leftUnitorHom f), ← B.leftUnitor_natural isoHom,
        B.vcomp_assoc, ← B.vcomp_assoc isoInv isoHom, hInvHom, B.id_vcomp]
  have hRHS : B.vcomp (B.hcomp isoInv (B.id₂ (B.id₁ x)))
      (B.vcomp (B.vcomp (B.hcomp (B.id₂ f) ux)
        (B.vcomp (B.assocHom f ix tx)
          (B.vcomp (B.hcomp invNat (B.id₂ tx))
            (B.vcomp (B.assocInv iy g tx)
              (B.vcomp (B.hcomp (B.id₂ iy) toNat) (B.assocHom iy ty f))))))
        (B.hcomp (B.id₂ (B.comp₁ iy ty)) isoHom)) =
      B.vcomp (B.hcomp (B.id₂ f') ux)
        (B.vcomp (B.assocHom f' ix tx)
          (B.vcomp (B.hcomp (B.vcomp (B.hcomp isoInv (B.id₂ ix)) invNat) (B.id₂ tx))
            (B.vcomp (B.assocInv iy g tx)
              (B.vcomp (B.hcomp (B.id₂ iy) (B.vcomp toNat (B.hcomp (B.id₂ ty) isoHom)))
                (B.assocHom iy ty f'))))) := by
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp isoInv _), B.interchange, B.vcomp_id, B.id_vcomp]
    have hSplit : B.hcomp isoInv ux =
        B.vcomp (B.hcomp (B.id₂ f') ux) (B.hcomp isoInv (B.id₂ (B.comp₁ ix tx))) := by
      rw [B.interchange, B.id_vcomp, B.vcomp_id]
    rw [hSplit, B.vcomp_assoc]
    congr 1
    rw [← B.vcomp_assoc (B.hcomp isoInv _), ← B.hcomp_id ix tx,
        B.assoc_natural isoInv (B.id₂ ix) (B.id₂ tx), B.vcomp_assoc]
    congr 1
    rw [← B.vcomp_assoc (B.hcomp (B.hcomp isoInv _) _), B.interchange, B.id_vcomp]
    congr 1; congr 1
    rw [← B.hcomp_id iy ty, ← B.assoc_natural (B.id₂ iy) (B.id₂ ty) isoHom,
        ← B.vcomp_assoc (B.hcomp (B.id₂ iy) _), B.interchange, B.id_vcomp]
  exact hRHS.symm.trans (h1.trans hLHS)

/-- Generic middle-cancellation for `counit.hom` / `counit.inv` under a pre-isomorphism `isoHom : f' ⇒ f`. -/
private theorem bicat_adj_preIso_counit_mid (B : Bicategory)
    {x y x' y' : B.Obj} {f f' : B.Hom x y} {g : B.Hom x' y'}
    {tx : B.Hom x x'} {ty : B.Hom y y'} {ix : B.Hom x' x} {iy : B.Hom y' y}
    (isoHom : B.Hom2 f' f) (isoInv : B.Hom2 f f')
    (hHomInv : B.vcomp isoHom isoInv = B.id₂ f)
    (toNat : B.Hom2 (B.comp₁ ty f) (B.comp₁ g tx))
    (invNat : B.Hom2 (B.comp₁ iy g) (B.comp₁ f ix)) :
    B.vcomp (B.hcomp (B.vcomp toNat (B.hcomp (B.id₂ ty) isoHom)) (B.id₂ ix))
      (B.vcomp (B.assocInv ty f' ix)
        (B.hcomp (B.id₂ ty) (B.vcomp (B.hcomp isoInv (B.id₂ ix)) invNat))) =
    B.vcomp (B.hcomp toNat (B.id₂ ix))
      (B.vcomp (B.assocInv ty f ix) (B.hcomp (B.id₂ ty) invNat)) := by
  have h1 : B.hcomp (B.vcomp toNat (B.hcomp (B.id₂ ty) isoHom)) (B.id₂ ix) =
      B.vcomp (B.hcomp toNat (B.id₂ ix)) (B.hcomp (B.hcomp (B.id₂ ty) isoHom) (B.id₂ ix)) := by
    rw [B.interchange, B.id_vcomp]
  have h2 : B.hcomp (B.id₂ ty) (B.vcomp (B.hcomp isoInv (B.id₂ ix)) invNat) =
      B.vcomp (B.hcomp (B.id₂ ty) (B.hcomp isoInv (B.id₂ ix))) (B.hcomp (B.id₂ ty) invNat) := by
    rw [B.interchange, B.id_vcomp]
  rw [h1, h2]
  simp only [B.vcomp_assoc]
  congr 1
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ ty) isoHom) _),
      B.assocInv_natural (B.id₂ ty) isoHom (B.id₂ ix), B.vcomp_assoc,
      ← B.vcomp_assoc (B.hcomp (B.id₂ ty) _), B.interchange, B.id_vcomp]
  congr 1
  rw [B.interchange, B.id_vcomp, B.interchange, hHomInv, B.id_vcomp, B.hcomp_id, B.id_vcomp]

/-- Source pseudofunctor of `(T.assoc z a b c).toFun` restricted to `((f, g), -)`. -/
abbrev gpsBinAssocSrc (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    Pseudofunctor (T.hom z a) (T.hom z c) :=
  ((T.comp z a c).comp ((T.comp a b c).prod (Pseudofunctor.id (T.hom z a)))).comp
    (Pseudofunctor.fixLeft ((T.hom b c).prod (T.hom a b)) (T.hom z a) (f, g))

/-- Target pseudofunctor of `(T.assoc z a b c).toFun` restricted to `((f, g), -)`. -/
abbrev gpsBinAssocTgt (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    Pseudofunctor (T.hom z a) (T.hom z c) :=
  ((T.comp z b c).comp
      (((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b)).comp
        (Pseudofunctor.prodAssoc (T.hom b c) (T.hom a b) (T.hom z a)))).comp
    (Pseudofunctor.fixLeft ((T.hom b c).prod (T.hom a b)) (T.hom z a) (f, g))

/-- Comparison 3-cell `T.comp₂ (T.id₂ (T.comp₁ f g)) α ⇛ T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α`. -/
def gpsBinSrcIsoHom (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    T.Hom₃ ((gpsCompL T z a c (T.comp₁ f g)).mapHom α) ((gpsBinAssocSrc T z f g).mapHom α) :=
  T.comp₃ ((T.comp a b c).mapIdHom (f, g)) ((T.hom z a).id₂ α)

/-- Inverse comparison 3-cell `T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α ⇛ T.comp₂ (T.id₂ (T.comp₁ f g)) α`. -/
def gpsBinSrcIsoInv (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    T.Hom₃ ((gpsBinAssocSrc T z f g).mapHom α) ((gpsCompL T z a c (T.comp₁ f g)).mapHom α) :=
  T.comp₃ ((T.comp a b c).mapIdInv (f, g)) ((T.hom z a).id₂ α)

theorem gpsBinSrcIso_inv_hom (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (T.hom z c).vcomp (gpsBinSrcIsoInv T z f g α) (gpsBinSrcIsoHom T z f g α) =
      (T.hom z c).id₂ ((gpsCompL T z a c (T.comp₁ f g)).mapHom α) := by
  let P := (T.hom a c).prod (T.hom z a)
  let m1 : P.Hom2 (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, y))
      (T.id₂ (T.comp₁ f g), α) (T.comp₂ (T.id₂ f) (T.id₂ g), α) :=
    ((T.comp a b c).mapIdHom (f, g), (T.hom z a).id₂ α)
  let m2 : P.Hom2 (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, y))
      (T.comp₂ (T.id₂ f) (T.id₂ g), α) (T.id₂ (T.comp₁ f g), α) :=
    ((T.comp a b c).mapIdInv (f, g), (T.hom z a).id₂ α)
  have h1 : (T.hom z c).vcomp ((T.comp z a c).mapHom2 m2) ((T.comp z a c).mapHom2 m1) =
      (T.comp z a c).mapHom2 (P.vcomp m2 m1) := ((T.comp z a c).map_vcomp m2 m1).symm
  have hP : P.vcomp m2 m1 = P.id₂ (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, y)) (T.id₂ (T.comp₁ f g), α) := by
    dsimp only [P, Bicategory.prod, m1, m2]
    exact Prod.ext ((T.comp a b c).mapId_inv_hom (f, g)) ((T.hom z a).id_vcomp _)
  exact h1.trans ((congrArg (T.comp z a c).mapHom2 hP).trans ((T.comp z a c).map_id₂ _))

theorem gpsBinSrcIso_hom_inv (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (T.hom z c).vcomp (gpsBinSrcIsoHom T z f g α) (gpsBinSrcIsoInv T z f g α) =
      (T.hom z c).id₂ ((gpsBinAssocSrc T z f g).mapHom α) := by
  let P := (T.hom a c).prod (T.hom z a)
  let m1 : P.Hom2 (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, y))
      (T.id₂ (T.comp₁ f g), α) (T.comp₂ (T.id₂ f) (T.id₂ g), α) :=
    ((T.comp a b c).mapIdHom (f, g), (T.hom z a).id₂ α)
  let m2 : P.Hom2 (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, y))
      (T.comp₂ (T.id₂ f) (T.id₂ g), α) (T.id₂ (T.comp₁ f g), α) :=
    ((T.comp a b c).mapIdInv (f, g), (T.hom z a).id₂ α)
  have h1 : (T.hom z c).vcomp ((T.comp z a c).mapHom2 m1) ((T.comp z a c).mapHom2 m2) =
      (T.comp z a c).mapHom2 (P.vcomp m1 m2) := ((T.comp z a c).map_vcomp m1 m2).symm
  have hP : P.vcomp m1 m2 = P.id₂ (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, y)) (T.comp₂ (T.id₂ f) (T.id₂ g), α) := by
    dsimp only [P, Bicategory.prod, m1, m2]
    exact Prod.ext ((T.comp a b c).mapId_hom_inv (f, g)) ((T.hom z a).id_vcomp _)
  exact h1.trans ((congrArg (T.comp z a c).mapHom2 hP).trans ((T.comp z a c).map_id₂ _))

theorem gpsBinSrcIso_naturality (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {x y : T.Hom₁ z a} {α₁ α₂ : T.Hom₂ x y}
    (Γ : T.Hom₃ α₁ α₂) :
    (T.hom z c).vcomp (gpsBinSrcIsoHom T z f g α₂) ((gpsCompL T z a c (T.comp₁ f g)).mapHom2 Γ) =
      (T.hom z c).vcomp ((gpsBinAssocSrc T z f g).mapHom2 Γ) (gpsBinSrcIsoHom T z f g α₁) := by
  dsimp only [gpsBinSrcIsoHom, gpsCompL, gpsBinAssocSrc, GPSTricategoryData.comp₃,
    Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.fixLeft]
  rw [(T.comp a b c).map_id₂]
  erw [← (T.comp z a c).map_vcomp, ← (T.comp z a c).map_vcomp]
  congr 1
  exact Prod.ext (((T.hom a c).vcomp_id _).trans ((T.hom a c).id_vcomp _).symm)
    (((T.hom z a).id_vcomp _).trans ((T.hom z a).vcomp_id _).symm)

theorem gpsBinSrcIso_mapId (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (T.hom z c).vcomp (gpsBinSrcIsoHom T z f g (T.id₂ x)) ((gpsCompL T z a c (T.comp₁ f g)).mapIdHom x) =
      (gpsBinAssocSrc T z f g).mapIdHom x := by
  dsimp only [gpsBinSrcIsoHom, gpsCompL, gpsBinAssocSrc, GPSTricategoryData.comp₃,
    Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.fixLeft]
  rw [(T.comp a b c).map_id₂]
  let P := (T.hom a c).prod (T.hom z a)
  have hL := (T.comp z a c).map_id₂ (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, x))
    (((T.hom a c).id₁ (T.comp₁ f g), (T.hom z a).id₁ x) : P.Hom _ _)
  have hR := (T.comp z a c).map_id₂ (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, x))
    (((T.comp a b c).mapHom (a := (f, g)) (b := (f, g)) ((T.hom b c).id₁ f, (T.hom a b).id₁ g),
      (T.hom z a).id₁ x) : P.Hom _ _)
  erw [hL, hR, (T.hom z c).id_vcomp, (T.hom z c).id_vcomp]

theorem gpsBinSrcIso_mapComp (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {x y w : T.Hom₁ z a}
    (β : T.Hom₂ y w) (α : T.Hom₂ x y) :
    (T.hom z c).vcomp (gpsBinSrcIsoHom T z f g (T.vcomp₂ β α))
        ((gpsCompL T z a c (T.comp₁ f g)).mapCompHom β α) =
      (T.hom z c).vcomp ((gpsBinAssocSrc T z f g).mapCompHom β α)
        ((T.hom z c).hcomp (gpsBinSrcIsoHom T z f g β) (gpsBinSrcIsoHom T z f g α)) := by
  let B := T.hom z c
  let P := (T.hom a c).prod (T.hom z a)
  have hMCN := (T.comp z a c).mapComp_natural
      (a := (T.comp₁ f g, x)) (b := (T.comp₁ f g, y)) (c := (T.comp₁ f g, w))
      (((T.comp a b c).mapIdHom (f, g), (T.hom z a).id₂ β) : P.Hom2 (T.id₂ (T.comp₁ f g), β) (T.comp₂ (T.id₂ f) (T.id₂ g), β))
      (((T.comp a b c).mapIdHom (f, g), (T.hom z a).id₂ α) : P.Hom2 (T.id₂ (T.comp₁ f g), α) (T.comp₂ (T.id₂ f) (T.id₂ g), α))
  dsimp only [gpsBinSrcIsoHom, gpsCompL, gpsBinAssocSrc, GPSTricategoryData.comp₃,
    Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.fixLeft]
  erw [B.vcomp_assoc, B.vcomp_assoc, ← hMCN]
  erw [← B.vcomp_assoc, ← (T.comp z a c).map_vcomp]
  erw [← B.vcomp_assoc, ← (T.comp z a c).map_vcomp]
  erw [← B.vcomp_assoc, ← (T.comp z a c).map_vcomp]
  congr 1; congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    have hL := (T.comp a b c).map_leftUnitor (a := (f, g)) (b := (f, g)) (T.id₂ f, T.id₂ g)
    have hId : (T.hom a c).vcomp ((T.comp a b c).mapIdHom (f, g))
        ((T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ f g))) =
        (T.hom a c).vcomp
          ((T.comp a b c).mapHom2 ((T.hom b c).leftUnitorHom (T.id₂ f), (T.hom a b).leftUnitorHom (T.id₂ g)))
          ((T.hom a c).vcomp ((T.comp a b c).mapCompHom (T.id₂ f, T.id₂ g) (T.id₂ f, T.id₂ g))
            ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (f, g)) ((T.comp a b c).mapIdHom (f, g)))) := by
      have hNat := (T.hom a c).leftUnitor_natural ((T.comp a b c).mapIdHom (f, g))
      calc (T.hom a c).vcomp ((T.comp a b c).mapIdHom (f, g))
              ((T.hom a c).leftUnitorHom (T.id₂ (T.comp₁ f g)))
          = (T.hom a c).vcomp ((T.hom a c).leftUnitorHom (T.comp₂ (T.id₂ f) (T.id₂ g)))
              ((T.hom a c).hcomp ((T.hom a c).id₂ (T.id₂ (T.comp₁ f g))) ((T.comp a b c).mapIdHom (f, g))) :=
            hNat
        _ = (T.hom a c).vcomp
              ((T.hom a c).vcomp
                ((T.comp a b c).mapHom2 ((T.hom b c).leftUnitorHom (T.id₂ f), (T.hom a b).leftUnitorHom (T.id₂ g)))
                ((T.hom a c).vcomp ((T.comp a b c).mapCompHom (T.id₂ f, T.id₂ g) (T.id₂ f, T.id₂ g))
                  ((T.hom a c).hcomp ((T.comp a b c).mapIdHom (f, g)) ((T.hom a c).id₂ (T.comp₂ (T.id₂ f) (T.id₂ g))))))
              ((T.hom a c).hcomp ((T.hom a c).id₂ (T.id₂ (T.comp₁ f g))) ((T.comp a b c).mapIdHom (f, g))) := by
            rw [← hL]
        _ = _ := by
            rw [(T.hom a c).vcomp_assoc, (T.hom a c).vcomp_assoc,
                (T.hom a c).interchange, (T.hom a c).vcomp_id, (T.hom a c).id_vcomp]
    erw [hId, (T.hom a c).vcomp_assoc]
  · dsimp only [Bicategory.prod]
    rw [(T.hom z a).hcomp_id, (T.hom z a).id_vcomp, (T.hom z a).vcomp_id]

theorem gpsBinAssocTgt_mapIdHom (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (gpsBinAssocTgt T z f g).mapIdHom x =
      ((gpsCompL T z b c f).comp (gpsCompL T z a b g)).mapIdHom x := by
  dsimp only [gpsBinAssocTgt, gpsCompL, Pseudofunctor.comp, Pseudofunctor.prod,
    Pseudofunctor.id, Pseudofunctor.prodAssoc, Pseudofunctor.fixLeft]
  have hF : (T.hom b c).vcomp ((T.hom b c).id₂ (T.id₂ f)) ((T.hom b c).id₂ (T.id₂ f)) =
      (T.hom b c).id₂ (T.id₂ f) := (T.hom b c).id_vcomp _
  have hG : (T.hom a b).vcomp ((T.hom a b).id₂ (T.id₂ g)) ((T.hom a b).id₂ (T.id₂ g)) =
      (T.hom a b).id₂ (T.id₂ g) := (T.hom a b).id_vcomp _
  have hX : (T.hom z a).vcomp ((T.hom z a).id₂ (T.id₂ x)) ((T.hom z a).id₂ (T.id₂ x)) =
      (T.hom z a).id₂ (T.id₂ x) := (T.hom z a).id_vcomp _
  simp only [hF]
  rw [← (T.hom z c).vcomp_assoc, ← (T.comp z b c).map_vcomp]
  rw [← (T.hom z c).vcomp_assoc, ← (T.comp z b c).map_vcomp]
  congr 1; congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
  · dsimp only [Bicategory.prod]
    rw [← (T.hom z b).vcomp_assoc, ← (T.comp z a b).map_vcomp, (T.hom z b).vcomp_id]
    dsimp only [Bicategory.prod]
    rw [hG, hX]

theorem gpsBinAssocTgt_mapCompHom (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {x y w : T.Hom₁ z a}
    (β : T.Hom₂ y w) (α : T.Hom₂ x y) :
    (gpsBinAssocTgt T z f g).mapCompHom β α =
      ((gpsCompL T z b c f).comp (gpsCompL T z a b g)).mapCompHom β α := by
  dsimp only [gpsBinAssocTgt, gpsCompL, Pseudofunctor.comp, Pseudofunctor.prod,
    Pseudofunctor.id, Pseudofunctor.prodAssoc, Pseudofunctor.fixLeft]
  rw [(T.hom b c).id_vcomp]
  have hIdG : (T.comp z a b).mapHom2 (a := (g, x)) (b := (g, w))
      ((T.hom a b).id₂ ((T.hom a b).comp₁ ((T.hom a b).id₁ g) ((T.hom a b).id₁ g)),
        (T.hom z a).id₂ ((T.hom z a).comp₁ β α)) =
      (T.hom z b).id₂ ((T.comp z a b).mapHom (a := (g, x)) (b := (g, w))
        ((T.hom a b).comp₁ ((T.hom a b).id₁ g) ((T.hom a b).id₁ g), (T.hom z a).comp₁ β α)) :=
    (T.comp z a b).map_id₂ (a := (g, x)) (b := (g, w)) _
  erw [hIdG, (T.hom z b).id_vcomp]
  rw [← (T.hom z c).vcomp_assoc, ← (T.comp z b c).map_vcomp]
  rw [← (T.hom z c).vcomp_assoc, ← (T.comp z b c).map_vcomp]
  congr 1; congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom b c).vcomp_id, (T.hom b c).id_vcomp]
  · dsimp only [Bicategory.prod]
    exact ((T.hom z b).vcomp_id _).symm

/-- Pseudonatural transformation `gpsCompL (f ⊗ g) ⇒ gpsCompL f ∘ gpsCompL g` from `T.assoc`. -/
def gpsBinAssocPsNat (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    PseudonaturalTrans
      (gpsCompL T z a c (T.comp₁ f g))
      ((gpsCompL T z b c f).comp (gpsCompL T z a b g)) where
  app x := T.assoc₂ f g x
  natHom {x y} α :=
    (T.hom z c).vcomp
      ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
      ((T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ f g y)) (gpsBinSrcIsoHom T z f g α))
  natInv {x y} α :=
    (T.hom z c).vcomp
      ((T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ f g y)) (gpsBinSrcIsoInv T z f g α))
      ((T.assoc z a b c).toFun.natInv (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
  nat_inv_hom {x y} α := by
    let B := T.hom z c
    have hN := (T.assoc z a b c).toFun.nat_inv_hom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
    erw [B.vcomp_assoc, ← B.vcomp_assoc ((T.assoc z a b c).toFun.natInv (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)),
        hN, B.id_vcomp, B.interchange, B.id_vcomp, gpsBinSrcIso_inv_hom T z f g α, B.hcomp_id]
  nat_hom_inv {x y} α := by
    let B := T.hom z c
    have hN := (T.assoc z a b c).toFun.nat_hom_inv (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
    erw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp _ (gpsBinSrcIsoHom T z f g α)),
        B.interchange, B.id_vcomp, gpsBinSrcIso_hom_inv T z f g α, B.hcomp_id,
        B.id_vcomp, hN]; rfl
  nat_naturality {x y} {α₁ α₂} Γ := by
    let Q := ((T.hom b c).prod (T.hom a b)).prod (T.hom z a)
    have hNat := (T.assoc z a b c).toFun.nat_naturality
      (a := ((f, g), x)) (b := ((f, g), y))
      ((((T.hom b c).id₂ (T.id₂ f), (T.hom a b).id₂ (T.id₂ g)), Γ) : Q.Hom2 ((T.id₂ f, T.id₂ g), α₁) ((T.id₂ f, T.id₂ g), α₂))
    erw [← (T.hom z c).vcomp_assoc, hNat, (T.hom z c).vcomp_assoc, (T.hom z c).vcomp_assoc]
    refine congrArg ((T.hom z c).vcomp _) ?_
    erw [(T.hom z c).interchange, (T.hom z c).interchange,
        (T.hom z c).id_vcomp, gpsBinSrcIso_naturality T z f g Γ]; rfl
  nat_id x := by
    have h := ((T.assoc z a b c).toFun.whiskerR
      (Pseudofunctor.fixLeft ((T.hom b c).prod (T.hom a b)) (T.hom z a) (f, g))).nat_id x
    erw [gpsBinAssocTgt_mapIdHom T z f g x] at h
    erw [(T.hom z c).vcomp_assoc, (T.hom z c).interchange,
        (T.hom z c).id_vcomp, gpsBinSrcIso_mapId T z f g x]
    exact h
  nat_comp {x y w} β α := by
    have h := ((T.assoc z a b c).toFun.whiskerR
      (Pseudofunctor.fixLeft ((T.hom b c).prod (T.hom a b)) (T.hom z a) (f, g))).nat_comp β α
    erw [gpsBinAssocTgt_mapCompHom T z f g β α] at h
    exact bicat_psNat_preIso_comp (T.hom z c)
      (gpsBinSrcIsoHom T z f g β) (gpsBinSrcIsoHom T z f g α)
      (gpsBinSrcIsoHom T z f g (T.vcomp₂ β α))
      ((gpsCompL T z a c (T.comp₁ f g)).mapCompHom β α)
      ((gpsBinAssocSrc T z f g).mapCompHom β α)
      (((gpsCompL T z b c f).comp (gpsCompL T z a b g)).mapCompHom β α)
      ((T.assoc z a b c).toFun.natHom (a := ((f, g), y)) (b := ((f, g), w)) ((T.id₂ f, T.id₂ g), β))
      ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
      ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), w)) ((T.id₂ f, T.id₂ g), T.vcomp₂ β α))
      (gpsBinSrcIso_mapComp T z f g β α)
      h

/-- Inverse pseudonatural transformation `gpsCompL f ∘ gpsCompL g ⇒ gpsCompL (f ⊗ g)` from `T.assoc`. -/
def gpsBinAssocPsNatInv (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    PseudonaturalTrans
      ((gpsCompL T z b c f).comp (gpsCompL T z a b g))
      (gpsCompL T z a c (T.comp₁ f g)) where
  app x := (T.assoc z a b c).invFun.app ((f, g), x)
  natHom {x y} α :=
    (T.hom z c).vcomp
      ((T.hom z c).hcomp (gpsBinSrcIsoInv T z f g α) ((T.hom z c).id₂ ((T.assoc z a b c).invFun.app ((f, g), x))))
      ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
  natInv {x y} α :=
    (T.hom z c).vcomp
      ((T.assoc z a b c).invFun.natInv (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
      ((T.hom z c).hcomp (gpsBinSrcIsoHom T z f g α) ((T.hom z c).id₂ ((T.assoc z a b c).invFun.app ((f, g), x))))
  nat_inv_hom {x y} α := by
    let B := T.hom z c
    have hN := (T.assoc z a b c).invFun.nat_inv_hom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
    erw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (gpsBinSrcIsoHom T z f g α) _),
        B.interchange, B.id_vcomp, gpsBinSrcIso_hom_inv T z f g α, B.hcomp_id,
        B.id_vcomp, hN]; rfl
  nat_hom_inv {x y} α := by
    let B := T.hom z c
    have hN := (T.assoc z a b c).invFun.nat_hom_inv (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
    erw [B.vcomp_assoc, ← B.vcomp_assoc ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)),
        hN, B.id_vcomp, B.interchange, B.id_vcomp, gpsBinSrcIso_inv_hom T z f g α, B.hcomp_id]
  nat_naturality {x y} {α₁ α₂} Γ := by
    let Q := ((T.hom b c).prod (T.hom a b)).prod (T.hom z a)
    have hNat := (T.assoc z a b c).invFun.nat_naturality
      (a := ((f, g), x)) (b := ((f, g), y))
      ((((T.hom b c).id₂ (T.id₂ f), (T.hom a b).id₂ (T.id₂ g)), Γ) : Q.Hom2 ((T.id₂ f, T.id₂ g), α₁) ((T.id₂ f, T.id₂ g), α₂))
    have hIsoInvNat :
        (T.hom z c).vcomp ((gpsCompL T z a c (T.comp₁ f g)).mapHom2 Γ) (gpsBinSrcIsoInv T z f g α₁) =
        (T.hom z c).vcomp (gpsBinSrcIsoInv T z f g α₂) ((gpsBinAssocSrc T z f g).mapHom2 Γ) := by
      have h1 := gpsBinSrcIso_naturality T z f g Γ
      have h2 := congrArg (fun w => (T.hom z c).vcomp (gpsBinSrcIsoInv T z f g α₂)
        ((T.hom z c).vcomp w (gpsBinSrcIsoInv T z f g α₁))) h1
      dsimp only at h2
      erw [(T.hom z c).vcomp_assoc (gpsBinSrcIsoHom T z f g α₂),
          ← (T.hom z c).vcomp_assoc (gpsBinSrcIsoInv T z f g α₂),
          gpsBinSrcIso_inv_hom T z f g α₂, (T.hom z c).id_vcomp,
          (T.hom z c).vcomp_assoc ((gpsBinAssocSrc T z f g).mapHom2 Γ),
          gpsBinSrcIso_hom_inv T z f g α₁, (T.hom z c).vcomp_id] at h2
      exact h2
    erw [← (T.hom z c).vcomp_assoc, (T.hom z c).interchange, (T.hom z c).id_vcomp,
        hIsoInvNat, ← (T.hom z c).id_vcomp ((T.hom z c).id₂ ((T.assoc z a b c).invFun.app ((f, g), x))),
        ← (T.hom z c).interchange, (T.hom z c).vcomp_assoc, hNat,
        (T.hom z c).vcomp_assoc, (T.hom z c).id_vcomp]; rfl
  nat_id x := by
    have h := ((T.assoc z a b c).invFun.whiskerR
      (Pseudofunctor.fixLeft ((T.hom b c).prod (T.hom a b)) (T.hom z a) (f, g))).nat_id x
    erw [gpsBinAssocTgt_mapIdHom T z f g x] at h
    have hMapIdInv :
        (T.hom z c).vcomp (gpsBinSrcIsoInv T z f g (T.id₂ x)) ((gpsBinAssocSrc T z f g).mapIdHom x) =
        (gpsCompL T z a c (T.comp₁ f g)).mapIdHom x := by
      erw [← gpsBinSrcIso_mapId T z f g x, ← (T.hom z c).vcomp_assoc,
          gpsBinSrcIso_inv_hom T z f g (T.id₂ x), (T.hom z c).id_vcomp]
    have hEq := congrArg (fun w => (T.hom z c).vcomp
      ((T.hom z c).hcomp (gpsBinSrcIsoInv T z f g (T.id₂ x))
        ((T.hom z c).id₂ ((T.assoc z a b c).invFun.app ((f, g), x)))) w) h
    dsimp only at hEq
    erw [← (T.hom z c).vcomp_assoc, (T.hom z c).interchange, (T.hom z c).id_vcomp, hMapIdInv] at hEq
    exact hEq.trans ((T.hom z c).vcomp_assoc _ _ _).symm
  nat_comp {x y w} β α := by
    let B := T.hom z c
    have h := ((T.assoc z a b c).invFun.whiskerR
      (Pseudofunctor.fixLeft ((T.hom b c).prod (T.hom a b)) (T.hom z a) (f, g))).nat_comp β α
    erw [gpsBinAssocTgt_mapCompHom T z f g β α] at h
    have hMC : B.vcomp (gpsBinSrcIsoInv T z f g (T.vcomp₂ β α)) ((gpsBinAssocSrc T z f g).mapCompHom β α) =
        B.vcomp ((gpsCompL T z a c (T.comp₁ f g)).mapCompHom β α)
          (B.hcomp (gpsBinSrcIsoInv T z f g β) (gpsBinSrcIsoInv T z f g α)) := by
      have h1 := gpsBinSrcIso_mapComp T z f g β α
      have h2 := congrArg (fun u => B.vcomp (gpsBinSrcIsoInv T z f g (T.vcomp₂ β α))
        (B.vcomp u (B.hcomp (gpsBinSrcIsoInv T z f g β) (gpsBinSrcIsoInv T z f g α)))) h1
      have hL : B.vcomp (gpsBinSrcIsoInv T z f g (T.vcomp₂ β α))
          (B.vcomp (B.vcomp (gpsBinSrcIsoHom T z f g (T.vcomp₂ β α)) ((gpsCompL T z a c (T.comp₁ f g)).mapCompHom β α))
            (B.hcomp (gpsBinSrcIsoInv T z f g β) (gpsBinSrcIsoInv T z f g α))) =
          B.vcomp ((gpsCompL T z a c (T.comp₁ f g)).mapCompHom β α)
            (B.hcomp (gpsBinSrcIsoInv T z f g β) (gpsBinSrcIsoInv T z f g α)) := by
        erw [B.vcomp_assoc (gpsBinSrcIsoHom T z f g (T.vcomp₂ β α)), ← B.vcomp_assoc,
            gpsBinSrcIso_inv_hom T z f g (T.vcomp₂ β α), B.id_vcomp]; rfl
      have hR : B.vcomp (gpsBinSrcIsoInv T z f g (T.vcomp₂ β α))
          (B.vcomp (B.vcomp ((gpsBinAssocSrc T z f g).mapCompHom β α)
              (B.hcomp (gpsBinSrcIsoHom T z f g β) (gpsBinSrcIsoHom T z f g α)))
            (B.hcomp (gpsBinSrcIsoInv T z f g β) (gpsBinSrcIsoInv T z f g α))) =
          B.vcomp (gpsBinSrcIsoInv T z f g (T.vcomp₂ β α)) ((gpsBinAssocSrc T z f g).mapCompHom β α) := by
        erw [B.vcomp_assoc ((gpsBinAssocSrc T z f g).mapCompHom β α), B.interchange,
            gpsBinSrcIso_hom_inv T z f g β, gpsBinSrcIso_hom_inv T z f g α, B.hcomp_id, B.vcomp_id]
      exact hR.symm.trans (h2.symm.trans hL)
    exact bicat_psNat_postIso_comp B
      (gpsBinSrcIsoInv T z f g β) (gpsBinSrcIsoInv T z f g α)
      (gpsBinSrcIsoInv T z f g (T.vcomp₂ β α))
      (((gpsCompL T z b c f).comp (gpsCompL T z a b g)).mapCompHom β α)
      ((gpsBinAssocSrc T z f g).mapCompHom β α)
      ((gpsCompL T z a c (T.comp₁ f g)).mapCompHom β α)
      ((T.assoc z a b c).invFun.natHom (a := ((f, g), y)) (b := ((f, g), w)) ((T.id₂ f, T.id₂ g), β))
      ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
      ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), w)) ((T.id₂ f, T.id₂ g), T.vcomp₂ β α))
      hMC h

/-- Full pseudonatural adjoint equivalence `gpsCompL (f ⊗ g) ≃ gpsCompL f ∘ gpsCompL g`
from `T.assoc z a b c`. -/
def gpsBinAssocAdj (T : GPSTricategory) (z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    PseudonaturalAdjointEquiv
      (gpsCompL T z a c (T.comp₁ f g))
      ((gpsCompL T z b c f).comp (gpsCompL T z a b g)) where
  toFun := gpsBinAssocPsNat T z f g
  invFun := gpsBinAssocPsNatInv T z f g
  unit := {
    hom := {
      app := fun x => (T.assoc z a b c).unit.hom.app ((f, g), x)
      naturality := fun {x y} α => by
        have hOrig := (T.assoc z a b c).unit.hom.naturality (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id] at hOrig
        repeat rw [(T.hom z c).vcomp_assoc] at hOrig
        have hRes := bicat_adj_preIso_unit_hom (T.hom z c)
          (f := (gpsBinAssocSrc T z f g).mapHom α)
          (g := (gpsBinAssocTgt T z f g).mapHom α)
          (gpsBinSrcIsoHom T z f g α) (gpsBinSrcIsoInv T z f g α)
          (gpsBinSrcIso_inv_hom T z f g α)
          ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          hOrig
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, gpsBinAssocPsNat, gpsBinAssocPsNatInv]
        repeat erw [(T.hom z c).vcomp_assoc]
        exact hRes
    }
    inv := {
      app := fun x => (T.assoc z a b c).unit.inv.app ((f, g), x)
      naturality := fun {x y} α => by
        have hOrig := (T.assoc z a b c).unit.inv.naturality (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id] at hOrig
        repeat rw [(T.hom z c).vcomp_assoc] at hOrig
        have hRes := bicat_adj_preIso_unit_inv (T.hom z c)
          (f := (gpsBinAssocSrc T z f g).mapHom α)
          (g := (gpsBinAssocTgt T z f g).mapHom α)
          (gpsBinSrcIsoHom T z f g α) (gpsBinSrcIsoInv T z f g α)
          (gpsBinSrcIso_inv_hom T z f g α)
          ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          hOrig
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, gpsBinAssocPsNat, gpsBinAssocPsNatInv]
        repeat erw [(T.hom z c).vcomp_assoc]
        exact hRes
    }
    inv_hom := fun x => (T.assoc z a b c).unit.inv_hom ((f, g), x)
    hom_inv := fun x => (T.assoc z a b c).unit.hom_inv ((f, g), x)
  }
  counit := {
    hom := {
      app := fun x => (T.assoc z a b c).counit.hom.app ((f, g), x)
      naturality := fun {x y} α => by
        have hOrig := (T.assoc z a b c).counit.hom.naturality
          (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id,
          gpsBinAssocPsNat, gpsBinAssocPsNatInv] at hOrig ⊢
        have hMid := bicat_adj_preIso_counit_mid (T.hom z c)
          (f := (gpsBinAssocSrc T z f g).mapHom α)
          (g := (gpsBinAssocTgt T z f g).mapHom α)
          (gpsBinSrcIsoHom T z f g α) (gpsBinSrcIsoInv T z f g α)
          (gpsBinSrcIso_hom_inv T z f g α)
          ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
        have hNatEq := congrArg (fun w => (T.hom z c).vcomp
          ((T.hom z c).assocHom ((gpsBinAssocTgt T z f g).mapHom α) (T.assoc₂ f g x) ((T.assoc z a b c).invFun.app ((f, g), x)))
          ((T.hom z c).vcomp w ((T.hom z c).assocHom (T.assoc₂ f g y) ((T.assoc z a b c).invFun.app ((f, g), y)) ((gpsBinAssocTgt T z f g).mapHom α)))) hMid
        repeat erw [(T.hom z c).vcomp_assoc] at hNatEq
        erw [hNatEq]
        exact hOrig
    }
    inv := {
      app := fun x => (T.assoc z a b c).counit.inv.app ((f, g), x)
      naturality := fun {x y} α => by
        have hOrig := (T.assoc z a b c).counit.inv.naturality
          (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id,
          gpsBinAssocPsNat, gpsBinAssocPsNatInv] at hOrig ⊢
        have hMid := bicat_adj_preIso_counit_mid (T.hom z c)
          (f := (gpsBinAssocSrc T z f g).mapHom α)
          (g := (gpsBinAssocTgt T z f g).mapHom α)
          (gpsBinSrcIsoHom T z f g α) (gpsBinSrcIsoInv T z f g α)
          (gpsBinSrcIso_hom_inv T z f g α)
          ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          ((T.assoc z a b c).invFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
        have hNatEq := congrArg (fun w => (T.hom z c).vcomp
          ((T.hom z c).assocHom ((gpsBinAssocTgt T z f g).mapHom α) (T.assoc₂ f g x) ((T.assoc z a b c).invFun.app ((f, g), x)))
          ((T.hom z c).vcomp w ((T.hom z c).assocHom (T.assoc₂ f g y) ((T.assoc z a b c).invFun.app ((f, g), y)) ((gpsBinAssocTgt T z f g).mapHom α)))) hMid
        repeat erw [(T.hom z c).vcomp_assoc] at hNatEq
        erw [hNatEq]
        exact hOrig
    }
    inv_hom := fun x => (T.assoc z a b c).counit.inv_hom ((f, g), x)
    hom_inv := fun x => (T.assoc z a b c).counit.hom_inv ((f, g), x)
  }
  triangle_left := fun x => (T.assoc z a b c).triangle_left ((f, g), x)
  triangle_right := fun x => (T.assoc z a b c).triangle_right ((f, g), x)

/-- `(strictifyMapCompFrom Q P).natHom (.cons f .nil)` is `eqToHom₂`. -/
theorem strictifyMapCompFrom_natHom_single {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B)
    {x y : A.Obj} (f : A.Hom x y) :
    (strictifyMapCompFrom Q P).natHom (.cons f .nil) =
      (strictifyBicat C).eqToHom₂
        (BicatPath1.append_nil (.cons (Q.mapHom (P.mapHom f)) .nil)) := by
  have hInv : compEvalInv Q P (.cons f .nil) =
      C.id₂ (BicatPath1.eval₁ (.cons (Q.mapHom (P.mapHom f)) .nil)) := by
    have h0 := compEval_inv_hom Q P (.cons f .nil)
    rw [compEvalHom_single Q P f, C.vcomp_id] at h0
    exact h0
  dsimp only [strictifyMapCompFrom]
  erw [hInv, C.vcomp_id]
  exact (strictifyBicat_eqToHom₂' C _).symm

/-- `(strictifyMap (gpsCompL T z a b f)).mapHom2 (lift2 m)` simplifies to `lift2 (T.comp2NatL ...)`. -/
theorem strictifyMap_gpsCompL_lift2 (T : GPSTricategory) {z a b : T.Obj}
    (f : T.Hom₁ a b)
    {g₁ g₂ g₁' g₂' : T.Hom₁ z a}
    (θ₁ : T.Hom₂ g₁ g₁') (θ₂ : T.Hom₂ g₂ g₂')
    (β : T.Hom₂ g₁ g₂) (β' : T.Hom₂ g₁' g₂')
    (m : T.Hom₃ (T.vcomp₂ θ₂ β) (T.vcomp₂ β' θ₁)) :
    (strictifyMap (gpsCompL T z a b f)).mapHom2 (lift2 (T.hom z a) m) =
      lift2 (T.hom z b) (T.comp2NatL θ₁ θ₂ (T.id₂ f) β β' m) := by
  rw [strictifyMap_lift2 (gpsCompL T z a b f) m]
  refine congrArg (lift2 (T.hom z b)) ?_
  dsimp only [gpsCompL, Pseudofunctor.comp, Pseudofunctor.fixLeft, GPSTricategoryData.comp2NatL,
    GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃, GPSTricategoryData.id₃]
  simp only [(T.hom z b).vcomp_assoc]
  refine congrArg ((T.hom z b).vcomp _) ?_
  rw [← (T.hom z b).vcomp_assoc ((T.comp z a b).mapHom2 _), ← (T.comp z a b).map_vcomp,
      ← (T.hom z b).vcomp_assoc ((T.comp z a b).mapHom2 _), ← (T.comp z a b).map_vcomp]
  refine congrArg (fun w => (T.hom z b).vcomp ((T.comp z a b).mapHom2 w) _) ?_
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom a b).vcomp_id, (T.hom a b).leftUnitorInv_id_eq_rightUnitorInv_id f]
  · dsimp only [Bicategory.prod]
    rw [(T.hom z a).vcomp_id, (T.hom z a).id_vcomp]

/-- Pointwise component of `binCompRaw : Diag2Cell (y₁ T (T.comp₁ f g)) ((y₁ T f).comp (y₁ T g))`. -/
def binCompApp (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (z : T.Obj) :
    Strict2PsNat ((y₁ T (T.comp₁ f g)).app z) (((y₁ T f).comp (y₁ T g)).app z) :=
  (strictifyMapCompFrom (gpsCompL T z b c f) (gpsCompL T z a b g)).vcomp
    (strictifyPsNat (gpsBinAssocPsNat T z f g))

/-- `(binCompApp T f g z).natHom (.cons α .nil)` simplifies to `lift2`. -/
theorem binCompApp_natHom_single (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (z : T.Obj)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    (binCompApp T f g z).natHom (.cons α .nil) =
      lift2 (T.hom z c) ((gpsBinAssocPsNat T z f g).natHom α) := by
  let S := strictifyBicat (T.hom z c)
  have h1 := s2_psnat_vcomp_idL
    (strictifyMapCompFrom (gpsCompL T z b c f) (gpsCompL T z a b g))
    (strictifyPsNat (gpsBinAssocPsNat T z f g))
    (.cons α .nil)
    (strictifyMapCompFrom_natHom_single (gpsCompL T z b c f) (gpsCompL T z a b g) α)
    rfl rfl
  change ((strictifyMapCompFrom (gpsCompL T z b c f) (gpsCompL T z a b g)).vcomp
    (strictifyPsNat (gpsBinAssocPsNat T z f g))).natHom (.cons α .nil) = _
  rw [h1, strictifyPsNat_natHom_single (gpsBinAssocPsNat T z f g) α]
  have hIdL : S.hcomp (S.id₂ (S.id₁ ((gpsCompL T z b c f).mapObj ((gpsCompL T z a b g).mapObj y))))
      (lift2 (T.hom z c) ((gpsBinAssocPsNat T z f g).natHom α)) =
      lift2 (T.hom z c) ((gpsBinAssocPsNat T z f g).natHom α) := by
    dsimp only [S, strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv]
    erw [← (T.hom z c).vcomp_assoc, ← (T.hom z c).leftUnitor_natural,
        (T.hom z c).vcomp_assoc, (T.hom z c).leftUnitor_hom_inv, (T.hom z c).vcomp_id]
  erw [hIdL]
  have hEq0 : ∀ {u v : S.Obj} {p : S.Hom u v} (h : p = p), S.eqToHom₂ h = S.id₂ p :=
    fun _ => rfl
  erw [hEq0, hEq0, S.id_vcomp, S.vcomp_id]

private theorem bicat_triangle_inv_bin (C : Bicategory) {w0 w1 w2 : C.Obj}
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

/-- Conjugating `S.hcomp (S.id₂ [a]) X` by `r4Hom`/`r4Inv` reduces to `id₂ a ⋆ (r3Hom ∘ X ∘ r3Inv)`. -/
private theorem r4_conj_hcomp_id_any (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (a : C.Hom w4 w5)
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {c1 : C.Hom w6 w4} {c2 : C.Hom w1 w6} {c3 : C.Hom w0 w1}
    (X : (strictifyBicat C).Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons c1 (.cons c2 (.cons c3 .nil)))) :
    C.vcomp (r4Hom C a c1 c2 c3)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil)) X)
        (r4Inv C a b1 b2 b3)) =
      C.hcomp (C.id₂ a) (C.vcomp (r3Hom C c1 c2 c3) (C.vcomp X (r3Inv C b1 b2 b3))) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r4Hom, r4Inv, r3Hom, r3Inv]
  rw [C.triangle, bicat_triangle_inv_bin]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]

/-- Conjugating `S.hcomp (lift32 C m) (S.id₂ [α])` by `r3Hom`/`r4Inv`. -/
private theorem r3_conj_hcomp_lift32_id (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    {s3 : C.Hom w4 w5} {s2 : C.Hom w3 w4} {s1 : C.Hom w1 w3}
    {t2 : C.Hom w2 w5} {t1 : C.Hom w1 w2}
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (α : C.Hom w0 w1) :
    C.vcomp (r3Hom C t2 t1 α)
      (C.vcomp ((strictifyBicat C).hcomp (lift32 C m) ((strictifyBicat C).id₂ (.cons α .nil)))
        (r4Inv C s3 s2 s1 α)) =
      C.vcomp (C.assocHom t2 t1 α)
        (C.vcomp (C.hcomp m (C.id₂ α))
          (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) α)
            (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 α)))) := by
  have hStepT : C.vcomp (r3Hom C t2 t1 α)
      (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) (.cons α .nil)) =
      C.vcomp (C.assocHom t2 t1 α) (C.hcomp (r2Hom C t2 t1) (C.rightUnitorHom α)) := by
    dsimp only [r3Hom, r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle t1 (C.comp₁ α (C.id₁ w0))]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ t2) _), C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ t2) (C.rightUnitorHom t1) (C.rightUnitorHom α)
  have hStepS : C.vcomp (r4Hom C s3 s2 s1 α)
      (BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons α .nil)) =
      C.vcomp (C.hcomp (C.id₂ s3) (C.assocHom s2 s1 α))
        (C.vcomp (C.assocHom s3 (C.comp₁ s2 s1) α)
          (C.hcomp (r3Hom C s3 s2 s1) (C.rightUnitorHom α))) := by
    dsimp only [r4Hom, r3Hom, BicatPath1.evalCompHom]
    rw [C.triangle s1 (C.comp₁ α (C.id₁ w0))]
    have hInner : C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) (C.rightUnitorHom α)))
        (C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.rightUnitorHom s1) (C.id₂ (C.comp₁ α (C.id₁ w0)))))
          (C.assocHom s2 (C.comp₁ s1 (C.id₁ w1)) (C.comp₁ α (C.id₁ w0)))) =
        C.vcomp (C.assocHom s2 s1 α) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom α)) := by
      rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
      exact C.assoc_natural (C.id₂ s2) (C.rightUnitorHom s1) (C.rightUnitorHom α)
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ s3) _), C.interchange, C.id_vcomp]
    erw [hInner]
    have hSplit : C.hcomp (C.id₂ s3)
        (C.vcomp (C.assocHom s2 s1 α) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom α))) =
        C.vcomp (C.hcomp (C.id₂ s3) (C.assocHom s2 s1 α))
          (C.hcomp (C.id₂ s3) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom α))) := by
      rw [C.interchange, C.id_vcomp]
    rw [hSplit, C.vcomp_assoc]
    congr 1
    exact C.assoc_natural (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) (C.rightUnitorHom α)
  have hStepSInv : C.vcomp (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons α .nil))
      (r4Inv C s3 s2 s1 α) =
      C.vcomp (C.hcomp (r3Inv C s3 s2 s1) (C.rightUnitorInv α))
        (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) α)
          (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 α))) := by
    have hL : C.vcomp
        (C.vcomp (r4Hom C s3 s2 s1 α)
          (BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons α .nil)))
        (C.vcomp (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons α .nil))
          (r4Inv C s3 s2 s1 α)) =
        C.id₂ (C.comp₁ s3 (C.comp₁ s2 (C.comp₁ s1 α))) := by
      rw [C.vcomp_assoc, ← C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
          BicatPath1.evalComp_hom_inv, C.id_vcomp, r4_hom_inv]
    rw [hStepS] at hL
    have hPre := congrArg (fun w => C.vcomp
      (C.vcomp (C.hcomp (r3Inv C s3 s2 s1) (C.rightUnitorInv α))
        (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) α)
          (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 α)))) w) hL
    simp only [C.vcomp_assoc] at hPre
    rw [C.vcomp_id, ← C.vcomp_assoc (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 α)),
        C.interchange, C.id_vcomp, C.assoc_inv_hom, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.assocInv s3 _ α), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (r3Inv C s3 s2 s1) _), C.interchange,
        r3_inv_hom, C.rightUnitor_inv_hom, C.hcomp_id, C.id_vcomp] at hPre
    exact hPre
  change C.vcomp (r3Hom C t2 t1 α)
    (C.vcomp (C.vcomp (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) (.cons α .nil))
      (C.vcomp (C.hcomp (lift32 C m) (C.id₂ (BicatPath1.eval₁ (.cons α .nil))))
        (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) (.cons α .nil))))
      (r4Inv C s3 s2 s1 α)) = _
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r3Hom C t2 t1 α), hStepT, hStepSInv]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (r2Hom C t2 t1) _), C.interchange, C.vcomp_id,
      ← C.vcomp_assoc (C.hcomp _ (C.rightUnitorHom α)), C.interchange, C.rightUnitor_hom_inv]
  congr 1
  dsimp only [lift32]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r2Hom C t2 t1), r2_hom_inv, C.id_vcomp, r3_hom_inv, C.vcomp_id]

/-- Strictification of naturality for a `lift32` 2-cell (pentagonator naturality). -/
private theorem s2_lift32_nat_of_bicat (C : Bicategory)
    {w0 w1 w2 w3 w4 y0 y1 y2 y3 y4 : C.Obj}
    {s3 : C.Hom w3 w4} {s2 : C.Hom w2 w3} {s1 : C.Hom w0 w2}
    {t2 : C.Hom w1 w4} {t1 : C.Hom w0 w1}
    {s3' : C.Hom y3 y4} {s2' : C.Hom y2 y3} {s1' : C.Hom y0 y2}
    {t2' : C.Hom y1 y4} {t1' : C.Hom y0 y1}
    {α : C.Hom w0 y0} {β1 : C.Hom w1 y1} {β2 : C.Hom w2 y2} {β3 : C.Hom w3 y3} {γ : C.Hom w4 y4}
    (m1 : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (m2 : C.Hom2 (C.comp₁ s3' (C.comp₁ s2' s1')) (C.comp₁ t2' t1'))
    (tNat1 : C.Hom2 (C.comp₁ t1' α) (C.comp₁ β1 t1))
    (tNat2 : C.Hom2 (C.comp₁ t2' β1) (C.comp₁ γ t2))
    (sNat1 : C.Hom2 (C.comp₁ s1' α) (C.comp₁ β2 s1))
    (sNat2 : C.Hom2 (C.comp₁ s2' β2) (C.comp₁ β3 s2))
    (sNat3 : C.Hom2 (C.comp₁ s3' β3) (C.comp₁ γ s3))
    (hBicat :
      C.vcomp (C.assocHom γ t2 t1)
        (C.vcomp (C.hcomp tNat2 (C.id₂ t1))
          (C.vcomp (C.assocInv t2' β1 t1)
            (C.vcomp (C.hcomp (C.id₂ t2') tNat1)
              (C.vcomp (C.assocHom t2' t1' α)
                (C.hcomp m2 (C.id₂ α)))))) =
      C.vcomp (C.hcomp (C.id₂ γ) m1)
        (C.vcomp (C.assocHom γ s3 (C.comp₁ s2 s1))
          (C.vcomp (C.hcomp sNat3 (C.id₂ (C.comp₁ s2 s1)))
            (C.vcomp (C.assocInv s3' β3 (C.comp₁ s2 s1))
              (C.vcomp (C.hcomp (C.id₂ s3')
                (C.vcomp (C.assocHom β3 s2 s1)
                  (C.vcomp (C.hcomp sNat2 (C.id₂ s1))
                    (C.vcomp (C.assocInv s2' β2 s1)
                      (C.vcomp (C.hcomp (C.id₂ s2') sNat1)
                        (C.assocHom s2' s1' α))))))
                (C.assocHom s3' (C.comp₁ s2' s1') α)))))) :
    let S := strictifyBicat C
    (S.vcomp
      (S.vcomp
        (S.hcomp (lift2 C tNat2) (S.id₂ (.cons t1 .nil)) :
          S.Hom2 (.cons t2' (.cons β1 (.cons t1 .nil))) (.cons γ (.cons t2 (.cons t1 .nil))))
        (S.hcomp (S.id₂ (.cons t2' .nil)) (lift2 C tNat1) :
          S.Hom2 (.cons t2' (.cons t1' (.cons α .nil))) (.cons t2' (.cons β1 (.cons t1 .nil)))))
      (S.hcomp (lift32 C m2) (S.id₂ (.cons α .nil)) :
        S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons t2' (.cons t1' (.cons α .nil))))) =
    S.vcomp
      (S.hcomp (S.id₂ (.cons γ .nil)) (lift32 C m1) :
        S.Hom2 (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil)))) (.cons γ (.cons t2 (.cons t1 .nil))))
      (S.vcomp
        (S.hcomp (lift2 C sNat3) (S.id₂ (.cons s2 (.cons s1 .nil))) :
          S.Hom2 (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil)))) (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil)))))
        (S.vcomp
          (S.hcomp (S.id₂ (.cons s3' .nil))
            (S.hcomp (lift2 C sNat2) (S.id₂ (.cons s1 .nil))) :
            S.Hom2 (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil)))) (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil)))))
          (S.hcomp (S.id₂ (.cons s3' .nil))
            (S.hcomp (S.id₂ (.cons s2' .nil)) (lift2 C sNat1)) :
            S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil))))))) := by
  let S := strictifyBicat C
  let lhs : S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons γ (.cons t2 (.cons t1 .nil))) :=
    S.vcomp
      (S.vcomp
        (S.hcomp (lift2 C tNat2) (S.id₂ (.cons t1 .nil)) :
          S.Hom2 (.cons t2' (.cons β1 (.cons t1 .nil))) (.cons γ (.cons t2 (.cons t1 .nil))))
        (S.hcomp (S.id₂ (.cons t2' .nil)) (lift2 C tNat1) :
          S.Hom2 (.cons t2' (.cons t1' (.cons α .nil))) (.cons t2' (.cons β1 (.cons t1 .nil)))))
      (S.hcomp (lift32 C m2) (S.id₂ (.cons α .nil)) :
        S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons t2' (.cons t1' (.cons α .nil))))
  let rhs : S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons γ (.cons t2 (.cons t1 .nil))) :=
    S.vcomp
      (S.hcomp (S.id₂ (.cons γ .nil)) (lift32 C m1) :
        S.Hom2 (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil)))) (.cons γ (.cons t2 (.cons t1 .nil))))
      (S.vcomp
        (S.hcomp (lift2 C sNat3) (S.id₂ (.cons s2 (.cons s1 .nil))) :
          S.Hom2 (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil)))) (.cons γ (.cons s3 (.cons s2 (.cons s1 .nil)))))
        (S.vcomp
          (S.hcomp (S.id₂ (.cons s3' .nil)) (S.hcomp (lift2 C sNat2) (S.id₂ (.cons s1 .nil))) :
            S.Hom2 (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil)))) (.cons s3' (.cons β3 (.cons s2 (.cons s1 .nil)))))
          (S.hcomp (S.id₂ (.cons s3' .nil)) (S.hcomp (S.id₂ (.cons s2' .nil)) (lift2 C sNat1)) :
            S.Hom2 (.cons s3' (.cons s2' (.cons s1' (.cons α .nil)))) (.cons s3' (.cons s2' (.cons β2 (.cons s1 .nil)))))))
  have hLHS : C.vcomp (r3Hom C γ t2 t1) (C.vcomp lhs (r4Inv C s3' s2' s1' α)) =
      C.vcomp (C.assocHom γ t2 t1)
        (C.vcomp (C.hcomp tNat2 (C.id₂ t1))
          (C.vcomp (C.assocInv t2' β1 t1)
            (C.vcomp (C.hcomp (C.id₂ t2') tNat1)
              (C.vcomp (C.assocHom t2' t1' α)
                (C.vcomp (C.hcomp m2 (C.id₂ α))
                  (C.vcomp (C.assocInv s3' (C.comp₁ s2' s1') α)
                    (C.hcomp (C.id₂ s3') (C.assocInv s2' s1' α)))))))) := by
    calc C.vcomp (r3Hom C γ t2 t1) (C.vcomp lhs (r4Inv C s3' s2' s1' α))
        = C.vcomp
            (C.vcomp (r3Hom C γ t2 t1) (C.vcomp (S.hcomp (lift2 C tNat2) (S.id₂ (.cons t1 .nil))) (r3Inv C t2' β1 t1)))
            (C.vcomp
              (C.vcomp (r3Hom C t2' β1 t1) (C.vcomp (S.hcomp (S.id₂ (.cons t2' .nil)) (lift2 C tNat1)) (r3Inv C t2' t1' α)))
              (C.vcomp (r3Hom C t2' t1' α) (C.vcomp (S.hcomp (lift32 C m2) (S.id₂ (.cons α .nil))) (r4Inv C s3' s2' s1' α)))) := by
            dsimp only [lhs]
            change C.vcomp _ (C.vcomp (C.vcomp (C.vcomp _ _) _) _) = _
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r3Inv C t2' β1 t1) (r3Hom C t2' β1 t1), r3_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C t2' t1' α) (r3Hom C t2' t1' α), r3_inv_hom, C.id_vcomp]
      _ = _ := by
            rw [r3_conj_hcomp_lift2_id C t1 tNat2, r3_conj_hcomp_id_lift2 C t2' tNat1,
                r3_conj_hcomp_lift32_id C m2 α]
            simp only [C.vcomp_assoc]
  have hRHS : C.vcomp (r3Hom C γ t2 t1) (C.vcomp rhs (r4Inv C s3' s2' s1' α)) =
      C.vcomp (C.hcomp (C.id₂ γ) m1)
        (C.vcomp (C.assocHom γ s3 (C.comp₁ s2 s1))
          (C.vcomp (C.hcomp sNat3 (C.id₂ (C.comp₁ s2 s1)))
            (C.vcomp (C.assocInv s3' β3 (C.comp₁ s2 s1))
              (C.vcomp (C.hcomp (C.id₂ s3')
                (C.vcomp (C.assocHom β3 s2 s1)
                  (C.vcomp (C.hcomp sNat2 (C.id₂ s1))
                    (C.vcomp (C.assocInv s2' β2 s1)
                      (C.hcomp (C.id₂ s2') sNat1)))))
                (C.id₂ (C.comp₁ s3' (C.comp₁ s2' (C.comp₁ s1' α)))))))) := by
    calc C.vcomp (r3Hom C γ t2 t1) (C.vcomp rhs (r4Inv C s3' s2' s1' α))
        = C.vcomp
            (C.vcomp (r3Hom C γ t2 t1) (C.vcomp (S.hcomp (S.id₂ (.cons γ .nil)) (lift32 C m1)) (r4Inv C γ s3 s2 s1)))
            (C.vcomp
              (C.vcomp (r4Hom C γ s3 s2 s1) (C.vcomp (S.hcomp (lift2 C sNat3) (S.id₂ (.cons s2 (.cons s1 .nil)))) (r4Inv C s3' β3 s2 s1)))
              (C.vcomp
                (C.vcomp (r4Hom C s3' β3 s2 s1) (C.vcomp (S.hcomp (S.id₂ (.cons s3' .nil)) (S.hcomp (lift2 C sNat2) (S.id₂ (.cons s1 .nil)))) (r4Inv C s3' s2' β2 s1)))
                (C.vcomp (r4Hom C s3' s2' β2 s1) (C.vcomp (S.hcomp (S.id₂ (.cons s3' .nil)) (S.hcomp (S.id₂ (.cons s2' .nil)) (lift2 C sNat1))) (r4Inv C s3' s2' s1' α))))) := by
            dsimp only [rhs]
            change C.vcomp _ (C.vcomp (C.vcomp _ (C.vcomp _ (C.vcomp _ _))) _) = _
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r4Inv C γ s3 s2 s1) (r4Hom C γ s3 s2 s1), r4_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r4Inv C s3' β3 s2 s1) (r4Hom C s3' β3 s2 s1), r4_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r4Inv C s3' s2' β2 s1) (r4Hom C s3' s2' β2 s1), r4_inv_hom, C.id_vcomp]
      _ = _ := by
            rw [r4_conj_hcomp_id_lift32 C γ m1,
                r4_conj_hcomp_lift2_id2 C s2 s1 sNat3,
                r4_conj_hcomp_id_any C s3' (S.hcomp (lift2 C sNat2) (S.id₂ (.cons s1 .nil))),
                r3_conj_hcomp_lift2_id C s1 sNat2,
                r4_conj_hcomp_id_any C s3' (S.hcomp (S.id₂ (.cons s2' .nil)) (lift2 C sNat1)),
                r3_conj_hcomp_id_lift2 C s2' sNat1]
            simp only [C.vcomp_assoc]
            rw [C.vcomp_id, C.interchange, C.id_vcomp]
            simp only [C.vcomp_assoc]
  have hBicat' := congrArg (fun w => C.vcomp w
    (C.vcomp (C.assocInv s3' (C.comp₁ s2' s1') α) (C.hcomp (C.id₂ s3') (C.assocInv s2' s1' α)))) hBicat
  simp only [C.vcomp_assoc] at hBicat'
  rw [← C.vcomp_assoc (C.assocHom s3' (C.comp₁ s2' s1') α), C.assoc_hom_inv, C.id_vcomp,
      C.interchange, C.id_vcomp, C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc,
      C.assoc_hom_inv, C.vcomp_id] at hBicat'
  rw [C.vcomp_id] at hRHS
  have hEq := hLHS.trans (hBicat'.trans hRHS.symm)
  have hFinal := congrArg (fun w => C.vcomp (r3Inv C γ t2 t1) (C.vcomp w (r4Hom C s3' s2' s1' α))) hEq
  simp only [C.vcomp_assoc] at hFinal
  rw [← C.vcomp_assoc (r3Inv C γ t2 t1) (r3Hom C γ t2 t1), r3_inv_hom, C.id_vcomp,
      r4_inv_hom, C.vcomp_id] at hFinal
  rw [← C.vcomp_assoc (r3Inv C γ t2 t1) (r3Hom C γ t2 t1), r3_inv_hom, C.id_vcomp, C.vcomp_id] at hFinal
  exact hFinal

/-- Bicategorical naturality equation for `binCompNat`, derived from `T.pent_nat` and
`gpsBinSrcIsoHom` naturality along `(T.assoc z' z a c).toFun`. -/
private theorem binCompNat_bicat (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {z' z : T.Obj} (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    let B := T.hom z' c
    let s3 := T.comp₂ (T.id₂ f) (T.assoc₂ g x k)
    let s2 := T.assoc₂ f (T.comp₁ g x) k
    let s1 := T.comp₂ (T.assoc₂ f g x) (T.id₂ k)
    let t2 := T.assoc₂ f g (T.comp₁ x k)
    let t1 := T.assoc₂ (T.comp₁ f g) x k
    let s3' := T.comp₂ (T.id₂ f) (T.assoc₂ g y k)
    let s2' := T.assoc₂ f (T.comp₁ g y) k
    let s1' := T.comp₂ (T.assoc₂ f g y) (T.id₂ k)
    let t2' := T.assoc₂ f g (T.comp₁ y k)
    let t1' := T.assoc₂ (T.comp₁ f g) y k
    let α0 := T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k)
    let γ := T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
    let β1 := T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ α (T.id₂ k))
    let β2 := T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
    let β3 := T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k))
    let tNat2 : B.Hom2 (B.comp₁ t2' β1) (B.comp₁ γ t2) :=
      (gpsBinAssocPsNat T z' f g).natHom (T.comp₂ α (T.id₂ k))
    let tNat1 : B.Hom2 (B.comp₁ t1' α0) (B.comp₁ β1 t1) :=
      (T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
        ((T.id₂ (T.comp₁ f g), α), T.id₂ k)
    let sNat3 : B.Hom2 (B.comp₁ s3' β3) (B.comp₁ γ s3) :=
      T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g y k) (T.id₂ f)
        (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
        ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k))
    let sNat2 : B.Hom2 (B.comp₁ s2' β2) (B.comp₁ β3 s2) :=
      (T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
        ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k)
    let sNat1 : B.Hom2 (B.comp₁ s1' α0) (B.comp₁ β2 s1) :=
      T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
        (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
        ((gpsBinAssocPsNat T z f g).natHom α)
    B.vcomp (B.assocHom γ t2 t1)
      (B.vcomp (B.hcomp tNat2 (B.id₂ t1))
        (B.vcomp (B.assocInv t2' β1 t1)
          (B.vcomp (B.hcomp (B.id₂ t2') tNat1)
            (B.vcomp (B.assocHom t2' t1' α0)
              (B.hcomp (T.pentHom f g y k) (B.id₂ α0)))))) =
    B.vcomp (B.hcomp (B.id₂ γ) (T.pentHom f g x k))
      (B.vcomp (B.assocHom γ s3 (B.comp₁ s2 s1))
        (B.vcomp (B.hcomp sNat3 (B.id₂ (B.comp₁ s2 s1)))
          (B.vcomp (B.assocInv s3' β3 (B.comp₁ s2 s1))
            (B.vcomp (B.hcomp (B.id₂ s3')
              (B.vcomp (B.assocHom β3 s2 s1)
                (B.vcomp (B.hcomp sNat2 (B.id₂ s1))
                  (B.vcomp (B.assocInv s2' β2 s1)
                    (B.vcomp (B.hcomp (B.id₂ s2') sNat1)
                      (B.assocHom s2' s1' α0))))))
              (B.assocHom s3' (B.comp₁ s2' s1') α0))))) := by
  let B := T.hom z' c
  let mIso : B.Hom2 (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k))
      (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k)) :=
    T.comp₃ (gpsBinSrcIsoHom T z f g α) (T.id₃ (T.id₂ k))
  let mIso' : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ α (T.id₂ k)))
      (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.comp₂ α (T.id₂ k))) :=
    gpsBinSrcIsoHom T z' f g (T.comp₂ α (T.id₂ k))
  have hPent := congrArg (fun w =>
    B.vcomp w (B.hcomp (B.id₂ (T.pentSrc f g y k)) mIso))
    (T.pent_nat (T.id₂ f) (T.id₂ g) α (T.id₂ k)).symm
  have hAssocNat :
      B.vcomp
        ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
          ((T.comp₂ (T.id₂ f) (T.id₂ g), α), T.id₂ k))
        (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) y k)) mIso) =
      B.vcomp
        (B.hcomp mIso' (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
        ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
          ((T.id₂ (T.comp₁ f g), α), T.id₂ k)) := by
    let Q := ((T.hom a c).prod (T.hom z a)).prod (T.hom z' z)
    have hNat := ((T.assoc z' z a c).toFun.nat_naturality
      (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
      ((((T.comp a b c).mapIdHom (f, g), (T.hom z a).id₂ α), (T.hom z' z).id₂ (T.id₂ k)) :
        Q.Hom2 ((T.id₂ (T.comp₁ f g), α), T.id₂ k) ((T.comp₂ (T.id₂ f) (T.id₂ g), α), T.id₂ k))).symm
    have hId : (T.comp z' z a).mapHom2 ((T.hom z a).id₂ α, (T.hom z' z).id₂ (T.id₂ k)) =
        (T.hom z' a).id₂ (T.comp₂ α (T.id₂ k)) :=
      (T.comp z' z a).map_id₂ (a := (x, k)) (b := (y, k)) (α, T.id₂ k)
    have hTgt :
        ((T.comp z' a c).comp (((Pseudofunctor.id (T.hom a c)).prod (T.comp z' z a)).comp
          (Pseudofunctor.prodAssoc (T.hom a c) (T.hom z a) (T.hom z' z)))).mapHom2
          (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
          ((((T.comp a b c).mapIdHom (f, g), (T.hom z a).id₂ α), (T.hom z' z).id₂ (T.id₂ k)) :
            Q.Hom2 ((T.id₂ (T.comp₁ f g), α), T.id₂ k) ((T.comp₂ (T.id₂ f) (T.id₂ g), α), T.id₂ k)) =
        mIso' := by
      dsimp only [Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc]
      exact congrArg (fun (w : (T.hom z' a).Hom2 (T.comp₂ α (T.id₂ k)) (T.comp₂ α (T.id₂ k))) =>
        (T.comp z' a c).mapHom2 (a := (T.comp₁ f g, T.comp₁ x k)) (b := (T.comp₁ f g, T.comp₁ y k))
          (f := (T.id₂ (T.comp₁ f g), T.comp₂ α (T.id₂ k)))
          (g := (T.comp₂ (T.id₂ f) (T.id₂ g), T.comp₂ α (T.id₂ k)))
          ((T.comp a b c).mapIdHom (f, g), w)) hId
    rw [hTgt] at hNat
    exact hNat
  have hSNat1 :
      T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
        (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
        ((gpsBinAssocPsNat T z f g).natHom α) =
      B.vcomp
        (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
          (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
          ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)))
        (B.hcomp (B.id₂ (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))) mIso) := by
    dsimp only [GPSTricategoryData.comp2NatR, gpsBinAssocPsNat,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.comp₃,
      GPSTricategoryData.id₃, mIso, B]
    simp only [(T.hom z' c).vcomp_assoc]
    congr 1
    have hPair :
        ((T.hom z c).vcomp ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          ((T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ f g y)) (gpsBinSrcIsoHom T z f g α)),
         (T.hom z' z).vcomp
          ((T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv (T.id₂ k)) ((T.hom z' z).leftUnitorHom (T.id₂ k)))
          ((T.hom z' z).hcomp ((T.hom z' z).id₂ (T.id₂ k)) ((T.hom z' z).id₂ (T.id₂ k)))) =
        ((T.hom z c).vcomp ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))
          ((T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ f g y)) (gpsBinSrcIsoHom T z f g α)),
         (T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv (T.id₂ k)) ((T.hom z' z).leftUnitorHom (T.id₂ k))) := by
      refine Prod.ext rfl ?_
      rw [(T.hom z' z).hcomp_id, (T.hom z' z).vcomp_id]
    have hMapV := (T.comp z' z c).map_vcomp
      (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g y), k))
      (f := (T.vcomp₂ (T.assoc₂ f g y) (T.comp₂ (T.id₂ (T.comp₁ f g)) α), (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k)))
      (g := (T.vcomp₂ (T.assoc₂ f g y) (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α), (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k)))
      (h := (T.vcomp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.assoc₂ f g x), (T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k)))
      ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α),
       (T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv (T.id₂ k)) ((T.hom z' z).leftUnitorHom (T.id₂ k)))
      ((T.hom z c).hcomp ((T.hom z c).id₂ (T.assoc₂ f g y)) (gpsBinSrcIsoHom T z f g α),
       (T.hom z' z).hcomp ((T.hom z' z).id₂ (T.id₂ k)) ((T.hom z' z).id₂ (T.id₂ k)))
    dsimp only [Bicategory.prod] at hMapV
    have hNat := (T.comp z' z c).mapComp_natural
      (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ (T.comp₁ f g) y, k))
      (c := (T.comp₁ f (T.comp₁ g y), k))
      (f₁ := (T.comp₂ (T.id₂ (T.comp₁ f g)) α, T.id₂ k))
      (f₂ := (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α, T.id₂ k))
      (g₁ := (T.assoc₂ f g y, T.id₂ k))
      (g₂ := (T.assoc₂ f g y, T.id₂ k))
      ((T.hom z c).id₂ (T.assoc₂ f g y), (T.hom z' z).id₂ (T.id₂ k))
      (gpsBinSrcIsoHom T z f g α, (T.hom z' z).id₂ (T.id₂ k))
    dsimp only [Bicategory.prod] at hNat
    rw [(T.comp z' z c).map_id₂] at hNat
    have hMapEq := (congrArg (T.comp z' z c).mapHom2 hPair.symm).trans hMapV
    have hStep := congrArg (fun w => (T.hom z' c).vcomp w
      ((T.comp z' z c).mapCompHom
        (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ (T.comp₁ f g) y, k))
        (c := (T.comp₁ f (T.comp₁ g y), k))
        (T.assoc₂ f g y, T.id₂ k) (T.comp₂ (T.id₂ (T.comp₁ f g)) α, T.id₂ k))) hMapEq
    exact hStep.trans (((T.hom z' c).vcomp_assoc _ _ _).trans (congrArg ((T.hom z' c).vcomp _) hNat))
  have hLHS :
      B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))
          (T.assoc₂ f g (T.comp₁ x k)) (T.assoc₂ (T.comp₁ f g) x k))
        (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ α (T.id₂ k)))
            (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
          (B.vcomp (B.assocInv (T.assoc₂ f g (T.comp₁ y k))
              (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ α (T.id₂ k))) (T.assoc₂ (T.comp₁ f g) x k))
            (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ y k)))
                ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
                  ((T.id₂ (T.comp₁ f g), α), T.id₂ k)))
              (B.vcomp (B.assocHom (T.assoc₂ f g (T.comp₁ y k)) (T.assoc₂ (T.comp₁ f g) y k)
                  (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k)))
                (B.hcomp (T.pentHom f g y k) (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k)))))))) =
      B.vcomp
        (B.vcomp (T.pentTgtNat (T.id₂ f) (T.id₂ g) α (T.id₂ k))
          (B.hcomp (T.pentHom f g y k)
            (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k)))))
        (B.hcomp (B.id₂ (T.pentSrc f g y k)) mIso) := by
    dsimp only [GPSTricategoryData.pentTgtNat, gpsBinAssocPsNat,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃, B]
    simp only [(T.hom z' c).vcomp_assoc]
    refine congrArg ((T.hom z' c).vcomp _) ?_
    have hSp1 : (T.hom z' c).hcomp
        ((T.hom z' c).vcomp ((T.assoc z' a b c).toFun.natHom (a := ((f, g), T.comp₁ x k)) (b := ((f, g), T.comp₁ y k)) ((T.id₂ f, T.id₂ g), T.comp₂ α (T.id₂ k)))
          ((T.hom z' c).hcomp ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) mIso'))
        ((T.hom z' c).id₂ (T.assoc₂ (T.comp₁ f g) x k)) =
        (T.hom z' c).vcomp
          ((T.hom z' c).hcomp ((T.assoc z' a b c).toFun.natHom (a := ((f, g), T.comp₁ x k)) (b := ((f, g), T.comp₁ y k)) ((T.id₂ f, T.id₂ g), T.comp₂ α (T.id₂ k)))
            ((T.hom z' c).id₂ (T.assoc₂ (T.comp₁ f g) x k)))
          ((T.hom z' c).hcomp ((T.hom z' c).hcomp ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) mIso')
            ((T.hom z' c).id₂ (T.assoc₂ (T.comp₁ f g) x k))) := by
      rw [(T.hom z' c).interchange, (T.hom z' c).id_vcomp]
    erw [hSp1, (T.hom z' c).vcomp_assoc]
    refine congrArg ((T.hom z' c).vcomp _) ?_
    erw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).hcomp _ _) _),
        (T.hom z' c).assocInv_natural ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) mIso' ((T.hom z' c).id₂ (T.assoc₂ (T.comp₁ f g) x k)),
        (T.hom z' c).vcomp_assoc]
    refine congrArg ((T.hom z' c).vcomp _) ?_
    have hSp2 : ∀ {o : (T.hom z' c).Obj} {u v w : (T.hom z' c).Hom o _}
        (X : (T.hom z' c).Hom2 v w) (Y : (T.hom z' c).Hom2 u v),
        (T.hom z' c).hcomp ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) ((T.hom z' c).vcomp X Y) =
        (T.hom z' c).vcomp ((T.hom z' c).hcomp ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) X)
          ((T.hom z' c).hcomp ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) Y) := by
      intro _ _ _ _ X Y; rw [(T.hom z' c).interchange, (T.hom z' c).id_vcomp]
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) _),
        (T.hom z' c).interchange, (T.hom z' c).id_vcomp, ← hAssocNat, hSp2, (T.hom z' c).vcomp_assoc]
    refine congrArg ((T.hom z' c).vcomp _) ?_
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) _),
        (T.hom z' c).assoc_natural ((T.hom z' c).id₂ (T.assoc₂ f g (T.comp₁ y k))) ((T.hom z' c).id₂ (T.assoc₂ (T.comp₁ f g) y k)) mIso,
        (T.hom z' c).vcomp_assoc]
    refine congrArg ((T.hom z' c).vcomp _) ?_
    rw [(T.hom z' c).interchange, (T.hom z' c).hcomp_id, (T.hom z' c).id_vcomp, (T.hom z' c).vcomp_id,
        (T.hom z' c).interchange, (T.hom z' c).vcomp_id, (T.hom z' c).id_vcomp]
  have hRHS :
      B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))) (T.pentHom f g x k))
        (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))
            (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
            (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
          (B.vcomp (B.hcomp (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g y k) (T.id₂ f)
                (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
                ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k)))
              (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))))
            (B.vcomp (B.assocInv (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
                (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
                (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
              (B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k)))
                (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
                    (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                  (B.vcomp (B.hcomp ((T.assoc z' z b c).toFun.natHom
                        (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
                        ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k))
                      (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
                    (B.vcomp (B.assocInv (T.assoc₂ f (T.comp₁ g y) k)
                        (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k))
                        (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                      (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k))
                          (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
                            (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
                            ((gpsBinAssocPsNat T z f g).natHom α)))
                        (B.assocHom (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
                          (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k))))))))
                (B.assocHom (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
                  (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))
                  (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k))))))) =
      B.vcomp
        (B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))) (T.pentHom f g x k))
          (T.pentSrcNat (T.id₂ f) (T.id₂ g) α (T.id₂ k)))
        (B.hcomp (B.id₂ (T.pentSrc f g y k)) mIso) := by
    dsimp only [GPSTricategoryData.pentSrcNat, GPSTricategoryData.pentSrc,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃, GPSTricategoryData.id₃]
    rw [hSNat1]
    dsimp only [B]
    simp only [(T.hom z' c).vcomp_assoc]
    refine congrArg ((T.hom z' c).vcomp _) (congrArg ((T.hom z' c).vcomp _)
      (congrArg ((T.hom z' c).vcomp _) (congrArg ((T.hom z' c).vcomp _) ?_)))
    have hIn :
        B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k))
            (B.vcomp
              (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
                (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
                ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α)))
              (B.hcomp (B.id₂ (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))) mIso)))
          (B.assocHom (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
            (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k))) =
        B.vcomp
          (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k))
              (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
                (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
                ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))))
            (B.assocHom (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
              (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k))))
          (B.hcomp (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))) mIso) := by
      have hSp : ∀ {o : B.Obj} {u v w : B.Hom o _} (X : B.Hom2 v w) (Y : B.Hom2 u v),
          B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k)) (B.vcomp X Y) =
          B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k)) X)
            (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k)) Y) := by
        intro _ _ _ _ X Y; rw [B.interchange, B.id_vcomp]
      rw [hSp, B.vcomp_assoc, B.vcomp_assoc]
      refine congrArg (B.vcomp _) ?_
      rw [B.assoc_natural (B.id₂ (T.assoc₂ f (T.comp₁ g y) k)) (B.id₂ (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))) mIso,
          B.hcomp_id]
    rw [hIn]
    have hAssocIn :
        B.vcomp
          (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
            (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
          (B.vcomp
            (B.hcomp ((T.assoc z' z b c).toFun.natHom
                (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
                ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k))
              (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
            (B.vcomp
              (B.assocInv (T.assoc₂ f (T.comp₁ g y) k)
                (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k))
                (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
              (B.vcomp
                (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k))
                    (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
                      (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
                      ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))))
                  (B.assocHom (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
                    (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k))))
                (B.hcomp (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))) mIso)))) =
        B.vcomp
          (B.vcomp
            (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
              (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
            (B.vcomp
              (B.hcomp ((T.assoc z' z b c).toFun.natHom
                  (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
                  ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k))
                (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
              (B.vcomp
                (B.assocInv (T.assoc₂ f (T.comp₁ g y) k)
                  (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k))
                  (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k))
                    (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
                      (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
                      ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))))
                  (B.assocHom (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
                    (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k)))))))
          (B.hcomp (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))) mIso) := by
      simp only [B.vcomp_assoc]
    rw [hAssocIn]
    have hPull :
        B.vcomp
          (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k)))
            (B.vcomp
              (B.vcomp
                (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
                  (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                (B.vcomp
                  (B.hcomp ((T.assoc z' z b c).toFun.natHom
                      (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
                      ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k))
                    (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
                  (B.vcomp
                    (B.assocInv (T.assoc₂ f (T.comp₁ g y) k)
                      (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k))
                      (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                    (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k))
                        (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
                          (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
                          ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))))
                      (B.assocHom (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
                        (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k)))))))
              (B.hcomp (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))) mIso)))
          (B.assocHom (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
            (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))
            (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k))) =
        B.vcomp
          (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k)))
            (B.vcomp
              (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
                (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
              (B.vcomp
                (B.hcomp ((T.assoc z' z b c).toFun.natHom
                    (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
                    ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k))
                  (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
                (B.vcomp
                  (B.assocInv (T.assoc₂ f (T.comp₁ g y) k)
                    (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k))
                    (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                  (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g y) k))
                      (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
                        (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
                        ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), y)) ((T.id₂ f, T.id₂ g), α))))
                    (B.assocHom (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
                      (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k))))))))
          (B.vcomp
            (B.assocHom (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
              (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))
              (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) α) (T.id₂ k)))
            (B.hcomp (B.id₂ (B.comp₁ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
              (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))))) mIso)) := by
      have hSp : ∀ {o : B.Obj} {u v w : B.Hom o _} (X : B.Hom2 v w) (Y : B.Hom2 u v),
          B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))) (B.vcomp X Y) =
          B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))) X)
            (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))) Y) := by
        intro _ _ _ _ X Y; rw [B.interchange, B.id_vcomp]
      rw [hSp, B.vcomp_assoc]
      refine congrArg (B.vcomp _) ?_
      rw [B.assoc_natural (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g y k)))
            (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g y) k) (T.comp₂ (T.assoc₂ f g y) (T.id₂ k)))) mIso,
          B.hcomp_id]
    rw [hPull]
    dsimp only [B]
    rw [← (T.hom z' c).vcomp_assoc ((T.hom z' c).hcomp _ _) ((T.hom z' c).hcomp _ _),
        (T.hom z' c).interchange, (T.hom z' c).id_vcomp]
    simp only [(T.hom z' c).vcomp_assoc]
  exact hLHS.trans (hPent.trans hRHS.symm)

private theorem s2_eqToHom₂_eq_id_bin (S : Strict2Cat) {a b : S.Obj} {f : S.Hom a b} (h : f = f) :
    S.eqToHom₂ h = S.id₂ f := by
  rfl

private theorem s2_eqToHom₂_conj_rfl (S : Strict2Cat) {a b : S.Obj} {f g : S.Hom a b}
    (h1 : g = g) (h2 : f = f) (m : S.Hom2 f g) :
    S.vcomp (S.eqToHom₂ h1) (S.vcomp m (S.eqToHom₂ h2)) = m := by
  rw [s2_eqToHom₂_eq_id_bin S h1, s2_eqToHom₂_eq_id_bin S h2, S.vcomp_id, S.id_vcomp]

private theorem s2_vcomp_eqToHom₂_3 (S : Strict2Cat) {a b : S.Obj} {f g h : S.Hom a b}
    (p1 : h = h) (p2 : g = g) (p3 : f = f)
    (m1 : S.Hom2 g h) (m2 : S.Hom2 f g) :
    S.vcomp (S.eqToHom₂ p1) (S.vcomp m1 (S.vcomp (S.eqToHom₂ p2) (S.vcomp m2 (S.eqToHom₂ p3)))) =
      S.vcomp m1 m2 := by
  rw [s2_eqToHom₂_eq_id_bin S p1, s2_eqToHom₂_eq_id_bin S p2, s2_eqToHom₂_eq_id_bin S p3,
      S.vcomp_id, S.id_vcomp, S.id_vcomp]



private theorem s2_vcomp_hcomp_3 (C : Bicategory)
    {w0 w2 w3 w4 y0 y2 y3 y4 : C.Obj}
    {a3 : C.Hom y3 y4} {b3 : C.Hom w3 y3} {c3 : C.Hom w4 y4} {d3 : C.Hom w3 w4}
    {a2 : C.Hom y2 y3} {b2 : C.Hom w2 y2} {d2 : C.Hom w2 w3}
    {a1 : C.Hom y0 y2} {b1 : C.Hom w0 y0} {d1 : C.Hom w0 w2}
    (m3 : (strictifyBicat C).Hom2 (.cons a3 (.cons b3 .nil)) (.cons c3 (.cons d3 .nil)))
    (m2 : (strictifyBicat C).Hom2 (.cons a2 (.cons b2 .nil)) (.cons b3 (.cons d2 .nil)))
    (m1 : (strictifyBicat C).Hom2 (.cons a1 (.cons b1 .nil)) (.cons b2 (.cons d1 .nil))) :
    let S := strictifyBicat C
    (S.vcomp
      (S.hcomp
        (S.vcomp
          (S.hcomp m3 (S.id₂ (.cons d2 .nil)) :
            S.Hom2 (.cons a3 (.cons b3 (.cons d2 .nil))) (.cons c3 (.cons d3 (.cons d2 .nil))))
          (S.hcomp (S.id₂ (.cons a3 .nil)) m2 :
            S.Hom2 (.cons a3 (.cons a2 (.cons b2 .nil))) (.cons a3 (.cons b3 (.cons d2 .nil)))))
        (S.id₂ (.cons d1 .nil)) :
        S.Hom2 (.cons a3 (.cons a2 (.cons b2 (.cons d1 .nil)))) (.cons c3 (.cons d3 (.cons d2 (.cons d1 .nil)))))
      (S.hcomp (S.id₂ (.cons a3 (.cons a2 .nil))) m1 :
        S.Hom2 (.cons a3 (.cons a2 (.cons a1 (.cons b1 .nil)))) (.cons a3 (.cons a2 (.cons b2 (.cons d1 .nil)))))) =
    S.vcomp
      (S.hcomp m3 (S.id₂ (.cons d2 (.cons d1 .nil))) :
        S.Hom2 (.cons a3 (.cons b3 (.cons d2 (.cons d1 .nil)))) (.cons c3 (.cons d3 (.cons d2 (.cons d1 .nil)))))
      (S.vcomp
        (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp m2 (S.id₂ (.cons d1 .nil))) :
          S.Hom2 (.cons a3 (.cons a2 (.cons b2 (.cons d1 .nil)))) (.cons a3 (.cons b3 (.cons d2 (.cons d1 .nil)))))
        (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp (S.id₂ (.cons a2 .nil)) m1) :
          S.Hom2 (.cons a3 (.cons a2 (.cons a1 (.cons b1 .nil)))) (.cons a3 (.cons a2 (.cons b2 (.cons d1 .nil)))))) := by
  let S := strictifyBicat C
  have h0 : S.hcomp
      (S.vcomp
        (S.hcomp m3 (S.id₂ (.cons d2 .nil)) :
          S.Hom2 (.cons a3 (.cons b3 (.cons d2 .nil))) (.cons c3 (.cons d3 (.cons d2 .nil))))
        (S.hcomp (S.id₂ (.cons a3 .nil)) m2 :
          S.Hom2 (.cons a3 (.cons a2 (.cons b2 .nil))) (.cons a3 (.cons b3 (.cons d2 .nil)))))
      (S.id₂ (.cons d1 .nil)) =
      S.vcomp
        (S.hcomp (S.hcomp m3 (S.id₂ (.cons d2 .nil)) :
          S.Hom2 (.cons a3 (.cons b3 (.cons d2 .nil))) (.cons c3 (.cons d3 (.cons d2 .nil))))
          (S.id₂ (.cons d1 .nil)))
        (S.hcomp (S.hcomp (S.id₂ (.cons a3 .nil)) m2 :
          S.Hom2 (.cons a3 (.cons a2 (.cons b2 .nil))) (.cons a3 (.cons b3 (.cons d2 .nil))))
          (S.id₂ (.cons d1 .nil))) := by
    rw [S.interchange, S.id_vcomp]
  have hA : S.hcomp (S.hcomp m3 (S.id₂ (.cons d2 .nil)) :
        S.Hom2 (.cons a3 (.cons b3 (.cons d2 .nil))) (.cons c3 (.cons d3 (.cons d2 .nil))))
      (S.id₂ (.cons d1 .nil)) =
      (S.hcomp m3 (S.id₂ (.cons d2 (.cons d1 .nil))) : S.Hom2 _ _) := by
    have h1 : S.vcomp (S.eqToHom₂ (rfl : _ = _))
        (S.hcomp (S.hcomp m3 (S.id₂ (.cons d2 .nil))) (S.id₂ (.cons d1 .nil))) =
        S.vcomp (S.hcomp m3 (S.hcomp (S.id₂ (.cons d2 .nil)) (S.id₂ (.cons d1 .nil))))
          (S.eqToHom₂ (rfl : _ = _)) :=
      S.hcomp_assoc m3 (S.id₂ (.cons d2 .nil)) (S.id₂ (.cons d1 .nil))
    rw [s2_eqToHom₂_eq_id_bin S, s2_eqToHom₂_eq_id_bin S, S.id_vcomp, S.vcomp_id, S.hcomp_id] at h1
    exact h1
  have hB : S.hcomp (S.hcomp (S.id₂ (.cons a3 .nil)) m2 :
        S.Hom2 (.cons a3 (.cons a2 (.cons b2 .nil))) (.cons a3 (.cons b3 (.cons d2 .nil))))
      (S.id₂ (.cons d1 .nil)) =
      (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp m2 (S.id₂ (.cons d1 .nil))) : S.Hom2 _ _) := by
    have h1 : S.vcomp (S.eqToHom₂ (rfl : _ = _))
        (S.hcomp (S.hcomp (S.id₂ (.cons a3 .nil)) m2) (S.id₂ (.cons d1 .nil))) =
        S.vcomp (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp m2 (S.id₂ (.cons d1 .nil))))
          (S.eqToHom₂ (rfl : _ = _)) :=
      S.hcomp_assoc (S.id₂ (.cons a3 .nil)) m2 (S.id₂ (.cons d1 .nil))
    rw [s2_eqToHom₂_eq_id_bin S, s2_eqToHom₂_eq_id_bin S, S.id_vcomp, S.vcomp_id] at h1
    exact h1
  have hC : S.hcomp (S.id₂ (.cons a3 (.cons a2 .nil))) m1 =
      (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp (S.id₂ (.cons a2 .nil)) m1) : S.Hom2 _ _) := by
    have h1 : S.vcomp (S.eqToHom₂ (rfl : _ = _))
        (S.hcomp (S.hcomp (S.id₂ (.cons a3 .nil)) (S.id₂ (.cons a2 .nil))) m1) =
        S.vcomp (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp (S.id₂ (.cons a2 .nil)) m1))
          (S.eqToHom₂ (rfl : _ = _)) :=
      S.hcomp_assoc (S.id₂ (.cons a3 .nil)) (S.id₂ (.cons a2 .nil)) m1
    rw [s2_eqToHom₂_eq_id_bin S, s2_eqToHom₂_eq_id_bin S, S.id_vcomp, S.vcomp_id, S.hcomp_id] at h1
    exact h1
  dsimp only [S] at h0 hA hB hC ⊢
  erw [h0, hA, hB, hC]
  exact C.vcomp_assoc _ _ _

private theorem binCompNat_hCompNat (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {z' z : T.Obj} (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    let S := strictifyBicat (T.hom z' c)
    let B := T.hom z' c
    ((((y₁ T f).comp (y₁ T g)).nat k).natHom (.cons α .nil)) =
    (S.vcomp
      (S.hcomp (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g y k) (T.id₂ f)
          (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
          ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k))))
        (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil))))
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k)) .nil))
        (lift2 B ((T.assoc z' z b c).toFun.natHom
            (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
            ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k))) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
            (.cons (T.assoc₂ f (T.comp₁ g y) k)
              (.cons (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)) .nil)))
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil))))) := by
  let S := strictifyBicat (T.hom z' c)
  let B := T.hom z' c
  have h1 : (((y₁ T g).nat k).whiskerL ((y₁ T f).app z')).natHom (.cons α .nil) =
      lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g y k) (T.id₂ f)
        (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
        ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k))) := by
    dsimp only [Strict2PsNat.whiskerL]
    rw [y1_nat_natHom_single T g k α]
    exact (s2_eqToHom₂_conj_rfl S _ _ _).trans
      (strictifyMap_gpsCompL_lift2 T f (T.assoc₂ g x k) (T.assoc₂ g y k)
        (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
        ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k)))
  have h2 : (((y₁ T f).nat k).whiskerR ((y₁ T g).app z)).natHom (.cons α .nil) =
      lift2 B ((T.assoc z' z b c).toFun.natHom
        (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
        ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k)) :=
    y1_nat_natHom_single T f k (T.comp₂ (T.id₂ g) α)
  change ((((y₁ T g).nat k).whiskerL ((y₁ T f).app z')).vcomp
      (((y₁ T f).nat k).whiskerR ((y₁ T g).app z))).natHom (.cons α .nil) = _
  rw [s2_psnat_vcomp_natHom
      (((y₁ T g).nat k).whiskerL ((y₁ T f).app z'))
      (((y₁ T f).nat k).whiskerR ((y₁ T g).app z)) (.cons α .nil), h1, h2]
  exact s2_vcomp_eqToHom₂_3 S _ _ _ _ _

private theorem s2_psnat_vcomp_natHom_3_aux (C : Bicategory)
    {w0 w2 w3 w4 y0 y2 y3 y4 : C.Obj}
    {a3 : C.Hom y3 y4} {b3 : C.Hom w3 y3} {c3 : C.Hom w4 y4} {d3 : C.Hom w3 w4}
    {a2 : C.Hom y2 y3} {b2 : C.Hom w2 y2} {d2 : C.Hom w2 w3}
    {a1 : C.Hom y0 y2} {b1 : C.Hom w0 y0} {d1 : C.Hom w0 w2}
    (m3 : (strictifyBicat C).Hom2 (.cons a3 (.cons b3 .nil)) (.cons c3 (.cons d3 .nil)))
    (m2 : (strictifyBicat C).Hom2 (.cons a2 (.cons b2 .nil)) (.cons b3 (.cons d2 .nil)))
    (m1 : (strictifyBicat C).Hom2 (.cons a1 (.cons b1 .nil)) (.cons b2 (.cons d1 .nil)))
    {pF : (strictifyBicat C).Hom w0 y0} {pG : (strictifyBicat C).Hom w2 y2} {pH : (strictifyBicat C).Hom w4 y4}
    {pθy : (strictifyBicat C).Hom y2 y4} {pθx : (strictifyBicat C).Hom w2 w4}
    {pηy : (strictifyBicat C).Hom y0 y2} {pηx : (strictifyBicat C).Hom w0 w2}
    (hF : pF = .cons b1 .nil) (hG : pG = .cons b2 .nil) (hH : pH = .cons c3 .nil)
    (hθy : pθy = .cons a3 (.cons a2 .nil)) (hθx : pθx = .cons d3 (.cons d2 .nil))
    (hηy : pηy = .cons a1 .nil) (hηx : pηx = .cons d1 .nil)
    (mθ : (strictifyBicat C).Hom2 ((strictifyBicat C).comp₁ pθy pG) ((strictifyBicat C).comp₁ pH pθx))
    (mη : (strictifyBicat C).Hom2 ((strictifyBicat C).comp₁ pηy pF) ((strictifyBicat C).comp₁ pG pηx))
    (hmθ : HEq mθ ((strictifyBicat C).vcomp
      ((strictifyBicat C).hcomp m3 ((strictifyBicat C).id₂ (.cons d2 .nil)) :
        (strictifyBicat C).Hom2 (.cons a3 (.cons b3 (.cons d2 .nil))) (.cons c3 (.cons d3 (.cons d2 .nil))))
      ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a3 .nil)) m2 :
        (strictifyBicat C).Hom2 (.cons a3 (.cons a2 (.cons b2 .nil))) (.cons a3 (.cons b3 (.cons d2 .nil))))))
    (hmη : HEq mη m1) :
    let S := strictifyBicat C
    HEq
      (S.vcomp (S.eqToHom₂ (S.assoc₁ pH pθx pηx))
        (S.vcomp (S.hcomp mθ (S.id₂ pηx))
          (S.vcomp (S.eqToHom₂ (S.assoc₁ pθy pG pηx).symm)
            (S.vcomp (S.hcomp (S.id₂ pθy) mη)
              (S.eqToHom₂ (S.assoc₁ pθy pηy pF))))))
      (S.vcomp
        (S.hcomp m3 (S.id₂ (.cons d2 (.cons d1 .nil))) :
          S.Hom2 (.cons a3 (.cons b3 (.cons d2 (.cons d1 .nil)))) (.cons c3 (.cons d3 (.cons d2 (.cons d1 .nil)))))
        (S.vcomp
          (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp m2 (S.id₂ (.cons d1 .nil))) :
            S.Hom2 (.cons a3 (.cons a2 (.cons b2 (.cons d1 .nil)))) (.cons a3 (.cons b3 (.cons d2 (.cons d1 .nil)))))
          (S.hcomp (S.id₂ (.cons a3 .nil)) (S.hcomp (S.id₂ (.cons a2 .nil)) m1) :
            S.Hom2 (.cons a3 (.cons a2 (.cons a1 (.cons b1 .nil)))) (.cons a3 (.cons a2 (.cons b2 (.cons d1 .nil))))))) := by
  cases hF; cases hG; cases hH; cases hθy; cases hθx; cases hηy; cases hηx
  cases eq_of_heq hmθ; cases eq_of_heq hmη
  exact heq_of_eq ((s2_vcomp_eqToHom₂_3 (strictifyBicat C) _ _ _ _ _).trans (s2_vcomp_hcomp_3 C m3 m2 m1))

private theorem binCompNat_hSrc (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {z' z : T.Obj} (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    let S := strictifyBicat (T.hom z' c)
    let B := T.hom z' c
    (((((y₁ T f).comp (y₁ T g)).nat k).vcomp
      ((binCompApp T f g z).whiskerL ((gpsDiagData T).D c k))).natHom (.cons α .nil)) =
    (S.vcomp
      (S.hcomp (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g y k) (T.id₂ f)
          (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
          ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k))))
        (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)))))
      (S.vcomp
        (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k)) .nil))
          (S.hcomp (lift2 B ((T.assoc z' z b c).toFun.natHom
              (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
              ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k)))
            (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))) :
          S.Hom2
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
              (.cons (T.assoc₂ f (T.comp₁ g y) k)
                (.cons (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k))
                  (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
              (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)))
                (.cons (T.assoc₂ f (T.comp₁ g x) k) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)))))
        (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k)) .nil))
          (S.hcomp (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g y) k) .nil))
            (lift2 B (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
              (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
              ((gpsBinAssocPsNat T z f g).natHom α)))) :
          S.Hom2
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
              (.cons (T.assoc₂ f (T.comp₁ g y) k)
                (.cons (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
                  (.cons (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k)) .nil))))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
              (.cons (T.assoc₂ f (T.comp₁ g y) k)
                (.cons (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k))
                  (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)))))) :
      S.Hom2
        (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g y k))
          (.cons (T.assoc₂ f (T.comp₁ g y) k)
            (.cons (T.comp₂ (T.assoc₂ f g y) (T.id₂ k))
              (.cons (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k)) .nil))))
        (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
            (.cons (T.assoc₂ f (T.comp₁ g x) k) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))) := by
  let S := strictifyBicat (T.hom z' c)
  let B := T.hom z' c
  have hBinL :
      (((binCompApp T f g z).whiskerL ((gpsDiagData T).D c k)).natHom (.cons α .nil)) =
      lift2 B (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
        (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
        ((gpsBinAssocPsNat T z f g).natHom α)) := by
    dsimp only [Strict2PsNat.whiskerL]
    rw [binCompApp_natHom_single T f g z α]
    exact (s2_eqToHom₂_conj_rfl S _ _ _).trans
      (strictifyMap_gpsCompR_lift2 T k (T.assoc₂ f g x) (T.assoc₂ f g y)
        (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α))
        ((gpsBinAssocPsNat T z f g).natHom α))
  have h1 := s2_psnat_vcomp_natHom (((y₁ T f).comp (y₁ T g)).nat k)
    ((binCompApp T f g z).whiskerL ((gpsDiagData T).D c k)) (.cons α .nil)
  have hAux := s2_psnat_vcomp_natHom_3_aux B
    (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g y k) (T.id₂ f)
      (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
      ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k))))
    (lift2 B ((T.assoc z' z b c).toFun.natHom
      (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
      ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k)))
    (lift2 B (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
      (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
      ((gpsBinAssocPsNat T z f g).natHom α)))
    rfl rfl rfl rfl rfl rfl rfl
    ((((y₁ T f).comp (y₁ T g)).nat k).natHom (.cons α .nil))
    (((binCompApp T f g z).whiskerL ((gpsDiagData T).D c k)).natHom (.cons α .nil))
    (heq_of_eq (binCompNat_hCompNat T f g k α))
    (heq_of_eq hBinL)
  exact h1.trans (eq_of_heq hAux)

/-- Naturality modification of `binCompRaw` along `k : T.Hom₁ z' z`. -/
def binCompNat (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {z' z : T.Obj} (k : T.Hom₁ z' z) :
    Strict2Mod
      ((((y₁ T f).comp (y₁ T g)).nat k).vcomp ((binCompApp T f g z).whiskerL ((gpsDiagData T).D c k)))
      (((binCompApp T f g z').whiskerR ((gpsDiagData T).D a k)).vcomp ((y₁ T (T.comp₁ f g)).nat k)) :=
  Strict2Mod.mkBicatPath
    (fun x => lift32 (T.hom z' c) (T.pentHom f g x k))
    (fun {x y} α => by
      let S := strictifyBicat (T.hom z' c)
      let B := T.hom z' c
      have hTgt :
          ((((binCompApp T f g z').whiskerR ((gpsDiagData T).D a k)).vcomp
            ((y₁ T (T.comp₁ f g)).nat k)).natHom (.cons α .nil)) =
          (S.vcomp
            (S.hcomp (lift2 B ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ α (T.id₂ k))))
              (S.id₂ (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil)))
            (S.hcomp (S.id₂ (.cons (T.assoc₂ f g (T.comp₁ y k)) .nil))
              (lift2 B ((T.assoc z' z a c).toFun.natHom
                (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
                ((T.id₂ (T.comp₁ f g), α), T.id₂ k)))) :
            S.Hom2
              (.cons (T.assoc₂ f g (T.comp₁ y k)) (.cons (T.assoc₂ (T.comp₁ f g) y k)
                (.cons (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.id₂ k)) .nil)))
              (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k))))
                (.cons (T.assoc₂ f g (T.comp₁ x k)) (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil)))) := by
        have hBinR : ((binCompApp T f g z').whiskerR ((gpsDiagData T).D a k)).natHom (.cons α .nil) =
            lift2 B ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ α (T.id₂ k))) :=
          binCompApp_natHom_single T f g z' (T.comp₂ α (T.id₂ k))
        rw [s2_psnat_vcomp_natHom ((binCompApp T f g z').whiskerR ((gpsDiagData T).D a k))
            ((y₁ T (T.comp₁ f g)).nat k) (.cons α .nil),
            hBinR, y1_nat_natHom_single T (T.comp₁ f g) k α]
        exact s2_vcomp_eqToHom₂_3 S _ _ _ _ _
      have hMain := s2_lift32_nat_of_bicat B
        (T.pentHom f g x k) (T.pentHom f g y k)
        ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, y), k))
          ((T.id₂ (T.comp₁ f g), α), T.id₂ k))
        ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ α (T.id₂ k)))
        (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g y)
          (T.comp₂ (T.id₂ (T.comp₁ f g)) α) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) α)) (T.id₂ k)
          ((gpsBinAssocPsNat T z f g).natHom α))
        ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g y), k))
          ((T.id₂ f, T.comp₂ (T.id₂ g) α), T.id₂ k))
        (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g y k) (T.id₂ f)
          (T.comp₂ (T.comp₂ (T.id₂ g) α) (T.id₂ k)) (T.comp₂ (T.id₂ g) (T.comp₂ α (T.id₂ k)))
          ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, y), k)) ((T.id₂ g, α), T.id₂ k)))
        (binCompNat_bicat T f g k α)
      rw [hTgt, binCompNat_hSrc T f g k α]
      exact hMain)

/-- Inverse naturality modification of `binCompRaw` along `k : T.Hom₁ z' z`. -/
def binCompNatInv (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {z' z : T.Obj} (k : T.Hom₁ z' z) :
    Strict2Mod
      (((binCompApp T f g z').whiskerR ((gpsDiagData T).D a k)).vcomp ((y₁ T (T.comp₁ f g)).nat k))
      ((((y₁ T f).comp (y₁ T g)).nat k).vcomp ((binCompApp T f g z).whiskerL ((gpsDiagData T).D c k))) :=
  Strict2Mod.invOfPointwise (binCompNat T f g k)
    (fun x => lift23 (T.hom z' c) (T.pentInv f g x k))
    (fun x => lift23_lift32 (T.hom z' c) (T.pentHom f g x k) (T.pentInv f g x k) (T.pent_inv_hom f g x k))
    (fun x => lift32_lift23 (T.hom z' c) (T.pentHom f g x k) (T.pentInv f g x k) (T.pent_hom_inv f g x k))

/-- Raw `Diag2Cell` from `y₁ T (T.comp₁ f g)` to `(y₁ T f).comp (y₁ T g)`. -/
def binCompRaw (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    Diag2Cell (y₁ T (T.comp₁ f g)) ((y₁ T f).comp (y₁ T g)) where
  app z := binCompApp T f g z
  nat k := binCompNat T f g k
  natInv k := binCompNatInv T f g k
  nat_inv_hom k := Strict2Mod.ext fun x =>
    lift23_lift32 (T.hom _ c) (T.pentHom f g x k) (T.pentInv f g x k) (T.pent_inv_hom f g x k)
  nat_hom_inv k := Strict2Mod.ext fun x =>
    lift32_lift23 (T.hom _ c) (T.pentHom f g x k) (T.pentInv f g x k) (T.pent_hom_inv f g x k)

/-- Adjoint equivalence structure on `binCompRaw T f g` in `(diagramGray (gpsDiagData T)).hom a c`. -/
def binCompRaw_adjEquiv (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat ((diagramGray (gpsDiagData T)).hom a c)) (binCompRaw T f g) :=
  Diag2Cell.mkAdjOfPointwise (binCompRaw T f g) fun z =>
    BicatAdjEquiv.s2Comp (S := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z c)))
      (strictifyMapCompFrom_adjEquiv (gpsCompL T z b c f) (gpsCompL T z a b g))
      (strictifyPsNat_adjEquiv (gpsBinAssocAdj T z f g)).toBicatAdjEquiv

/-! ### Section 2a: Edge-Cube Coherence (`binCompRaw_nat2Cell`) via `T.pent_nat` -/

/-- Sliding `(gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)` against the two `mapIdHom` composites
yields `T.comp2NatR` of `(T.assoc z a b c).toFun.natHom ((id f, id g), id x)`. -/
private theorem gpsCompR2_natInv_assoc2 (T : GPSTricategory) (z' z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (x : T.Hom₁ z a)
    {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') :
    let B := T.hom z' c
    let mF : B.Hom2
        (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ)
        (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x)) Φ) :=
      T.comp₃
        ((T.hom z c).vcomp
          (T.comp₃ ((T.comp a b c).mapIdHom (f, g)) (T.id₃ (T.id₂ x)))
          ((T.comp z a c).mapIdHom (T.comp₁ f g, x)))
        (T.id₃ Φ)
    let mG : B.Hom2
        (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
        (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x))) Φ) :=
      T.comp₃
        ((T.hom z c).vcomp
          (T.comp₃ (T.id₃ (T.id₂ f)) ((T.comp z a b).mapIdHom (g, x)))
          ((T.comp z b c).mapIdHom (f, T.comp₁ g x)))
        (T.id₃ Φ)
    B.vcomp (B.hcomp mG (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
      ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)) =
    B.vcomp
      (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g x)
        (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x))
        (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x))) Φ
        ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), x))
          ((T.id₂ f, T.id₂ g), T.id₂ x)))
      (B.hcomp (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))) mF) := by
  let B := T.hom z' c
  let Bc := T.hom z c
  let Bz := T.hom z' z
  let P := Bc.prod Bz
  let F_a := (T.comp z a c).comp ((T.comp a b c).prod (Pseudofunctor.id (T.hom z a)))
  let G_a := (T.comp z b c).comp
    (((Pseudofunctor.id (T.hom b c)).prod (T.comp z a b)).comp
      (Pseudofunctor.prodAssoc (T.hom b c) (T.hom a b) (T.hom z a)))
  let fId : Bc.Hom2 (T.id₂ (T.comp₁ (T.comp₁ f g) x))
      (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x)) :=
    Bc.vcomp (T.comp₃ ((T.comp a b c).mapIdHom (f, g)) (T.id₃ (T.id₂ x)))
      ((T.comp z a c).mapIdHom (T.comp₁ f g, x))
  let gId : Bc.Hom2 (T.id₂ (T.comp₁ f (T.comp₁ g x)))
      (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x))) :=
    Bc.vcomp (T.comp₃ (T.id₃ (T.id₂ f)) ((T.comp z a b).mapIdHom (g, x)))
      ((T.comp z b c).mapIdHom (f, T.comp₁ g x))
  have hFId : F_a.mapIdHom ((f, g), x) = fId := by
    dsimp only [F_a, fId, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
      GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  have hGId : G_a.mapIdHom ((f, g), x) = gId := by
    dsimp only [G_a, gId, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
      Pseudofunctor.prodAssoc, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [(T.hom b c).id_vcomp, (T.comp z a b).map_id₂, (T.hom z b).id_vcomp]
  have hNatId :
      Bc.vcomp (Bc.hcomp gId (Bc.id₂ (T.assoc₂ f g x)))
        (Bc.vcomp (Bc.leftUnitorInv (T.assoc₂ f g x)) (Bc.rightUnitorHom (T.assoc₂ f g x))) =
      Bc.vcomp
        ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), x)) ((T.id₂ f, T.id₂ g), T.id₂ x))
        (Bc.hcomp (Bc.id₂ (T.assoc₂ f g x)) fId) := by
    have h0 := (T.assoc z a b c).toFun.nat_id ((f, g), x)
    erw [hFId, hGId] at h0
    exact h0
  -- Slide mG past mapCompInv on the LHS
  have hMCN1 := (T.comp z' z c).mapComp_natural
    (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g x), k)) (c := (T.comp₁ f (T.comp₁ g x), k'))
    ((gId, Bz.id₂ Φ) : P.Hom2 (T.id₂ (T.comp₁ f (T.comp₁ g x)), Φ) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x)), Φ))
    ((Bc.id₂ (T.assoc₂ f g x), Bz.id₂ (T.id₂ k)) : P.Hom2 (T.assoc₂ f g x, T.id₂ k) (T.assoc₂ f g x, T.id₂ k))
  have hSlideL :
      B.vcomp
        (B.hcomp (T.comp₃ gId (T.id₃ Φ)) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
        ((T.comp z' z c).mapCompInv
          (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g x), k)) (c := (T.comp₁ f (T.comp₁ g x), k'))
          (T.id₂ (T.comp₁ f (T.comp₁ g x)), Φ) (T.assoc₂ f g x, T.id₂ k)) =
      B.vcomp
        ((T.comp z' z c).mapCompInv
          (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g x), k)) (c := (T.comp₁ f (T.comp₁ g x), k'))
          (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x)), Φ) (T.assoc₂ f g x, T.id₂ k))
        ((T.comp z' z c).mapHom2
          (P.hcomp (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g x), k)) (c := (T.comp₁ f (T.comp₁ g x), k'))
            ((gId, Bz.id₂ Φ) : P.Hom2 (a := (T.comp₁ f (T.comp₁ g x), k)) (b := (T.comp₁ f (T.comp₁ g x), k'))
              (T.id₂ (T.comp₁ f (T.comp₁ g x)), Φ) (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x)), Φ))
            ((Bc.id₂ (T.assoc₂ f g x), Bz.id₂ (T.id₂ k)) : P.Hom2 (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g x), k))
              (T.assoc₂ f g x, T.id₂ k) (T.assoc₂ f g x, T.id₂ k)))) := by
    have hA := congrArg (fun w => B.vcomp
      ((T.comp z' z c).mapCompInv
        (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g x), k)) (c := (T.comp₁ f (T.comp₁ g x), k'))
        (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x)), Φ) (T.assoc₂ f g x, T.id₂ k))
      (B.vcomp w ((T.comp z' z c).mapCompInv
        (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ f (T.comp₁ g x), k)) (c := (T.comp₁ f (T.comp₁ g x), k'))
        (T.id₂ (T.comp₁ f (T.comp₁ g x)), Φ) (T.assoc₂ f g x, T.id₂ k)))) hMCN1
    erw [B.vcomp_assoc ((T.comp z' z c).mapHom2 _), (T.comp z' z c).mapComp_hom_inv, B.vcomp_id] at hA
    erw [← B.vcomp_assoc ((T.comp z' z c).mapCompInv _ _), ← B.vcomp_assoc ((T.comp z' z c).mapCompInv _ _),
        (T.comp z' z c).mapComp_inv_hom, B.id_vcomp] at hA
    erw [(T.comp z' z c).map_id₂] at hA
    exact hA.symm
  -- Slide mF past mapCompHom on the RHS
  have hMCN2 := (T.comp z' z c).mapComp_natural
    (a := (T.comp₁ (T.comp₁ f g) x, k)) (b := (T.comp₁ (T.comp₁ f g) x, k')) (c := (T.comp₁ f (T.comp₁ g x), k'))
    ((Bc.id₂ (T.assoc₂ f g x), Bz.id₂ (T.id₂ k')) : P.Hom2 (T.assoc₂ f g x, T.id₂ k') (T.assoc₂ f g x, T.id₂ k'))
    ((fId, Bz.id₂ Φ) : P.Hom2 (T.id₂ (T.comp₁ (T.comp₁ f g) x), Φ) (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x), Φ))
  erw [(T.comp z' z c).map_id₂] at hMCN2
  dsimp only [gpsCompR₂, psNatWhiskerL, fixRight₂, GPSTricategoryData.comp2NatR,
    GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  erw [← B.vcomp_assoc, hSlideL, B.vcomp_assoc, ← B.vcomp_assoc ((T.comp z' z c).mapHom2 _),
      ← (T.comp z' z c).map_vcomp]
  erw [B.vcomp_assoc ((T.comp z' z c).mapCompInv _ _),
      B.vcomp_assoc ((T.comp z' z c).mapHom2 _), ← hMCN2,
      ← B.vcomp_assoc ((T.comp z' z c).mapHom2 _), ← (T.comp z' z c).map_vcomp]
  refine congrArg (B.vcomp _) (congrArg (fun w => B.vcomp w _) (congrArg (T.comp z' z c).mapHom2 ?_))
  refine Prod.ext ?_ ?_
  · exact hNatId
  · dsimp only [P, Bicategory.prod]
    erw [Bz.hcomp_id, Bz.id_vcomp, Bz.hcomp_id, Bz.vcomp_id]; rfl

/-- Bicategory-level naturality of `T.pentHom` along `Φ : k ⇛ k'` matching the hypothesis of
`s2_lift32_nat_of_bicat`. -/
private theorem binCompRaw_nat2Cell_bicat (T : GPSTricategory) (z' z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (x : T.Hom₁ z a)
    {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') :
    let B := T.hom z' c
    let α := T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ
    let β1 := T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ (T.id₂ x) Φ)
    let β2 := T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ
    let β3 := T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
    let γ := T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
    let s1 := T.comp₂ (T.assoc₂ f g x) (T.id₂ k)
    let s2 := T.assoc₂ f (T.comp₁ g x) k
    let s3 := T.comp₂ (T.id₂ f) (T.assoc₂ g x k)
    let s1' := T.comp₂ (T.assoc₂ f g x) (T.id₂ k')
    let s2' := T.assoc₂ f (T.comp₁ g x) k'
    let s3' := T.comp₂ (T.id₂ f) (T.assoc₂ g x k')
    let t1 := T.assoc₂ (T.comp₁ f g) x k
    let t2 := T.assoc₂ f g (T.comp₁ x k)
    let t1' := T.assoc₂ (T.comp₁ f g) x k'
    let t2' := T.assoc₂ f g (T.comp₁ x k')
    let tNat1 : B.Hom2 (B.comp₁ t1' α) (B.comp₁ β1 t1) :=
      (gpsNat2CellMod T z' z a c (T.comp₁ f g) Φ).app x
    let tNat2 : B.Hom2 (B.comp₁ t2' β1) (B.comp₁ γ t2) :=
      (gpsBinAssocPsNat T z' f g).natHom (T.comp₂ (T.id₂ x) Φ)
    let sNat1 : B.Hom2 (B.comp₁ s1' α) (B.comp₁ β2 s1) :=
      (gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)
    let sNat2 : B.Hom2 (B.comp₁ s2' β2) (B.comp₁ β3 s2) :=
      (gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x)
    let sNat3 : B.Hom2 (B.comp₁ s3' β3) (B.comp₁ γ s3) :=
      T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
        (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
        (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
        ((gpsNat2CellMod T z' z a b g Φ).app x)
    B.vcomp (B.assocHom γ t2 t1)
      (B.vcomp (B.hcomp tNat2 (B.id₂ t1))
        (B.vcomp (B.assocInv t2' β1 t1)
          (B.vcomp (B.hcomp (B.id₂ t2') tNat1)
            (B.vcomp (B.assocHom t2' t1' α)
              (B.hcomp (T.pentHom f g x k') (B.id₂ α)))))) =
    B.vcomp (B.hcomp (B.id₂ γ) (T.pentHom f g x k))
      (B.vcomp (B.assocHom γ s3 (B.comp₁ s2 s1))
        (B.vcomp (B.hcomp sNat3 (B.id₂ (B.comp₁ s2 s1)))
          (B.vcomp (B.assocInv s3' β3 (B.comp₁ s2 s1))
            (B.vcomp (B.hcomp (B.id₂ s3')
              (B.vcomp (B.assocHom β3 s2 s1)
                (B.vcomp (B.hcomp sNat2 (B.id₂ s1))
                  (B.vcomp (B.assocInv s2' β2 s1)
                    (B.vcomp (B.hcomp (B.id₂ s2') sNat1)
                      (B.assocHom s2' s1' α))))))
              (B.assocHom s3' (B.comp₁ s2' s1') α))))) := by
  let B := T.hom z' c
  let mF1 : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ)
      (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.id₂ x)) Φ) :=
    T.comp₃ ((T.comp z a c).mapIdHom (T.comp₁ f g, x)) (T.id₃ Φ)
  let mF2 : B.Hom2 (T.comp₂ (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.id₂ x)) Φ)
      (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x)) Φ) :=
    T.comp₃ (T.comp₃ ((T.comp a b c).mapIdHom (f, g)) (T.id₃ (T.id₂ x))) (T.id₃ Φ)
  let mF : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ)
      (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x)) Φ) :=
    T.comp₃
      ((T.hom z c).vcomp
        (T.comp₃ ((T.comp a b c).mapIdHom (f, g)) (T.id₃ (T.id₂ x)))
        ((T.comp z a c).mapIdHom (T.comp₁ f g, x)))
      (T.id₃ Φ)
  have hmF : mF = B.vcomp mF2 mF1 := by
    dsimp only [mF, mF2, mF1, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [← (T.comp z' z c).map_vcomp]
    refine congrArg (T.comp z' z c).mapHom2 ?_
    exact Prod.ext rfl ((T.hom z' z).id_vcomp _).symm
  let mG1 : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
      (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ (T.comp₁ g x))) Φ) :=
    T.comp₃ ((T.comp z b c).mapIdHom (f, T.comp₁ g x)) (T.id₃ Φ)
  let mG2 : B.Hom2 (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ (T.comp₁ g x))) Φ)
      (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x))) Φ) :=
    T.comp₃ (T.comp₃ (T.id₃ (T.id₂ f)) ((T.comp z a b).mapIdHom (g, x))) (T.id₃ Φ)
  let mG : B.Hom2 (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
      (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x))) Φ) :=
    T.comp₃
      ((T.hom z c).vcomp
        (T.comp₃ (T.id₃ (T.id₂ f)) ((T.comp z a b).mapIdHom (g, x)))
        ((T.comp z b c).mapIdHom (f, T.comp₁ g x)))
      (T.id₃ Φ)
  have hmG : mG = B.vcomp mG2 mG1 := by
    dsimp only [mG, mG2, mG1, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [← (T.comp z' z c).map_vcomp]
    refine congrArg (T.comp z' z c).mapHom2 ?_
    exact Prod.ext rfl ((T.hom z' z).id_vcomp _).symm
  let mG_ab : (T.hom z' b).Hom2 (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
      (T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ x)) Φ) :=
    T.comp₃ ((T.comp z a b).mapIdHom (g, x)) (T.id₃ Φ)
  -- Naturality of T.assoc z' z a c along (((T.comp a b c).mapIdHom (f, g), id₃ (id₂ x)), id₃ Φ)
  have hNatAC :
      B.vcomp
        ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, x), k'))
          ((T.comp₂ (T.id₂ f) (T.id₂ g), T.id₂ x), Φ))
        (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF2) =
      B.vcomp
        (B.hcomp (gpsBinSrcIsoHom T z' f g (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
        ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, x), k'))
          ((T.id₂ (T.comp₁ f g), T.id₂ x), Φ)) := by
    let Q := ((T.hom a c).prod (T.hom z a)).prod (T.hom z' z)
    have h0 := (T.assoc z' z a c).toFun.nat_naturality
      (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, x), k'))
      ((((T.comp a b c).mapIdHom (f, g), (T.hom z a).id₂ (T.id₂ x)), (T.hom z' z).id₂ Φ) :
        Q.Hom2 ((T.id₂ (T.comp₁ f g), T.id₂ x), Φ) ((T.comp₂ (T.id₂ f) (T.id₂ g), T.id₂ x), Φ))
    refine h0.symm.trans ?_
    refine congrArg (fun w => B.vcomp (B.hcomp w _) _) ?_
    exact congrArg (T.comp z' a c).mapHom2 (Prod.ext rfl ((T.comp z' z a).map_id₂ _))
  -- Naturality of T.assoc z' z b c along ((id₃ (id₂ f), (T.comp z a b).mapIdHom (g, x)), id₃ Φ)
  have hNatBC :
      B.vcomp
        ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
          ((T.id₂ f, T.comp₂ (T.id₂ g) (T.id₂ x)), Φ))
        (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG2) =
      B.vcomp
        (B.hcomp (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab) (B.id₂ (T.assoc₂ f (T.comp₁ g x) k)))
        ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
          ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ)) := by
    let Q := ((T.hom b c).prod (T.hom z b)).prod (T.hom z' z)
    exact ((T.assoc z' z b c).toFun.nat_naturality
      (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
      ((((T.hom b c).id₂ (T.id₂ f), (T.comp z a b).mapIdHom (g, x)), (T.hom z' z).id₂ Φ) :
        Q.Hom2 ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ) ((T.id₂ f, T.comp₂ (T.id₂ g) (T.id₂ x)), Φ))).symm
  -- Combining comp2NatL with (id₃ (id₂ f) ⊗ mG_ab)
  have hComp2NatL_mId :
      B.vcomp
        (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
          (T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ x)) Φ)
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
          ((T.assoc z' z a b).toFun.natHom (a := ((g, x), k)) (b := ((g, x), k')) ((T.id₂ g, T.id₂ x), Φ)))
        (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')))
          (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab)) =
      T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
        (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
        (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
        ((gpsNat2CellMod T z' z a b g Φ).app x) := by
    let P := (T.hom b c).prod (T.hom z' b)
    have hMCN := (T.comp z' b c).mapComp_natural
      (a := (f, T.comp₁ (T.comp₁ g x) k)) (b := (f, T.comp₁ (T.comp₁ g x) k')) (c := (f, T.comp₁ g (T.comp₁ x k')))
      (((T.hom b c).id₂ (T.id₂ f), (T.hom z' b).id₂ (T.assoc₂ g x k')) :
        P.Hom2 (T.id₂ f, T.assoc₂ g x k') (T.id₂ f, T.assoc₂ g x k'))
      (((T.hom b c).id₂ (T.id₂ f), mG_ab) :
        P.Hom2 (T.id₂ f, T.comp₂ (T.id₂ (T.comp₁ g x)) Φ) (T.id₂ f, T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ x)) Φ))
    erw [(T.comp z' b c).map_id₂] at hMCN
    dsimp only [GPSTricategoryData.comp2NatL, GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃,
      GPSTricategoryData.id₃, gpsNat2CellMod]
    erw [B.vcomp_assoc, B.vcomp_assoc, ← hMCN, ← B.vcomp_assoc ((T.comp z' b c).mapHom2 _),
        ← (T.comp z' b c).map_vcomp]
    refine congrArg (B.vcomp _) (congrArg (fun w => B.vcomp w _) (congrArg (T.comp z' b c).mapHom2 ?_))
    refine Prod.ext ?_ ?_
    · dsimp only [P, Bicategory.prod]
      erw [(T.hom b c).hcomp_id, (T.hom b c).vcomp_id]
    · rfl
  -- Start from T.pent_nat and precompose with (id₂ (pentSrc k') ⊗ mF)
  have hPent := (T.pent_nat (T.id₂ f) (T.id₂ g) (T.id₂ x) Φ).symm
  have hPre := congrArg (fun w => B.vcomp w (B.hcomp (B.id₂ (T.pentSrc f g x k')) mF)) hPent
  -- Simplify LHS of hPre
  have hLHS :
      B.vcomp
        (B.vcomp (T.pentTgtNat (T.id₂ f) (T.id₂ g) (T.id₂ x) Φ)
          (B.hcomp (T.pentHom f g x k') (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x)) Φ))))
        (B.hcomp (B.id₂ (T.pentSrc f g x k')) mF) =
      B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
          (T.assoc₂ f g (T.comp₁ x k)) (T.assoc₂ (T.comp₁ f g) x k))
        (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
          (B.vcomp (B.assocInv (T.assoc₂ f g (T.comp₁ x k'))
              (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ (T.id₂ x) Φ)) (T.assoc₂ (T.comp₁ f g) x k))
            (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k'))) ((gpsNat2CellMod T z' z a c (T.comp₁ f g) Φ).app x))
              (B.vcomp (B.assocHom (T.assoc₂ f g (T.comp₁ x k')) (T.assoc₂ (T.comp₁ f g) x k')
                  (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ))
                (B.hcomp (T.pentHom f g x k') (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ))))))) := by
    have hSwap :
        B.vcomp
          (B.hcomp (T.pentHom f g x k') (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x)) Φ)))
          (B.hcomp (B.id₂ (T.pentSrc f g x k')) mF) =
        B.vcomp
          (B.hcomp (B.id₂ (T.pentTgt f g x k')) mF)
          (B.hcomp (T.pentHom f g x k') (B.id₂ (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ))) := by
      erw [B.interchange, B.interchange, B.vcomp_id, B.id_vcomp, B.id_vcomp, B.vcomp_id]
    erw [B.vcomp_assoc, hSwap, ← B.vcomp_assoc]
    have hLHS1 :
        B.vcomp (T.pentTgtNat (T.id₂ f) (T.id₂ g) (T.id₂ x) Φ)
          (B.hcomp (B.id₂ (T.pentTgt f g x k')) mF) =
        B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (T.assoc₂ f g (T.comp₁ x k)) (T.assoc₂ (T.comp₁ f g) x k))
          (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
            (B.vcomp (B.assocInv (T.assoc₂ f g (T.comp₁ x k'))
                (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ (T.id₂ x) Φ)) (T.assoc₂ (T.comp₁ f g) x k))
              (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k'))) ((gpsNat2CellMod T z' z a c (T.comp₁ f g) Φ).app x))
                (B.assocHom (T.assoc₂ f g (T.comp₁ x k')) (T.assoc₂ (T.comp₁ f g) x k')
                  (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ))))) := by
      dsimp only [GPSTricategoryData.pentTgtNat, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
        GPSTricategoryData.id₃, gpsBinAssocPsNat, gpsNat2CellMod]
      repeat erw [B.vcomp_assoc]
      refine congrArg (B.vcomp _) ?_
      -- Push mF past assocHom (t2', t1', -)
      have hA1 := (B.assoc_natural (B.id₂ (T.assoc₂ f g (T.comp₁ x k')))
        (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF).symm
      erw [B.hcomp_id (T.assoc₂ f g (T.comp₁ x k')) (T.assoc₂ (T.comp₁ f g) x k')] at hA1
      erw [hA1, ← B.vcomp_assoc (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k'))) _),
          B.interchange, B.id_vcomp, hmF]
      have hSpL1 :
          B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) (B.vcomp mF2 mF1) =
          B.vcomp (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF2)
            (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF1) := by
        symm; rw [B.interchange, B.id_vcomp]
      have hMidL :
          B.vcomp ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, x), k'))
              ((T.comp₂ (T.id₂ f) (T.id₂ g), T.id₂ x), Φ))
            (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF2)
              (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF1)) =
          B.vcomp (B.hcomp (gpsBinSrcIsoHom T z' f g (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
            (B.vcomp ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, x), k'))
                ((T.id₂ (T.comp₁ f g), T.id₂ x), Φ))
              (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF1)) := by
        rw [← B.vcomp_assoc, hNatAC]
        exact B.vcomp_assoc _ _ _
      erw [hSpL1, hMidL]
      have hSpL2 :
          B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k')))
            (B.vcomp (B.hcomp (gpsBinSrcIsoHom T z' f g (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
              (B.vcomp ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, x), k'))
                ((T.id₂ (T.comp₁ f g), T.id₂ x), Φ)) (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF1))) =
          B.vcomp
            (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k')))
              (B.hcomp (gpsBinSrcIsoHom T z' f g (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k))))
            (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k')))
              (B.vcomp ((T.assoc z' z a c).toFun.natHom (a := ((T.comp₁ f g, x), k)) (b := ((T.comp₁ f g, x), k'))
                ((T.id₂ (T.comp₁ f g), T.id₂ x), Φ)) (B.hcomp (B.id₂ (T.assoc₂ (T.comp₁ f g) x k')) mF1))) := by
        symm; rw [B.interchange, B.id_vcomp]
      erw [hSpL2]
      -- Now push (gpsBinSrcIsoHom ⊗ id t1) past assocInv
      have hA2 := B.assocInv_natural (B.id₂ (T.assoc₂ f g (T.comp₁ x k')))
        (gpsBinSrcIsoHom T z' f g (T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k))
      repeat erw [B.vcomp_assoc]
      erw [← B.vcomp_assoc (B.assocInv _ _ _), ← hA2, B.vcomp_assoc]
      have hIntL :
          B.vcomp
            (B.hcomp ((T.assoc z' a b c).toFun.natHom (a := ((f, g), T.comp₁ x k)) (b := ((f, g), T.comp₁ x k'))
              ((T.id₂ f, T.id₂ g), T.comp₂ (T.id₂ x) Φ)) (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)))
            (B.hcomp (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k'))) (gpsBinSrcIsoHom T z' f g (T.comp₂ (T.id₂ x) Φ)))
              (B.id₂ (T.assoc₂ (T.comp₁ f g) x k))) =
          B.hcomp
            (B.vcomp ((T.assoc z' a b c).toFun.natHom (a := ((f, g), T.comp₁ x k)) (b := ((f, g), T.comp₁ x k'))
              ((T.id₂ f, T.id₂ g), T.comp₂ (T.id₂ x) Φ))
              (B.hcomp (B.id₂ (T.assoc₂ f g (T.comp₁ x k'))) (gpsBinSrcIsoHom T z' f g (T.comp₂ (T.id₂ x) Φ))))
            (B.id₂ (T.assoc₂ (T.comp₁ f g) x k)) := by
        rw [B.interchange, B.id_vcomp]
      exact (B.vcomp_assoc _ _ _).symm.trans (congrArg (fun w => B.vcomp w _) hIntL)
    erw [hLHS1]
    repeat erw [B.vcomp_assoc]
  -- Simplify RHS of hPre
  have hRHS :
      B.vcomp
        (B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))) (T.pentHom f g x k))
          (T.pentSrcNat (T.id₂ f) (T.id₂ g) (T.id₂ x) Φ))
        (B.hcomp (B.id₂ (T.pentSrc f g x k')) mF) =
      B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))) (T.pentHom f g x k))
        (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (T.comp₂ (T.id₂ f) (T.assoc₂ g x k)) (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
          (B.vcomp (B.hcomp
              (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
                (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
                (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
                ((gpsNat2CellMod T z' z a b g Φ).app x))
              (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))))
            (B.vcomp (B.assocInv (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
                (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
                (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
              (B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')))
                (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
                    (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                  (B.vcomp (B.hcomp ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x)) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
                    (B.vcomp (B.assocInv (T.assoc₂ f (T.comp₁ g x) k')
                        (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                      (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))
                        (B.assocHom (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))
                          (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ)))))))
                (B.assocHom (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
                  (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k')))
                  (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ)))))) := by
    erw [B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    dsimp only [GPSTricategoryData.pentSrcNat, GPSTricategoryData.vcomp₃, GPSTricategoryData.hcomp₃,
      GPSTricategoryData.id₃, gpsNat2CellMod]
    repeat erw [B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    -- Push (id (pentSrc k') ⊗ mF) past assocHom (s3', s2'∘s1', -)
    have hA0 := (B.assoc_natural (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')))
      (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k')))) mF).symm
    erw [B.hcomp_id (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
      (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k')))] at hA0
    erw [hA0, ← B.vcomp_assoc (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))) _),
        B.interchange, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))) _),
        B.interchange, B.id_vcomp]
    -- Inside the (id s3' ⊗ -) block, push (id (s2'∘s1') ⊗ mF) up to mG
    have hInner :
        B.vcomp
          (B.vcomp
            (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ x)) Φ))
                (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
              (B.vcomp (B.hcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                  ((T.id₂ f, T.comp₂ (T.id₂ g) (T.id₂ x)), Φ)) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
                (B.assocInv (T.assoc₂ f (T.comp₁ g x) k')
                  (T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x))) Φ) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))))
            (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
                (T.comp2NatR (T.assoc₂ f g x) (T.assoc₂ f g x)
                  (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x))
                  (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.id₂ x))) Φ
                  ((T.assoc z a b c).toFun.natHom (a := ((f, g), x)) (b := ((f, g), x)) ((T.id₂ f, T.id₂ g), T.id₂ x))))
              (B.assocHom (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))
                (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.id₂ g)) (T.id₂ x)) Φ))))
          (B.hcomp (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k')))) mF) =
        B.vcomp
          (B.hcomp (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab)
            (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))))
          (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
              (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
            (B.vcomp (B.hcomp
                (B.vcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                    ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ))
                  (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG1))
                (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
              (B.vcomp (B.assocInv (T.assoc₂ f (T.comp₁ g x) k')
                  (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))
                  (B.assocHom (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))
                    (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ)))))) := by
      repeat erw [B.vcomp_assoc]
      have hA1 := (B.assoc_natural (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
        (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))) mF).symm
      erw [B.hcomp_id (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))] at hA1
      erw [hA1, ← B.vcomp_assoc (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) _),
          B.interchange, B.id_vcomp, ← gpsCompR2_natInv_assoc2 T z' z f g x Φ]
      have hSp1 :
          B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
            (B.vcomp (B.hcomp mG (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
              ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x))) =
          B.vcomp
            (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
              (B.hcomp mG (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))))
            (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
              ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x))) := by
        symm; exact (B.interchange _ _ _ _).trans (by rw [B.id_vcomp])
      erw [hSp1]
      repeat erw [B.vcomp_assoc]
      have hA2 := B.assocInv_natural (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
        mG (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
      erw [← B.vcomp_assoc (B.assocInv _ _ _), ← hA2, B.vcomp_assoc]
      have hInt :
          B.vcomp
            (B.hcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
              ((T.id₂ f, T.comp₂ (T.id₂ g) (T.id₂ x)), Φ)) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
            (B.hcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))) =
          B.hcomp
            (B.vcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
              ((T.id₂ f, T.comp₂ (T.id₂ g) (T.id₂ x)), Φ)) (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG))
            (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))) := by
        rw [B.interchange, B.id_vcomp]
      have hSp2 :
          B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
            (B.vcomp (T.comp₃ (T.comp₃ (T.id₃ (T.id₂ f)) ((T.comp z a b).mapIdHom (g, x))) (T.id₃ Φ)) mG1) =
          B.vcomp
            (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k'))
              (T.comp₃ (T.comp₃ (T.id₃ (T.id₂ f)) ((T.comp z a b).mapIdHom (g, x))) (T.id₃ Φ)))
            (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG1) := by
        symm; rw [B.interchange, B.id_vcomp]
      have hSp3 :
          B.hcomp
            (B.vcomp (B.hcomp (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab) (B.id₂ (T.assoc₂ f (T.comp₁ g x) k)))
              (B.vcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                  ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ))
                (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG1)))
            (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))) =
          B.vcomp
            (B.hcomp (B.hcomp (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab) (B.id₂ (T.assoc₂ f (T.comp₁ g x) k)))
              (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
            (B.hcomp
              (B.vcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                  ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ))
                (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG1))
              (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))) := by
        symm; rw [B.interchange, B.id_vcomp]
      have hA3 := B.assoc_natural (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab)
        (B.id₂ (T.assoc₂ f (T.comp₁ g x) k)) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
      erw [B.hcomp_id (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))] at hA3
      have hPref :
          B.vcomp
            (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ (T.id₂ g) (T.id₂ x)) Φ))
              (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
            (B.vcomp
              (B.hcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                ((T.id₂ f, T.comp₂ (T.id₂ g) (T.id₂ x)), Φ)) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
              (B.hcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG) (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))) =
          B.vcomp
            (B.hcomp (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab)
              (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))))
            (B.vcomp
              (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
                (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
              (B.hcomp
                (B.vcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                  ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ)) (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG1))
                (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))) := by
        rw [hInt, hmG, hSp2, ← B.vcomp_assoc ((T.assoc z' z b c).toFun.natHom _), hNatBC, B.vcomp_assoc, hSp3,
            ← B.vcomp_assoc (B.assocHom _ _ _), ← hA3, B.vcomp_assoc]
      have hTailStep : ∀ {X Y : B.Obj} {p q r s t q' r' : B.Hom X Y}
          (a1 : B.Hom2 q p) (a2 : B.Hom2 r q) (a3 : B.Hom2 s r) (tail : B.Hom2 t s)
          (b1 : B.Hom2 q' p) (b2 : B.Hom2 r' q') (b3 : B.Hom2 s r'),
          B.vcomp a1 (B.vcomp a2 a3) = B.vcomp b1 (B.vcomp b2 b3) →
          B.vcomp a1 (B.vcomp a2 (B.vcomp a3 tail)) = B.vcomp b1 (B.vcomp b2 (B.vcomp b3 tail)) := by
        intro X Y p q r s t q' r' a1 a2 a3 tail b1 b2 b3 h
        rw [← B.vcomp_assoc a2 a3 tail, ← B.vcomp_assoc a1 (B.vcomp a2 a3) tail, h,
            B.vcomp_assoc, B.vcomp_assoc]
      exact hTailStep _ _ _ _ _ _ _ hPref
    erw [hInner]
    have hSplit :
        B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')))
          (B.vcomp
            (B.hcomp (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab)
              (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))))
            (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
                (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
              (B.vcomp (B.hcomp
                  (B.vcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                      ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ))
                    (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG1))
                  (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
                (B.vcomp (B.assocInv (T.assoc₂ f (T.comp₁ g x) k')
                    (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                  (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))
                    (B.assocHom (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))
                      (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ))))))) =
        B.vcomp
          (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')))
            (B.hcomp (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab)
              (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))))
          (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')))
            (B.vcomp (B.assocHom (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
                (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
              (B.vcomp (B.hcomp
                  (B.vcomp ((T.assoc z' z b c).toFun.natHom (a := ((f, T.comp₁ g x), k)) (b := ((f, T.comp₁ g x), k'))
                      ((T.id₂ f, T.id₂ (T.comp₁ g x)), Φ))
                    (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) mG1))
                  (B.id₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
                (B.vcomp (B.assocInv (T.assoc₂ f (T.comp₁ g x) k')
                    (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)))
                  (B.vcomp (B.hcomp (B.id₂ (T.assoc₂ f (T.comp₁ g x) k')) ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))
                    (B.assocHom (T.assoc₂ f (T.comp₁ g x) k') (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))
                      (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ))))))) := by
      symm
      rw [B.interchange, B.id_vcomp]
    erw [hSplit]
    have hA4 := B.assocInv_natural (B.id₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')))
      (T.comp₃ (T.id₃ (T.id₂ f)) mG_ab)
      (B.id₂ (B.comp₁ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))))
    repeat erw [B.vcomp_assoc]
    erw [← B.vcomp_assoc (B.assocInv _ _ _), ← hA4, B.vcomp_assoc,
        ← B.vcomp_assoc (B.hcomp (T.comp2NatL _ _ _ _ _ _) _),
        B.interchange, B.id_vcomp, hComp2NatL_mId]
    repeat erw [B.vcomp_assoc]
    rfl
  exact hLHS.symm.trans (hPre.trans hRHS)

private theorem cubeEdgePhiComp_app {Δ : DiagData} {z' z : Δ.I} (e₁ e₂ : Δ.E z' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat (Δ.D c e₁) (Δ.D c e₂))
    {a b c : Δ.Obj} {G : Diag1Cell Δ b c} {F : Diag1Cell Δ a b}
    (φG : CubePhi (cubeEdgeSpec e₁ e₂ σ) G)
    (φF : CubePhi (cubeEdgeSpec e₁ e₂ σ) F)
    (x : (Δ.K a z).Obj)
    (hMid :
      (Δ.K c z').comp₁ ((G.app z').mapHom ((F.nat e₂).app x))
          ((((cubeEdgeSpec e₁ e₂ σ).σ b).whiskerL (G.app z') |>.vcomp ((cubeEdgeSpec e₁ e₂ σ).nat₁ G)).app
            ((F.app z).mapObj x)) =
        (Δ.K c z').comp₁
          ((G.app z').mapHom
            ((((cubeEdgeSpec e₁ e₂ σ).nat₂ F).vcomp (((cubeEdgeSpec e₁ e₂ σ).σ b).whiskerR (F.app z))).app x))
          ((G.nat e₁).app ((F.app z).mapObj x))) :
    let K := Δ.K c z'
    HEq ((cubeEdgePhiComp e₁ e₂ σ φG φF).app x)
      (K.vcomp
        (K.hcomp ((G.app z').mapHom2 (φF.app x)) (K.id₂ ((G.nat e₁).app ((F.app z).mapObj x))))
        (K.vcomp (K.eqToHom₂ hMid)
          (K.hcomp (K.id₂ ((G.app z').mapHom ((F.nat e₂).app x))) (φG.app ((F.app z).mapObj x))))) := by
  let K := Δ.K c z'
  have hStrip7 : ∀ {X Y Z W : K.Obj}
      {p0 p7 : K.Hom X W}
      {a1 a2 b1 b2 : K.Hom Z W} {u : K.Hom X Z}
      {v : K.Hom Y W} {c1 c2 d1 d2 : K.Hom X Y}
      (α : K.Hom2 a1 a2) (β : K.Hom2 c1 c2)
      (m1 : K.Hom2 (K.comp₁ b2 u) p0) (m2 : K.Hom2 a2 b2) (m3 : K.Hom2 b1 a1)
      (m4 : K.Hom2 (K.comp₁ v d2) (K.comp₁ b1 u))
      (m5 : K.Hom2 c2 d2) (m6 : K.Hom2 d1 c1) (m7 : K.Hom2 p7 (K.comp₁ v d1))
      (e1 : K.comp₁ b2 u = p0) (e2 : a2 = b2) (e3 : b1 = a1) (e4 : K.comp₁ v d2 = K.comp₁ b1 u)
      (e5 : c2 = d2) (e6 : d1 = c1) (e7 : p7 = K.comp₁ v d1)
      (h2 : K.comp₁ v c2 = K.comp₁ a1 u),
      m1 = K.eqToHom₂ e1 → m2 = K.eqToHom₂ e2 → m3 = K.eqToHom₂ e3 →
      m4 = K.eqToHom₂ e4 → m5 = K.eqToHom₂ e5 → m6 = K.eqToHom₂ e6 → m7 = K.eqToHom₂ e7 →
      HEq (K.vcomp m1
        (K.vcomp (K.hcomp (K.vcomp m2 (K.vcomp α m3)) (K.id₂ u))
          (K.vcomp m4
            (K.vcomp (K.hcomp (K.id₂ v) (K.vcomp m5 (K.vcomp β m6))) m7))))
        (K.vcomp (K.hcomp α (K.id₂ u)) (K.vcomp (K.eqToHom₂ h2) (K.hcomp (K.id₂ v) β))) := by
    intro X Y Z W p0 p7 a1 a2 b1 b2 u v c1 c2 d1 d2 α β
      m1 m2 m3 m4 m5 m6 m7 e1 e2 e3 e4 e5 e6 e7 h2
      hm1 hm2 hm3 hm4 hm5 hm6 hm7
    subst hm1 hm2 hm3 hm4 hm5 hm6 hm7
    cases e1; cases e2; cases e3; cases e5; cases e6; cases e7
    rw [s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K,
        s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K,
        K.id_vcomp, K.vcomp_id, K.id_vcomp, K.vcomp_id, K.id_vcomp, K.vcomp_id]
  dsimp only [cubeEdgePhiComp, CubePhi, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
    Strict2Mod.id, Strict2Mod.whiskerL, Strict2Mod.whiskerR]
  exact hStrip7 ((G.app z').mapHom2 (φF.app x)) (φG.app ((F.app z).mapObj x))
    _ _ _ _ _ _ _
    (K.assoc₁ _ _ _) ((G.app z').map_comp₁ _ _) (((G.app z').map_comp₁ _ _).symm)
    (K.assoc₁ _ _ _).symm rfl rfl (K.assoc₁ _ _ _) hMid
    rfl rfl rfl rfl rfl rfl rfl

/-- Pointwise evaluation of `cubeEdgePhiComp` on `(y₁ T f).comp (y₁ T g)`. -/
private theorem cubeEdgePhiComp_y1_app (T : GPSTricategory) (z' z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') (x : T.Hom₁ z a) :
    let B := T.hom z' c
    let S := strictifyBicat B
    ((cubeEdgePhiComp (Δ := gpsDiagData T) k k' (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
        (G := y₁ T f) (F := y₁ T g)
        (gpsNat2CellPhi_y1 T z' z Φ f) (gpsNat2CellPhi_y1 T z' z Φ g)).app x :
      S.Hom2
        (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
          (.cons (T.assoc₂ f (T.comp₁ g x) k')
            (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) .nil)))
        (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
            (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))) =
    S.vcomp
      (S.hcomp
        (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
          (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
          ((gpsNat2CellMod T z' z a b g Φ).app x)))
        (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil))))
      (S.hcomp
        (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
        (lift2 B ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x))) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.assoc₂ f (T.comp₁ g x) k')
              (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) .nil)))
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))) := by
  let B := T.hom z' c
  let S := strictifyBicat B
  have h0 : (cubeEdgePhiComp (Δ := gpsDiagData T) k k' (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
      (G := y₁ T f) (F := y₁ T g)
      (gpsNat2CellPhi_y1 T z' z Φ f) (gpsNat2CellPhi_y1 T z' z Φ g)).app x =
    S.vcomp
      (S.hcomp (((y₁ T f).app z').mapHom2 ((gpsNat2CellPhi_y1 T z' z Φ g).app x))
        (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil))))
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
        ((gpsNat2CellPhi_y1 T z' z Φ f).app (T.comp₁ g x)) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.assoc₂ f (T.comp₁ g x) k')
              (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) .nil)))
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ))
              (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))) := by
    have hEq := eq_of_heq (cubeEdgePhiComp_app (Δ := gpsDiagData T) k k'
      (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
      (G := y₁ T f) (F := y₁ T g)
      (gpsNat2CellPhi_y1 T z' z Φ f) (gpsNat2CellPhi_y1 T z' z Φ g) x rfl)
    erw [s2_eqToHom₂_eq_id_bin ((gpsDiagData T).K c z'), ((gpsDiagData T).K c z').id_vcomp] at hEq
    exact hEq
  rw [h0, gpsNat2CellPhi_y1_app T z' z a b Φ g x,
      gpsNat2CellPhi_y1_app T z' z b c Φ f (T.comp₁ g x)]
  exact congrArg (fun w => S.vcomp (S.hcomp w _) _)
    (strictifyMap_gpsCompL_lift2 T f _ _ _ _ ((gpsNat2CellMod T z' z a b g Φ).app x))

private theorem s2_hcomp_assoc_cons_bin (C : Bicategory) {w x y z : C.Obj}
    {f₁ f₂ : C.Hom y z} {g₁ g₂ : BicatPath1 C x y} {h₁ h₂ : BicatPath1 C w x}
    (α : (strictifyBicat C).Hom2 (.cons f₁ .nil) (.cons f₂ .nil))
    (β : (strictifyBicat C).Hom2 g₁ g₂)
    (γ : (strictifyBicat C).Hom2 h₁ h₂) :
    (strictifyBicat C).hcomp ((strictifyBicat C).hcomp α β) γ =
      (strictifyBicat C).hcomp α ((strictifyBicat C).hcomp β γ) := by
  have h0 := (strictifyBicat C).hcomp_assoc α β γ
  change (strictifyBicat C).vcomp ((strictifyBicat C).id₂ _) _ =
         (strictifyBicat C).vcomp _ ((strictifyBicat C).id₂ _) at h0
  rw [(strictifyBicat C).id_vcomp, (strictifyBicat C).vcomp_id] at h0
  exact h0

private theorem s2_hcomp_assoc_cons2_bin (C : Bicategory) {w x y z u₁ u₂ : C.Obj}
    {f1a : C.Hom u₁ z} {f1b : C.Hom y u₁}
    {f2a : C.Hom u₂ z} {f2b : C.Hom y u₂}
    {g₁ g₂ : BicatPath1 C x y} {h₁ h₂ : BicatPath1 C w x}
    (α : (strictifyBicat C).Hom2 (.cons f1a (.cons f1b .nil)) (.cons f2a (.cons f2b .nil)))
    (β : (strictifyBicat C).Hom2 g₁ g₂)
    (γ : (strictifyBicat C).Hom2 h₁ h₂) :
    (strictifyBicat C).hcomp ((strictifyBicat C).hcomp α β) γ =
      (strictifyBicat C).hcomp α ((strictifyBicat C).hcomp β γ) := by
  have h0 := (strictifyBicat C).hcomp_assoc α β γ
  change (strictifyBicat C).vcomp ((strictifyBicat C).id₂ _) _ =
         (strictifyBicat C).vcomp _ ((strictifyBicat C).id₂ _) at h0
  rw [(strictifyBicat C).id_vcomp, (strictifyBicat C).vcomp_id] at h0
  exact h0

private theorem s2_cube_strip_heq (S : Strict2Cat) {X Y : S.Obj}
    {p0 p0' p1 p1' p2 p2' q1 q1' q2 q2' q3 q3' : S.Hom X Y}
    (l1 : S.Hom2 p1 p0) (l2 : S.Hom2 p2 p1')
    (r1 : S.Hom2 q1 p0') (r2 : S.Hom2 q2 q1') (r3 : S.Hom2 q3 q2') (r4 : S.Hom2 p2' q3')
    (h1 : p1' = p1) (h2 : p2' = p2)
    (h3 : p0' = p0) (h4 : q1' = q1) (h5 : q2' = q2) (h6 : q3' = q3)
    {a0 a1 a2 b1 b2 b3 : S.Hom X Y}
    (l1' : S.Hom2 a1 a0) (l2' : S.Hom2 a2 a1)
    (r1' : S.Hom2 b1 a0) (r2' : S.Hom2 b2 b1) (r3' : S.Hom2 b3 b2) (r4' : S.Hom2 a2 b3)
    (ea0 : p0 = a0) (ea1 : p1 = a1) (ea2 : p2 = a2)
    (eb1 : q1 = b1) (eb2 : q2 = b2) (eb3 : q3 = b3)
    (hl1 : HEq l1 l1') (hl2 : HEq l2 l2')
    (hr1 : HEq r1 r1') (hr2 : HEq r2 r2') (hr3 : HEq r3 r3') (hr4 : HEq r4 r4')
    (hCore : S.vcomp l1' l2' = S.vcomp r1' (S.vcomp r2' (S.vcomp r3' r4'))) :
    S.vcomp l1 (S.vcomp (S.eqToHom₂ h1) (S.vcomp l2 (S.eqToHom₂ h2))) =
    S.vcomp (S.eqToHom₂ h3) (S.vcomp r1 (S.vcomp (S.eqToHom₂ h4)
      (S.vcomp r2 (S.vcomp (S.eqToHom₂ h5) (S.vcomp r3 (S.vcomp (S.eqToHom₂ h6) r4)))))) := by
  subst h1 h2 h3 h4 h5 h6 ea0 ea1 ea2 eb1 eb2 eb3
  cases eq_of_heq hl1
  cases eq_of_heq hl2
  cases eq_of_heq hr1
  cases eq_of_heq hr2
  cases eq_of_heq hr3
  cases eq_of_heq hr4
  rw [s2_eqToHom₂_eq_id_bin S, s2_eqToHom₂_eq_id_bin S,
      s2_eqToHom₂_eq_id_bin S, s2_eqToHom₂_eq_id_bin S,
      s2_eqToHom₂_eq_id_bin S, s2_eqToHom₂_eq_id_bin S,
      S.id_vcomp, S.vcomp_id, S.id_vcomp, S.id_vcomp, S.id_vcomp, S.id_vcomp]
  exact hCore

private theorem binCompRaw_nat2Cell_core (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b)
    (z' z : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') (x : T.Hom₁ z a) :
    let B := T.hom z' c
    let S := strictifyBicat B
    let phi2 : S.Hom2
        (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
          (.cons (T.assoc₂ f (T.comp₁ g x) k')
            (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) .nil)))
        (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
            (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil))) :=
      S.vcomp
        (S.hcomp
          (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
            (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
            (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
            ((gpsNat2CellMod T z' z a b g Φ).app x)))
          (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))
        (S.hcomp
          (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
          (lift2 B ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x))))
    (S.vcomp
      (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))) .nil))
        (lift32 B (T.pentHom f g x k)) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k)
                (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.assoc₂ f g (T.comp₁ x k))
              (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil))))
      (S.hcomp phi2 (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.assoc₂ f (T.comp₁ g x) k')
              (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
                (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k)
                (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)))))) =
    S.vcomp
      (S.hcomp (lift2 B ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ (T.id₂ x) Φ)))
        (S.id₂ (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil)) :
        S.Hom2
          (.cons (T.assoc₂ f g (T.comp₁ x k'))
            (.cons (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ (T.id₂ x) Φ))
              (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil)))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.assoc₂ f g (T.comp₁ x k))
              (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil))))
      (S.vcomp
        (S.hcomp (S.id₂ (.cons (T.assoc₂ f g (T.comp₁ x k')) .nil))
          (lift2 B ((gpsNat2CellMod T z' z a c (T.comp₁ f g) Φ).app x)) :
          S.Hom2
            (.cons (T.assoc₂ f g (T.comp₁ x k'))
              (.cons (T.assoc₂ (T.comp₁ f g) x k')
                (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ) .nil)))
            (.cons (T.assoc₂ f g (T.comp₁ x k'))
              (.cons (T.comp₂ (T.id₂ (T.comp₁ f g)) (T.comp₂ (T.id₂ x) Φ))
                (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil))))
        (S.vcomp
          (S.hcomp (lift32 B (T.pentHom f g x k'))
            (S.id₂ (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ) .nil)) :
            S.Hom2
              (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
                (.cons (T.assoc₂ f (T.comp₁ g x) k')
                  (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))
                    (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ) .nil))))
              (.cons (T.assoc₂ f g (T.comp₁ x k'))
                (.cons (T.assoc₂ (T.comp₁ f g) x k')
                  (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ) .nil))))
          (S.hcomp
            (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) (.cons (T.assoc₂ f (T.comp₁ g x) k') .nil)))
            (lift2 B ((gpsCompR₂ T z' z c Φ).natHom (T.assoc₂ f g x))) :
            S.Hom2
              (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
                (.cons (T.assoc₂ f (T.comp₁ g x) k')
                  (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
                    (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
              (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
                (.cons (T.assoc₂ f (T.comp₁ g x) k')
                  (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k'))
                    (.cons (T.comp₂ (T.id₂ (T.comp₁ (T.comp₁ f g) x)) Φ) .nil))))))) := by
  let B := T.hom z' c
  let S := strictifyBicat B
  have hS2 := s2_lift32_nat_of_bicat B
    (T.pentHom f g x k) (T.pentHom f g x k')
    ((gpsNat2CellMod T z' z a c (T.comp₁ f g) Φ).app x)
    ((gpsBinAssocPsNat T z' f g).natHom (T.comp₂ (T.id₂ x) Φ))
    ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x))
    ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x))
    (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
      (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
      (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
      ((gpsNat2CellMod T z' z a b g Φ).app x))
    (binCompRaw_nat2Cell_bicat T z' z f g x Φ)
  have hInvHom :
      S.vcomp
        (lift2 B ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))
        (lift2 B ((gpsCompR₂ T z' z c Φ).natHom (T.assoc₂ f g x))) =
      S.id₂ (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)) := by
    change B.vcomp (lift2 B _) (lift2 B _) = B.id₂ _
    dsimp only [lift2]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)) _),
        B.interchange, (gpsCompR₂ T z' z c Φ).nat_inv_hom, B.id_vcomp, B.hcomp_id,
        B.id_vcomp, B.assoc_hom_inv]
  let natStep := S.hcomp
    (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) (.cons (T.assoc₂ f (T.comp₁ g x) k') .nil)))
    (lift2 B ((gpsCompR₂ T z' z c Φ).natHom (T.assoc₂ f g x)))
  have hPre := congrArg (fun w => S.vcomp w natStep) hS2.symm
  have hCancel :
      S.vcomp
        (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
          (S.hcomp (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k') .nil))
            (lift2 B ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))))
        natStep =
      S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
        (.cons (T.assoc₂ f (T.comp₁ g x) k')
          (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
            (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)))) := by
    dsimp only [natStep]
    have hAssoc :
        S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
          (S.hcomp (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k') .nil))
            (lift2 B ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))) =
        S.hcomp
          (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) (.cons (T.assoc₂ f (T.comp₁ g x) k') .nil)))
          (lift2 B ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x))) := by
      have h0 := (s2_hcomp_assoc_cons_bin B
        (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
        (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k') .nil))
        (lift2 B ((gpsCompR₂ T z' z c Φ).natInv (T.assoc₂ f g x)))).symm
      rw [S.hcomp_id] at h0
      exact h0
    erw [hAssoc, S.interchange, S.id_vcomp, hInvHom, S.hcomp_id]; rfl
  have hPre1 := by
    have h4cancel : ∀ {X Y : S.Obj} {p0 p1 p2 p3 p4 : S.Hom X Y}
        (a : S.Hom2 p1 p0) (b : S.Hom2 p2 p1) (c : S.Hom2 p3 p2) (d : S.Hom2 p4 p3) (e : S.Hom2 p3 p4),
        S.vcomp d e = S.id₂ p3 →
        S.vcomp (S.vcomp a (S.vcomp b (S.vcomp c d))) e = S.vcomp a (S.vcomp b c) := by
      intro X Y p0 p1 p2 p3 p4 a b c d e hde
      rw [S.vcomp_assoc, S.vcomp_assoc, S.vcomp_assoc, hde, S.vcomp_id]
    exact (h4cancel _ _ _ _ natStep hCancel).symm.trans
      (hPre.trans ((S.vcomp_assoc _ _ _).trans (S.vcomp_assoc _ _ _)))
  have hPhi2 :
      (S.vcomp
        (S.hcomp
          (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
            (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
            (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
            ((gpsNat2CellMod T z' z a b g Φ).app x)))
          (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
        (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
          (S.hcomp (lift2 B ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x)))
            (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)))) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.assoc₂ f (T.comp₁ g x) k')
              (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
                (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k)
                (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))) =
      (S.hcomp
        (S.vcomp
          (S.hcomp
            (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
              (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
              (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
              ((gpsNat2CellMod T z' z a b g Φ).app x)))
            (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))
          (S.hcomp
            (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
            (lift2 B ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x)))) :
          S.Hom2
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
              (.cons (T.assoc₂ f (T.comp₁ g x) k')
                (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ) .nil)))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
              (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
                (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil))))
        (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)) :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k'))
            (.cons (T.assoc₂ f (T.comp₁ g x) k')
              (.cons (T.comp₂ (T.id₂ (T.comp₁ f (T.comp₁ g x))) Φ)
                (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))
          (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ)))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (.cons (T.assoc₂ f (T.comp₁ g x) k)
                (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))))) := by
    have hA : S.hcomp
        (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
          (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
          ((gpsNat2CellMod T z' z a b g Φ).app x)))
        (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))) =
      S.hcomp
        (S.hcomp
          (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
            (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
            (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
            ((gpsNat2CellMod T z' z a b g Φ).app x)))
          (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil)))
        (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)) := by
      have h0 := (s2_hcomp_assoc_cons2_bin B
        (lift2 B (T.comp2NatL (T.assoc₂ g x k) (T.assoc₂ g x k') (T.id₂ f)
          (T.comp₂ (T.id₂ (T.comp₁ g x)) Φ)
          (T.comp₂ (T.id₂ g) (T.comp₂ (T.id₂ x) Φ))
          ((gpsNat2CellMod T z' z a b g Φ).app x)))
        (S.id₂ (.cons (T.assoc₂ f (T.comp₁ g x) k) .nil))
        (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))).symm
      rw [S.hcomp_id] at h0
      exact h0
    have hB : S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
        (S.hcomp (lift2 B ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x)))
          (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil))) =
      S.hcomp
        (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) .nil))
          (lift2 B ((gpsNat2CellMod T z' z b c f Φ).app (T.comp₁ g x))))
        (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)) :=
      (s2_hcomp_assoc_cons_bin B _ _ _).symm
    exact (congr (congrArg S.vcomp hA) hB).trans
      ((S.interchange _ _ _ _).trans (congrArg (S.hcomp _) (S.id_vcomp _)))
  exact (congrArg (S.vcomp _) hPhi2).symm.trans hPre1

/-- Edge-cube coherence (`gpsNat2CellPred`) for `binCompRaw T f g`. -/
theorem binCompRaw_nat2Cell (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b)
    (z' z : T.Obj) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') :
    CubeCoh (gpsNat2CellSpec T z' z Φ)
      (gpsNat2CellPhi_y1 T z' z Φ (T.comp₁ f g))
      (cubeEdgePhiComp (Δ := gpsDiagData T) k k' (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
        (G := y₁ T f) (F := y₁ T g)
        (gpsNat2CellPhi_y1 T z' z Φ f) (gpsNat2CellPhi_y1 T z' z Φ g))
      (binCompRaw T f g) := by
  refine CubeCoh_of_eqToHom₂ _ _ _ _ fun (x : T.Hom₁ z a) h1 h2 h3 h4 h5 h6 => ?_
  dsimp only [gpsNat2CellSpec, cubeEdgeSpec, binCompRaw, binCompNat]
  let B := T.hom z' c
  let S := strictifyBicat B
  refine s2_cube_strip_heq ((gpsDiagData T).K c z') _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
    _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    (binCompRaw_nat2Cell_core T f g z' z Φ x)
  · exact HEq.rfl
  · exact heq_of_eq (congrArg (fun w => S.hcomp w (S.id₂ (.cons (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) .nil)))
      (cubeEdgePhiComp_y1_app T z' z f g Φ x))
  · exact heq_of_eq (congrArg (fun w => S.hcomp w (S.id₂ (.cons (T.assoc₂ (T.comp₁ f g) x k) .nil)))
      (binCompApp_natHom_single T f g z' (T.comp₂ (T.id₂ x) Φ)))
  · exact heq_of_eq (congrArg (fun w => S.hcomp (S.id₂ (.cons (T.assoc₂ f g (T.comp₁ x k')) .nil)) w)
      (gpsNat2CellPhi_y1_app T z' z a c Φ (T.comp₁ f g) x))
  · exact HEq.rfl
  · exact heq_of_eq (congrArg (fun w => S.hcomp
        (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x k')) (.cons (T.assoc₂ f (T.comp₁ g x) k') .nil))) w)
      (strictifyPsNat_natHom_single (gpsCompR₂ T z' z c Φ) (T.assoc₂ f g x)))

/-! ### Section 2b: Composition-Cube Coherence (`binCompRaw_natComp`) and `stBinComp` -/

/-- `(strictifyPsNat η).natInv (.cons α .nil)` equals `lift2 C (η.natInv α)`. -/
private theorem strictifyPsNat_natInv_single {B C : Bicategory} {G₁ G₂ : Pseudofunctor B C}
    (η : PseudonaturalTrans G₁ G₂) {x y : B.Obj} (α : B.Hom x y) :
    (strictifyPsNat η).natInv (.cons α .nil) = lift2 C (η.natInv α) := by
  let S := strictifyBicat C
  have hHomInv : S.vcomp (lift2 C (η.natHom α)) (lift2 C (η.natInv α)) =
      S.id₂ (.cons (G₂.mapHom α) (.cons (η.app x) .nil)) := by
    change C.vcomp (lift2 C (η.natHom α)) (lift2 C (η.natInv α)) = C.id₂ _
    dsimp only [lift2]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocInv _ _ _), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (η.natHom α) _), C.interchange, η.nat_hom_inv,
        C.id_vcomp, C.hcomp_id, C.id_vcomp, C.assoc_hom_inv]
  have h0 : S.vcomp ((strictifyPsNat η).natInv (.cons α .nil))
      (S.vcomp ((strictifyPsNat η).natHom (.cons α .nil)) (lift2 C (η.natInv α))) =
      (strictifyPsNat η).natInv (.cons α .nil) := by
    rw [strictifyPsNat_natHom_single η α]; erw [hHomInv, S.vcomp_id]
  rw [← h0]; erw [← S.vcomp_assoc, (strictifyPsNat η).nat_inv_hom (.cons α .nil), S.id_vcomp]; rfl

private theorem evalMapHom_r2 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (a1 : B.Hom w1 w2) (a2 : B.Hom w0 w1) :
    C.vcomp (P.mapHom2 (r2Hom B a1 a2)) (evalMapHom P (.cons a1 (.cons a2 .nil))) =
      C.vcomp (P.mapCompHom a1 a2) (r2Hom C (P.mapHom a1) (P.mapHom a2)) := by
  dsimp only [r2Hom, evalMapHom, BicatPath1.eval₁]
  have hNat := P.mapComp_natural (B.id₂ a1) (B.rightUnitorHom a2)
  rw [P.map_id₂] at hNat
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, P.map_rightUnitor]

private theorem evalMapInv_r2 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (a1 : B.Hom w1 w2) (a2 : B.Hom w0 w1) :
    C.vcomp (evalMapInv P (.cons a1 (.cons a2 .nil))) (P.mapHom2 (r2Inv B a1 a2)) =
      C.vcomp (r2Inv C (P.mapHom a1) (P.mapHom a2)) (P.mapCompInv a1 a2) := by
  have h1 := evalMapHom_r2 P a1 a2
  have hPre := congrArg (fun w => C.vcomp (r2Inv C (P.mapHom a1) (P.mapHom a2))
    (C.vcomp (P.mapCompInv a1 a2) (C.vcomp w (C.vcomp (evalMapInv P (.cons a1 (.cons a2 .nil)))
      (P.mapHom2 (r2Inv B a1 a2)))))) h1
  simp only [C.vcomp_assoc] at hPre
  rw [← C.vcomp_assoc (evalMapHom P (.cons a1 (.cons a2 .nil))), evalMap_hom_inv, C.id_vcomp,
      ← P.map_vcomp, r2_hom_inv, P.map_id₂, C.vcomp_id,
      ← C.vcomp_assoc (P.mapCompInv a1 a2), P.mapComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (r2Inv C _ _), r2_inv_hom, C.id_vcomp] at hPre
  exact hPre.symm

private theorem evalMapHom_r3 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 : B.Obj} (b1 : B.Hom w2 w3) (b2 : B.Hom w1 w2) (b3 : B.Hom w0 w1) :
    C.vcomp (P.mapHom2 (r3Hom B b1 b2 b3)) (evalMapHom P (.cons b1 (.cons b2 (.cons b3 .nil)))) =
      C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
        (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))
          (r3Hom C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))) := by
  change C.vcomp (P.mapHom2 (B.hcomp (B.id₂ b1) (r2Hom B b2 b3)))
      (C.vcomp (P.mapCompHom b1 (B.comp₁ b2 (B.comp₁ b3 (B.id₁ w0))))
        (C.hcomp (C.id₂ (P.mapHom b1)) (evalMapHom P (.cons b2 (.cons b3 .nil))))) = _
  have hNat := P.mapComp_natural (B.id₂ b1) (r2Hom B b2 b3)
  rw [P.map_id₂] at hNat
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, evalMapHom_r2 P b2 b3]
  change _ = C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
      (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))
        (C.hcomp (C.id₂ (P.mapHom b1)) (r2Hom C (P.mapHom b2) (P.mapHom b3))))
  rw [C.interchange, C.id_vcomp]

private theorem evalMapInv_r3 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 : B.Obj} (b1 : B.Hom w2 w3) (b2 : B.Hom w1 w2) (b3 : B.Hom w0 w1) :
    C.vcomp (evalMapInv P (.cons b1 (.cons b2 (.cons b3 .nil)))) (P.mapHom2 (r3Inv B b1 b2 b3)) =
      C.vcomp (r3Inv C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))
        (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
          (P.mapCompInv b1 (B.comp₁ b2 b3))) := by
  have h1 := evalMapHom_r3 P b1 b2 b3
  have hPre := congrArg (fun w => C.vcomp (r3Inv C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))
    (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
      (C.vcomp (P.mapCompInv b1 (B.comp₁ b2 b3))
        (C.vcomp w (C.vcomp (evalMapInv P (.cons b1 (.cons b2 (.cons b3 .nil))))
          (P.mapHom2 (r3Inv B b1 b2 b3))))))) h1
  simp only [C.vcomp_assoc] at hPre
  rw [← C.vcomp_assoc (evalMapHom P (.cons b1 (.cons b2 (.cons b3 .nil)))), evalMap_hom_inv, C.id_vcomp,
      ← P.map_vcomp, r3_hom_inv, P.map_id₂, C.vcomp_id,
      ← C.vcomp_assoc (P.mapCompInv b1 _), P.mapComp_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3)), C.interchange, C.id_vcomp,
      P.mapComp_inv_hom, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (r3Inv C _ _ _) (r3Hom C _ _ _), r3_inv_hom, C.id_vcomp] at hPre
  exact hPre.symm

/-- `(strictifyMap P).mapHom2 (lift32 B m)` simplifies to `lift32 C` of the `mapComp`-conjugated 2-cell. -/
private theorem strictifyMap_lift32 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 w4 : B.Obj}
    {b1 : B.Hom w3 w4} {b2 : B.Hom w2 w3} {b3 : B.Hom w0 w2}
    {a1 : B.Hom w1 w4} {a2 : B.Hom w0 w1}
    (m : B.Hom2 (B.comp₁ b1 (B.comp₁ b2 b3)) (B.comp₁ a1 a2)) :
    (strictifyMap P).mapHom2 (lift32 B m) =
      lift32 C (C.vcomp (P.mapCompInv a1 a2)
        (C.vcomp (P.mapHom2 m)
          (C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
            (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))))) := by
  change C.vcomp (evalMapInv P (.cons a1 (.cons a2 .nil)))
      (C.vcomp (P.mapHom2 (B.vcomp (r2Inv B a1 a2) (B.vcomp m (r3Hom B b1 b2 b3))))
        (evalMapHom P (.cons b1 (.cons b2 (.cons b3 .nil))))) =
    C.vcomp (r2Inv C (P.mapHom a1) (P.mapHom a2))
      (C.vcomp (C.vcomp (P.mapCompInv a1 a2)
        (C.vcomp (P.mapHom2 m)
          (C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
            (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3)))))
        (r3Hom C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3)))
  rw [P.map_vcomp, P.map_vcomp]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapInv P _), evalMapInv_r2 P a1 a2]
  simp only [C.vcomp_assoc]
  rw [evalMapHom_r3 P b1 b2 b3]

/-- `(strictifyMap P).mapHom2 (lift23 B m)` simplifies to `lift23 C` of the `mapComp`-conjugated 2-cell. -/
private theorem strictifyMap_lift23 {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 w4 : B.Obj}
    {a1 : B.Hom w1 w4} {a2 : B.Hom w0 w1}
    {b1 : B.Hom w3 w4} {b2 : B.Hom w2 w3} {b3 : B.Hom w0 w2}
    (m : B.Hom2 (B.comp₁ a1 a2) (B.comp₁ b1 (B.comp₁ b2 b3))) :
    (strictifyMap P).mapHom2 (lift23 B m) =
      lift23 C (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
        (C.vcomp (P.mapCompInv b1 (B.comp₁ b2 b3))
          (C.vcomp (P.mapHom2 m) (P.mapCompHom a1 a2)))) := by
  change C.vcomp (evalMapInv P (.cons b1 (.cons b2 (.cons b3 .nil))))
      (C.vcomp (P.mapHom2 (B.vcomp (r3Inv B b1 b2 b3) (B.vcomp m (r2Hom B a1 a2))))
        (evalMapHom P (.cons a1 (.cons a2 .nil)))) =
    C.vcomp (r3Inv C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))
      (C.vcomp (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
        (C.vcomp (P.mapCompInv b1 (B.comp₁ b2 b3))
          (C.vcomp (P.mapHom2 m) (P.mapCompHom a1 a2))))
        (r2Hom C (P.mapHom a1) (P.mapHom a2)))
  rw [P.map_vcomp, P.map_vcomp]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (evalMapInv P _), evalMapInv_r3 P b1 b2 b3]
  simp only [C.vcomp_assoc]
  rw [evalMapHom_r2 P a1 a2]

/-- Right-unitor contraction for 5-edge paths. -/
private def r5Hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0))))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) :=
  C.hcomp (C.id₂ f1) (r4Hom C f2 f3 f4 f5)

private def r5Inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) :=
  C.hcomp (C.id₂ f1) (r4Inv C f2 f3 f4 f5)

private theorem r5_inv_hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Inv C f1 f2 f3 f4 f5) (r5Hom C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) := by
  dsimp only [r5Inv, r5Hom]; rw [C.interchange, C.id_vcomp, r4_inv_hom, C.hcomp_id]

private theorem r5_hom_inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Hom C f1 f2 f3 f4 f5) (r5Inv C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) := by
  dsimp only [r5Inv, r5Hom]; rw [C.interchange, C.id_vcomp, r4_hom_inv, C.hcomp_id]

/-- Right-unitor contraction for 6-edge paths. -/
private def r6Hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0)))))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 f6))))) :=
  C.hcomp (C.id₂ f1) (r5Hom C f2 f3 f4 f5 f6)

private def r6Inv (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 f6)))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0))))))) :=
  C.hcomp (C.id₂ f1) (r5Inv C f2 f3 f4 f5 f6)

private theorem r6_inv_hom (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.vcomp (r6Inv C f1 f2 f3 f4 f5 f6) (r6Hom C f1 f2 f3 f4 f5 f6) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0))))))) := by
  dsimp only [r6Inv, r6Hom]; rw [C.interchange, C.id_vcomp, r5_inv_hom, C.hcomp_id]

/-- General left-whiskering conjugation: strips a leading `S.id₂ [a]` for any path lengths. -/
private theorem r_conj_hcomp_id_left (C : Bicategory) {w0 w1 w2 : C.Obj}
    (a : C.Hom w1 w2) {p q : BicatPath1 C w0 w1} {fp fq : C.Hom w0 w1}
    (rH : C.Hom2 q.eval₁ fq) (rI : C.Hom2 fp p.eval₁)
    (X : (strictifyBicat C).Hom2 p q) :
    C.vcomp (C.hcomp (C.id₂ a) rH)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil)) X)
        (C.hcomp (C.id₂ a) rI)) =
      C.hcomp (C.id₂ a) (C.vcomp rH (C.vcomp X rI)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv]
  rw [C.triangle, bicat_triangle_inv_bin]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]

/-- Conjugating `lift32 C m` directly by `r2Hom`/`r3Inv` gives `m`. -/
private theorem r2_conj_lift32 (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ b1 (C.comp₁ b2 b3)) (C.comp₁ a1 a2)) :
    C.vcomp (r2Hom C a1 a2) (C.vcomp (lift32 C m) (r3Inv C b1 b2 b3)) = m := by
  dsimp only [lift32]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r2Hom C a1 a2), r2_hom_inv, C.id_vcomp, r3_hom_inv, C.vcomp_id]

/-- General right-whiskering conjugation of `S.hcomp (lift32 C m) (S.id₂ q)` for any right path `q`. -/
private theorem r_conj_hcomp_lift32_right (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    {s3 : C.Hom w4 w5} {s2 : C.Hom w3 w4} {s1 : C.Hom w1 w3}
    {t2 : C.Hom w2 w5} {t1 : C.Hom w1 w2}
    (m : C.Hom2 (C.comp₁ s3 (C.comp₁ s2 s1)) (C.comp₁ t2 t1))
    (q : BicatPath1 C w0 w1) (fq : C.Hom w0 w1)
    (rQ : C.Hom2 q.eval₁ fq) (rQInv : C.Hom2 fq q.eval₁)
    (hQ_hom_inv : C.vcomp rQ rQInv = C.id₂ fq)
    (hQ_inv_hom : C.vcomp rQInv rQ = C.id₂ q.eval₁) :
    C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ))
      (C.vcomp ((strictifyBicat C).hcomp (lift32 C m) ((strictifyBicat C).id₂ q))
        (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv)))) =
      C.vcomp (C.assocHom t2 t1 fq)
        (C.vcomp (C.hcomp m (C.id₂ fq))
          (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) fq)
            (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 fq)))) := by
  have hStepT : C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ))
      (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) q) =
      C.vcomp (C.assocHom t2 t1 fq) (C.hcomp (r2Hom C t2 t1) rQ) := by
    dsimp only [r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle t1 q.eval₁]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ t2) _), C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ t2) (C.rightUnitorHom t1) rQ
  have hStepS : C.vcomp (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQ)))
      (BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) q) =
      C.vcomp (C.hcomp (C.id₂ s3) (C.assocHom s2 s1 fq))
        (C.vcomp (C.assocHom s3 (C.comp₁ s2 s1) fq)
          (C.hcomp (r3Hom C s3 s2 s1) rQ)) := by
    dsimp only [r3Hom, BicatPath1.evalCompHom]
    rw [C.triangle s1 q.eval₁]
    have hInner : C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQ))
        (C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.rightUnitorHom s1) (C.id₂ q.eval₁)))
          (C.assocHom s2 (C.comp₁ s1 (C.id₁ w1)) q.eval₁)) =
        C.vcomp (C.assocHom s2 s1 fq) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) rQ) := by
      rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
      exact C.assoc_natural (C.id₂ s2) (C.rightUnitorHom s1) rQ
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ s3) _), C.interchange, C.id_vcomp]
    erw [hInner]
    have hSplit : C.hcomp (C.id₂ s3)
        (C.vcomp (C.assocHom s2 s1 fq) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) rQ)) =
        C.vcomp (C.hcomp (C.id₂ s3) (C.assocHom s2 s1 fq))
          (C.hcomp (C.id₂ s3) (C.hcomp (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) rQ)) := by
      rw [C.interchange, C.id_vcomp]
    rw [hSplit, C.vcomp_assoc]
    congr 1
    exact C.assoc_natural (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.rightUnitorHom s1)) rQ
  have hStepSInv : C.vcomp (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) q)
      (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv))) =
      C.vcomp (C.hcomp (r3Inv C s3 s2 s1) rQInv)
        (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) fq)
          (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 fq))) := by
    have hL : C.vcomp
        (C.vcomp (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQ)))
          (BicatPath1.evalCompHom C (.cons s3 (.cons s2 (.cons s1 .nil))) q))
        (C.vcomp (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) q)
          (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv)))) =
        C.id₂ (C.comp₁ s3 (C.comp₁ s2 (C.comp₁ s1 fq))) := by
      rw [C.vcomp_assoc, ← C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
          BicatPath1.evalComp_hom_inv, C.id_vcomp,
          C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
          hQ_hom_inv, C.hcomp_id, C.hcomp_id, C.hcomp_id]
    rw [hStepS] at hL
    have hPre := congrArg (fun w => C.vcomp
      (C.vcomp (C.hcomp (r3Inv C s3 s2 s1) rQInv)
        (C.vcomp (C.assocInv s3 (C.comp₁ s2 s1) fq)
          (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 fq)))) w) hL
    simp only [C.vcomp_assoc] at hPre
    rw [C.vcomp_id] at hPre
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ s3) (C.assocInv s2 s1 fq)), C.interchange, C.id_vcomp,
        C.assoc_inv_hom, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.assocInv s3 _ _), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (r3Inv C s3 s2 s1) _), C.interchange, r3_inv_hom,
        hQ_inv_hom, C.hcomp_id, C.id_vcomp] at hPre
    exact hPre
  change C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ))
    (C.vcomp
      (C.vcomp (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) q)
        (C.vcomp (C.hcomp (lift32 C m) (C.id₂ q.eval₁))
          (BicatPath1.evalCompInv C (.cons s3 (.cons s2 (.cons s1 .nil))) q)))
      (C.hcomp (C.id₂ s3) (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv)))) = _
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ)), hStepT, C.vcomp_assoc,
      hStepSInv]
  congr 1
  simp only [← C.vcomp_assoc]
  congr 2
  rw [C.interchange, C.interchange, C.vcomp_id, hQ_hom_inv]
  congr 1
  rw [C.vcomp_assoc]
  exact r2_conj_lift32 C m

/-- Pointwise formula for `cubeCompSwap` stripping its 2 `s2ModEq` wrappers via `subst`. -/
private theorem cubeCompSwap_app {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z)
    {a b c : Δ.Obj} (G : Diag1Cell Δ b c) (F : Diag1Cell Δ a b)
    (x : (Δ.K a z).Obj) :
    let K := Δ.K c z''
    let top := ((F.nat e').whiskerL (G.app z'')).whiskerR (Δ.D a e)
    let bot := ((G.nat e).whiskerR (F.app z)).whiskerL (Δ.D c e')
    HEq ((cubeCompSwap e' e G F).app x)
      (K.hcomp (K.id₂ (top.app x))
        (K.hcomp (((G.nat e').natInv ((F.nat e).app x)))
          (K.id₂ (bot.app x)))) := by
  let K := Δ.K c z''
  have hStrip2 : ∀ {X Y : K.Obj} {p0 p1 a0 a1 : K.Hom X Y}
      (m : K.Hom2 a1 a0)
      (mT : K.Hom2 a0 p0) (mS : K.Hom2 p1 a1)
      (eT : a0 = p0) (eS : p1 = a1),
      mT = K.eqToHom₂ eT → mS = K.eqToHom₂ eS →
      HEq (K.vcomp mT (K.vcomp m mS)) m := by
    intro X Y p0 p1 a0 a1 m mT mS eT eS hmT hmS
    subst hmT hmS; cases eT; cases eS
    rw [s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K, K.id_vcomp, K.vcomp_id]
  dsimp only [cubeCompSwap, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
    Strict2Mod.id, Strict2Mod.interInv]
  exact hStrip2 _ _ _ _ _ rfl rfl

/-- Pointwise formula for `cubeCompPhiComp` stripping all `s2ModEq` wrappers via `subst`. -/
private theorem cubeCompPhiComp_app {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b c : Δ.Obj} {G : Diag1Cell Δ b c} {F : Diag1Cell Δ a b}
    (φG : CubePhi (cubeCompSpec e' e e₁₂ σ) G)
    (φF : CubePhi (cubeCompSpec e' e e₁₂ σ) F)
    (x : (Δ.K a z).Obj)
    (hTop :
      (Δ.K c z'').comp₁
        ((G.app z'').mapHom ((((σ a).whiskerL (F.app z'')).vcomp ((cubeCompSpec e' e e₁₂ σ).nat₁ F)).app x))
        (((cubeCompSpec e' e e₁₂ σ).nat₁ G).app ((F.app z).mapObj x)) =
      (Δ.K c z'').comp₁
        (((σ a).whiskerL ((G.app z'').comp (F.app z''))).app x)
        ((Δ.K c z'').comp₁
          ((((cubeCompSpec e' e e₁₂ σ).nat₁ F).whiskerL (G.app z'')).app x)
          ((((cubeCompSpec e' e e₁₂ σ).nat₁ G).whiskerR (F.app z)).app x)))
    (hMid :
      (Δ.K c z'').comp₁
        (((cubeCompSpec e' e e₁₂ σ).nat₂ F).whiskerL (G.app z'') |>.app x)
        ((((σ b).whiskerL (G.app z'')).vcomp ((cubeCompSpec e' e e₁₂ σ).nat₁ G)).app ((F.app z).mapObj x)) =
      (Δ.K c z'').comp₁
        ((G.app z'').mapHom ((((cubeCompSpec e' e e₁₂ σ).nat₂ F).vcomp ((σ b).whiskerR (F.app z))).app x))
        (((cubeCompSpec e' e e₁₂ σ).nat₁ G).app ((F.app z).mapObj x))) :
    let K := Δ.K c z''
    let S := cubeCompSpec e' e e₁₂ σ
    HEq ((cubeCompPhiComp e' e e₁₂ σ φG φF).app x)
      (K.vcomp
        (K.hcomp (K.id₂ (((σ a).whiskerL ((G.app z'').comp (F.app z''))).app x))
          ((cubeCompSwap e' e G F).app x))
        (K.vcomp (K.eqToHom₂ hTop)
          (K.vcomp
            (K.hcomp ((G.app z'').mapHom2 (φF.app x)) (K.id₂ ((S.nat₁ G).app ((F.app z).mapObj x))))
            (K.vcomp (K.eqToHom₂ hMid)
              (K.hcomp (K.id₂ (((S.nat₂ F).whiskerL (G.app z'')).app x)) (φG.app ((F.app z).mapObj x))))))) := by
  let K := Δ.K c z''
  have hStrip7 : ∀ {X Y Z W : K.Obj} {p0 p7 : K.Hom X W}
      {a1 a2 b1 b2 : K.Hom Z W} {u : K.Hom X Z}
      {v : K.Hom Y W} {c1 c2 d1 d2 : K.Hom X Y}
      (α : K.Hom2 a1 a2) (β : K.Hom2 c1 c2)
      (m1 : K.Hom2 (K.comp₁ b2 u) p0) (m2 : K.Hom2 a2 b2) (m3 : K.Hom2 b1 a1)
      (m4 : K.Hom2 (K.comp₁ v d2) (K.comp₁ b1 u))
      (m5 : K.Hom2 c2 d2) (m6 : K.Hom2 d1 c1) (m7 : K.Hom2 p7 (K.comp₁ v d1))
      (e1 : K.comp₁ b2 u = p0) (e2 : a2 = b2) (e3 : b1 = a1) (e4 : K.comp₁ v d2 = K.comp₁ b1 u)
      (e5 : c2 = d2) (e6 : d1 = c1) (e7 : p7 = K.comp₁ v d1)
      (h1 : K.comp₁ a2 u = p0)
      (h2 : K.comp₁ v c2 = K.comp₁ a1 u),
      m1 = K.eqToHom₂ e1 → m2 = K.eqToHom₂ e2 → m3 = K.eqToHom₂ e3 →
      m4 = K.eqToHom₂ e4 → m5 = K.eqToHom₂ e5 → m6 = K.eqToHom₂ e6 → m7 = K.eqToHom₂ e7 →
      HEq (K.vcomp m1
        (K.vcomp (K.hcomp (K.vcomp m2 (K.vcomp α m3)) (K.id₂ u))
          (K.vcomp m4
            (K.vcomp (K.hcomp (K.id₂ v) (K.vcomp m5 (K.vcomp β m6))) m7))))
        (K.vcomp (K.eqToHom₂ h1)
          (K.vcomp (K.hcomp α (K.id₂ u)) (K.vcomp (K.eqToHom₂ h2) (K.hcomp (K.id₂ v) β)))) := by
    intro X Y Z W p0 p7 a1 a2 b1 b2 u v c1 c2 d1 d2 α β
      m1 m2 m3 m4 m5 m6 m7 e1 e2 e3 e4 e5 e6 e7 h1 h2
      hm1 hm2 hm3 hm4 hm5 hm6 hm7
    subst hm1 hm2 hm3 hm4 hm5 hm6 hm7
    cases e1; cases e2; cases e3; cases e5; cases e6; cases e7
    simp only [s2_eqToHom₂_eq_id_bin, K.id_vcomp, K.vcomp_id]
    exact HEq.rfl
  have hCongrV : ∀ {X Y : K.Obj} {p0 p1 p2 p2' : K.Hom X Y}
      (f : K.Hom2 p1 p0) (g : K.Hom2 p2 p1) (g' : K.Hom2 p2' p1),
      p2 = p2' → HEq g g' → HEq (K.vcomp f g) (K.vcomp f g') := by
    intro X Y p0 p1 p2 p2' f g g' hp hg
    subst hp; cases eq_of_heq hg; exact HEq.rfl
  dsimp only [cubeCompPhiComp, CubePhi, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp,
    Strict2Mod.id, Strict2Mod.whiskerL, Strict2Mod.whiskerR]
  refine hCongrV _ _ _ ?_ ?_
  · exact K.assoc₁ _ _ _
  · exact hStrip7 ((G.app z'').mapHom2 (φF.app x)) (φG.app ((F.app z).mapObj x))
      _ _ _ _ _ _ _
      (K.assoc₁ _ _ _) ((G.app z'').map_comp₁ _ _) (((G.app z'').map_comp₁ _ _).symm)
      (K.assoc₁ _ _ _).symm rfl rfl (K.assoc₁ _ _ _) hTop hMid
      rfl rfl rfl rfl rfl rfl rfl

/-- Pointwise evaluation of `cubeCompPhiComp` on `y₁ T f` and `y₁ T g` in `strictifyBicat (T.hom z'' c)`. -/
private theorem y1_nat_natInv_single (T : GPSTricategory) {z' z a b : T.Obj}
    (f : T.Hom₁ a b) (k : T.Hom₁ z' z) {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    ((y₁ T f).nat k).natInv (.cons α .nil) =
      lift2 (T.hom z' b) ((gpsAssocPsNat T z' z a b f k).natInv α) := by
  let B := T.hom z' b
  let S := strictifyBicat B
  have hInvHom : S.vcomp (lift2 B ((gpsAssocPsNat T z' z a b f k).natInv α))
      (lift2 B ((gpsAssocPsNat T z' z a b f k).natHom α)) =
      S.id₂ (.cons (T.assoc₂ f y k)
        (.cons (T.comp₂ (T.comp₂ (T.id₂ f) α) (T.id₂ k)) .nil)) := by
    change B.vcomp (lift2 B _) (lift2 B _) = B.id₂ _
    dsimp only [lift2]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp ((gpsAssocPsNat T z' z a b f k).natInv _) _), B.interchange,
        (gpsAssocPsNat T z' z a b f k).nat_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp,
        B.assoc_hom_inv]
  have h1 := ((y₁ T f).nat k).nat_hom_inv (.cons α .nil)
  have h2 := y1_nat_natHom_single T f k α
  have h0 : S.vcomp (S.vcomp (lift2 B ((gpsAssocPsNat T z' z a b f k).natInv α))
        (((y₁ T f).nat k).natHom (.cons α .nil)))
        (((y₁ T f).nat k).natInv (.cons α .nil)) =
      ((y₁ T f).nat k).natInv (.cons α .nil) := by
    rw [h2]; erw [hInvHom, S.id_vcomp]
  rw [← h0]; erw [S.vcomp_assoc, h1, S.vcomp_id]

set_option maxHeartbeats 400000 in
private theorem cubeCompPhiComp_y1_app (T : GPSTricategory) (z'' z' z : T.Obj) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z'' c
    let S := strictifyBicat B
    let e6 := T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.assoc₂ x k k'))
    let e5 := T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k')
    let e4 := T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k'
    let e3 := T.comp₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k)) (T.id₂ k')
    let e2 := T.comp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.id₂ k')
    let s_mid := T.comp₂ (T.id₂ f) (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))
    let a_mid := T.assoc₂ f (T.comp₁ (T.comp₁ g x) k) k'
    let natM_inv : T.Hom₃ (T.vcomp₂ s_mid a_mid) (T.vcomp₂ e4 e3) :=
      T.assocNatM f (T.assoc₂ g x k) k'
    let s2Inv : T.Hom₃
        (T.vcomp₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x (T.comp₁ k k')))
                  (T.comp₂ (T.id₂ f) (T.assoc₂ (T.comp₁ g x) k k')))
        (T.vcomp₂ e6 (T.vcomp₂ e5 s_mid)) :=
      B.vcomp (B.hcomp (B.id₂ e6)
          (T.comp2L_split f (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))
        (B.vcomp (T.comp2L_split f (T.comp₂ (T.id₂ g) (T.assoc₂ x k k'))
            (T.vcomp₂ (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))
          (B.vcomp (T.comp₃ (T.id₃ (T.id₂ f)) (T.pentInv g x k k'))
            (T.comp2L_merge f (T.assoc₂ g x (T.comp₁ k k')) (T.assoc₂ (T.comp₁ g x) k k'))))
    HEq ((cubeCompPhiComp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun d => gpsCompRCompStrict T z'' z' z d k' k)
        (G := y₁ T f) (F := y₁ T g)
        (gpsNatCompPhi_y1 T z'' z' z k' k f) (gpsNatCompPhi_y1 T z'' z' z k' k g)).app x)
    (S.vcomp
      (S.hcomp (S.id₂ (.cons e6 .nil))
        (S.hcomp (S.id₂ (.cons e5 .nil))
          (S.hcomp (lift2 B natM_inv) (S.id₂ (.cons e2 .nil)))) :
        S.Hom2
          (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 .nil)))))
          (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 .nil))))))
      (S.vcomp
        (S.hcomp (lift23 B s2Inv) (S.id₂ (.cons a_mid (.cons e2 .nil))) :
          S.Hom2
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x (T.comp₁ k k')))
              (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ (T.comp₁ g x) k k'))
                (.cons a_mid (.cons e2 .nil))))
            (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 .nil))))))
        (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x (T.comp₁ k k'))) .nil))
          (lift23 B (T.pentInv f (T.comp₁ g x) k k')) :
          S.Hom2
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x (T.comp₁ k k')))
              (.cons (T.assoc₂ f (T.comp₁ g x) (T.comp₁ k k'))
                (.cons (T.assoc₂ (T.comp₁ f (T.comp₁ g x)) k k') .nil)))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g x (T.comp₁ k k')))
              (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ (T.comp₁ g x) k k'))
                (.cons a_mid (.cons e2 .nil))))))) := by
  let B := T.hom z'' c
  let S := strictifyBicat B
  have hSwap :
      ((cubeCompSwap (Δ := gpsDiagData T) k' k (y₁ T f) (y₁ T g)).app x :
        S.Hom2
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k'))
            (.cons (T.comp₂ (T.id₂ f) (T.comp₂ (T.assoc₂ g x k) (T.id₂ k')))
              (.cons (T.assoc₂ f (T.comp₁ (T.comp₁ g x) k) k')
                (.cons (T.comp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.id₂ k')) .nil))))
          (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k'))
            (.cons (T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k')
              (.cons (T.comp₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k)) (T.id₂ k'))
                (.cons (T.comp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.id₂ k')) .nil))))) =
      S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k')) .nil))
        (S.hcomp (lift2 B (T.assocNatM f (T.assoc₂ g x k) k'))
          (S.id₂ (.cons (T.comp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.id₂ k')) .nil))) := by
    have h0 := eq_of_heq (cubeCompSwap_app (Δ := gpsDiagData T) k' k (y₁ T f) (y₁ T g) x)
    exact h0.trans (congrArg (S.hcomp (S.id₂ _)) (congrArg (fun w => S.hcomp w (S.id₂ _))
      (y1_nat_natInv_single T f k' (T.assoc₂ g x k))))
  have hHcompR : ∀ {X Y Z : S.Obj} {p1 p2 p1' p2' : S.Hom Y Z} {q q' : S.Hom X Y}
      {u : S.Hom2 p1 p2} {v : S.Hom2 p1' p2'},
      p1 = p1' → p2 = p2' → q = q' → HEq u v →
      HEq (S.hcomp u (S.id₂ q)) (S.hcomp v (S.id₂ q')) := by
    intro X Y Z p1 p2 p1' p2' q q' u v hp1 hp2 hq huv
    subst hp1; subst hp2; subst hq; cases huv; exact HEq.rfl
  have hHcompL : ∀ {X Y Z : S.Obj} {q q' : S.Hom Y Z} {p1 p2 p1' p2' : S.Hom X Y}
      {u : S.Hom2 p1 p2} {v : S.Hom2 p1' p2'},
      q = q' → p1 = p1' → p2 = p2' → HEq u v →
      HEq (S.hcomp (S.id₂ q) u) (S.hcomp (S.id₂ q') v) := by
    intro X Y Z q q' p1 p2 p1' p2' u v hq hp1 hp2 huv
    subst hq; subst hp1; subst hp2; cases huv; exact HEq.rfl
  have hStrip3 : ∀ {X Y : S.Obj} {p0 p1 p1b p2 p2b p3 p0' p1' p2' p3' : S.Hom X Y}
      {u1 : S.Hom2 p1 p0} {u2 : S.Hom2 p2 p1b} {u3 : S.Hom2 p3 p2b}
      {v1 : S.Hom2 p1' p0'} {v2 : S.Hom2 p2' p1'} {v3 : S.Hom2 p3' p2'}
      (eTop : p1b = p1) (eMid : p2b = p2),
      p0 = p0' → p1 = p1' → p2 = p2' → p3 = p3' →
      HEq u1 v1 → HEq u2 v2 → HEq u3 v3 →
      HEq (S.vcomp u1 (S.vcomp (S.eqToHom₂ eTop) (S.vcomp u2 (S.vcomp (S.eqToHom₂ eMid) u3))))
        (S.vcomp v1 (S.vcomp v2 v3)) := by
    intro X Y p0 p1 p1b p2 p2b p3 p0' p1' p2' p3' u1 u2 u3 v1 v2 v3 eTop eMid hp0 hp1 hp2 hp3 h1 h2 h3
    subst eTop eMid hp0 hp1 hp2 hp3
    rw [s2_eqToHom₂_eq_id_bin S, S.id_vcomp, s2_eqToHom₂_eq_id_bin S, S.id_vcomp]
    cases h1; cases h2; cases h3; exact HEq.rfl
  refine (cubeCompPhiComp_app (Δ := gpsDiagData T) k' k (T.comp₁ k k')
    (fun d => gpsCompRCompStrict T z'' z' z d k' k)
    (G := y₁ T f) (F := y₁ T g)
    (gpsNatCompPhi_y1 T z'' z' z k' k f) (gpsNatCompPhi_y1 T z'' z' z k' k g) x rfl rfl).trans ?_
  refine hStrip3 _ _ rfl rfl rfl rfl ?_ ?_ ?_
  · exact hHcompL rfl rfl rfl (heq_of_eq hSwap)
  · exact hHcompR rfl rfl rfl (heq_of_eq
      ((congrArg ((y₁ T f).app z'').mapHom2 (gpsNatCompPhi_y1_app T z'' z' z a b k' k g x)).trans
        (strictifyMap_lift23 (gpsCompL T z'' b c f) (T.pentInv g x k k'))))
  · exact hHcompL rfl rfl rfl (heq_of_eq (gpsNatCompPhi_y1_app T z'' z' z b c k' k f (T.comp₁ g x)))

private theorem binCompRaw_natComp_core (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b)
    (z'' z' z : T.Obj) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z'' c
    let S := strictifyBicat B
    let e1 := T.comp₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) (T.id₂ k')
    let e2 := T.comp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.id₂ k')
    let e3 := T.comp₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k)) (T.id₂ k')
    let e4 := T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k'
    let e5 := T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k')
    let e6 := T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.assoc₂ x k k'))
    let q1 := T.comp₂ (T.assoc₂ (T.comp₁ f g) x k) (T.id₂ k')
    let q2 := T.comp₂ (T.assoc₂ f g (T.comp₁ x k)) (T.id₂ k')
    let a1 := T.assoc₂ f g (T.comp₁ (T.comp₁ x k) k')
    let a2 := T.assoc₂ (T.comp₁ f g) (T.comp₁ x k) k'
    let t3 := T.assoc₂ f g (T.comp₁ x (T.comp₁ k k'))
    let t2 := T.assoc₂ (T.comp₁ f g) x (T.comp₁ k k')
    let t1 := T.assoc₂ (T.comp₁ (T.comp₁ f g) x) k k'
    let c1 := T.comp₂ (T.id₂ (T.comp₁ f g)) (T.assoc₂ x k k')
    let s_mid := T.comp₂ (T.id₂ f) (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))
    let a_mid := T.assoc₂ f (T.comp₁ (T.comp₁ g x) k) k'
    let b1 := T.comp₂ (T.id₂ f) (T.assoc₂ g x (T.comp₁ k k'))
    let b2 := T.comp₂ (T.id₂ f) (T.assoc₂ (T.comp₁ g x) k k')
    let d2 := T.assoc₂ f (T.comp₁ g x) (T.comp₁ k k')
    let d3 := T.assoc₂ (T.comp₁ f (T.comp₁ g x)) k k'
    let d4 := T.comp₂ (T.assoc₂ f g x) (T.id₂ (T.comp₁ k k'))
    let s1 : B.Hom2 (B.comp₁ e3 (B.comp₁ e2 e1)) (B.comp₁ q2 q1) :=
      B.vcomp (T.comp2R_split (T.assoc₂ f g (T.comp₁ x k)) (T.assoc₂ (T.comp₁ f g) x k) k')
        (B.vcomp (T.comp₃ (T.pentHom f g x k) (T.id₃ (T.id₂ k')))
          (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
              (T.vcomp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))) k')
            (B.hcomp (B.id₂ e3)
              (T.comp2R_merge (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) k'))))
    let s2Inv : B.Hom2 (B.comp₁ b1 b2) (B.comp₁ e6 (B.comp₁ e5 s_mid)) :=
      B.vcomp (B.hcomp (B.id₂ e6)
          (T.comp2L_split f (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))
        (B.vcomp (T.comp2L_split f (T.comp₂ (T.id₂ g) (T.assoc₂ x k k'))
            (T.vcomp₂ (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))
          (B.vcomp (T.comp₃ (T.id₃ (T.id₂ f)) (T.pentInv g x k k'))
            (T.comp2L_merge f (T.assoc₂ g x (T.comp₁ k k')) (T.assoc₂ (T.comp₁ g x) k k'))))
    let phi2 : S.Hom2 (.cons b1 (.cons d2 (.cons d3 .nil)))
        (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 .nil))))) :=
      S.vcomp
        (S.hcomp (S.id₂ (.cons e6 .nil))
          (S.hcomp (S.id₂ (.cons e5 .nil))
            (S.hcomp (lift2 B (T.assocNatM f (T.assoc₂ g x k) k')) (S.id₂ (.cons e2 .nil)))) :
          S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 .nil)))))
            (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 .nil))))))
        (S.vcomp
          (S.hcomp (lift23 B s2Inv) (S.id₂ (.cons a_mid (.cons e2 .nil))) :
            S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 .nil))))
              (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 .nil))))))
          (S.hcomp (S.id₂ (.cons b1 .nil)) (lift23 B (T.pentInv f (T.comp₁ g x) k k')) :
            S.Hom2 (.cons b1 (.cons d2 (.cons d3 .nil)))
              (.cons b1 (.cons b2 (.cons a_mid (.cons e2 .nil))))))
    let m1 : S.Hom2 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil)))))
        (.cons a1 (.cons a2 (.cons q1 .nil))) :=
      S.vcomp
        (S.hcomp (lift32 B (T.pentHom f g (T.comp₁ x k) k')) (S.id₂ (.cons q1 .nil)) :
          S.Hom2 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil))))
            (.cons a1 (.cons a2 (.cons q1 .nil))))
        (S.hcomp (S.id₂ (.cons e5 (.cons e4 .nil))) (lift32 B s1) :
          S.Hom2 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil)))))
            (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil)))))
    (S.vcomp
      (S.hcomp (S.id₂ (.cons e6 .nil)) m1 :
        S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
          (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))))
      (S.hcomp phi2 (S.id₂ (.cons e1 .nil)) :
        S.Hom2 (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil))))
          (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil)))))))) =
    S.vcomp
      (S.hcomp (lift2 B ((gpsBinAssocPsNat T z'' f g).natHom (T.assoc₂ x k k')))
        (S.id₂ (.cons a2 (.cons q1 .nil))) :
        S.Hom2 (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil))))
          (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))))
      (S.vcomp
        (S.hcomp (S.id₂ (.cons t3 .nil)) (lift23 B (T.pentInv (T.comp₁ f g) x k k')) :
          S.Hom2 (.cons t3 (.cons t2 (.cons t1 .nil)))
            (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil)))))
        (S.vcomp
          (S.hcomp (lift32 B (T.pentHom f g x (T.comp₁ k k'))) (S.id₂ (.cons t1 .nil)) :
            S.Hom2 (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil))))
              (.cons t3 (.cons t2 (.cons t1 .nil))))
          (S.hcomp (S.id₂ (.cons b1 (.cons d2 .nil)))
            (lift2 B ((gpsCompRComp T z'' z' z c k' k).natHom (T.assoc₂ f g x))) :
            S.Hom2 (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil))))
              (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil))))))) := by
  let B := T.hom z'' c
  let S := strictifyBicat B
  let e1 := T.comp₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) (T.id₂ k')
  let e2 := T.comp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.id₂ k')
  let e3 := T.comp₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k)) (T.id₂ k')
  let e4 := T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k'
  let e5 := T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k')
  let e6 := T.comp₂ (T.id₂ f) (T.comp₂ (T.id₂ g) (T.assoc₂ x k k'))
  let q1 := T.comp₂ (T.assoc₂ (T.comp₁ f g) x k) (T.id₂ k')
  let q2 := T.comp₂ (T.assoc₂ f g (T.comp₁ x k)) (T.id₂ k')
  let a1 := T.assoc₂ f g (T.comp₁ (T.comp₁ x k) k')
  let a2 := T.assoc₂ (T.comp₁ f g) (T.comp₁ x k) k'
  let t3 := T.assoc₂ f g (T.comp₁ x (T.comp₁ k k'))
  let t2 := T.assoc₂ (T.comp₁ f g) x (T.comp₁ k k')
  let t1 := T.assoc₂ (T.comp₁ (T.comp₁ f g) x) k k'
  let c1 := T.comp₂ (T.id₂ (T.comp₁ f g)) (T.assoc₂ x k k')
  let s_mid := T.comp₂ (T.id₂ f) (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))
  let a_mid := T.assoc₂ f (T.comp₁ (T.comp₁ g x) k) k'
  let b1 := T.comp₂ (T.id₂ f) (T.assoc₂ g x (T.comp₁ k k'))
  let b2 := T.comp₂ (T.id₂ f) (T.assoc₂ (T.comp₁ g x) k k')
  let d2 := T.assoc₂ f (T.comp₁ g x) (T.comp₁ k k')
  let d3 := T.assoc₂ (T.comp₁ f (T.comp₁ g x)) k k'
  let d4 := T.comp₂ (T.assoc₂ f g x) (T.id₂ (T.comp₁ k k'))
  let s1 : B.Hom2 (B.comp₁ e3 (B.comp₁ e2 e1)) (B.comp₁ q2 q1) :=
    B.vcomp (T.comp2R_split (T.assoc₂ f g (T.comp₁ x k)) (T.assoc₂ (T.comp₁ f g) x k) k')
      (B.vcomp (T.comp₃ (T.pentHom f g x k) (T.id₃ (T.id₂ k')))
        (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
            (T.vcomp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))) k')
          (B.hcomp (B.id₂ e3)
            (T.comp2R_merge (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) k'))))
  let s2 : B.Hom2 (B.comp₁ e6 (B.comp₁ e5 s_mid)) (B.comp₁ b1 b2) :=
    B.vcomp (T.comp2L_split f (T.assoc₂ g x (T.comp₁ k k')) (T.assoc₂ (T.comp₁ g x) k k'))
      (B.vcomp (T.comp₃ (T.id₃ (T.id₂ f)) (T.pentHom g x k k'))
        (B.vcomp (T.comp2L_merge f (T.comp₂ (T.id₂ g) (T.assoc₂ x k k'))
            (T.vcomp₂ (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))
          (B.hcomp (B.id₂ e6)
            (T.comp2L_merge f (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))))
  let s2Inv : B.Hom2 (B.comp₁ b1 b2) (B.comp₁ e6 (B.comp₁ e5 s_mid)) :=
    B.vcomp (B.hcomp (B.id₂ e6)
        (T.comp2L_split f (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))
      (B.vcomp (T.comp2L_split f (T.comp₂ (T.id₂ g) (T.assoc₂ x k k'))
          (T.vcomp₂ (T.assoc₂ g (T.comp₁ x k) k') (T.comp₂ (T.assoc₂ g x k) (T.id₂ k'))))
        (B.vcomp (T.comp₃ (T.id₃ (T.id₂ f)) (T.pentInv g x k k'))
          (T.comp2L_merge f (T.assoc₂ g x (T.comp₁ k k')) (T.assoc₂ (T.comp₁ g x) k k'))))
  have hs2_hom_inv : B.vcomp s2 s2Inv = B.id₂ (B.comp₁ b1 b2) := by
    let P := gpsCompL T z'' b c f
    have hPent : B.vcomp (P.mapHom2 (T.pentHom g x k k')) (P.mapHom2 (T.pentInv g x k k')) =
        B.id₂ (P.mapHom ((T.hom z'' b).comp₁ (T.assoc₂ g x (T.comp₁ k k')) (T.assoc₂ (T.comp₁ g x) k k'))) := by
      rw [← P.map_vcomp]
      exact (congrArg P.mapHom2 (T.pent_hom_inv g x k k')).trans (P.map_id₂ _)
    change B.vcomp
        (B.vcomp (P.mapCompInv _ _)
          (B.vcomp (P.mapHom2 (T.pentHom g x k k'))
            (B.vcomp (P.mapCompHom _ _) (B.hcomp (B.id₂ e6) (P.mapCompHom _ _)))))
        (B.vcomp (B.hcomp (B.id₂ e6) (P.mapCompInv _ _))
          (B.vcomp (P.mapCompInv _ _)
            (B.vcomp (P.mapHom2 (T.pentInv g x k k')) (P.mapCompHom _ _)))) = _
    simp only [B.vcomp_assoc]
    erw [← B.vcomp_assoc (B.hcomp (B.id₂ e6) (P.mapCompHom _ _)), B.interchange, B.id_vcomp,
         P.mapComp_hom_inv, B.hcomp_id, B.id_vcomp,
         ← B.vcomp_assoc (P.mapCompHom _ _), P.mapComp_hom_inv, B.id_vcomp,
         ← B.vcomp_assoc (P.mapHom2 (T.pentHom g x k k')), hPent, B.id_vcomp,
         P.mapComp_inv_hom]
    rfl
  let natM : B.Hom2 (B.comp₁ e4 e3) (B.comp₁ s_mid a_mid) :=
    (T.assoc z'' z' b c).toFun.natHom
      (a := ((f, T.comp₁ (T.comp₁ g x) k), k'))
      (b := ((f, T.comp₁ g (T.comp₁ x k)), k'))
      ((T.id₂ f, T.assoc₂ g x k), T.id₂ k')
  let natL_fwd : B.Hom2 (B.comp₁ d3 e1) (B.comp₁ d4 t1) :=
    (gpsCompRComp T z'' z' z c k' k).natHom (T.assoc₂ f g x)
  let P1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
      (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil))))) :=
    S.hcomp (S.id₂ (.cons e6 .nil))
      (S.hcomp (S.id₂ (.cons e5 .nil))
        (S.hcomp (S.id₂ (.cons e4 .nil)) (lift32 B s1)))
  let P2 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil)))))
      (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))) :=
    S.hcomp (S.id₂ (.cons e6 .nil))
      (S.hcomp (lift32 B (T.pentHom f g (T.comp₁ x k) k')) (S.id₂ (.cons q1 .nil)))
  let P3 : S.Hom2 (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil))))
      (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil)))) :=
    S.hcomp (lift2 B (T.assocNatR f g (T.assoc₂ x k k'))) (S.id₂ (.cons a2 (.cons q1 .nil)))
  let P4 : S.Hom2 (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil))))
      (.cons t3 (.cons t2 (.cons t1 .nil))) :=
    S.hcomp (S.id₂ (.cons t3 .nil)) (lift32 B (T.pentHom (T.comp₁ f g) x k k'))
  let R1 : S.Hom2 (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))))
      (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil)))))) :=
    S.hcomp (S.id₂ (.cons e6 .nil))
      (S.hcomp (S.id₂ (.cons e5 .nil))
        (S.hcomp (lift2 B natM) (S.id₂ (.cons e2 (.cons e1 .nil)))))
  let R2 : S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))))
      (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) :=
    S.hcomp (lift32 B s2) (S.id₂ (.cons a_mid (.cons e2 (.cons e1 .nil))))
  let R3 : S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))))
      (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1 .nil))
      (S.hcomp (lift32 B (T.pentHom f (T.comp₁ g x) k k')) (S.id₂ (.cons e1 .nil)))
  let R4 : S.Hom2 (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil))))
      (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil)))) :=
    S.hcomp (S.id₂ (.cons b1 .nil))
      (S.hcomp (S.id₂ (.cons d2 .nil)) (lift2 B natL_fwd))
  let R5 : S.Hom2 (.cons b1 (.cons d2 (.cons d4 (.cons t1 .nil))))
      (.cons t3 (.cons t2 (.cons t1 .nil))) :=
    S.hcomp (lift32 B (T.pentHom f g x (T.comp₁ k k'))) (S.id₂ (.cons t1 .nil))
  have hLHS_conj :
      B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
      T.ta1LHS f g x k k' := by
    have hp4 := r4_conj_hcomp_id_lift32 B t3 (T.pentHom (T.comp₁ f g) x k k')
    have hp3 := r4_conj_hcomp_lift2_id2 B a2 q1 (T.assocNatR f g (T.assoc₂ x k k'))
    have hp2 : B.vcomp (r4Hom B e6 a1 a2 q1) (B.vcomp P2 (r5Inv B e6 e5 e4 q2 q1)) =
        B.hcomp (B.id₂ e6)
          (B.vcomp (B.assocHom a1 a2 q1)
            (B.vcomp (B.hcomp (T.pentHom f g (T.comp₁ x k) k') (B.id₂ q1))
              (B.vcomp (B.assocInv e5 (B.comp₁ e4 q2) q1)
                (B.hcomp (B.id₂ e5) (B.assocInv e4 q2 q1))))) := by
      dsimp only [P2, r4Hom, r5Inv]
      rw [r_conj_hcomp_id_left B e6 (p := .cons e5 (.cons e4 (.cons q2 (.cons q1 .nil))))
          (q := .cons a1 (.cons a2 (.cons q1 .nil))) (r3Hom B a1 a2 q1) (r4Inv B e5 e4 q2 q1)]
      rw [r3_conj_hcomp_lift32_id B (T.pentHom f g (T.comp₁ x k) k') q1]
    have hp1 : B.vcomp (r5Hom B e6 e5 e4 q2 q1) (B.vcomp P1 (r6Inv B e6 e5 e4 e3 e2 e1)) =
        B.hcomp (B.id₂ e6) (B.hcomp (B.id₂ e5) (B.hcomp (B.id₂ e4) s1)) := by
      dsimp only [P1, r5Hom, r6Inv]
      rw [r_conj_hcomp_id_left B e6
          (p := .cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil)))))
          (q := .cons e5 (.cons e4 (.cons q2 (.cons q1 .nil))))
          (r4Hom B e5 e4 q2 q1) (r5Inv B e5 e4 e3 e2 e1)]
      change B.hcomp (B.id₂ e6)
          (B.vcomp (B.hcomp (B.id₂ e5) (r3Hom B e4 q2 q1))
            (B.vcomp (S.hcomp (S.id₂ (.cons e5 .nil))
                (S.hcomp (S.id₂ (.cons e4 .nil)) (lift32 B s1)))
              (B.hcomp (B.id₂ e5) (r4Inv B e4 e3 e2 e1)))) = _
      rw [r_conj_hcomp_id_left B e5
          (p := .cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))
          (q := .cons e4 (.cons q2 (.cons q1 .nil)))
          (r3Hom B e4 q2 q1) (r4Inv B e4 e3 e2 e1)]
      change B.hcomp (B.id₂ e6) (B.hcomp (B.id₂ e5)
          (B.vcomp (B.hcomp (B.id₂ e4) (r2Hom B q2 q1))
            (B.vcomp (S.hcomp (S.id₂ (.cons e4 .nil)) (lift32 B s1))
              (B.hcomp (B.id₂ e4) (r3Inv B e3 e2 e1))))) = _
      rw [r_conj_hcomp_id_left B e4
          (p := .cons e3 (.cons e2 (.cons e1 .nil)))
          (q := .cons q2 (.cons q1 .nil))
          (r2Hom B q2 q1) (r3Inv B e3 e2 e1),
          r2_conj_lift32 B s1]
    change B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (B.vcomp P4 (B.vcomp P3 (B.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) = _
    have hFactor :
        B.vcomp (r3Hom B t3 t2 t1)
          (B.vcomp (B.vcomp P4 (B.vcomp P3 (B.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
        B.vcomp (B.vcomp (r3Hom B t3 t2 t1) (B.vcomp P4 (r4Inv B t3 c1 a2 q1)))
          (B.vcomp (B.vcomp (r4Hom B t3 c1 a2 q1) (B.vcomp P3 (r4Inv B e6 a1 a2 q1)))
            (B.vcomp (B.vcomp (r4Hom B e6 a1 a2 q1) (B.vcomp P2 (r5Inv B e6 e5 e4 q2 q1)))
              (B.vcomp (r5Hom B e6 e5 e4 q2 q1) (B.vcomp P1 (r6Inv B e6 e5 e4 e3 e2 e1))))) := by
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r4Inv B t3 c1 a2 q1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r4Inv B e6 a1 a2 q1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r5Inv B e6 e5 e4 q2 q1), r5_inv_hom, B.id_vcomp]
    rw [hFactor, hp4, hp3, hp2, hp1]
    dsimp only [GPSTricategoryPre.ta1LHS]
    have hTassoc : ∀ {x y : T.Hom₁ z'' c} {p q r s : T.Hom₂ x y}
        (α : T.Hom₃ r s) (β : T.Hom₃ q r) (γ : T.Hom₃ p q),
        T.vcomp₃ (T.vcomp₃ α β) γ = T.vcomp₃ α (T.vcomp₃ β γ) := fun α β γ => B.vcomp_assoc α β γ
    simp only [B.vcomp_assoc, hTassoc]
    refine congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_)))
    rw [B.interchange, B.id_vcomp]
    have hR :
        B.vcomp (B.hcomp (B.id₂ e6) (B.assocHom a1 a2 q1))
          (B.vcomp (B.hcomp (B.id₂ e6) (B.hcomp (T.pentHom f g (T.comp₁ x k) k') (B.id₂ q1)))
            (B.vcomp (B.hcomp (B.id₂ e6) (B.vcomp (B.assocInv e5 (B.comp₁ e4 q2) q1) (B.hcomp (B.id₂ e5) (B.assocInv e4 q2 q1))))
              (B.hcomp (B.id₂ e6) (B.hcomp (B.id₂ e5) (B.hcomp (B.id₂ e4) s1))))) =
        B.hcomp (B.id₂ e6)
          (B.vcomp (B.assocHom a1 a2 q1)
            (B.vcomp (B.hcomp (T.pentHom f g (T.comp₁ x k) k') (B.id₂ q1))
              (B.vcomp (B.assocInv e5 (B.comp₁ e4 q2) q1)
                (B.vcomp (B.hcomp (B.id₂ e5) (B.assocInv e4 q2 q1))
                  (B.hcomp (B.id₂ e5) (B.hcomp (B.id₂ e4) s1)))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
      simp only [B.vcomp_assoc]
    simp only [B.vcomp_assoc]
    exact hR.symm
  have hRHS_conj :
      B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
      T.ta1RHS f g x k k' := by
    have hr5 := r3_conj_hcomp_lift32_id B (T.pentHom f g x (T.comp₁ k k')) t1
    have hr4 : B.vcomp (r4Hom B b1 d2 d4 t1) (B.vcomp R4 (r4Inv B b1 d2 d3 e1)) =
        B.hcomp (B.id₂ b1) (B.hcomp (B.id₂ d2) natL_fwd) := by
      dsimp only [R4, r4Hom, r4Inv]
      rw [r_conj_hcomp_id_left B b1 (p := .cons d2 (.cons d3 (.cons e1 .nil)))
          (q := .cons d2 (.cons d4 (.cons t1 .nil)))
          (r3Hom B d2 d4 t1) (r3Inv B d2 d3 e1)]
      change B.hcomp (B.id₂ b1)
          (B.vcomp (B.hcomp (B.id₂ d2) (r2Hom B d4 t1))
            (B.vcomp (S.hcomp (S.id₂ (.cons d2 .nil)) (lift2 B natL_fwd))
              (B.hcomp (B.id₂ d2) (r2Inv B d3 e1)))) = _
      rw [r_conj_hcomp_id_left B d2 (p := .cons d3 (.cons e1 .nil)) (q := .cons d4 (.cons t1 .nil))
          (r2Hom B d4 t1) (r2Inv B d3 e1),
          r2_conj_lift2 B natL_fwd]
    have hr3 : B.vcomp (r4Hom B b1 d2 d3 e1) (B.vcomp R3 (r5Inv B b1 b2 a_mid e2 e1)) =
        B.hcomp (B.id₂ b1)
          (B.vcomp (B.assocHom d2 d3 e1)
            (B.vcomp (B.hcomp (T.pentHom f (T.comp₁ g x) k k') (B.id₂ e1))
              (B.vcomp (B.assocInv b2 (B.comp₁ a_mid e2) e1)
                (B.hcomp (B.id₂ b2) (B.assocInv a_mid e2 e1))))) := by
      dsimp only [R3, r4Hom, r5Inv]
      rw [r_conj_hcomp_id_left B b1 (p := .cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))
          (q := .cons d2 (.cons d3 (.cons e1 .nil))) (r3Hom B d2 d3 e1) (r4Inv B b2 a_mid e2 e1)]
      rw [r3_conj_hcomp_lift32_id B (T.pentHom f (T.comp₁ g x) k k') e1]
    have hr2 : B.vcomp (r5Hom B b1 b2 a_mid e2 e1) (B.vcomp R2 (r6Inv B e6 e5 s_mid a_mid e2 e1)) =
        B.vcomp (B.assocHom b1 b2 (B.comp₁ a_mid (B.comp₁ e2 e1)))
          (B.vcomp (B.hcomp s2 (B.id₂ (B.comp₁ a_mid (B.comp₁ e2 e1))))
            (B.vcomp (B.assocInv e6 (B.comp₁ e5 s_mid) (B.comp₁ a_mid (B.comp₁ e2 e1)))
              (B.hcomp (B.id₂ e6) (B.assocInv e5 s_mid (B.comp₁ a_mid (B.comp₁ e2 e1)))))) := by
      dsimp only [R2, r5Hom, r4Hom, r6Inv, r5Inv, r4Inv]
      exact r_conj_hcomp_lift32_right B s2 (.cons a_mid (.cons e2 (.cons e1 .nil)))
        (B.comp₁ a_mid (B.comp₁ e2 e1))
        (r3Hom B a_mid e2 e1) (r3Inv B a_mid e2 e1)
        (r3_hom_inv B a_mid e2 e1) (r3_inv_hom B a_mid e2 e1)
    have hr1 : B.vcomp (r6Hom B e6 e5 s_mid a_mid e2 e1) (B.vcomp R1 (r6Inv B e6 e5 e4 e3 e2 e1)) =
        B.hcomp (B.id₂ e6) (B.hcomp (B.id₂ e5)
          (B.vcomp (B.assocHom s_mid a_mid (B.comp₁ e2 e1))
            (B.vcomp (B.hcomp natM (B.id₂ (B.comp₁ e2 e1)))
              (B.assocInv e4 e3 (B.comp₁ e2 e1))))) := by
      dsimp only [R1, r6Hom, r5Hom, r6Inv, r5Inv]
      rw [r_conj_hcomp_id_left B e6 (p := .cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil)))))
          (q := .cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))),
          r_conj_hcomp_id_left B e5 (p := .cons e4 (.cons e3 (.cons e2 (.cons e1 .nil))))
          (q := .cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))
          (r4Hom B s_mid a_mid e2 e1) (r4Inv B e4 e3 e2 e1)]
      rw [r4_conj_hcomp_lift2_id2 B e2 e1 natM]
    change B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (B.vcomp R5 (B.vcomp R4 (B.vcomp R3 (B.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) = _
    have hFactor :
        B.vcomp (r3Hom B t3 t2 t1)
          (B.vcomp (B.vcomp R5 (B.vcomp R4 (B.vcomp R3 (B.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
        B.vcomp (B.vcomp (r3Hom B t3 t2 t1) (B.vcomp R5 (r4Inv B b1 d2 d4 t1)))
          (B.vcomp (B.vcomp (r4Hom B b1 d2 d4 t1) (B.vcomp R4 (r4Inv B b1 d2 d3 e1)))
            (B.vcomp (B.vcomp (r4Hom B b1 d2 d3 e1) (B.vcomp R3 (r5Inv B b1 b2 a_mid e2 e1)))
              (B.vcomp (B.vcomp (r5Hom B b1 b2 a_mid e2 e1) (B.vcomp R2 (r6Inv B e6 e5 s_mid a_mid e2 e1)))
                (B.vcomp (r6Hom B e6 e5 s_mid a_mid e2 e1) (B.vcomp R1 (r6Inv B e6 e5 e4 e3 e2 e1)))))) := by
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (r4Inv B b1 d2 d4 t1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r4Inv B b1 d2 d3 e1), r4_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r5Inv B b1 b2 a_mid e2 e1), r5_inv_hom, B.id_vcomp,
          ← B.vcomp_assoc (r6Inv B e6 e5 s_mid a_mid e2 e1), r6_inv_hom, B.id_vcomp]
    rw [hFactor, hr5, hr4, hr3, hr2, hr1]
    dsimp only [GPSTricategoryPre.ta1RHS]
    have hDropId : ∀ {x y : T.Hom₁ z'' c} {p q : T.Hom₂ x y} (α : T.Hom₃ p q),
        T.vcomp₃ α (T.id₃ p) = α := fun α => B.vcomp_id α
    have hTassoc : ∀ {x y : T.Hom₁ z'' c} {p q r s : T.Hom₂ x y}
        (α : T.Hom₃ r s) (β : T.Hom₃ q r) (γ : T.Hom₃ p q),
        T.vcomp₃ (T.vcomp₃ α β) γ = T.vcomp₃ α (T.vcomp₃ β γ) := fun α β γ => B.vcomp_assoc α β γ
    rw [hDropId]
    simp only [B.vcomp_assoc, hTassoc]
    have hSplit3 :
        B.vcomp (B.hcomp (B.id₂ b1) (B.assocHom d2 d3 e1))
          (B.vcomp (B.hcomp (B.id₂ b1) (B.hcomp (T.pentHom f (T.comp₁ g x) k k') (B.id₂ e1)))
            (B.hcomp (B.id₂ b1) (B.vcomp (B.assocInv b2 (B.comp₁ a_mid e2) e1) (B.hcomp (B.id₂ b2) (B.assocInv a_mid e2 e1))))) =
        B.hcomp (B.id₂ b1)
          (B.vcomp (B.assocHom d2 d3 e1)
            (B.vcomp (B.hcomp (T.pentHom f (T.comp₁ g x) k k') (B.id₂ e1))
              (B.vcomp (B.assocInv b2 (B.comp₁ a_mid e2) e1) (B.hcomp (B.id₂ b2) (B.assocInv a_mid e2 e1))))) := by
      rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [← hSplit3]
    simp only [B.vcomp_assoc]
    refine congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _)
      (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _)
        (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_))))))))))
    rw [B.interchange, B.id_vcomp]
  have hS_eq : S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1)) =
      S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1))) := by
    have h0 : B.vcomp (r3Hom B t3 t2 t1)
        (B.vcomp (S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1))) (r6Inv B e6 e5 e4 e3 e2 e1)) =
        B.vcomp (r3Hom B t3 t2 t1)
          (B.vcomp (S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)))) (r6Inv B e6 e5 e4 e3 e2 e1)) :=
      hLHS_conj.trans ((T.ta1_K5 f g x k k').trans hRHS_conj.symm)
    have h1 := congrArg (fun w => B.vcomp (r3Inv B t3 t2 t1)
      (B.vcomp w (r6Hom B e6 e5 e4 e3 e2 e1))) h0
    simp only [B.vcomp_assoc] at h1
    rw [← B.vcomp_assoc (r3Inv B t3 t2 t1), r3_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (r3Inv B t3 t2 t1), r3_inv_hom, B.id_vcomp,
        r6_inv_hom, B.vcomp_id, B.vcomp_id] at h1
    exact h1
  let P3Inv : S.Hom2 (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil))))
      (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))) :=
    S.hcomp (lift2 B ((gpsBinAssocPsNat T z'' f g).natHom (T.assoc₂ x k k')))
      (S.id₂ (.cons a2 (.cons q1 .nil)))
  let P4Inv : S.Hom2 (.cons t3 (.cons t2 (.cons t1 .nil)))
      (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil)))) :=
    S.hcomp (S.id₂ (.cons t3 .nil)) (lift23 B (T.pentInv (T.comp₁ f g) x k k'))
  let R1Inv : S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil))))))
      (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil)))))) :=
    S.hcomp (S.id₂ (.cons e6 .nil))
      (S.hcomp (S.id₂ (.cons e5 .nil))
        (S.hcomp (lift2 B (T.assocNatM f (T.assoc₂ g x k) k')) (S.id₂ (.cons e2 (.cons e1 .nil)))))
  let R2Inv : S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil)))))
      (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil)))))) :=
    S.hcomp (lift23 B s2Inv) (S.id₂ (.cons a_mid (.cons e2 (.cons e1 .nil))))
  let R3Inv : S.Hom2 (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil))))
      (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) :=
    S.hcomp (S.id₂ (.cons b1 .nil))
      (S.hcomp (lift23 B (T.pentInv f (T.comp₁ g x) k k')) (S.id₂ (.cons e1 .nil)))
  have hP3_inv : S.vcomp P3Inv P3 = S.id₂ (.cons e6 (.cons a1 (.cons a2 (.cons q1 .nil)))) := by
    dsimp only [P3Inv, P3]
    erw [S.interchange, S.id_vcomp]
    have hL : S.vcomp (lift2 B ((gpsBinAssocPsNat T z'' f g).natHom (T.assoc₂ x k k')))
        (lift2 B (T.assocNatR f g (T.assoc₂ x k k'))) = S.id₂ _ := by
      change B.vcomp (lift2 B _) (lift2 B _) = B.id₂ _
      dsimp only [lift2]
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp]
      erw [← B.vcomp_assoc (B.hcomp ((gpsBinAssocPsNat T z'' f g).natHom (T.assoc₂ x k k')) _),
           B.interchange, (gpsBinAssocPsNat T z'' f g).nat_hom_inv (T.assoc₂ x k k'),
           B.id_vcomp, B.hcomp_id, B.id_vcomp, B.assoc_hom_inv]
    erw [hL, S.hcomp_id]
  have hP4_inv : S.vcomp P4Inv P4 = S.id₂ (.cons t3 (.cons c1 (.cons a2 (.cons q1 .nil)))) := by
    dsimp only [P4Inv, P4]
    rw [S.interchange, S.id_vcomp,
        lift23_lift32 B (T.pentHom (T.comp₁ f g) x k k') (T.pentInv (T.comp₁ f g) x k k')
          (T.pent_inv_hom (T.comp₁ f g) x k k'), S.hcomp_id]
  have hR1_inv : S.vcomp R1 R1Inv = S.id₂ (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 (.cons e1 .nil)))))) := by
    dsimp only [R1, R1Inv]
    rw [S.interchange, S.id_vcomp, S.interchange, S.id_vcomp, S.interchange, S.id_vcomp]
    have hL : S.vcomp (lift2 B natM) (lift2 B (T.assocNatM f (T.assoc₂ g x k) k')) = S.id₂ _ := by
      change B.vcomp (lift2 B _) (lift2 B _) = B.id₂ _
      dsimp only [lift2]
      simp only [B.vcomp_assoc]
      rw [← B.vcomp_assoc (B.assocInv _ _ _), B.assoc_inv_hom, B.id_vcomp]
      erw [← B.vcomp_assoc (B.hcomp natM _), B.interchange,
           (T.assoc z'' z' b c).toFun.nat_hom_inv
             (a := ((f, T.comp₁ (T.comp₁ g x) k), k'))
             (b := ((f, T.comp₁ g (T.comp₁ x k)), k'))
             ((T.id₂ f, T.assoc₂ g x k), T.id₂ k'),
           B.id_vcomp, B.hcomp_id, B.id_vcomp, B.assoc_hom_inv]
    rw [hL, S.hcomp_id, S.hcomp_id, S.hcomp_id]
  have hR2_inv : S.vcomp R2 R2Inv = S.id₂ (.cons b1 (.cons b2 (.cons a_mid (.cons e2 (.cons e1 .nil))))) := by
    dsimp only [R2, R2Inv]
    rw [S.interchange, S.id_vcomp, lift32_lift23 B s2 s2Inv hs2_hom_inv, S.hcomp_id]
  have hR3_inv : S.vcomp R3 R3Inv = S.id₂ (.cons b1 (.cons d2 (.cons d3 (.cons e1 .nil)))) := by
    dsimp only [R3, R3Inv]
    rw [S.interchange, S.id_vcomp, S.interchange, S.id_vcomp,
        lift32_lift23 B (T.pentHom f (T.comp₁ g x) k k') (T.pentInv f (T.comp₁ g x) k k')
          (T.pent_hom_inv f (T.comp₁ g x) k k'), S.hcomp_id, S.hcomp_id]
  have hRearr : S.vcomp (S.vcomp P2 P1) (S.vcomp R1Inv (S.vcomp R2Inv R3Inv)) =
      S.vcomp P3Inv (S.vcomp P4Inv (S.vcomp R5 R4)) := by
    have h0 := congrArg (fun w => S.vcomp (S.vcomp P3Inv P4Inv)
      (S.vcomp w (S.vcomp R1Inv (S.vcomp R2Inv R3Inv)))) hS_eq
    have hL : S.vcomp (S.vcomp P3Inv P4Inv)
        (S.vcomp (S.vcomp P4 (S.vcomp P3 (S.vcomp P2 P1))) (S.vcomp R1Inv (S.vcomp R2Inv R3Inv))) =
        S.vcomp (S.vcomp P2 P1) (S.vcomp R1Inv (S.vcomp R2Inv R3Inv)) := by
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc P4Inv P4, hP4_inv, S.id_vcomp,
          ← S.vcomp_assoc P3Inv P3, hP3_inv, S.id_vcomp]
    have hR : S.vcomp (S.vcomp P3Inv P4Inv)
        (S.vcomp (S.vcomp R5 (S.vcomp R4 (S.vcomp R3 (S.vcomp R2 R1)))) (S.vcomp R1Inv (S.vcomp R2Inv R3Inv))) =
        S.vcomp P3Inv (S.vcomp P4Inv (S.vcomp R5 R4)) := by
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc R1 R1Inv, hR1_inv, S.id_vcomp,
          ← S.vcomp_assoc R2 R2Inv, hR2_inv, S.id_vcomp,
          hR3_inv, S.vcomp_id]
    rw [hL, hR] at h0
    exact h0
  have hM1 : S.vcomp P2 P1 =
      S.hcomp (S.id₂ (.cons e6 .nil))
        (S.vcomp
          (S.hcomp (lift32 B (T.pentHom f g (T.comp₁ x k) k')) (S.id₂ (.cons q1 .nil)) :
            S.Hom2 (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil))))
              (.cons a1 (.cons a2 (.cons q1 .nil))))
          (S.hcomp (S.id₂ (.cons e5 (.cons e4 .nil))) (lift32 B s1) :
            S.Hom2 (.cons e5 (.cons e4 (.cons e3 (.cons e2 (.cons e1 .nil)))))
              (.cons e5 (.cons e4 (.cons q2 (.cons q1 .nil)))))) := by
    dsimp only [P2, P1]
    have hP1a : S.hcomp (S.id₂ (.cons e5 .nil)) (S.hcomp (S.id₂ (.cons e4 .nil)) (lift32 B s1)) =
        S.hcomp (S.id₂ (.cons e5 (.cons e4 .nil))) (lift32 B s1) := by
      have h0 := (s2_hcomp_assoc_cons_bin B (S.id₂ (.cons e5 .nil)) (S.id₂ (.cons e4 .nil)) (lift32 B s1)).symm
      rw [S.hcomp_id] at h0; exact h0
    rw [hP1a, S.interchange, S.id_vcomp]
  have hPhi2 : S.vcomp R1Inv (S.vcomp R2Inv R3Inv) =
      S.hcomp
        (S.vcomp
          (S.hcomp (S.id₂ (.cons e6 .nil))
            (S.hcomp (S.id₂ (.cons e5 .nil))
              (S.hcomp (lift2 B (T.assocNatM f (T.assoc₂ g x k) k')) (S.id₂ (.cons e2 .nil)))) :
            S.Hom2 (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 .nil)))))
              (.cons e6 (.cons e5 (.cons e4 (.cons e3 (.cons e2 .nil))))))
          (S.vcomp
            (S.hcomp (lift23 B s2Inv) (S.id₂ (.cons a_mid (.cons e2 .nil))) :
              S.Hom2 (.cons b1 (.cons b2 (.cons a_mid (.cons e2 .nil))))
                (.cons e6 (.cons e5 (.cons s_mid (.cons a_mid (.cons e2 .nil))))))
            (S.hcomp (S.id₂ (.cons b1 .nil)) (lift23 B (T.pentInv f (T.comp₁ g x) k k')) :
              S.Hom2 (.cons b1 (.cons d2 (.cons d3 .nil)))
                (.cons b1 (.cons b2 (.cons a_mid (.cons e2 .nil)))))))
        (S.id₂ (.cons e1 .nil)) := by
    dsimp only [R1Inv, R2Inv, R3Inv]
    have hA : S.hcomp (S.id₂ (.cons e6 .nil))
        (S.hcomp (S.id₂ (.cons e5 .nil))
          (S.hcomp (lift2 B (T.assocNatM f (T.assoc₂ g x k) k')) (S.id₂ (.cons e2 (.cons e1 .nil))))) =
      S.hcomp
        (S.hcomp (S.id₂ (.cons e6 .nil))
          (S.hcomp (S.id₂ (.cons e5 .nil))
            (S.hcomp (lift2 B (T.assocNatM f (T.assoc₂ g x k) k')) (S.id₂ (.cons e2 .nil)))))
        (S.id₂ (.cons e1 .nil)) := by
      have h1 := (s2_hcomp_assoc_cons2_bin B
        (lift2 B (T.assocNatM f (T.assoc₂ g x k) k')) (S.id₂ (.cons e2 .nil)) (S.id₂ (.cons e1 .nil))).symm
      rw [S.hcomp_id] at h1
      rw [h1, ← s2_hcomp_assoc_cons_bin B (S.id₂ (.cons e5 .nil)),
          ← s2_hcomp_assoc_cons_bin B (S.id₂ (.cons e6 .nil))]
    have hB : S.hcomp (lift23 B s2Inv) (S.id₂ (.cons a_mid (.cons e2 (.cons e1 .nil)))) =
      S.hcomp (S.hcomp (lift23 B s2Inv) (S.id₂ (.cons a_mid (.cons e2 .nil)))) (S.id₂ (.cons e1 .nil)) := by
      have h1 := S.hcomp_assoc (lift23 B s2Inv) (S.id₂ (.cons a_mid (.cons e2 .nil))) (S.id₂ (.cons e1 .nil))
      change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h1
      rw [S.id_vcomp, S.vcomp_id, S.hcomp_id] at h1
      exact h1.symm
    have hC : S.hcomp (S.id₂ (.cons b1 .nil))
        (S.hcomp (lift23 B (T.pentInv f (T.comp₁ g x) k k')) (S.id₂ (.cons e1 .nil))) =
      S.hcomp (S.hcomp (S.id₂ (.cons b1 .nil)) (lift23 B (T.pentInv f (T.comp₁ g x) k k')))
        (S.id₂ (.cons e1 .nil)) :=
      (s2_hcomp_assoc_cons_bin B _ _ _).symm
    exact (congr (congrArg S.vcomp hA) (congr (congrArg S.vcomp hB) hC)).trans
      ((congrArg (S.vcomp _) ((S.interchange _ _ _ _).trans (congrArg (S.hcomp _) (S.id_vcomp _)))).trans
        ((S.interchange _ _ _ _).trans (congrArg (S.hcomp _) (S.id_vcomp _))))
  have hR4a : R4 = S.hcomp (S.id₂ (.cons b1 (.cons d2 .nil))) (lift2 B natL_fwd) := by
    dsimp only [R4]
    have h0 := (s2_hcomp_assoc_cons_bin B (S.id₂ (.cons b1 .nil)) (S.id₂ (.cons d2 .nil)) (lift2 B natL_fwd)).symm
    rw [S.hcomp_id] at h0; exact h0
  exact (congr (congrArg S.vcomp hM1.symm) hPhi2.symm).trans
    (hRearr.trans (congrArg (fun w => S.vcomp P3Inv (S.vcomp P4Inv (S.vcomp R5 w))) hR4a))

/-- Polymorphic `HEq` normal form for `((cubeCompSpec e' e e₁₂ σ).m₁ θ).app x`,
    avoiding `whnf` unfolding of `gpsDiagData`. -/
private theorem s2_cubeComp_m1_app_heq {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    (x : (Δ.K a z).Obj)
    {q0 q1 q2 : (Δ.K b z'').Hom _ _}
    (b1 : (Δ.K b z'').Hom2 q1 q0) (b2 : (Δ.K b z'').Hom2 q2 q1)
    (hq0 : (Δ.K b z'').comp₁ ((Δ.K b z'').comp₁ ((θ.app z'').app ((Δ.D a e').mapObj ((Δ.D a e).mapObj x)))
        ((F₁.nat e').app ((Δ.D a e).mapObj x)))
        ((Δ.D b e').mapHom ((F₁.nat e).app x)) = q0)
    (hq1 : (Δ.K b z'').comp₁ ((Δ.K b z'').comp₁ ((F₂.nat e').app ((Δ.D a e).mapObj x))
        ((Δ.D b e').mapHom ((θ.app z').app ((Δ.D a e).mapObj x))))
        ((Δ.D b e').mapHom ((F₁.nat e).app x)) = q1)
    (hq2 : (Δ.K b z'').comp₁ ((F₂.nat e').app ((Δ.D a e).mapObj x))
        ((Δ.D b e').mapHom (((F₂.nat e).vcomp (Strict2PsNat.whiskerL (Δ.D b e) (θ.app z))).app x)) = q2)
    (h1 : HEq ((Δ.K b z'').hcomp ((θ.nat e').app ((Δ.D a e).mapObj x))
        ((Δ.K b z'').id₂ ((Δ.D b e').mapHom ((F₁.nat e).app x)))) b1)
    (h2 : HEq ((Δ.K b z'').hcomp ((Δ.K b z'').id₂ ((F₂.nat e').app ((Δ.D a e).mapObj x)))
        ((Δ.D b e').mapHom2 ((θ.nat e).app x))) b2) :
    HEq (((cubeCompSpec e' e e₁₂ σ).m₁ θ).app x) ((Δ.K b z'').vcomp b1 b2) := by
  let K := Δ.K b z''
  have hStrip : ∀ {X Y1 Y2 Z : K.Obj}
      {p0 : K.Hom X Z} {p2' : K.Hom X Z}
      {a0 a0' a1 a1' : K.Hom Y1 Z} {f : K.Hom X Y1}
      {g : K.Hom Y2 Z} {c0 c0' c1 c1' : K.Hom X Y2}
      {r0 r1 r2 : K.Hom X Z}
      (u1 : K.Hom2 a1' a0') (u2 : K.Hom2 c1' c0')
      (m1 : K.Hom2 (K.comp₁ a0 f) p0)
      (m4 : K.Hom2 a0' a0) (m5 : K.Hom2 a1 a1')
      (m2 : K.Hom2 (K.comp₁ g c0) (K.comp₁ a1 f))
      (m6 : K.Hom2 c0' c0) (m7 : K.Hom2 c1 c1')
      (m3 : K.Hom2 p2' (K.comp₁ g c1))
      (e1 : K.comp₁ a0 f = p0)
      (e4 : a0' = a0) (e5 : a1 = a1')
      (e2 : K.comp₁ g c0 = K.comp₁ a1 f)
      (e6 : c0' = c0) (e7 : c1 = c1')
      (e3 : p2' = K.comp₁ g c1)
      (v1 : K.Hom2 r1 r0) (v2 : K.Hom2 r2 r1)
      (hr0 : K.comp₁ a0' f = r0) (hr1 : K.comp₁ a1' f = r1) (hr2 : K.comp₁ g c1' = r2),
      m1 = K.eqToHom₂ e1 → m4 = K.eqToHom₂ e4 → m5 = K.eqToHom₂ e5 →
      m2 = K.eqToHom₂ e2 → m6 = K.eqToHom₂ e6 → m7 = K.eqToHom₂ e7 → m3 = K.eqToHom₂ e3 →
      HEq (K.hcomp u1 (K.id₂ f)) v1 →
      HEq (K.hcomp (K.id₂ g) u2) v2 →
      HEq (K.vcomp m1
            (K.vcomp (K.hcomp (K.vcomp m4 (K.vcomp u1 m5)) (K.id₂ f))
              (K.vcomp m2
                (K.vcomp (K.hcomp (K.id₂ g) (K.vcomp m6 (K.vcomp u2 m7))) m3))))
          (K.vcomp v1 v2) := by
    intro X Y1 Y2 Z p0 p2' a0 a0' a1 a1' f g c0 c0' c1 c1' r0 r1 r2
      u1 u2 m1 m4 m5 m2 m6 m7 m3 e1 e4 e5 e2 e6 e7 e3 v1 v2 hr0 hr1 hr2
      hm1 hm4 hm5 hm2 hm6 hm7 hm3 hu1 hu2
    subst hm1 hm4 hm5 hm2 hm6 hm7 hm3
    subst e4; subst e5; subst e6; subst e7; subst e1; subst e3
    subst hr0; subst hr1; subst hr2
    rw [s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K,
        s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K, s2_eqToHom₂_eq_id_bin K,
        K.id_vcomp, K.vcomp_id, K.id_vcomp, K.vcomp_id, K.id_vcomp, K.vcomp_id]
    have hMid : ∀ {q0 q1 q1' q2 : K.Hom X Z}
        (e : q1' = q1) (a : K.Hom2 q1 q0) (b : K.Hom2 q2 q1')
        (w1 : K.Hom2 q1 q0) (w2 : K.Hom2 q2 q1),
        HEq a w1 → HEq b w2 →
        HEq (K.vcomp a (K.vcomp (K.eqToHom₂ e) b)) (K.vcomp w1 w2) := by
      intro q0 q1 q1' q2 e a b w1 w2 ha hb
      subst e
      rw [s2_eqToHom₂_eq_id_bin K, K.id_vcomp, eq_of_heq ha, eq_of_heq hb]
    exact hMid e2 _ _ v1 v2 hu1 hu2
  dsimp only [cubeCompSpec, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR]
  exact hStrip ((θ.nat e').app ((Δ.D a e).mapObj x)) ((Δ.D b e').mapHom2 ((θ.nat e).app x))
    _ _ _ _ _ _ _
    (K.assoc₁ _ _ _) rfl rfl (K.assoc₁ _ _ _).symm
    ((Δ.D b e').map_comp₁ _ _) (((Δ.D b e').map_comp₁ _ _).symm) (K.assoc₁ _ _ _)
    b1 b2 hq0 hq1 hq2 rfl rfl rfl rfl rfl rfl rfl h1 h2

private theorem binCompRaw_natComp_m1 (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b)
    (z'' z' z : T.Obj) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    let B := T.hom z'' c
    let S := strictifyBicat B
    HEq (((gpsNatCompSpec T z'' z' z k' k).m₁ (binCompRaw T f g)).app x)
      (S.vcomp
        (S.hcomp (lift32 B (T.pentHom f g (T.comp₁ x k) k'))
          (S.id₂ (.cons (T.comp₂ (T.assoc₂ (T.comp₁ f g) x k) (T.id₂ k')) .nil)) :
          S.Hom2
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k'))
              (.cons (T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k')
                (.cons (T.comp₂ (T.assoc₂ f g (T.comp₁ x k)) (T.id₂ k'))
                  (.cons (T.comp₂ (T.assoc₂ (T.comp₁ f g) x k) (T.id₂ k')) .nil))))
            (.cons (T.assoc₂ f g (T.comp₁ (T.comp₁ x k) k'))
              (.cons (T.assoc₂ (T.comp₁ f g) (T.comp₁ x k) k')
                (.cons (T.comp₂ (T.assoc₂ (T.comp₁ f g) x k) (T.id₂ k')) .nil))))
        (S.hcomp
          (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k'))
            (.cons (T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k') .nil)))
          (lift32 B
            (B.vcomp (T.comp2R_split (T.assoc₂ f g (T.comp₁ x k)) (T.assoc₂ (T.comp₁ f g) x k) k')
              (B.vcomp (T.comp₃ (T.pentHom f g x k) (T.id₃ (T.id₂ k')))
                (B.vcomp (T.comp2R_merge (T.comp₂ (T.id₂ f) (T.assoc₂ g x k))
                    (T.vcomp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k))) k')
                  (B.hcomp (B.id₂ (T.comp₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k)) (T.id₂ k')))
                    (T.comp2R_merge (T.assoc₂ f (T.comp₁ g x) k) (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) k')))))) :
          S.Hom2
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k'))
              (.cons (T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k')
                (.cons (T.comp₂ (T.comp₂ (T.id₂ f) (T.assoc₂ g x k)) (T.id₂ k'))
                  (.cons (T.comp₂ (T.assoc₂ f (T.comp₁ g x) k) (T.id₂ k'))
                    (.cons (T.comp₂ (T.comp₂ (T.assoc₂ f g x) (T.id₂ k)) (T.id₂ k')) .nil)))))
            (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k'))
              (.cons (T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k')
                (.cons (T.comp₂ (T.assoc₂ f g (T.comp₁ x k)) (T.id₂ k'))
                  (.cons (T.comp₂ (T.assoc₂ (T.comp₁ f g) x k) (T.id₂ k')) .nil)))))) := by
  let B := T.hom z'' c
  let S := strictifyBicat B
  exact s2_cubeComp_m1_app_heq (Δ := gpsDiagData T) k' k (T.comp₁ k k')
    (fun d => gpsCompRCompStrict T z'' z' z d k' k) (binCompRaw T f g) x _ _ rfl rfl rfl HEq.rfl
    (heq_of_eq (congrArg (S.hcomp (S.id₂ (.cons (T.comp₂ (T.id₂ f) (T.assoc₂ g (T.comp₁ x k) k'))
      (.cons (T.assoc₂ f (T.comp₁ g (T.comp₁ x k)) k') .nil))))
      (strictifyMap_lift32 (gpsCompR T z'' z' c k') (T.pentHom f g x k))))

set_option maxHeartbeats 400000 in
/-- Composition-cube coherence (`gpsNatCompPred`) for `binCompRaw T f g`. -/
theorem binCompRaw_natComp (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b)
    (z'' z' z : T.Obj) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    CubeCoh (gpsNatCompSpec T z'' z' z k' k)
      (gpsNatCompPhi_y1 T z'' z' z k' k (T.comp₁ f g))
      (cubeCompPhiComp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun d => gpsCompRCompStrict T z'' z' z d k' k)
        (G := y₁ T f) (F := y₁ T g)
        (gpsNatCompPhi_y1 T z'' z' z k' k f) (gpsNatCompPhi_y1 T z'' z' z k' k g))
      (binCompRaw T f g) := by
  refine CubeCoh_of_eqToHom₂ _ _ _ _ fun (x : T.Hom₁ z a) h1 h2 h3 h4 h5 h6 => ?_
  let B := T.hom z'' c
  let S := strictifyBicat B
  have hHcompR : ∀ {X Y Z : S.Obj} {p1 p2 p1' p2' : S.Hom Y Z} {q q' : S.Hom X Y}
      {u : S.Hom2 p1 p2} {v : S.Hom2 p1' p2'},
      p1 = p1' → p2 = p2' → q = q' → HEq u v →
      HEq (S.hcomp u (S.id₂ q)) (S.hcomp v (S.id₂ q')) := by
    intro X Y Z p1 p2 p1' p2' q q' u v hp1 hp2 hq huv
    subst hp1; subst hp2; subst hq; cases huv; exact HEq.rfl
  have hHcompL : ∀ {X Y Z : S.Obj} {q q' : S.Hom Y Z} {p1 p2 p1' p2' : S.Hom X Y}
      {u : S.Hom2 p1 p2} {v : S.Hom2 p1' p2'},
      q = q' → p1 = p1' → p2 = p2' → HEq u v →
      HEq (S.hcomp (S.id₂ q) u) (S.hcomp (S.id₂ q') v) := by
    intro X Y Z q q' p1 p2 p1' p2' u v hq hp1 hp2 huv
    subst hq; subst hp1; subst hp2; cases huv; exact HEq.rfl
  refine s2_cube_strip_heq S _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
    _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    (binCompRaw_natComp_core T f g z'' z' z k' k x)
  · exact hHcompL rfl rfl rfl (binCompRaw_natComp_m1 T f g z'' z' z k' k x)
  · exact hHcompR rfl rfl rfl (cubeCompPhiComp_y1_app T z'' z' z f g k' k x)
  · exact hHcompR rfl rfl rfl (heq_of_eq (binCompApp_natHom_single T f g z'' (T.assoc₂ x k k')))
  · exact hHcompL rfl rfl rfl (heq_of_eq (gpsNatCompPhi_y1_app T z'' z' z a c k' k (T.comp₁ f g) x))
  · exact HEq.rfl
  · exact hHcompL rfl rfl rfl (heq_of_eq (gpsCompRCompStrict_natHom_single T z'' z' z c k' k (T.assoc₂ f g x)))

/-! ### Section 2c: `stBinCompTo` and `stBinComp` -/

/-- 2-cell `stBinCompTo T f g : (stToFun T a c).mapObj (T.comp₁ f g) ⇒ (st T).comp₁ ((stToFun T b c).mapObj f) ((stToFun T a b).mapObj g)` in `(st T).hom a c`. -/
def stBinCompTo (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    ((st T).hom a c).Hom
      ((stToFun T a c).mapObj (T.comp₁ f g))
      ((st T).comp₁ ((stToFun T b c).mapObj f) ((stToFun T a b).mapObj g)) :=
  let raw : Diag2Cell (eval1G T (.cons (T.comp₁ f g) .nil)) (eval1G T (.cons f (.cons g .nil))) :=
    s2TransportHom ((diagramGray (gpsDiagData T)).hom a c)
      rfl (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a))
  ⟨raw,
   fun z' z k k' Φ =>
     CubeCoh_transport (gpsNat2CellSpec T z' z Φ)
       rfl (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
       _ _ _ _
       rfl
       (cubeEdgePhiComp_assoc (Δ := gpsDiagData T) k k'
         (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
         (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)
         (gpsNat2CellPhi_y1 T z' z Φ f)
         (gpsNat2CellPhi_y1 T z' z Φ g)
         (gpsNat2CellPhiPath T z' z Φ .nil))
       (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a))
       (cubeEdgeCoh_whiskerR (Δ := gpsDiagData T) k k'
         (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
         (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)
         (gpsNat2CellPhi_y1 T z' z Φ (T.comp₁ f g))
         (cubeEdgePhiComp (Δ := gpsDiagData T) k k'
           (fun d => strictifyPsNat (gpsCompR₂ T z' z d Φ))
           (gpsNat2CellPhi_y1 T z' z Φ f) (gpsNat2CellPhi_y1 T z' z Φ g))
         (gpsNat2CellPhiPath T z' z Φ .nil)
         (binCompRaw_nat2Cell T f g z' z Φ)),
   fun z'' z' z k' k =>
     CubeCoh_transport (gpsNatCompSpec T z'' z' z k' k)
       rfl (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
       _ _ _ _
       rfl
       (cubeCompPhiComp_assoc (Δ := gpsDiagData T) k' k (T.comp₁ k k')
         (fun d => gpsCompRCompStrict T z'' z' z d k' k)
         (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)
         (gpsNatCompPhi_y1 T z'' z' z k' k f)
         (gpsNatCompPhi_y1 T z'' z' z k' k g)
         (gpsNatCompPhiPath T z'' z' z k' k .nil))
       (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a))
       (cubeCompCoh_whiskerR (Δ := gpsDiagData T) k' k (T.comp₁ k k')
         (fun d => gpsCompRCompStrict T z'' z' z d k' k)
         (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)
         (gpsNatCompPhi_y1 T z'' z' z k' k (T.comp₁ f g))
         (cubeCompPhiComp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
           (fun d => gpsCompRCompStrict T z'' z' z d k' k)
           (gpsNatCompPhi_y1 T z'' z' z k' k f) (gpsNatCompPhi_y1 T z'' z' z k' k g))
         (gpsNatCompPhiPath T z'' z' z k' k .nil)
         (binCompRaw_natComp T f g z'' z' z k' k))⟩

/-- Full adjoint equivalence `stBinComp T f g : (stToFun T a c).mapObj (T.comp₁ f g) ≃ (st T).comp₁ ((stToFun T b c).mapObj f) ((stToFun T a b).mapObj g)` in `(st T).hom a c`. -/
def stBinComp (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat ((st T).hom a c)) (stBinCompTo T f g) :=
  stAdjEquivOfRaw T (stBinCompTo T f g)
    (BicatAdjEquiv.s2Transport rfl
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
      (BicatAdjEquiv.s2MapStrict2
        (GrayCategory.whiskerRFunctor (diagramGray (gpsDiagData T)) (Diag1Cell.id (gpsDiagData T) a))
        (binCompRaw_adjEquiv T f g)))

end StBinComp

end TriDHTT
