/-
  TriDHTT — Constructive Local Biequivalences for GPS Tricategory Strictification (Completion)
  Constructs:
  - Section 1: `ofStrict2Functor`, `evalAtId`, and `stInvFun`.
  - Section 2: `stUnit` (via `T.rightUnitor` and pseudofunctor 2-iso transport).
  - Section 3: `stCounit` and `stLocalBiequiv`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSLocalBiequivFinal

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 1: `ofStrict2Functor`, `evalAtId`, and `stInvFun` -/

section InvFun

private theorem s2_eqToHom₂_vcomp (S : Strict2Cat) {a b : S.Obj} {f g h : S.Hom a b}
    (p : f = g) (q : g = h) :
    S.vcomp (S.eqToHom₂ q) (S.eqToHom₂ p) = S.eqToHom₂ (p.trans q) := by
  cases p; cases q; exact S.id_vcomp _

/-- Lift any `Strict2Functor A B` to a `Pseudofunctor` between `Bicategory.ofStrict2Cat`. -/
def ofStrict2Functor {A B : Strict2Cat} (F : Strict2Functor A B) :
    Pseudofunctor (Bicategory.ofStrict2Cat A) (Bicategory.ofStrict2Cat B) where
  mapObj := F.mapObj
  mapHom := F.mapHom
  mapHom2 := F.mapHom2
  map_id₂ := F.map_id₂
  map_vcomp := F.map_vcomp
  mapCompHom g f := B.eqToHom₂ (F.map_comp₁ g f).symm
  mapCompInv g f := B.eqToHom₂ (F.map_comp₁ g f)
  mapComp_inv_hom g f := s2_eqToHom₂_symm_right B (F.map_comp₁ g f)
  mapComp_hom_inv g f := s2_eqToHom₂_symm_left B (F.map_comp₁ g f)
  mapComp_natural {a b c} {g₁ g₂} {f₁ f₂} β α := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [F.map_hcomp β α]
    simp only [B.vcomp_assoc]
    rw [s2_eqToHom₂_symm_right B (F.map_comp₁ g₁ f₁), B.vcomp_id]
  mapIdHom a := B.eqToHom₂ (F.map_id₁ a).symm
  mapIdInv a := B.eqToHom₂ (F.map_id₁ a)
  mapId_inv_hom a := s2_eqToHom₂_symm_right B (F.map_id₁ a)
  mapId_hom_inv a := s2_eqToHom₂_symm_left B (F.map_id₁ a)
  map_assoc {a b c d} h g f := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [F.map_eqToHom₂ (A.assoc₁ h g f),
        s2_hcomp_eqToHom₂_id B (F.map_comp₁ h g).symm (F.mapHom f),
        s2_hcomp_id_eqToHom₂ B (F.mapHom h) (F.map_comp₁ g f).symm]
    simp only [s2_eqToHom₂_vcomp]
  map_leftUnitor {a b} f := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [F.map_eqToHom₂ (A.id_comp₁ f),
        s2_hcomp_eqToHom₂_id B (F.map_id₁ b).symm (F.mapHom f)]
    simp only [s2_eqToHom₂_vcomp]
  map_rightUnitor {a b} f := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [F.map_eqToHom₂ (A.comp₁_id f),
        s2_hcomp_id_eqToHom₂ B (F.mapHom f) (F.map_id₁ a).symm]
    simp only [s2_eqToHom₂_vcomp]

/-- Strict 2-functor `evalAtId T a b : (st T).hom a b ⟶ strictifyBicat (T.hom a b)`
evaluating diagram 1-, 2-, and 3-cells at `(a, T.id₁ a)`. -/
def evalAtId (T : GPSTricategory) (a b : T.Obj) :
    Strict2Functor ((st T).hom a b) (strictifyBicat (T.hom a b)) where
  mapObj p := ((eval1G T p).app a).mapObj (T.id₁ a)
  mapHom θ := (θ.val.app a).app (T.id₁ a)
  mapHom2 Φ := (Φ.app a).app (T.id₁ a)
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp {_ _ _} {_ _} {_ _} Ψ Φ := by
    let S := strictifyBicat (T.hom a b)
    change S.hcomp ((Ψ.app a).app (T.id₁ a)) ((Φ.app a).app (T.id₁ a)) =
      S.vcomp (S.id₂ _) (S.vcomp (S.hcomp ((Ψ.app a).app (T.id₁ a)) ((Φ.app a).app (T.id₁ a))) (S.id₂ _))
    erw [S.id_vcomp, S.vcomp_id]

/-- Backward pseudofunctor `stInvFun T a b : Bicategory.ofStrict2Cat ((st T).hom a b) ⟶ T.hom a b`. -/
def stInvFun (T : GPSTricategory) (a b : T.Obj) :
    Pseudofunctor (Bicategory.ofStrict2Cat ((st T).hom a b)) (T.hom a b) :=
  (fromStrict (T.hom a b)).comp (ofStrict2Functor (evalAtId T a b))

end InvFun

/-! ## Section 2: Pseudofunctor 2-Isomorphism Transport & `stUnit` -/

section StUnit

/-- Helper: build an `InvertibleModification` from a forward `Modification` and pointwise inverses. -/
private def mkInvModEnd {B C : Bicategory} {F G : Pseudofunctor B C}
    {θ η : PseudonaturalTrans F G}
    (hom : Modification θ η)
    (invApp : ∀ a : B.Obj, C.Hom2 (η.app a) (θ.app a))
    (inv_hom : ∀ a : B.Obj, C.vcomp (invApp a) (hom.app a) = C.id₂ (θ.app a))
    (hom_inv : ∀ a : B.Obj, C.vcomp (hom.app a) (invApp a) = C.id₂ (η.app a)) :
    InvertibleModification θ η where
  hom := hom
  inv := {
    app := invApp
    naturality := fun {a b} f => by
      have h := congrArg (fun z =>
        C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (invApp a))
          (C.vcomp z (C.hcomp (invApp b) (C.id₂ (F.mapHom f))))) (hom.naturality f)
      simp only [C.vcomp_assoc] at h
      rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G.mapHom f)) (invApp a)),
          C.interchange, C.id_vcomp, inv_hom a, C.hcomp_id, C.id_vcomp] at h
      rw [C.interchange, hom_inv b, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h
      exact h.symm
  }
  inv_hom := inv_hom
  hom_inv := hom_inv

/-- Helper: `mapIdInv` of `T.unit a` commutes with `mapCompHom () ()` and `leftUnitorHom`. -/
private theorem unit_mapIdInv_comp (T : GPSTricategory) (a : T.Obj) :
    (T.hom a a).vcomp ((T.unit a).mapIdInv ()) ((T.unit a).mapCompHom () ()) =
      (T.hom a a).vcomp ((T.hom a a).leftUnitorHom (T.id₂ (T.id₁ a)))
        ((T.hom a a).hcomp ((T.unit a).mapIdInv ()) ((T.unit a).mapIdInv ())) := by
  have hL := (T.unit a).map_leftUnitor (a := ()) (b := ()) ()
  have h1 := congrArg (fun t => (T.hom a a).vcomp ((T.unit a).mapIdInv ())
    ((T.hom a a).vcomp t ((T.hom a a).hcomp ((T.unit a).mapIdInv ()) ((T.hom a a).id₂ ((T.unit a).mapHom ()))))) hL
  simp only [(T.hom a a).vcomp_assoc] at h1
  rw [(T.hom a a).interchange, (T.unit a).mapId_hom_inv (), (T.hom a a).id_vcomp,
      (T.hom a a).hcomp_id, (T.hom a a).vcomp_id,
      ← (T.hom a a).vcomp_assoc ((T.unit a).mapIdInv ()) ((T.hom a a).leftUnitorHom ((T.unit a).mapHom ())),
      (T.hom a a).leftUnitor_natural ((T.unit a).mapIdInv ()), (T.hom a a).vcomp_assoc,
      (T.hom a a).interchange, (T.hom a a).id_vcomp, (T.hom a a).vcomp_id] at h1
  have hId : (T.unit a).mapHom2 (a := ()) (b := ()) (f := ()) (g := ()) () =
      (T.hom a a).id₂ ((T.unit a).mapHom ()) := (T.unit a).map_id₂ ()
  rw [hId, (T.hom a a).id_vcomp] at h1
  exact h1

private theorem diag_eqToHom₂_app_app' {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {θ η : Diag2Cell F G} (h : θ = η)
    (z : Δ.I) (x : (Δ.K a z).Obj) :
    (((diagramHom2Cat Δ a b).eqToHom₂ h).app z).app x =
      (Δ.K b z).eqToHom₂ (congrArg (fun t => (t.app z).app x) h) := by
  subst h; rfl

private theorem diag_vcomp_whiskerR_id_symm_app' {Δ : DiagData} {a b c : Δ.Obj}
    {F : Diag1Cell Δ b c} {E : Diag1Cell Δ a b} {κ : Diag2Cell (F.comp E) (F.comp E)}
    (Φ : Diag3Cell (Diag2Cell.whiskerR (Diag2Cell.id F) E) κ) (z : Δ.I) (x : (Δ.K a z).Obj) :
    ((Diag3Cell.vcomp Φ ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_id F E).symm)).app z).app x =
      (Φ.app z).app x := by
  have h := diag_eqToHom₂_app_app' (Diag2Cell.whiskerR_id F E).symm z x
  change (Δ.K c z).vcomp ((Φ.app z).app x) _ = _
  rw [h]; exact (Δ.K c z).vcomp_id _

private theorem diag_vcomp_whiskerR_vcomp_symm_app' {Δ : DiagData} {a b c : Δ.Obj}
    {F G H : Diag1Cell Δ b c} {E : Diag1Cell Δ a b}
    {η : Diag2Cell G H} {θ : Diag2Cell F G} {κ : Diag2Cell (F.comp E) (H.comp E)}
    (Φ : Diag3Cell (Diag2Cell.whiskerR (η.vcomp θ) E) κ) (z : Δ.I) (x : (Δ.K a z).Obj) :
    ((Diag3Cell.vcomp Φ ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_vcomp η θ E).symm)).app z).app x =
      (Φ.app z).app x := by
  have h := diag_eqToHom₂_app_app' (Diag2Cell.whiskerR_vcomp η θ E).symm z x
  change (Δ.K c z).vcomp ((Φ.app z).app x) _ = _
  rw [h]; exact (Δ.K c z).vcomp_id _

private theorem stToFun_mapIdHom_app (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    (((stToFun T a b).mapIdHom f).app z).app x =
      (T.hom z b).vcomp
        ((T.hom z b).hcomp ((T.comp z a b).mapIdHom (f, x))
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
        ((T.hom z b).leftUnitorInv ((T.hom z b).id₁ (T.comp₁ f x))) := by
  have hMod : (gpsCompL₂_id_hom T z a b f).app x = (T.comp z a b).mapIdHom (f, x) :=
    Eq.trans
      (congrArg (fun u => (T.hom z b).vcomp u ((T.comp z a b).mapIdHom (f, x)))
        ((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, x))
          ((T.hom a b).id₁ f, (T.hom z a).id₁ x)))
      ((T.hom z b).id_vcomp _)
  erw [diag_vcomp_whiskerR_id_symm_app' (Δ := gpsDiagData T) (Diag3Cell.whiskerR (y₂_id_hom T f) (eval1G T .nil)) z x]
  exact congrArg (fun u => (T.hom z b).vcomp ((T.hom z b).hcomp u _) _) hMod

private theorem stToFun_mapCompHom_app (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) (z : T.Obj) (x : T.Hom₁ z a) :
    (((stToFun T a b).mapCompHom β α).app z).app x =
      (T.hom z b).vcomp
        ((T.hom z b).hcomp ((gpsCompL₂_vcomp_hom T z a b β α).app x)
          ((T.hom z b).id₂ ((T.hom z b).id₁ (T.comp₁ f x))))
        ((T.hom z b).assocInv ((gpsCompL₂ T z a b β).app x) ((gpsCompL₂ T z a b α).app x)
          ((T.hom z b).id₁ (T.comp₁ f x))) := by
  dsimp only [stToFun]
  change (T.hom z b).vcomp _ _ = _
  erw [diag_eqToHom₂_app_app' (Δ := gpsDiagData T)]
  exact (T.hom z b).vcomp_id _

/-- Abbreviation for the source pseudofunctor `R_id` of `T.rightUnitor a b`. -/
private abbrev stRightUnitSrc (T : GPSTricategory) (a b : T.Obj) :
    Pseudofunctor (T.hom a b) (T.hom a b) :=
  (T.comp a a b).comp (((Pseudofunctor.id (T.hom a b)).prod (T.unit a)).comp
    (Pseudofunctor.rightUnitInsert (T.hom a b)))

private def stUnitIsoHom (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (T.hom a b).Hom2 ((stRightUnitSrc T a b).mapHom α)
      (((stInvFun T a b).comp (stToFun T a b)).mapHom α) :=
  (T.hom a b).vcomp
    ((T.hom a b).rightUnitorInv (T.comp₂ α (T.id₂ (T.id₁ a))))
    ((T.comp a a b).mapHom2
      (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
      (f := (α, (T.unit a).mapHom ())) (g := (α, T.id₂ (T.id₁ a)))
      ((T.hom a b).id₂ α, (T.unit a).mapIdInv ()))

private def stUnitIsoInv (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (T.hom a b).Hom2 (((stInvFun T a b).comp (stToFun T a b)).mapHom α)
      ((stRightUnitSrc T a b).mapHom α) :=
  (T.hom a b).vcomp
    ((T.comp a a b).mapHom2
      (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
      (f := (α, T.id₂ (T.id₁ a))) (g := (α, (T.unit a).mapHom ()))
      ((T.hom a b).id₂ α, (T.unit a).mapIdHom ()))
    ((T.hom a b).rightUnitorHom (T.comp₂ α (T.id₂ (T.id₁ a))))

private theorem stUnitIso_inv_hom (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (T.hom a b).vcomp (stUnitIsoInv T α) (stUnitIsoHom T α) =
      (T.hom a b).id₂ ((stRightUnitSrc T a b).mapHom α) := by
  dsimp only [stUnitIsoInv, stUnitIsoHom]
  erw [(T.hom a b).vcomp_assoc, ← (T.hom a b).vcomp_assoc ((T.hom a b).rightUnitorHom _),
      (T.hom a b).rightUnitor_hom_inv, (T.hom a b).id_vcomp, ← (T.comp a a b).map_vcomp]
  have hP : ((T.hom a b).prod (T.hom a a)).vcomp
      (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
      (f := (α, (T.unit a).mapHom ())) (g := (α, T.id₂ (T.id₁ a))) (h := (α, (T.unit a).mapHom ()))
      ((T.hom a b).id₂ α, (T.unit a).mapIdHom ()) ((T.hom a b).id₂ α, (T.unit a).mapIdInv ()) =
      ((T.hom a b).prod (T.hom a a)).id₂ (a := (f, T.id₁ a)) (b := (g, T.id₁ a)) (α, (T.unit a).mapHom ()) :=
    Prod.ext ((T.hom a b).id_vcomp _) ((T.unit a).mapId_hom_inv ())
  erw [hP, (T.comp a a b).map_id₂]

private theorem stUnitIso_hom_inv (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (T.hom a b).vcomp (stUnitIsoHom T α) (stUnitIsoInv T α) =
      (T.hom a b).id₂ (((stInvFun T a b).comp (stToFun T a b)).mapHom α) := by
  dsimp only [stUnitIsoInv, stUnitIsoHom]
  erw [(T.hom a b).vcomp_assoc, ← (T.hom a b).vcomp_assoc ((T.comp a a b).mapHom2 _),
      ← (T.comp a a b).map_vcomp]
  have hP : ((T.hom a b).prod (T.hom a a)).vcomp
      (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
      (f := (α, T.id₂ (T.id₁ a))) (g := (α, (T.unit a).mapHom ())) (h := (α, T.id₂ (T.id₁ a)))
      ((T.hom a b).id₂ α, (T.unit a).mapIdInv ()) ((T.hom a b).id₂ α, (T.unit a).mapIdHom ()) =
      ((T.hom a b).prod (T.hom a a)).id₂ (a := (f, T.id₁ a)) (b := (g, T.id₁ a)) (α, T.id₂ (T.id₁ a)) :=
    Prod.ext ((T.hom a b).id_vcomp _) ((T.unit a).mapId_inv_hom ())
  erw [hP, (T.comp a a b).map_id₂, (T.hom a b).id_vcomp, (T.hom a b).rightUnitor_inv_hom]
  rfl

private theorem stUnitIso_naturality (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b}
    {α₁ α₂ : T.Hom₂ f g} (Γ : T.Hom₃ α₁ α₂) :
    (T.hom a b).vcomp (((stInvFun T a b).comp (stToFun T a b)).mapHom2 Γ) (stUnitIsoHom T α₁) =
      (T.hom a b).vcomp (stUnitIsoHom T α₂) ((stRightUnitSrc T a b).mapHom2 Γ) := by
  let B := T.hom a b
  change B.vcomp
      (B.hcomp ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
          (f := (α₁, T.id₂ (T.id₁ a))) (g := (α₂, T.id₂ (T.id₁ a))) (Γ, (T.hom a a).id₂ (T.id₂ (T.id₁ a))))
        (B.id₂ (B.id₁ (T.comp₁ f (T.id₁ a)))))
      (B.vcomp (B.rightUnitorInv (T.comp₂ α₁ (T.id₂ (T.id₁ a))))
        ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
          (f := (α₁, (T.unit a).mapHom ())) (g := (α₁, T.id₂ (T.id₁ a)))
          (B.id₂ α₁, (T.unit a).mapIdInv ()))) =
    B.vcomp
      (B.vcomp (B.rightUnitorInv (T.comp₂ α₂ (T.id₂ (T.id₁ a))))
        ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
          (f := (α₂, (T.unit a).mapHom ())) (g := (α₂, T.id₂ (T.id₁ a)))
          (B.id₂ α₂, (T.unit a).mapIdInv ())))
      ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
        (f := (α₁, (T.unit a).mapHom ())) (g := (α₂, (T.unit a).mapHom ()))
        (Γ, (T.unit a).mapHom2 ()))
  rw [← B.vcomp_assoc, B.rightUnitorInv_natural, B.vcomp_assoc, B.vcomp_assoc,
      ← (T.comp a a b).map_vcomp, ← (T.comp a a b).map_vcomp]
  refine congrArg (B.vcomp _) (congrArg ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (g, T.id₁ a))) ?_)
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]; rw [B.vcomp_id, B.id_vcomp]
  · dsimp only [Bicategory.prod]
    rw [(T.unit a).map_id₂ (), (T.hom a a).id_vcomp, (T.hom a a).vcomp_id]

private theorem stUnitIso_inv_naturality (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b}
    {α₁ α₂ : T.Hom₂ f g} (Γ : T.Hom₃ α₁ α₂) :
    (T.hom a b).vcomp ((stRightUnitSrc T a b).mapHom2 Γ) (stUnitIsoInv T α₁) =
      (T.hom a b).vcomp (stUnitIsoInv T α₂) (((stInvFun T a b).comp (stToFun T a b)).mapHom2 Γ) := by
  have h := congrArg (fun t => (T.hom a b).vcomp (stUnitIsoInv T α₂) ((T.hom a b).vcomp t (stUnitIsoInv T α₁)))
    (stUnitIso_naturality T Γ)
  have hL : (T.hom a b).vcomp (stUnitIsoInv T α₂)
      ((T.hom a b).vcomp ((T.hom a b).vcomp (((stInvFun T a b).comp (stToFun T a b)).mapHom2 Γ) (stUnitIsoHom T α₁))
        (stUnitIsoInv T α₁)) =
      (T.hom a b).vcomp (stUnitIsoInv T α₂) (((stInvFun T a b).comp (stToFun T a b)).mapHom2 Γ) :=
    congrArg ((T.hom a b).vcomp (stUnitIsoInv T α₂))
      (((T.hom a b).vcomp_assoc _ _ _).trans
        ((congrArg ((T.hom a b).vcomp _) (stUnitIso_hom_inv T α₁)).trans ((T.hom a b).vcomp_id _)))
  have hR : (T.hom a b).vcomp (stUnitIsoInv T α₂)
      ((T.hom a b).vcomp ((T.hom a b).vcomp (stUnitIsoHom T α₂) ((stRightUnitSrc T a b).mapHom2 Γ))
        (stUnitIsoInv T α₁)) =
      (T.hom a b).vcomp ((stRightUnitSrc T a b).mapHom2 Γ) (stUnitIsoInv T α₁) :=
    (congrArg ((T.hom a b).vcomp (stUnitIsoInv T α₂)) ((T.hom a b).vcomp_assoc _ _ _)).trans
      (((T.hom a b).vcomp_assoc _ _ _).symm.trans
        ((congrArg (fun u => (T.hom a b).vcomp u _) (stUnitIso_inv_hom T α₂)).trans ((T.hom a b).id_vcomp _)))
  exact hR.symm.trans (h.symm.trans hL)

private theorem stUnitIso_compat_id (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b) :
    (T.hom a b).vcomp (stUnitIsoHom T ((T.hom a b).id₁ f)) ((stRightUnitSrc T a b).mapIdHom f) =
      ((stInvFun T a b).comp (stToFun T a b)).mapIdHom f := by
  let B := T.hom a b
  have hR : (stRightUnitSrc T a b).mapIdHom f =
      B.vcomp ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (f, T.id₁ a))
          (f := (B.id₁ f, T.id₂ (T.id₁ a))) (g := (B.id₁ f, (T.unit a).mapHom ()))
          (B.id₂ (B.id₁ f), (T.unit a).mapIdHom ()))
        ((T.comp a a b).mapIdHom (f, T.id₁ a)) := by
    dsimp only [stRightUnitSrc, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.rightUnitInsert]
    rw [(T.unit a).map_id₂ (), (T.hom a a).id_vcomp, B.id_vcomp]
  have hS : ((stInvFun T a b).comp (stToFun T a b)).mapIdHom f =
      B.vcomp (B.hcomp ((T.comp a a b).mapIdHom (f, T.id₁ a)) (B.id₂ (B.id₁ (T.comp₁ f (T.id₁ a)))))
        (B.leftUnitorInv (B.id₁ (T.comp₁ f (T.id₁ a)))) := by
    dsimp only [stInvFun, fromStrict, ofStrict2Functor, evalAtId, Pseudofunctor.comp]
    change B.vcomp ((((stToFun T a b).mapIdHom f).app a).app (T.id₁ a))
      (B.vcomp (B.id₂ (B.id₁ (T.comp₁ f (T.id₁ a)))) (B.id₂ (B.id₁ (T.comp₁ f (T.id₁ a))))) = _
    erw [B.id_vcomp, B.vcomp_id]
    exact stToFun_mapIdHom_app T f a (T.id₁ a)
  rw [hR, hS]
  dsimp only [stUnitIsoHom]
  erw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp a a b).mapHom2 _), ← (T.comp a a b).map_vcomp]
  have hP : ((T.hom a b).prod (T.hom a a)).vcomp
      (a := (f, T.id₁ a)) (b := (f, T.id₁ a))
      (f := (B.id₁ f, T.id₂ (T.id₁ a))) (g := (B.id₁ f, (T.unit a).mapHom ())) (h := (B.id₁ f, T.id₂ (T.id₁ a)))
      (B.id₂ (B.id₁ f), (T.unit a).mapIdInv ()) (B.id₂ (B.id₁ f), (T.unit a).mapIdHom ()) =
      ((T.hom a b).prod (T.hom a a)).id₂ (a := (f, T.id₁ a)) (b := (f, T.id₁ a)) (B.id₁ f, T.id₂ (T.id₁ a)) :=
    Prod.ext (B.id_vcomp _) ((T.unit a).mapId_inv_hom ())
  erw [hP, (T.comp a a b).map_id₂, B.id_vcomp, ← B.rightUnitorInv_natural,
      B.leftUnitorInv_id_eq_rightUnitorInv_id]

private theorem stUnitIso_compat_comp (T : GPSTricategory) {a b : T.Obj}
    {f g h : T.Hom₁ a b} (β : T.Hom₂ g h) (α : T.Hom₂ f g) :
    (T.hom a b).vcomp (stUnitIsoHom T ((T.hom a b).comp₁ β α)) ((stRightUnitSrc T a b).mapCompHom β α) =
      (T.hom a b).vcomp (((stInvFun T a b).comp (stToFun T a b)).mapCompHom β α)
        ((T.hom a b).hcomp (stUnitIsoHom T β) (stUnitIsoHom T α)) := by
  let B := T.hom a b
  let uβ := T.comp₂ β (T.id₂ (T.id₁ a))
  let uα := T.comp₂ α (T.id₂ (T.id₁ a))
  let uβα := T.comp₂ (B.comp₁ β α) (T.id₂ (T.id₁ a))
  have hR : (stRightUnitSrc T a b).mapCompHom β α =
      B.vcomp ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (h, T.id₁ a))
          (f := (B.comp₁ β α, (T.hom a a).comp₁ ((T.unit a).mapHom ()) ((T.unit a).mapHom ())))
          (g := (B.comp₁ β α, (T.unit a).mapHom ()))
          (B.id₂ (B.comp₁ β α), (T.unit a).mapCompHom () ()))
        ((T.comp a a b).mapCompHom (a := (f, T.id₁ a)) (b := (g, T.id₁ a)) (c := (h, T.id₁ a))
          (β, (T.unit a).mapHom ()) (α, (T.unit a).mapHom ())) := by
    dsimp only [stRightUnitSrc, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.rightUnitInsert]
    rw [(T.unit a).map_id₂ (), (T.hom a a).id_vcomp, B.id_vcomp]
  have hS : ((stInvFun T a b).comp (stToFun T a b)).mapCompHom β α =
      B.vcomp
        (B.vcomp (B.hcomp ((gpsCompL₂_vcomp_hom T a a b β α).app (T.id₁ a)) (B.id₂ (B.id₁ (T.comp₁ f (T.id₁ a)))))
          (B.assocInv uβ uα (B.id₁ (T.comp₁ f (T.id₁ a)))))
        (B.hcomp (B.rightUnitorHom uβ) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f (T.id₁ a)))))) := by
    dsimp only [stInvFun, fromStrict, ofStrict2Functor, evalAtId, Pseudofunctor.comp]
    change B.vcomp ((((stToFun T a b).mapCompHom β α).app a).app (T.id₁ a))
      (B.vcomp (B.id₂ _) (BicatPath1.evalCompHom B (.cons uβ .nil) (.cons uα .nil))) = _
    erw [B.id_vcomp, BicatPath1.evalCompHom_singleton, stToFun_mapCompHom_app T β α a (T.id₁ a)]
    rfl
  rw [hR, hS]
  let mβ := (T.comp a a b).mapHom2 (a := (g, T.id₁ a)) (b := (h, T.id₁ a))
    (f := (β, (T.unit a).mapHom ())) (g := (β, T.id₂ (T.id₁ a))) (B.id₂ β, (T.unit a).mapIdInv ())
  let mα := (T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (g, T.id₁ a))
    (f := (α, (T.unit a).mapHom ())) (g := (α, T.id₂ (T.id₁ a))) (B.id₂ α, (T.unit a).mapIdInv ())
  change B.vcomp
      (B.vcomp (B.rightUnitorInv uβα)
        ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (h, T.id₁ a))
          (f := (B.comp₁ β α, (T.unit a).mapHom ())) (g := (B.comp₁ β α, T.id₂ (T.id₁ a)))
          (B.id₂ (B.comp₁ β α), (T.unit a).mapIdInv ())))
      (B.vcomp ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (h, T.id₁ a))
          (f := (B.comp₁ β α, (T.hom a a).comp₁ ((T.unit a).mapHom ()) ((T.unit a).mapHom ())))
          (g := (B.comp₁ β α, (T.unit a).mapHom ()))
          (B.id₂ (B.comp₁ β α), (T.unit a).mapCompHom () ()))
        ((T.comp a a b).mapCompHom (a := (f, T.id₁ a)) (b := (g, T.id₁ a)) (c := (h, T.id₁ a))
          (β, (T.unit a).mapHom ()) (α, (T.unit a).mapHom ()))) =
    B.vcomp
      (B.vcomp
        (B.vcomp (B.hcomp ((gpsCompL₂_vcomp_hom T a a b β α).app (T.id₁ a)) (B.id₂ (B.id₁ (T.comp₁ f (T.id₁ a)))))
          (B.assocInv uβ uα (B.id₁ (T.comp₁ f (T.id₁ a)))))
        (B.hcomp (B.rightUnitorHom uβ) (B.id₂ (B.comp₁ uα (B.id₁ (T.comp₁ f (T.id₁ a)))))))
      (B.hcomp (B.vcomp (B.rightUnitorInv uβ) mβ) (B.vcomp (B.rightUnitorInv uα) mα))
  have hSp : B.hcomp (B.vcomp (B.rightUnitorInv uβ) mβ) (B.vcomp (B.rightUnitorInv uα) mα) =
      B.vcomp (B.hcomp (B.rightUnitorInv uβ) (B.rightUnitorInv uα)) (B.hcomp mβ mα) := by
    rw [B.interchange]
  erw [hSp, B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc,
      ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom uβ) _) (B.hcomp (B.rightUnitorInv uβ) _),
      B.interchange, B.rightUnitor_hom_inv, B.id_vcomp,
      ← B.vcomp_assoc (B.assocInv uβ uα _), ← B.rightUnitorInv_comp uβ uα,
      ← B.vcomp_assoc (B.hcomp ((gpsCompL₂_vcomp_hom T a a b β α).app (T.id₁ a)) _),
      B.rightUnitorInv_natural ((gpsCompL₂_vcomp_hom T a a b β α).app (T.id₁ a)),
      B.vcomp_assoc]
  refine congrArg (B.vcomp (B.rightUnitorInv uβα)) ?_
  change B.vcomp ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (h, T.id₁ a))
          (f := (B.comp₁ β α, (T.unit a).mapHom ())) (g := (B.comp₁ β α, T.id₂ (T.id₁ a)))
          (B.id₂ (B.comp₁ β α), (T.unit a).mapIdInv ()))
      (B.vcomp ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (h, T.id₁ a))
          (f := (B.comp₁ β α, (T.hom a a).comp₁ ((T.unit a).mapHom ()) ((T.unit a).mapHom ())))
          (g := (B.comp₁ β α, (T.unit a).mapHom ()))
          (B.id₂ (B.comp₁ β α), (T.unit a).mapCompHom () ()))
        ((T.comp a a b).mapCompHom (a := (f, T.id₁ a)) (b := (g, T.id₁ a)) (c := (h, T.id₁ a))
          (β, (T.unit a).mapHom ()) (α, (T.unit a).mapHom ()))) =
    B.vcomp (B.vcomp ((T.comp a a b).mapHom2 (a := (f, T.id₁ a)) (b := (h, T.id₁ a))
          (f := (B.comp₁ β α, (T.hom a a).comp₁ (T.id₂ (T.id₁ a)) (T.id₂ (T.id₁ a))))
          (g := (B.comp₁ β α, T.id₂ (T.id₁ a)))
          (B.id₂ (B.comp₁ β α), (T.hom a a).leftUnitorHom (T.id₂ (T.id₁ a))))
        ((T.comp a a b).mapCompHom (a := (f, T.id₁ a)) (b := (g, T.id₁ a)) (c := (h, T.id₁ a))
          (β, T.id₂ (T.id₁ a)) (α, T.id₂ (T.id₁ a))))
      (B.hcomp mβ mα)
  rw [B.vcomp_assoc]
  have hNat := (T.comp a a b).mapComp_natural
    (a := (f, T.id₁ a)) (b := (g, T.id₁ a)) (c := (h, T.id₁ a))
    (g₁ := (β, (T.unit a).mapHom ())) (g₂ := (β, T.id₂ (T.id₁ a)))
    (f₁ := (α, (T.unit a).mapHom ())) (f₂ := (α, T.id₂ (T.id₁ a)))
    (B.id₂ β, (T.unit a).mapIdInv ()) (B.id₂ α, (T.unit a).mapIdInv ())
  erw [← hNat]
  rw [← B.vcomp_assoc, ← (T.comp a a b).map_vcomp, ← B.vcomp_assoc, ← (T.comp a a b).map_vcomp]
  refine congrArg (fun m => B.vcomp ((T.comp a a b).mapHom2 m) _) ?_
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]; rw [B.id_vcomp, B.hcomp_id, B.id_vcomp]
  · dsimp only [Bicategory.prod]; exact unit_mapIdInv_comp T a

/-- Unit forward pseudonatural transformation `Id_{T.hom a b} ⇒ stInvFun ∘ stToFun`. -/
private def stUnitTo (T : GPSTricategory) (a b : T.Obj) :
    PseudonaturalTrans (Pseudofunctor.id (T.hom a b)) ((stInvFun T a b).comp (stToFun T a b)) :=
  let B := T.hom a b
  let θ := (T.rightUnitor a b).symm.toFun
  let F := stRightUnitSrc T a b
  let G := (stInvFun T a b).comp (stToFun T a b)
  {
    app := θ.app
    natHom := fun {x _} f => B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (θ.app x))) (θ.natHom f)
    natInv := fun {x _} f => B.vcomp (θ.natInv f) (B.hcomp (stUnitIsoInv T f) (B.id₂ (θ.app x)))
    nat_inv_hom := fun {x _} f => by
      erw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (stUnitIsoInv T f) _),
          B.interchange, stUnitIso_inv_hom T f, B.id_vcomp, B.hcomp_id, B.id_vcomp, θ.nat_inv_hom f]
      rfl
    nat_hom_inv := fun {x _} f => by
      erw [B.vcomp_assoc, ← B.vcomp_assoc (θ.natHom f), θ.nat_hom_inv f, B.id_vcomp,
          B.interchange, stUnitIso_hom_inv T f, B.id_vcomp, B.hcomp_id]
    nat_naturality := fun {x _} {f₁ f₂} α => by
      erw [← B.vcomp_assoc, B.interchange, B.id_vcomp, stUnitIso_naturality T α,
          ← B.id_vcomp (B.id₂ (θ.app x)), ← B.interchange, B.id_vcomp (B.id₂ (θ.app x)),
          B.vcomp_assoc, θ.nat_naturality α, B.vcomp_assoc]
      rfl
    nat_id := fun x => by
      erw [B.vcomp_assoc, ← θ.nat_id x, ← B.vcomp_assoc (B.hcomp (stUnitIsoHom T (B.id₁ x)) _),
          B.interchange, stUnitIso_compat_id T x, B.id_vcomp]
      rfl
    nat_comp := fun {x y z} g f => by
      erw [B.vcomp_assoc, θ.nat_comp g f,
          ← B.vcomp_assoc (B.hcomp (stUnitIsoHom T (B.comp₁ g f)) _), B.interchange, B.id_vcomp,
          stUnitIso_compat_comp T g f]
      have hSp0 : B.hcomp (B.vcomp (G.mapCompHom g f) (B.hcomp (stUnitIsoHom T g) (stUnitIsoHom T f))) (B.id₂ (θ.app x)) =
          B.vcomp (B.hcomp (G.mapCompHom g f) (B.id₂ (θ.app x)))
            (B.hcomp (B.hcomp (stUnitIsoHom T g) (stUnitIsoHom T f)) (B.id₂ (θ.app x))) := by
        erw [B.interchange, B.id_vcomp]
      erw [hSp0, B.vcomp_assoc]
      refine congrArg (B.vcomp _) ?_
      erw [← B.vcomp_assoc (B.hcomp (B.hcomp (stUnitIsoHom T g) (stUnitIsoHom T f)) _),
          B.assocInv_natural (stUnitIsoHom T g) (stUnitIsoHom T f) (B.id₂ (θ.app x)), B.vcomp_assoc]
      refine congrArg (B.vcomp _) ?_
      have hSp1 : B.hcomp (B.id₂ (G.mapHom g)) (B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (θ.app x))) (θ.natHom f)) =
          B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (B.hcomp (stUnitIsoHom T f) (B.id₂ (θ.app x))))
            (B.hcomp (B.id₂ (G.mapHom g)) (θ.natHom f)) := by
        erw [B.interchange, B.id_vcomp]
      have hSp2 : B.hcomp (B.vcomp (B.hcomp (stUnitIsoHom T g) (B.id₂ (θ.app y))) (θ.natHom g)) (B.id₂ f) =
          B.vcomp (B.hcomp (B.hcomp (stUnitIsoHom T g) (B.id₂ (θ.app y))) (B.id₂ f))
            (B.hcomp (θ.natHom g) (B.id₂ f)) := by
        erw [B.interchange, B.id_vcomp]
      erw [hSp1, hSp2]
      have hSwap1 : B.vcomp (B.hcomp (stUnitIsoHom T g) (B.hcomp (stUnitIsoHom T f) (B.id₂ (θ.app x))))
          (B.hcomp (B.id₂ (F.mapHom g)) (θ.natHom f)) =
          B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (B.hcomp (stUnitIsoHom T f) (B.id₂ (θ.app x))))
            (B.vcomp (B.hcomp (B.id₂ (G.mapHom g)) (θ.natHom f))
              (B.hcomp (stUnitIsoHom T g) (B.id₂ (B.comp₁ (θ.app y) f)))) := by
        erw [B.interchange, B.vcomp_id,
            B.interchange, B.id_vcomp, B.vcomp_id,
            B.interchange, B.id_vcomp]
        rfl
      erw [← B.vcomp_assoc (B.hcomp (stUnitIsoHom T g) _), hSwap1]
      erw [B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc]
      refine congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_)
      erw [← B.vcomp_assoc (B.hcomp (stUnitIsoHom T g) _), ← B.hcomp_id (θ.app y) f,
          B.assoc_natural (stUnitIsoHom T g) (B.id₂ (θ.app y)) (B.id₂ f), B.vcomp_assoc,
          B.vcomp_assoc (B.hcomp (B.hcomp (stUnitIsoHom T g) (B.id₂ (θ.app y))) (B.id₂ f))]
      rfl
  }

/-- Unit inverse pseudonatural transformation `stInvFun ∘ stToFun ⇒ Id_{T.hom a b}`. -/
private def stUnitInv (T : GPSTricategory) (a b : T.Obj) :
    PseudonaturalTrans ((stInvFun T a b).comp (stToFun T a b)) (Pseudofunctor.id (T.hom a b)) :=
  let B := T.hom a b
  let e := (T.rightUnitor a b).symm
  let F := stRightUnitSrc T a b
  let G := (stInvFun T a b).comp (stToFun T a b)
  {
    app := e.invFun.app
    natHom := fun {_ y} f => B.vcomp (e.invFun.natHom f) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f))
    natInv := fun {_ y} f => B.vcomp (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoHom T f)) (e.invFun.natInv f)
    nat_inv_hom := fun {_ y} f => by
      erw [B.vcomp_assoc, ← B.vcomp_assoc (e.invFun.natInv f), e.invFun.nat_inv_hom f, B.id_vcomp,
          B.interchange, B.id_vcomp, stUnitIso_hom_inv T f, B.hcomp_id]
    nat_hom_inv := fun {_ y} f => by
      erw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f)),
          B.interchange, B.id_vcomp, stUnitIso_inv_hom T f, B.hcomp_id, B.id_vcomp, e.invFun.nat_hom_inv f]
      rfl
    nat_naturality := fun {_ y} {f₁ f₂} α => by
      erw [← B.vcomp_assoc, e.invFun.nat_naturality α, B.vcomp_assoc, B.vcomp_assoc,
          B.interchange, B.id_vcomp, stUnitIso_inv_naturality T α,
          ← B.id_vcomp (B.id₂ (e.invFun.app y)), ← B.interchange, B.id_vcomp (B.id₂ (e.invFun.app y))]
      rfl
    nat_id := fun x => by
      have hInvId : B.vcomp (stUnitIsoInv T (B.id₁ x)) (G.mapIdHom x) = F.mapIdHom x := by
        erw [← stUnitIso_compat_id T x, ← B.vcomp_assoc, stUnitIso_inv_hom T (B.id₁ x), B.id_vcomp]
      erw [B.vcomp_assoc, B.interchange, B.id_vcomp, hInvId, e.invFun.nat_id x]
      rfl
    nat_comp := fun {x y z} g f => by
      have hInvComp : B.vcomp (stUnitIsoInv T (B.comp₁ g f)) (G.mapCompHom g f) =
          B.vcomp (F.mapCompHom g f) (B.hcomp (stUnitIsoInv T g) (stUnitIsoInv T f)) := by
        have h := congrArg (fun t => B.vcomp (stUnitIsoInv T (B.comp₁ g f))
          (B.vcomp t (B.hcomp (stUnitIsoInv T g) (stUnitIsoInv T f)))) (stUnitIso_compat_comp T g f)
        erw [← B.vcomp_assoc (stUnitIsoInv T (B.comp₁ g f)),
            ← B.vcomp_assoc (stUnitIsoInv T (B.comp₁ g f)),
            stUnitIso_inv_hom T (B.comp₁ g f), B.id_vcomp,
            B.vcomp_assoc (G.mapCompHom g f), B.interchange,
            stUnitIso_hom_inv T g, stUnitIso_hom_inv T f, B.hcomp_id, B.vcomp_id] at h
        exact h.symm
      erw [B.vcomp_assoc, B.interchange, B.id_vcomp, hInvComp,
          ← B.id_vcomp (B.id₂ (e.invFun.app z)), ← B.interchange, ← B.vcomp_assoc, e.invFun.nat_comp g f]
      have hSp1 : B.hcomp (B.id₂ g) (B.vcomp (e.invFun.natHom f) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f))) =
          B.vcomp (B.hcomp (B.id₂ g) (e.invFun.natHom f))
            (B.hcomp (B.id₂ g) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f))) := by
        rw [B.interchange, B.id_vcomp]
      have hSp2 : B.hcomp (B.vcomp (e.invFun.natHom g) (B.hcomp (B.id₂ (e.invFun.app z)) (stUnitIsoInv T g))) (B.id₂ (G.mapHom f)) =
          B.vcomp (B.hcomp (e.invFun.natHom g) (B.id₂ (G.mapHom f)))
            (B.hcomp (B.hcomp (B.id₂ (e.invFun.app z)) (stUnitIsoInv T g)) (B.id₂ (G.mapHom f))) := by
        erw [B.interchange, B.id_vcomp]
      erw [B.id_vcomp (B.id₂ (e.invFun.app z)), hSp1, hSp2]
      erw [B.vcomp_assoc, B.vcomp_assoc]
      refine congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_)
      erw [B.vcomp_assoc, B.vcomp_assoc (B.hcomp (B.id₂ g) (e.invFun.natHom f))]
      refine congrArg (B.vcomp _) ?_
      erw [B.vcomp_assoc, B.vcomp_assoc,
          ← B.assocInv_natural (B.id₂ (e.invFun.app z)) (stUnitIsoInv T g) (stUnitIsoInv T f),
          ← B.vcomp_assoc (B.hcomp (B.id₂ g) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f))),
          B.assoc_natural (B.id₂ g) (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f),
          B.hcomp_id g (e.invFun.app y), B.vcomp_assoc]
      refine congrArg (B.vcomp _) ?_
      have hSwap : B.vcomp (B.hcomp (B.id₂ (B.comp₁ g (e.invFun.app y))) (stUnitIsoInv T f))
          (B.hcomp (e.invFun.natHom g) (B.id₂ (G.mapHom f))) =
          B.vcomp (B.hcomp (e.invFun.natHom g) (B.id₂ (F.mapHom f)))
            (B.hcomp (B.id₂ (B.comp₁ (e.invFun.app z) (F.mapHom g))) (stUnitIsoInv T f)) := by
        erw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
        rfl
      erw [B.vcomp_assoc (B.hcomp (e.invFun.natHom g) (B.id₂ (G.mapHom f))),
          ← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ g (e.invFun.app y))) (stUnitIsoInv T f)),
          hSwap, B.vcomp_assoc]
      refine congrArg (B.vcomp _) ?_
      erw [← B.vcomp_assoc (B.hcomp (B.id₂ (B.comp₁ (e.invFun.app z) (F.mapHom g))) (stUnitIsoInv T f)),
          B.interchange, B.id_vcomp, B.vcomp_id]
      rfl
  }

/-- Unit pseudonatural adjoint equivalence
`stUnit T a b : Id_{T.hom a b} ≃ stInvFun T a b ∘ stToFun T a b`. -/
def stUnit (T : GPSTricategory) (a b : T.Obj) :
    PseudonaturalAdjointEquiv (Pseudofunctor.id (T.hom a b))
      ((stInvFun T a b).comp (stToFun T a b)) :=
  let B := T.hom a b
  let e := (T.rightUnitor a b).symm
  let F := stRightUnitSrc T a b
  let G := (stInvFun T a b).comp (stToFun T a b)
  {
    toFun := stUnitTo T a b
    invFun := stUnitInv T a b
    unit := mkInvModEnd
      { app := e.unit.hom.app
        naturality := fun {x y} f => by
          dsimp only [PseudonaturalTrans.vcomp, stUnitTo, stUnitInv]
          have hS1 : B.hcomp (B.id₂ (e.invFun.app y)) (B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (e.toFun.app x))) (e.toFun.natHom f)) =
              B.vcomp (B.hcomp (B.id₂ (e.invFun.app y)) (B.hcomp (stUnitIsoHom T f) (B.id₂ (e.toFun.app x))))
                (B.hcomp (B.id₂ (e.invFun.app y)) (e.toFun.natHom f)) := by
            rw [B.interchange, B.id_vcomp]
          have hS2 : B.hcomp (B.vcomp (e.invFun.natHom f) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f))) (B.id₂ (e.toFun.app x)) =
              B.vcomp (B.hcomp (e.invFun.natHom f) (B.id₂ (e.toFun.app x)))
                (B.hcomp (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f)) (B.id₂ (e.toFun.app x))) := by
            rw [B.interchange, B.id_vcomp]
          erw [hS1, hS2]
          have hCancel : B.vcomp
              (B.hcomp (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f)) (B.id₂ (e.toFun.app x)))
              (B.vcomp (B.assocInv (e.invFun.app y) (G.mapHom f) (e.toFun.app x))
                (B.hcomp (B.id₂ (e.invFun.app y)) (B.hcomp (stUnitIsoHom T f) (B.id₂ (e.toFun.app x))))) =
              B.assocInv (e.invFun.app y) (F.mapHom f) (e.toFun.app x) := by
            erw [← B.vcomp_assoc, B.assocInv_natural (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f) (B.id₂ (e.toFun.app x)),
                B.vcomp_assoc, B.interchange, B.id_vcomp, B.interchange, stUnitIso_inv_hom T f, B.id_vcomp,
                B.hcomp_id, B.hcomp_id, B.vcomp_id]
            rfl
          erw [B.vcomp_assoc (B.hcomp (e.invFun.natHom f) _),
              B.vcomp_assoc (B.hcomp (B.id₂ (e.invFun.app y)) (B.hcomp (stUnitIsoHom T f) _)),
              ← B.vcomp_assoc (B.assocInv (e.invFun.app y) (G.mapHom f) (e.toFun.app x)),
              ← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f)) _),
              hCancel]
          exact e.unit.hom.naturality f }
      e.unit.inv.app e.unit.inv_hom e.unit.hom_inv
    counit := mkInvModEnd
      { app := e.counit.hom.app
        naturality := fun {x y} f => by
          dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, stUnitTo, stUnitInv]
          have hNat := e.counit.hom.naturality f
          dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id] at hNat
          have hS1 : B.hcomp (B.id₂ (e.toFun.app y)) (B.vcomp (e.invFun.natHom f) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f))) =
              B.vcomp (B.hcomp (B.id₂ (e.toFun.app y)) (e.invFun.natHom f))
                (B.hcomp (B.id₂ (e.toFun.app y)) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f))) := by
            rw [B.interchange, B.id_vcomp]
          have hS2 : B.hcomp (B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (e.toFun.app x))) (e.toFun.natHom f)) (B.id₂ (e.invFun.app x)) =
              B.vcomp (B.hcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (e.toFun.app x))) (B.id₂ (e.invFun.app x)))
                (B.hcomp (e.toFun.natHom f) (B.id₂ (e.invFun.app x))) := by
            rw [B.interchange, B.id_vcomp]
          erw [hS1, hS2]
          have hConj := congrArg (fun t => B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (B.id₁ (F.mapObj x))))
            (B.vcomp t (B.hcomp (B.id₂ (B.comp₁ (e.toFun.app y) (e.invFun.app y))) (stUnitIsoInv T f)))) hNat
          have hL : B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (B.id₁ (F.mapObj x))))
              (B.vcomp (B.vcomp (B.hcomp (B.id₂ (F.mapHom f)) (e.counit.hom.app x))
                (B.vcomp (B.assocHom (F.mapHom f) (e.toFun.app x) (e.invFun.app x))
                  (B.vcomp (B.hcomp (e.toFun.natHom f) (B.id₂ (e.invFun.app x)))
                    (B.vcomp (B.assocInv (e.toFun.app y) f (e.invFun.app x))
                      (B.vcomp (B.hcomp (B.id₂ (e.toFun.app y)) (e.invFun.natHom f))
                        (B.assocHom (e.toFun.app y) (e.invFun.app y) (F.mapHom f)))))))
                (B.hcomp (B.id₂ (B.comp₁ (e.toFun.app y) (e.invFun.app y))) (stUnitIsoInv T f))) =
              B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (e.counit.hom.app x))
                (B.vcomp (B.assocHom (G.mapHom f) (e.toFun.app x) (e.invFun.app x))
                  (B.vcomp (B.hcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (e.toFun.app x))) (B.id₂ (e.invFun.app x)))
                    (B.vcomp (B.hcomp (e.toFun.natHom f) (B.id₂ (e.invFun.app x)))
                      (B.vcomp (B.assocInv (e.toFun.app y) f (e.invFun.app x))
                        (B.vcomp (B.hcomp (B.id₂ (e.toFun.app y)) (e.invFun.natHom f))
                          (B.vcomp (B.hcomp (B.id₂ (e.toFun.app y)) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f)))
                            (B.assocHom (e.toFun.app y) (e.invFun.app y) (G.mapHom f)))))))) := by
            simp only [B.vcomp_assoc]
            have hSwL : B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (B.id₁ (F.mapObj x))))
                (B.hcomp (B.id₂ (F.mapHom f)) (e.counit.hom.app x)) =
                B.vcomp (B.hcomp (B.id₂ (G.mapHom f)) (e.counit.hom.app x))
                  (B.hcomp (stUnitIsoHom T f) (B.id₂ (B.comp₁ (e.toFun.app x) (e.invFun.app x)))) := by
              erw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
              rfl
            have hR : B.vcomp (B.assocHom (e.toFun.app y) (e.invFun.app y) (F.mapHom f))
                (B.hcomp (B.id₂ (B.comp₁ (e.toFun.app y) (e.invFun.app y))) (stUnitIsoInv T f)) =
                B.vcomp (B.hcomp (B.id₂ (e.toFun.app y)) (B.hcomp (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f)))
                  (B.assocHom (e.toFun.app y) (e.invFun.app y) (G.mapHom f)) := by
              erw [← B.hcomp_id (e.toFun.app y) (e.invFun.app y)]
              exact (B.assoc_natural (B.id₂ (e.toFun.app y)) (B.id₂ (e.invFun.app y)) (stUnitIsoInv T f)).symm
            erw [← B.vcomp_assoc (B.hcomp (stUnitIsoHom T f) _), hSwL, B.vcomp_assoc,
                ← B.vcomp_assoc (B.hcomp (stUnitIsoHom T f) _),
                ← B.hcomp_id (e.toFun.app x) (e.invFun.app x),
                ← B.vcomp_assoc (B.hcomp (stUnitIsoHom T f) _),
                B.assoc_natural (stUnitIsoHom T f) (B.id₂ (e.toFun.app x)) (B.id₂ (e.invFun.app x)),
                B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc, hR]
            rfl
          have hR : B.vcomp (B.hcomp (stUnitIsoHom T f) (B.id₂ (B.id₁ (F.mapObj x))))
              (B.vcomp (B.vcomp (B.vcomp (B.rightUnitorInv (F.mapHom f)) (B.leftUnitorHom (F.mapHom f)))
                  (B.hcomp (e.counit.hom.app y) (B.id₂ (F.mapHom f))))
                (B.hcomp (B.id₂ (B.comp₁ (e.toFun.app y) (e.invFun.app y))) (stUnitIsoInv T f))) =
              B.vcomp (B.vcomp (B.rightUnitorInv (G.mapHom f)) (B.leftUnitorHom (G.mapHom f)))
                (B.hcomp (e.counit.hom.app y) (B.id₂ (G.mapHom f))) := by
            have hSwR : B.vcomp (B.hcomp (e.counit.hom.app y) (B.id₂ (F.mapHom f)))
                (B.hcomp (B.id₂ (B.comp₁ (e.toFun.app y) (e.invFun.app y))) (stUnitIsoInv T f)) =
                B.vcomp (B.hcomp (B.id₂ (B.id₁ (F.mapObj y))) (stUnitIsoInv T f))
                  (B.hcomp (e.counit.hom.app y) (B.id₂ (G.mapHom f))) := by
              erw [B.interchange, B.interchange, B.id_vcomp, B.vcomp_id, B.vcomp_id, B.id_vcomp]
              rfl
            simp only [B.vcomp_assoc]
            erw [hSwR, ← B.vcomp_assoc (B.leftUnitorHom (F.mapHom f)),
                ← B.leftUnitor_natural (stUnitIsoInv T f),
                ← B.vcomp_assoc (B.hcomp (stUnitIsoHom T f) _),
                B.rightUnitorInv_natural (stUnitIsoHom T f), B.vcomp_assoc,
                B.vcomp_assoc (stUnitIsoInv T f),
                ← B.vcomp_assoc (stUnitIsoHom T f) (stUnitIsoInv T f), stUnitIso_hom_inv T f, B.id_vcomp]
            rfl
          have hDone := hL.symm.trans (hConj.trans hR)
          erw [B.vcomp_assoc, B.vcomp_assoc]
          exact hDone }
      e.counit.inv.app e.counit.inv_hom e.counit.hom_inv
    triangle_left := e.triangle_left
    triangle_right := e.triangle_right
  }

end StUnit

/-! ## Section 3a: Pointwise Adjoint Equivalences Lift to `PseudonaturalAdjointEquiv` -/

section PointwiseAdjEquiv

/-- An internal adjoint equivalence in a weak bicategory `C` with forward 1-cell `to`. -/
structure BicatAdjEquiv (C : Bicategory) {x y : C.Obj} (to : C.Hom x y) where
  inv : C.Hom y x
  unitHom : C.Hom2 (C.id₁ x) (C.comp₁ inv to)
  unitInv : C.Hom2 (C.comp₁ inv to) (C.id₁ x)
  unit_inv_hom : C.vcomp unitInv unitHom = C.id₂ (C.id₁ x)
  unit_hom_inv : C.vcomp unitHom unitInv = C.id₂ (C.comp₁ inv to)
  counitHom : C.Hom2 (C.comp₁ to inv) (C.id₁ y)
  counitInv : C.Hom2 (C.id₁ y) (C.comp₁ to inv)
  counit_inv_hom : C.vcomp counitInv counitHom = C.id₂ (C.comp₁ to inv)
  counit_hom_inv : C.vcomp counitHom counitInv = C.id₂ (C.id₁ y)
  triL : C.vcomp (C.leftUnitorHom to)
      (C.vcomp (C.hcomp counitHom (C.id₂ to))
        (C.vcomp (C.assocInv to inv to)
          (C.vcomp (C.hcomp (C.id₂ to) unitHom) (C.rightUnitorInv to)))) = C.id₂ to
  triR : C.vcomp (C.rightUnitorHom inv)
      (C.vcomp (C.hcomp (C.id₂ inv) counitHom)
        (C.vcomp (C.assocHom inv to inv)
          (C.vcomp (C.hcomp unitHom (C.id₂ inv)) (C.leftUnitorInv inv)))) = C.id₂ inv

private theorem bicat_hcomp_id_vcomp {C : Bicategory} {p q r : C.Obj} {u v w : C.Hom p q}
    (k : C.Hom q r) (x : C.Hom2 v w) (y : C.Hom2 u v) :
    C.hcomp (C.id₂ k) (C.vcomp x y) = C.vcomp (C.hcomp (C.id₂ k) x) (C.hcomp (C.id₂ k) y) := by
  rw [C.interchange, C.id_vcomp]

private theorem bicat_hcomp_vcomp_id {C : Bicategory} {p q r : C.Obj} {u v w : C.Hom q r}
    (k : C.Hom p q) (x : C.Hom2 v w) (y : C.Hom2 u v) :
    C.hcomp (C.vcomp x y) (C.id₂ k) = C.vcomp (C.hcomp x (C.id₂ k)) (C.hcomp y (C.id₂ k)) := by
  rw [C.interchange, C.id_vcomp]

/-- Left whiskering by an equivalence 1-cell is injective on 2-cells. -/
private theorem BicatAdjEquiv.cancel_whiskerL {C : Bicategory} {x y z : C.Obj}
    {to : C.Hom x y} (e : BicatAdjEquiv C to)
    {u v : C.Hom z x} {α β : C.Hom2 u v}
    (h : C.hcomp (C.id₂ to) α = C.hcomp (C.id₂ to) β) : α = β := by
  have h1 := congrArg (fun t =>
    C.vcomp (C.hcomp e.unitInv (C.id₂ v))
      (C.vcomp (C.assocInv e.inv to v)
        (C.vcomp (C.hcomp (C.id₂ e.inv) t)
          (C.vcomp (C.assocHom e.inv to u) (C.hcomp e.unitHom (C.id₂ u)))))) h
  have hsimp : ∀ {w : C.Hom2 u v},
      C.vcomp (C.hcomp e.unitInv (C.id₂ v))
        (C.vcomp (C.assocInv e.inv to v)
          (C.vcomp (C.hcomp (C.id₂ e.inv) (C.hcomp (C.id₂ to) w))
            (C.vcomp (C.assocHom e.inv to u) (C.hcomp e.unitHom (C.id₂ u))))) =
      C.hcomp (C.id₂ (C.id₁ x)) w := by
    intro w
    rw [← C.vcomp_assoc (C.assocInv e.inv to v),
        ← C.assocInv_natural (C.id₂ e.inv) (C.id₂ to) w, C.hcomp_id,
        C.vcomp_assoc, ← C.vcomp_assoc (C.assocInv e.inv to u), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc, C.interchange, C.id_vcomp, C.vcomp_id,
        C.interchange, e.unit_inv_hom, C.vcomp_id]
  rw [hsimp, hsimp] at h1
  exact C.cancel_whiskerL_id h1

/-- Rearranged left triangle identity:
`λ_to ∘ (ε ⋆ id_to) ∘ α⁻¹_{to, inv, to} = ρ_to ∘ (id_to ⋆ η⁻¹)`. -/
private theorem BicatAdjEquiv.triL_rearr {C : Bicategory} {x y : C.Obj}
    {to : C.Hom x y} (e : BicatAdjEquiv C to) :
    C.vcomp (C.leftUnitorHom to)
      (C.vcomp (C.hcomp e.counitHom (C.id₂ to)) (C.assocInv to e.inv to)) =
    C.vcomp (C.rightUnitorHom to) (C.hcomp (C.id₂ to) e.unitInv) := by
  have h := congrArg (fun t =>
    C.vcomp t (C.vcomp (C.rightUnitorHom to) (C.hcomp (C.id₂ to) e.unitInv))) e.triL
  rw [C.id_vcomp] at h
  simp only [C.vcomp_assoc] at h
  rw [← C.vcomp_assoc (C.rightUnitorInv to), C.rightUnitor_inv_hom, C.id_vcomp,
      C.interchange, C.id_vcomp, e.unit_hom_inv, C.hcomp_id, C.vcomp_id] at h
  exact h

/-- Key whiskering identity for the left-adjunction counit map `L u`:
`id_to ⋆ (λ_u ∘ (η⁻¹ ⋆ id_u) ∘ α⁻¹_{inv, to, u}) = λ_{to ∘ u} ∘ (ε ⋆ id_{to ∘ u}) ∘ α⁻¹_{to, inv, to ∘ u}`. -/
private theorem BicatAdjEquiv.whiskerL_counitMap {C : Bicategory} {x y z : C.Obj}
    {to : C.Hom x y} (e : BicatAdjEquiv C to) (u : C.Hom z x) :
    C.hcomp (C.id₂ to)
      (C.vcomp (C.leftUnitorHom u)
        (C.vcomp (C.hcomp e.unitInv (C.id₂ u)) (C.assocInv e.inv to u))) =
    C.vcomp (C.leftUnitorHom (C.comp₁ to u))
      (C.vcomp (C.hcomp e.counitHom (C.id₂ (C.comp₁ to u))) (C.assocInv to e.inv (C.comp₁ to u))) := by
  have h0 := congrArg (fun t => C.hcomp t (C.id₂ u)) e.triL_rearr
  have hL : C.hcomp (C.vcomp (C.leftUnitorHom to)
        (C.vcomp (C.hcomp e.counitHom (C.id₂ to)) (C.assocInv to e.inv to))) (C.id₂ u) =
      C.vcomp (C.leftUnitorHom (C.comp₁ to u))
        (C.vcomp (C.hcomp e.counitHom (C.id₂ (C.comp₁ to u)))
          (C.vcomp (C.assocInv to e.inv (C.comp₁ to u))
            (C.vcomp (C.hcomp (C.id₂ to) (C.assocHom e.inv to u)) (C.assocHom to (C.comp₁ e.inv to) u)))) := by
    rw [bicat_hcomp_vcomp_id, bicat_hcomp_vcomp_id, C.leftUnitor_comp to u, C.vcomp_assoc]
    refine congrArg (C.vcomp (C.hcomp (C.leftUnitorHom to) (C.id₂ u))) ?_
    rw [← C.vcomp_assoc (C.assocInv (C.id₁ y) to u),
        ← C.hcomp_id to u, ← C.assocInv_natural e.counitHom (C.id₂ to) (C.id₂ u), C.vcomp_assoc]
    refine congrArg (C.vcomp (C.hcomp (C.hcomp e.counitHom (C.id₂ to)) (C.id₂ u))) ?_
    have hp := C.pentagon to e.inv to u
    have h1 := congrArg (fun t => C.vcomp (C.assocInv (C.comp₁ to e.inv) to u)
      (C.vcomp (C.assocInv to e.inv (C.comp₁ to u))
        (C.vcomp t (C.hcomp (C.assocInv to e.inv to) (C.id₂ u))))) hp
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (C.assocInv to e.inv (C.comp₁ to u)) (C.assocHom to e.inv (C.comp₁ to u)),
        C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.assocInv (C.comp₁ to e.inv) to u) (C.assocHom (C.comp₁ to e.inv) to u),
        C.assoc_inv_hom, C.id_vcomp,
        C.interchange, C.assoc_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h1
    exact h1.symm
  have hR : C.hcomp (C.vcomp (C.rightUnitorHom to) (C.hcomp (C.id₂ to) e.unitInv)) (C.id₂ u) =
      C.vcomp (C.hcomp (C.id₂ to) (C.vcomp (C.leftUnitorHom u) (C.hcomp e.unitInv (C.id₂ u))))
        (C.assocHom to (C.comp₁ e.inv to) u) := by
    rw [bicat_hcomp_vcomp_id, ← C.triangle to u, C.vcomp_assoc,
        ← C.assoc_natural (C.id₂ to) e.unitInv (C.id₂ u), ← C.vcomp_assoc,
        C.interchange, C.id_vcomp]
  rw [hL, hR] at h0
  have h2 := congrArg (fun t => C.vcomp t
    (C.vcomp (C.assocInv to (C.comp₁ e.inv to) u) (C.hcomp (C.id₂ to) (C.assocInv e.inv to u)))) h0
  simp only [C.vcomp_assoc] at h2
  rw [← C.vcomp_assoc (C.assocHom to (C.comp₁ e.inv to) u) (C.assocInv to (C.comp₁ e.inv to) u),
      C.assoc_hom_inv, C.id_vcomp,
      C.interchange, C.id_vcomp, C.assoc_hom_inv, C.hcomp_id, C.vcomp_id,
      C.interchange, C.id_vcomp, C.vcomp_assoc] at h2
  exact h2.symm

/-- Mate building block `M_hom f : G f → θ_b ∘ (F f ∘ g_a)`. -/
private def mateMHom {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.Hom2 (G.mapHom f) (C.comp₁ (θ.app b) (C.comp₁ (F.mapHom f) (e a).inv)) :=
  C.vcomp (C.assocHom (θ.app b) (F.mapHom f) (e a).inv)
    (C.vcomp (C.hcomp (θ.natInv f) (C.id₂ (e a).inv))
      (C.vcomp (C.assocInv (G.mapHom f) (θ.app a) (e a).inv)
        (C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (e a).counitInv)
          (C.rightUnitorInv (G.mapHom f)))))

/-- Inverse mate building block `M_inv f : θ_b ∘ (F f ∘ g_a) → G f`. -/
private def mateMInv {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.Hom2 (C.comp₁ (θ.app b) (C.comp₁ (F.mapHom f) (e a).inv)) (G.mapHom f) :=
  C.vcomp (C.rightUnitorHom (G.mapHom f))
    (C.vcomp (C.hcomp (C.id₂ (G.mapHom f)) (e a).counitHom)
      (C.vcomp (C.assocHom (G.mapHom f) (θ.app a) (e a).inv)
        (C.vcomp (C.hcomp (θ.natHom f) (C.id₂ (e a).inv))
          (C.assocInv (θ.app b) (F.mapHom f) (e a).inv))))

private theorem mateM_inv_hom {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (mateMInv θ e f) (mateMHom θ e f) = C.id₂ (G.mapHom f) := by
  dsimp only [mateMInv, mateMHom]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.assocInv (θ.app b) (F.mapHom f) (e a).inv), C.assoc_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (θ.natHom f) _), C.interchange, θ.nat_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.assocHom (G.mapHom f) (θ.app a) (e a).inv), C.assoc_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (G.mapHom f)) (e a).counitHom), C.interchange, C.id_vcomp,
      (e a).counit_hom_inv, C.hcomp_id, C.id_vcomp, C.rightUnitor_hom_inv]

private theorem mateM_hom_inv {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (mateMHom θ e f) (mateMInv θ e f) =
      C.id₂ (C.comp₁ (θ.app b) (C.comp₁ (F.mapHom f) (e a).inv)) := by
  dsimp only [mateMInv, mateMHom]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.rightUnitorInv (G.mapHom f)), C.rightUnitor_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (G.mapHom f)) (e a).counitInv), C.interchange, C.id_vcomp,
      (e a).counit_inv_hom, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.assocInv (G.mapHom f) (θ.app a) (e a).inv), C.assoc_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (θ.natInv f) _), C.interchange, θ.nat_inv_hom, C.id_vcomp, C.hcomp_id, C.id_vcomp,
      C.assoc_hom_inv]

/-- Mate 2-cell `mateNatHom f : g_b ∘ G f → F f ∘ g_a`. -/
private def mateNatHom {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.Hom2 (C.comp₁ (e b).inv (G.mapHom f)) (C.comp₁ (F.mapHom f) (e a).inv) :=
  C.vcomp (C.leftUnitorHom (C.comp₁ (F.mapHom f) (e a).inv))
    (C.vcomp (C.hcomp (e b).unitInv (C.id₂ (C.comp₁ (F.mapHom f) (e a).inv)))
      (C.vcomp (C.assocInv (e b).inv (θ.app b) (C.comp₁ (F.mapHom f) (e a).inv))
        (C.hcomp (C.id₂ (e b).inv) (mateMHom θ e f))))

/-- Inverse mate 2-cell `mateNatInv f : F f ∘ g_a → g_b ∘ G f`. -/
private def mateNatInv {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.Hom2 (C.comp₁ (F.mapHom f) (e a).inv) (C.comp₁ (e b).inv (G.mapHom f)) :=
  C.vcomp (C.hcomp (C.id₂ (e b).inv) (mateMInv θ e f))
    (C.vcomp (C.assocHom (e b).inv (θ.app b) (C.comp₁ (F.mapHom f) (e a).inv))
      (C.vcomp (C.hcomp (e b).unitHom (C.id₂ (C.comp₁ (F.mapHom f) (e a).inv)))
        (C.leftUnitorInv (C.comp₁ (F.mapHom f) (e a).inv))))

private theorem mateNat_inv_hom {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (mateNatInv θ e f) (mateNatHom θ e f) = C.id₂ (C.comp₁ (e b).inv (G.mapHom f)) := by
  dsimp only [mateNatInv, mateNatHom]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.leftUnitorInv _), C.leftUnitor_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (e b).unitHom _), C.interchange, (e b).unit_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.assocHom (e b).inv _ _), C.assoc_hom_inv, C.id_vcomp,
      C.interchange, C.id_vcomp, mateM_inv_hom, C.hcomp_id]

private theorem mateNat_hom_inv {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.vcomp (mateNatHom θ e f) (mateNatInv θ e f) = C.id₂ (C.comp₁ (F.mapHom f) (e a).inv) := by
  dsimp only [mateNatInv, mateNatHom]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (e b).inv) (mateMHom θ e f)), C.interchange, C.id_vcomp,
      mateM_hom_inv, C.hcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.assocInv (e b).inv _ _), C.assoc_inv_hom, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (e b).unitInv _), C.interchange, (e b).unit_inv_hom, C.id_vcomp,
      C.hcomp_id, C.id_vcomp, C.leftUnitor_hom_inv]

/-- Key whiskering identity for `mateNatHom`:
`id_{θ b} ⋆ mateNatHom f = M_hom f ∘ λ_{G f} ∘ (ε_b ⋆ id_{G f}) ∘ α⁻¹_{θ b, g_b, G f}`. -/
private theorem mate_whiskerL_app {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} (f : B.Hom a b) :
    C.hcomp (C.id₂ (θ.app b)) (mateNatHom θ e f) =
      C.vcomp (mateMHom θ e f)
        (C.vcomp (C.leftUnitorHom (G.mapHom f))
          (C.vcomp (C.hcomp (e b).counitHom (C.id₂ (G.mapHom f)))
            (C.assocInv (θ.app b) (e b).inv (G.mapHom f)))) := by
  dsimp only [mateNatHom]
  rw [← C.vcomp_assoc (C.hcomp (e b).unitInv _), ← C.vcomp_assoc (C.leftUnitorHom _),
      bicat_hcomp_id_vcomp,
      (e b).whiskerL_counitMap (C.comp₁ (F.mapHom f) (e a).inv),
      C.vcomp_assoc, C.vcomp_assoc,
      ← C.assocInv_natural (C.id₂ (θ.app b)) (C.id₂ (e b).inv) (mateMHom θ e f),
      C.hcomp_id,
      ← C.vcomp_assoc (C.hcomp (e b).counitHom _),
      C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.id_vcomp (e b).counitHom, ← C.vcomp_id (mateMHom θ e f), ← C.interchange,
      C.vcomp_id, C.id_vcomp, C.vcomp_assoc, ← C.vcomp_assoc (C.leftUnitorHom _),
      ← C.leftUnitor_natural (mateMHom θ e f), C.vcomp_assoc]

/-- Naturality of `θ.natInv` on 2-cells. -/
private theorem psNat_natInv_naturality {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) {a b : B.Obj} {f₁ f₂ : B.Hom a b} (α : B.Hom2 f₁ f₂) :
    C.vcomp (C.hcomp (C.id₂ (θ.app b)) (F.mapHom2 α)) (θ.natInv f₁) =
      C.vcomp (θ.natInv f₂) (C.hcomp (G.mapHom2 α) (C.id₂ (θ.app a))) := by
  have h := congrArg (fun t => C.vcomp (θ.natInv f₂) (C.vcomp t (θ.natInv f₁))) (θ.nat_naturality α)
  simp only [C.vcomp_assoc] at h
  rw [θ.nat_hom_inv, C.vcomp_id, ← C.vcomp_assoc (θ.natInv f₂) (θ.natHom f₂), θ.nat_inv_hom, C.id_vcomp] at h
  exact h.symm

private theorem mateNat_naturality {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b : B.Obj} {f₁ f₂ : B.Hom a b} (α : B.Hom2 f₁ f₂) :
    C.vcomp (C.hcomp (F.mapHom2 α) (C.id₂ (e a).inv)) (mateNatHom θ e f₁) =
      C.vcomp (mateNatHom θ e f₂) (C.hcomp (C.id₂ (e b).inv) (G.mapHom2 α)) := by
  apply (e b).cancel_whiskerL
  rw [bicat_hcomp_id_vcomp, bicat_hcomp_id_vcomp,
      mate_whiskerL_app θ e f₁, mate_whiskerL_app θ e f₂]
  have hM : C.vcomp (C.hcomp (C.id₂ (θ.app b)) (C.hcomp (F.mapHom2 α) (C.id₂ (e a).inv))) (mateMHom θ e f₁) =
      C.vcomp (mateMHom θ e f₂) (G.mapHom2 α) := by
    dsimp only [mateMHom]
    rw [← C.vcomp_assoc, C.assoc_natural (C.id₂ (θ.app b)) (F.mapHom2 α) (C.id₂ (e a).inv),
        C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (C.hcomp _ _) _), C.interchange, C.id_vcomp,
        psNat_natInv_naturality θ α, ← C.id_vcomp (C.id₂ (e a).inv), ← C.interchange,
        C.id_vcomp (C.id₂ (e a).inv), C.vcomp_assoc,
        ← C.vcomp_assoc (C.hcomp (C.hcomp (G.mapHom2 α) _) _),
        C.assocInv_natural (G.mapHom2 α) (C.id₂ (θ.app a)) (C.id₂ (e a).inv), C.hcomp_id,
        C.vcomp_assoc, ← C.vcomp_assoc (C.hcomp (G.mapHom2 α) _),
        C.interchange, C.vcomp_id, C.id_vcomp, ← C.id_vcomp (G.mapHom2 α), ← C.vcomp_id (e a).counitInv,
        ← C.interchange, C.vcomp_id, C.id_vcomp, C.vcomp_assoc,
        C.rightUnitorInv_natural (G.mapHom2 α)]
    simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc, hM]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp (mateMHom θ e f₂)) ?_
  rw [← C.vcomp_assoc (G.mapHom2 α), C.leftUnitor_natural (G.mapHom2 α), C.vcomp_assoc,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.id₁ (G.mapObj b))) _),
      C.interchange, C.id_vcomp, C.vcomp_id, ← C.vcomp_id (e b).counitHom, ← C.id_vcomp (G.mapHom2 α),
      ← C.interchange, C.id_vcomp, C.vcomp_id, C.vcomp_assoc,
      ← C.hcomp_id (θ.app b) (e b).inv,
      C.assocInv_natural (C.id₂ (θ.app b)) (C.id₂ (e b).inv) (G.mapHom2 α)]

private theorem mateNat_id {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a)) (a : B.Obj) :
    C.vcomp (C.hcomp (F.mapIdHom a) (C.id₂ (e a).inv))
      (C.vcomp (C.leftUnitorInv (e a).inv) (C.rightUnitorHom (e a).inv)) =
    C.vcomp (mateNatHom θ e (B.id₁ a)) (C.hcomp (C.id₂ (e a).inv) (G.mapIdHom a)) := by
  apply (e a).cancel_whiskerL
  rw [bicat_hcomp_id_vcomp, bicat_hcomp_id_vcomp, bicat_hcomp_id_vcomp, mate_whiskerL_app θ e (B.id₁ a)]
  have hRHS : C.vcomp (mateMHom θ e (B.id₁ a))
        (C.vcomp (C.leftUnitorHom (G.mapHom (B.id₁ a)))
          (C.vcomp (C.hcomp (e a).counitHom (C.id₂ (G.mapHom (B.id₁ a))))
            (C.vcomp (C.assocInv (θ.app a) (e a).inv (G.mapHom (B.id₁ a)))
              (C.hcomp (C.id₂ (θ.app a)) (C.hcomp (C.id₂ (e a).inv) (G.mapIdHom a)))))) =
      C.vcomp (C.assocHom (θ.app a) (F.mapHom (B.id₁ a)) (e a).inv)
        (C.vcomp (C.hcomp (C.hcomp (C.id₂ (θ.app a)) (F.mapIdHom a)) (C.id₂ (e a).inv))
          (C.vcomp (C.hcomp (C.vcomp (C.rightUnitorInv (θ.app a)) (C.leftUnitorHom (θ.app a))) (C.id₂ (e a).inv))
            (C.vcomp (C.assocInv (C.id₁ (G.mapObj a)) (θ.app a) (e a).inv)
              (C.vcomp (C.hcomp (C.id₂ (C.id₁ (G.mapObj a))) (e a).counitInv)
                (C.vcomp (C.rightUnitorInv (C.id₁ (G.mapObj a)))
                  (C.vcomp (C.leftUnitorHom (C.id₁ (G.mapObj a)))
                    (C.vcomp (C.hcomp (e a).counitHom (C.id₂ (C.id₁ (G.mapObj a))))
                      (C.assocInv (θ.app a) (e a).inv (C.id₁ (G.mapObj a)))))))))) := by
    have hSw1 : C.vcomp (C.hcomp (e a).counitHom (C.id₂ (G.mapHom (B.id₁ a))))
        (C.hcomp (C.id₂ (C.comp₁ (θ.app a) (e a).inv)) (G.mapIdHom a)) =
        C.vcomp (C.hcomp (C.id₂ (C.id₁ (G.mapObj a))) (G.mapIdHom a))
          (C.hcomp (e a).counitHom (C.id₂ (C.id₁ (G.mapObj a)))) := by
      rw [C.interchange, C.interchange, C.vcomp_id, C.id_vcomp, C.id_vcomp, C.vcomp_id]
    rw [← C.assocInv_natural (C.id₂ (θ.app a)) (C.id₂ (e a).inv) (G.mapIdHom a), C.hcomp_id,
        ← C.vcomp_assoc (C.hcomp (e a).counitHom _), hSw1]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.leftUnitorHom _), ← C.leftUnitor_natural (G.mapIdHom a)]
    dsimp only [mateMHom]
    simp only [C.vcomp_assoc]
    have hSw2 : C.vcomp (C.hcomp (C.id₂ (G.mapHom (B.id₁ a))) (e a).counitInv)
        (C.hcomp (G.mapIdHom a) (C.id₂ (C.id₁ (G.mapObj a)))) =
        C.vcomp (C.hcomp (G.mapIdHom a) (C.id₂ (C.comp₁ (θ.app a) (e a).inv)))
          (C.hcomp (C.id₂ (C.id₁ (G.mapObj a))) (e a).counitInv) := by
      rw [C.interchange, C.interchange, C.id_vcomp, C.vcomp_id, C.vcomp_id, C.id_vcomp]
    rw [← C.vcomp_assoc (C.rightUnitorInv (G.mapHom (B.id₁ a))),
        ← C.rightUnitorInv_natural (G.mapIdHom a)]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G.mapHom (B.id₁ a))) (e a).counitInv), hSw2]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.assocInv (G.mapHom (B.id₁ a)) _ _),
        ← C.hcomp_id (θ.app a) (e a).inv,
        ← C.assocInv_natural (G.mapIdHom a) (C.id₂ (θ.app a)) (C.id₂ (e a).inv)]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (C.hcomp (θ.natInv (B.id₁ a)) _), C.interchange, C.id_vcomp]
    have hNatId : C.vcomp (θ.natInv (B.id₁ a)) (C.hcomp (G.mapIdHom a) (C.id₂ (θ.app a))) =
        C.vcomp (C.hcomp (C.id₂ (θ.app a)) (F.mapIdHom a))
          (C.vcomp (C.rightUnitorInv (θ.app a)) (C.leftUnitorHom (θ.app a))) := by
      have h0 := congrArg (fun t => C.vcomp (θ.natInv (B.id₁ a))
        (C.vcomp t (C.vcomp (C.rightUnitorInv (θ.app a)) (C.leftUnitorHom (θ.app a))))) (θ.nat_id a)
      simp only [C.vcomp_assoc] at h0
      rw [← C.vcomp_assoc (C.rightUnitorHom _), C.rightUnitor_hom_inv, C.id_vcomp,
          C.leftUnitor_inv_hom, C.vcomp_id,
          ← C.vcomp_assoc (θ.natInv (B.id₁ a)), θ.nat_inv_hom, C.id_vcomp] at h0
      exact h0
    rw [hNatId, bicat_hcomp_vcomp_id]
    simp only [C.vcomp_assoc]
  rw [C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc, hRHS]
  rw [← C.vcomp_assoc (C.rightUnitorInv (C.id₁ (G.mapObj a))),
      ← C.leftUnitorInv_id_eq_rightUnitorInv_id, C.leftUnitor_inv_hom, C.id_vcomp]
  rw [← C.vcomp_assoc (C.assocHom (θ.app a) (F.mapHom (B.id₁ a)) (e a).inv),
      ← C.assoc_natural (C.id₂ (θ.app a)) (F.mapIdHom a) (C.id₂ (e a).inv), C.vcomp_assoc]
  refine congrArg (C.vcomp (C.hcomp (C.id₂ (θ.app a)) (C.hcomp (F.mapIdHom a) (C.id₂ (e a).inv)))) ?_
  rw [bicat_hcomp_vcomp_id, C.vcomp_assoc]
  have hTriInv : C.vcomp (C.assocHom (θ.app a) (C.id₁ (F.mapObj a)) (e a).inv)
      (C.hcomp (C.rightUnitorInv (θ.app a)) (C.id₂ (e a).inv)) =
      C.hcomp (C.id₂ (θ.app a)) (C.leftUnitorInv (e a).inv) := by
    have h0 := congrArg (fun t => C.vcomp (C.hcomp (C.id₂ (θ.app a)) (C.leftUnitorInv (e a).inv))
      (C.vcomp t (C.hcomp (C.rightUnitorInv (θ.app a)) (C.id₂ (e a).inv)))) (C.triangle (θ.app a) (e a).inv)
    simp only [C.vcomp_assoc] at h0
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ (θ.app a)) (C.leftUnitorInv (e a).inv)),
        C.interchange, C.id_vcomp, C.leftUnitor_inv_hom, C.hcomp_id, C.id_vcomp,
        C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h0
    exact h0
  rw [← C.vcomp_assoc (C.assocHom (θ.app a) (C.id₁ (F.mapObj a)) (e a).inv), hTriInv]
  refine congrArg (C.vcomp (C.hcomp (C.id₂ (θ.app a)) (C.leftUnitorInv (e a).inv))) ?_
  rw [← C.vcomp_assoc (C.hcomp (C.leftUnitorHom (θ.app a)) (C.id₂ (e a).inv)),
      ← C.leftUnitor_comp (θ.app a) (e a).inv,
      ← C.vcomp_assoc (C.leftUnitorHom (C.comp₁ (θ.app a) (e a).inv)),
      ← C.leftUnitor_natural (e a).counitInv, C.vcomp_assoc,
      ← C.vcomp_assoc (C.leftUnitorHom (C.id₁ (G.mapObj a))),
      C.leftUnitor_id_eq_rightUnitor_id, ← C.rightUnitor_natural (e a).counitHom,
      C.vcomp_assoc (e a).counitHom, ← C.vcomp_assoc (e a).counitInv (e a).counitHom, (e a).counit_inv_hom, C.id_vcomp,
      ← C.rightUnitor_comp (θ.app a) (e a).inv, C.vcomp_assoc, C.assoc_hom_inv, C.vcomp_id]

private theorem mateNat_comp {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a))
    {a b c : B.Obj} (g : B.Hom b c) (f : B.Hom a b) :
    C.vcomp (mateNatHom θ e (B.comp₁ g f)) (C.hcomp (C.id₂ (e c).inv) (G.mapCompHom g f)) =
    C.vcomp (C.hcomp (F.mapCompHom g f) (C.id₂ (e a).inv))
      (C.vcomp (C.assocInv (F.mapHom g) (F.mapHom f) (e a).inv)
        (C.vcomp (C.hcomp (C.id₂ (F.mapHom g)) (mateNatHom θ e f))
          (C.vcomp (C.assocHom (F.mapHom g) (e b).inv (G.mapHom f))
            (C.vcomp (C.hcomp (mateNatHom θ e g) (C.id₂ (G.mapHom f)))
              (C.assocInv (e c).inv (G.mapHom g) (G.mapHom f)))))) := by
  apply (e c).cancel_whiskerL
  have hLsplit : ∀ {p q r : C.Obj} {u v w : C.Hom p q} (k : C.Hom q r)
      (x : C.Hom2 v w) (y : C.Hom2 u v),
      C.hcomp (C.id₂ k) (C.vcomp x y) = C.vcomp (C.hcomp (C.id₂ k) x) (C.hcomp (C.id₂ k) y) := by
    intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
  rw [hLsplit, hLsplit, hLsplit, hLsplit, hLsplit, hLsplit, mate_whiskerL_app θ e (B.comp₁ g f)]
  let fc := θ.app c; let fb := θ.app b; let fa := θ.app a
  let gc := (e c).inv; let gb := (e b).inv; let ga := (e a).inv
  let Fg := F.mapHom g; let Ff := F.mapHom f; let Fgf := F.mapHom (B.comp₁ g f)
  let Gg := G.mapHom g; let Gf := G.mapHom f; let Ggf := G.mapHom (B.comp₁ g f)
  have hNatCompInv :
      C.vcomp (θ.natInv (B.comp₁ g f)) (C.hcomp (G.mapCompHom g f) (C.id₂ fa)) =
      C.vcomp (C.hcomp (C.id₂ fc) (F.mapCompHom g f))
        (C.vcomp (C.assocHom fc Fg Ff)
          (C.vcomp (C.hcomp (θ.natInv g) (C.id₂ Ff))
            (C.vcomp (C.assocInv Gg fb Ff)
              (C.vcomp (C.hcomp (C.id₂ Gg) (θ.natInv f))
                (C.assocHom Gg Gf fa))))) := by
    have h0 := congrArg (fun t => C.vcomp (θ.natInv (B.comp₁ g f))
      (C.vcomp t (C.vcomp (C.assocHom fc Fg Ff)
        (C.vcomp (C.hcomp (θ.natInv g) (C.id₂ Ff))
          (C.vcomp (C.assocInv Gg fb Ff)
            (C.vcomp (C.hcomp (C.id₂ Gg) (θ.natInv f))
              (C.assocHom Gg Gf fa))))))) (θ.nat_comp g f)
    simp only [C.vcomp_assoc] at h0
    rw [← C.vcomp_assoc (θ.natInv (B.comp₁ g f)) (θ.natHom (B.comp₁ g f)), θ.nat_inv_hom, C.id_vcomp] at h0
    rw [← C.vcomp_assoc (C.assocInv fc Fg Ff), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (θ.natHom g) _), C.interchange, θ.nat_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
        ← C.vcomp_assoc (C.assocHom Gg fb Ff), C.assoc_hom_inv, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.id₂ Gg) (θ.natHom f)), C.interchange, C.id_vcomp, θ.nat_hom_inv, C.hcomp_id, C.id_vcomp,
        C.assoc_inv_hom, C.vcomp_id] at h0
    exact h0.symm
  have hLHS :
      C.vcomp (C.vcomp (mateMHom θ e (B.comp₁ g f))
          (C.vcomp (C.leftUnitorHom Ggf)
            (C.vcomp (C.hcomp (e c).counitHom (C.id₂ Ggf)) (C.assocInv fc gc Ggf))))
        (C.hcomp (C.id₂ fc) (C.hcomp (C.id₂ gc) (G.mapCompHom g f))) =
      C.vcomp (C.hcomp (C.id₂ fc) (C.hcomp (F.mapCompHom g f) (C.id₂ ga)))
        (C.vcomp (C.assocHom fc (C.comp₁ Fg Ff) ga)
          (C.vcomp (C.hcomp (C.assocHom fc Fg Ff) (C.id₂ ga))
            (C.vcomp (C.hcomp (C.hcomp (θ.natInv g) (C.id₂ Ff)) (C.id₂ ga))
              (C.vcomp (C.hcomp (C.assocInv Gg fb Ff) (C.id₂ ga))
                (C.vcomp (C.hcomp (C.hcomp (C.id₂ Gg) (θ.natInv f)) (C.id₂ ga))
                  (C.vcomp (C.hcomp (C.assocHom Gg Gf fa) (C.id₂ ga))
                    (C.vcomp (C.assocInv (C.comp₁ Gg Gf) fa ga)
                      (C.vcomp (C.hcomp (C.id₂ (C.comp₁ Gg Gf)) (e a).counitInv)
                        (C.vcomp (C.rightUnitorInv (C.comp₁ Gg Gf))
                          (C.vcomp (C.leftUnitorHom (C.comp₁ Gg Gf))
                            (C.vcomp (C.hcomp (e c).counitHom (C.id₂ (C.comp₁ Gg Gf)))
                              (C.assocInv fc gc (C.comp₁ Gg Gf))))))))))))) := by
    simp only [C.vcomp_assoc]
    have hSw1 : C.vcomp (C.hcomp (e c).counitHom (C.id₂ Ggf))
        (C.hcomp (C.id₂ (C.comp₁ fc gc)) (G.mapCompHom g f)) =
        C.vcomp (C.hcomp (C.id₂ (C.id₁ (G.mapObj c))) (G.mapCompHom g f))
          (C.hcomp (e c).counitHom (C.id₂ (C.comp₁ Gg Gf))) := by
      rw [C.interchange, C.interchange, C.vcomp_id, C.id_vcomp, C.id_vcomp, C.vcomp_id]
    rw [← C.assocInv_natural (C.id₂ fc) (C.id₂ gc) (G.mapCompHom g f), C.hcomp_id,
        ← C.vcomp_assoc (C.hcomp (e c).counitHom _), hSw1]
    simp only [C.vcomp_assoc]
    erw [← C.vcomp_assoc (C.leftUnitorHom Ggf), ← C.leftUnitor_natural (G.mapCompHom g f)]
    dsimp only [mateMHom]
    simp only [C.vcomp_assoc]
    have hSw2 : C.vcomp (C.hcomp (C.id₂ Ggf) (e a).counitInv)
        (C.hcomp (G.mapCompHom g f) (C.id₂ (C.id₁ (G.mapObj a)))) =
        C.vcomp (C.hcomp (G.mapCompHom g f) (C.id₂ (C.comp₁ fa ga)))
          (C.hcomp (C.id₂ (C.comp₁ Gg Gf)) (e a).counitInv) := by
      rw [C.interchange, C.interchange, C.id_vcomp, C.vcomp_id, C.vcomp_id, C.id_vcomp]
    erw [← C.vcomp_assoc (C.rightUnitorInv Ggf), ← C.rightUnitorInv_natural (G.mapCompHom g f)]
    simp only [C.vcomp_assoc]
    erw [← C.vcomp_assoc (C.hcomp (C.id₂ Ggf) (e a).counitInv), hSw2]
    simp only [C.vcomp_assoc]
    erw [← C.vcomp_assoc (C.assocInv Ggf fa ga),
        ← C.hcomp_id fa ga,
        ← C.assocInv_natural (G.mapCompHom g f) (C.id₂ fa) (C.id₂ ga)]
    simp only [C.vcomp_assoc]
    erw [← C.vcomp_assoc (C.hcomp (θ.natInv (B.comp₁ g f)) _), C.interchange, C.id_vcomp, hNatCompInv]
    have hRsplit : ∀ {p q r : C.Obj} {u v w : C.Hom q r} (k : C.Hom p q)
        (x : C.Hom2 v w) (y : C.Hom2 u v),
        C.hcomp (C.vcomp x y) (C.id₂ k) = C.vcomp (C.hcomp x (C.id₂ k)) (C.hcomp y (C.id₂ k)) := by
      intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
    rw [hRsplit, hRsplit, hRsplit, hRsplit, hRsplit]
    simp only [C.vcomp_assoc]
    erw [← C.vcomp_assoc (C.assocHom fc Fgf ga),
        ← C.assoc_natural (C.id₂ fc) (F.mapCompHom g f) (C.id₂ ga)]
    simp only [C.vcomp_assoc]; rfl
  rw [hLHS]
  refine congrArg (C.vcomp (C.hcomp (C.id₂ fc) (C.hcomp (F.mapCompHom g f) (C.id₂ ga)))) ?_
  have hStepG :
      C.vcomp (C.hcomp (C.id₂ fc) (C.hcomp (mateNatHom θ e g) (C.id₂ Gf)))
        (C.hcomp (C.id₂ fc) (C.assocInv gc Gg Gf)) =
      C.vcomp (C.assocHom fc (C.comp₁ Fg gb) Gf)
        (C.vcomp (C.hcomp (mateMHom θ e g) (C.id₂ Gf))
          (C.vcomp (C.hcomp (C.leftUnitorHom Gg) (C.id₂ Gf))
            (C.vcomp (C.hcomp (C.hcomp (e c).counitHom (C.id₂ Gg)) (C.id₂ Gf))
              (C.vcomp (C.hcomp (C.assocInv fc gc Gg) (C.id₂ Gf))
                (C.vcomp (C.assocInv fc (C.comp₁ gc Gg) Gf) (C.hcomp (C.id₂ fc) (C.assocInv gc Gg Gf))))))) := by
    have hNat := C.assocInv_natural (C.id₂ fc) (mateNatHom θ e g) (C.id₂ Gf)
    have hNat' := congrArg (C.vcomp (C.assocHom fc (C.comp₁ Fg gb) Gf)) hNat
    rw [← C.vcomp_assoc (C.assocHom fc (C.comp₁ Fg gb) Gf) (C.assocInv fc _ Gf), C.assoc_hom_inv, C.id_vcomp] at hNat'
    rw [← hNat', mate_whiskerL_app θ e g]
    have hRsplit : ∀ {p q r : C.Obj} {u v w : C.Hom q r} (k : C.Hom p q)
        (x : C.Hom2 v w) (y : C.Hom2 u v),
        C.hcomp (C.vcomp x y) (C.id₂ k) = C.vcomp (C.hcomp x (C.id₂ k)) (C.hcomp y (C.id₂ k)) := by
      intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
    rw [hRsplit, hRsplit, hRsplit]
    simp only [C.vcomp_assoc]; rfl
  rw [hStepG]
  have hTail :
      C.vcomp (C.hcomp (C.leftUnitorHom Gg) (C.id₂ Gf))
        (C.vcomp (C.hcomp (C.hcomp (e c).counitHom (C.id₂ Gg)) (C.id₂ Gf))
          (C.vcomp (C.hcomp (C.assocInv fc gc Gg) (C.id₂ Gf))
            (C.vcomp (C.assocInv fc (C.comp₁ gc Gg) Gf) (C.hcomp (C.id₂ fc) (C.assocInv gc Gg Gf))))) =
      C.vcomp (C.leftUnitorHom (C.comp₁ Gg Gf))
        (C.vcomp (C.hcomp (e c).counitHom (C.id₂ (C.comp₁ Gg Gf))) (C.assocInv fc gc (C.comp₁ Gg Gf))) := by
    rw [C.pentagon_inv fc gc Gg Gf, C.leftUnitor_comp Gg Gf, C.vcomp_assoc]
    refine congrArg (C.vcomp (C.hcomp (C.leftUnitorHom Gg) (C.id₂ Gf))) ?_
    rw [← C.vcomp_assoc (C.hcomp (C.hcomp (e c).counitHom (C.id₂ Gg)) (C.id₂ Gf)),
        C.assocInv_natural (e c).counitHom (C.id₂ Gg) (C.id₂ Gf), C.hcomp_id, C.vcomp_assoc]
  rw [hTail]
  simp only [← C.vcomp_assoc]
  refine congrArg (fun t => C.vcomp t (C.assocInv fc gc (C.comp₁ Gg Gf))) ?_
  refine congrArg (fun t => C.vcomp t (C.hcomp (e c).counitHom (C.id₂ (C.comp₁ Gg Gf)))) ?_
  refine congrArg (fun t => C.vcomp t (C.leftUnitorHom (C.comp₁ Gg Gf))) ?_
  simp only [C.vcomp_assoc]
  dsimp only [mateMHom]
  have hRsplit : ∀ {p q r : C.Obj} {u v w : C.Hom q r} (k : C.Hom p q)
      (x : C.Hom2 v w) (y : C.Hom2 u v),
      C.hcomp (C.vcomp x y) (C.id₂ k) = C.vcomp (C.hcomp x (C.id₂ k)) (C.hcomp y (C.id₂ k)) := by
    intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
  rw [hRsplit, hRsplit, hRsplit, hRsplit]
  erw [← C.vcomp_assoc (C.assocHom fc (C.comp₁ Fg gb) Gf),
      ← C.vcomp_assoc (C.hcomp (C.id₂ fc) (C.assocHom Fg gb Gf)),
      C.pentagon fc Fg gb Gf]
  simp only [C.vcomp_assoc]
  erw [← C.vcomp_assoc (C.hcomp (C.id₂ fc) (C.hcomp (C.id₂ Fg) (mateNatHom θ e f))),
      C.assoc_natural (C.id₂ fc) (C.id₂ Fg) (mateNatHom θ e f), C.hcomp_id]
  simp only [C.vcomp_assoc]
  have hp_top : C.vcomp (C.hcomp (C.id₂ fc) (C.assocInv Fg Ff ga)) (C.assocHom fc Fg (C.comp₁ Ff ga)) =
      C.vcomp (C.assocHom fc (C.comp₁ Fg Ff) ga)
        (C.vcomp (C.hcomp (C.assocHom fc Fg Ff) (C.id₂ ga)) (C.assocInv (C.comp₁ fc Fg) Ff ga)) := by
    have hp := C.pentagon fc Fg Ff ga
    have h1 := congrArg (fun t => C.vcomp (C.hcomp (C.id₂ fc) (C.assocInv Fg Ff ga))
      (C.vcomp t (C.assocInv (C.comp₁ fc Fg) Ff ga))) hp
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ fc) (C.assocInv Fg Ff ga)), C.interchange, C.id_vcomp,
        C.assoc_inv_hom, C.hcomp_id, C.id_vcomp, C.assoc_hom_inv, C.vcomp_id] at h1
    exact h1.symm
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ fc) (C.assocInv Fg Ff ga)), hp_top]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp (C.assocHom fc (C.comp₁ Fg Ff) ga)) ?_
  refine congrArg (C.vcomp (C.hcomp (C.assocHom fc Fg Ff) (C.id₂ ga))) ?_
  rw [← C.vcomp_assoc (C.assocHom (C.comp₁ fc Fg) gb Gf),
      ← C.assoc_natural (θ.natInv g) (C.id₂ gb) (C.id₂ Gf), C.hcomp_id]
  simp only [C.vcomp_assoc]
  have hSwapG : C.vcomp (C.hcomp (C.id₂ (C.comp₁ fc Fg)) (mateNatHom θ e f))
      (C.hcomp (θ.natInv g) (C.id₂ (C.comp₁ gb Gf))) =
      C.vcomp (C.hcomp (θ.natInv g) (C.id₂ (C.comp₁ Ff ga)))
        (C.hcomp (C.id₂ (C.comp₁ Gg fb)) (mateNatHom θ e f)) := by
    rw [C.interchange, C.interchange, C.id_vcomp, C.vcomp_id, C.vcomp_id, C.id_vcomp]
  erw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ fc Fg)) (mateNatHom θ e f)), hSwapG]
  simp only [C.vcomp_assoc]
  erw [← C.vcomp_assoc (C.assocInv (C.comp₁ fc Fg) Ff ga),
      ← C.hcomp_id Ff ga,
      ← C.assocInv_natural (θ.natInv g) (C.id₂ Ff) (C.id₂ ga)]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp (C.hcomp (C.hcomp (θ.natInv g) (C.id₂ Ff)) (C.id₂ ga))) ?_
  have hp_mid : C.vcomp (C.assocHom (C.comp₁ Gg fb) gb Gf) (C.hcomp (C.assocInv Gg fb gb) (C.id₂ Gf)) =
      C.vcomp (C.assocInv Gg fb (C.comp₁ gb Gf))
        (C.vcomp (C.hcomp (C.id₂ Gg) (C.assocHom fb gb Gf)) (C.assocHom Gg (C.comp₁ fb gb) Gf)) := by
    have hp := C.pentagon Gg fb gb Gf
    have h1 := congrArg (fun t => C.vcomp (C.assocInv Gg fb (C.comp₁ gb Gf))
      (C.vcomp t (C.hcomp (C.assocInv Gg fb gb) (C.id₂ Gf)))) hp
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (C.assocInv Gg fb (C.comp₁ gb Gf)) (C.assocHom Gg fb (C.comp₁ gb Gf)), C.assoc_inv_hom, C.id_vcomp,
        C.interchange, C.assoc_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id] at h1
    exact h1.symm
  rw [← C.vcomp_assoc (C.assocHom (C.comp₁ Gg fb) gb Gf), hp_mid]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ Gg fb)) (mateNatHom θ e f)),
      ← C.hcomp_id Gg fb,
      C.assocInv_natural (C.id₂ Gg) (C.id₂ fb) (mateNatHom θ e f)]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ Gg) (C.hcomp (C.id₂ fb) (mateNatHom θ e f))),
      C.interchange, C.id_vcomp, mate_whiskerL_app θ e f,
      C.vcomp_assoc, C.vcomp_assoc, C.vcomp_assoc,
      C.assoc_inv_hom, C.vcomp_id]
  rw [hLsplit, hLsplit]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.assocHom Gg (C.comp₁ fb gb) Gf),
      ← C.assoc_natural (C.id₂ Gg) (e b).counitInv (C.id₂ Gf),
      ← C.vcomp_assoc (C.hcomp (C.id₂ Gg) (C.hcomp (e b).counitHom (C.id₂ Gf))),
      ← C.vcomp_assoc (C.hcomp (C.id₂ Gg) (C.hcomp (e b).counitHom (C.id₂ Gf))),
      ← hLsplit Gg, C.interchange, (e b).counit_hom_inv, C.id_vcomp, C.hcomp_id, C.hcomp_id, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ Gg) (C.leftUnitorHom Gf)),
      C.triangle Gg Gf, C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id]
  dsimp only [mateMHom]
  rw [hLsplit, hLsplit, hLsplit, hLsplit]
  have hp_f1 : C.vcomp (C.assocInv (C.comp₁ Gg fb) Ff ga)
      (C.vcomp (C.assocInv Gg fb (C.comp₁ Ff ga)) (C.hcomp (C.id₂ Gg) (C.assocHom fb Ff ga))) =
      C.vcomp (C.hcomp (C.assocInv Gg fb Ff) (C.id₂ ga)) (C.assocInv Gg (C.comp₁ fb Ff) ga) := by
    have hp := C.pentagon_inv Gg fb Ff ga
    have h1 := congrArg (fun t => C.vcomp t (C.hcomp (C.id₂ Gg) (C.assocHom fb Ff ga))) hp
    simp only [C.vcomp_assoc] at h1
    rw [C.interchange, C.id_vcomp, C.assoc_inv_hom, C.hcomp_id, C.vcomp_id] at h1
    exact h1.symm
  rw [← C.vcomp_assoc (C.assocInv Gg fb (C.comp₁ Ff ga)),
      ← C.vcomp_assoc (C.assocInv (C.comp₁ Gg fb) Ff ga), hp_f1]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp (C.hcomp (C.assocInv Gg fb Ff) (C.id₂ ga))) ?_
  rw [← C.vcomp_assoc (C.assocInv Gg (C.comp₁ fb Ff) ga),
      ← C.assocInv_natural (C.id₂ Gg) (θ.natInv f) (C.id₂ ga)]
  simp only [C.vcomp_assoc]
  refine congrArg (C.vcomp (C.hcomp (C.hcomp (C.id₂ Gg) (θ.natInv f)) (C.id₂ ga))) ?_
  rw [C.rightUnitorInv_comp Gg Gf,
      ← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ Gg Gf)) (e a).counitInv),
      ← C.hcomp_id Gg Gf,
      C.assocInv_natural (C.id₂ Gg) (C.id₂ Gf) (e a).counitInv]
  simp only [C.vcomp_assoc]
  have hp_end : C.vcomp (C.hcomp (C.assocHom Gg Gf fa) (C.id₂ ga))
      (C.vcomp (C.assocInv (C.comp₁ Gg Gf) fa ga) (C.assocInv Gg Gf (C.comp₁ fa ga))) =
      C.vcomp (C.assocInv Gg (C.comp₁ Gf fa) ga) (C.hcomp (C.id₂ Gg) (C.assocInv Gf fa ga)) := by
    have hp := C.pentagon_inv Gg Gf fa ga
    have h1 := congrArg (C.vcomp (C.hcomp (C.assocHom Gg Gf fa) (C.id₂ ga))) hp
    rw [← C.vcomp_assoc (C.hcomp (C.assocHom Gg Gf fa) (C.id₂ ga)),
        C.interchange, C.assoc_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp] at h1
    exact h1.symm
  rw [← C.vcomp_assoc (C.assocInv (C.comp₁ Gg Gf) fa ga),
      ← C.vcomp_assoc (C.hcomp (C.assocHom Gg Gf fa) (C.id₂ ga)), hp_end]
  simp only [C.vcomp_assoc]; rfl

/-- Assemble the inverse pseudonatural transformation `invFun : G ⇒ F` from pointwise adjoint equivalences. -/
private def mateInvPsNat {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a)) :
    PseudonaturalTrans G F where
  app a := (e a).inv
  natHom f := mateNatHom θ e f
  natInv f := mateNatInv θ e f
  nat_inv_hom f := mateNat_inv_hom θ e f
  nat_hom_inv f := mateNat_hom_inv θ e f
  nat_naturality α := mateNat_naturality θ e α
  nat_id a := mateNat_id θ e a
  nat_comp g f := mateNat_comp θ e g f

/-- Lift a pseudonatural transformation whose 1-cell components are pointwise adjoint equivalences
in `C` to a full `PseudonaturalAdjointEquiv F G`. -/
def psNatAdjointEquivOfPointwise {B C : Bicategory} {F G : Pseudofunctor B C}
    (θ : PseudonaturalTrans F G) (e : ∀ a : B.Obj, BicatAdjEquiv C (θ.app a)) :
    PseudonaturalAdjointEquiv F G where
  toFun := θ
  invFun := mateInvPsNat θ e
  counit := mkInvModEnd
    { app := fun a => (e a).counitHom
      naturality := fun {a b} f => by
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, mateInvPsNat]
        rw [mate_whiskerL_app θ e f]
        dsimp only [mateMHom]
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.assocInv (θ.app b) (F.mapHom f) (e a).inv), C.assoc_inv_hom, C.id_vcomp,
            ← C.vcomp_assoc (C.hcomp (θ.natHom f) _), C.interchange, θ.nat_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp,
            ← C.vcomp_assoc (C.assocHom (G.mapHom f) (θ.app a) (e a).inv), C.assoc_hom_inv, C.id_vcomp,
            ← C.vcomp_assoc (C.hcomp (C.id₂ (G.mapHom f)) (e a).counitHom), C.interchange, C.id_vcomp,
            (e a).counit_hom_inv, C.hcomp_id, C.id_vcomp,
            C.assoc_inv_hom, C.vcomp_id] }
    (fun a => (e a).counitInv) (fun a => (e a).counit_inv_hom) (fun a => (e a).counit_hom_inv)
  unit := mkInvModEnd
    { app := fun a => (e a).unitHom
      naturality := fun {a b} f => by
        dsimp only [PseudonaturalTrans.vcomp, PseudonaturalTrans.id, mateInvPsNat]
        apply (e b).cancel_whiskerL
        let fb := θ.app b; let fa := θ.app a
        let gb := (e b).inv; let ga := (e a).inv
        let Ff := F.mapHom f; let Gf := G.mapHom f
        have hLsplit : ∀ {p q r : C.Obj} {u v w : C.Hom p q} (k : C.Hom q r)
            (x : C.Hom2 v w) (y : C.Hom2 u v),
            C.hcomp (C.id₂ k) (C.vcomp x y) = C.vcomp (C.hcomp (C.id₂ k) x) (C.hcomp (C.id₂ k) y) := by
          intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
        rw [hLsplit, hLsplit, hLsplit, hLsplit, hLsplit, hLsplit, hLsplit]
        have hStep :
            C.hcomp (C.id₂ fb) (C.hcomp (mateNatHom θ e f) (C.id₂ fa)) =
            C.vcomp (C.assocHom fb (C.comp₁ Ff ga) fa)
              (C.vcomp (C.hcomp (mateMHom θ e f) (C.id₂ fa))
                (C.vcomp (C.hcomp (C.leftUnitorHom Gf) (C.id₂ fa))
                  (C.vcomp (C.hcomp (C.hcomp (e b).counitHom (C.id₂ Gf)) (C.id₂ fa))
                    (C.vcomp (C.hcomp (C.assocInv fb gb Gf) (C.id₂ fa)) (C.assocInv fb (C.comp₁ gb Gf) fa))))) := by
          have hNat := C.assocInv_natural (C.id₂ fb) (mateNatHom θ e f) (C.id₂ fa)
          have hNat' := congrArg (C.vcomp (C.assocHom fb (C.comp₁ Ff ga) fa)) hNat
          rw [← C.vcomp_assoc (C.assocHom fb (C.comp₁ Ff ga) fa) (C.assocInv fb _ fa), C.assoc_hom_inv, C.id_vcomp] at hNat'
          rw [← hNat', mate_whiskerL_app θ e f]
          have hRsplit : ∀ {p q r : C.Obj} {u v w : C.Hom q r} (k : C.Hom p q)
              (x : C.Hom2 v w) (y : C.Hom2 u v),
              C.hcomp (C.vcomp x y) (C.id₂ k) = C.vcomp (C.hcomp x (C.id₂ k)) (C.hcomp y (C.id₂ k)) := by
            intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
          rw [hRsplit, hRsplit, hRsplit]
          simp only [C.vcomp_assoc]; rfl
        rw [hStep]
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.assocInv fb (C.comp₁ gb Gf) fa),
            ← C.vcomp_assoc (C.hcomp (C.assocInv fb gb Gf) (C.id₂ fa)),
            C.pentagon_inv fb gb Gf fa]
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.assocInv fb gb (C.comp₁ Gf fa)),
            ← C.assocInv_natural (C.id₂ fb) (C.id₂ gb) (θ.natHom f), C.hcomp_id]
        simp only [C.vcomp_assoc]
        have hCol1 :
            C.vcomp (C.hcomp (C.leftUnitorHom Gf) (C.id₂ fa))
              (C.vcomp (C.hcomp (C.hcomp (e b).counitHom (C.id₂ Gf)) (C.id₂ fa))
                (C.assocInv (C.comp₁ fb gb) Gf fa)) =
            C.vcomp (C.leftUnitorHom (C.comp₁ Gf fa)) (C.hcomp (e b).counitHom (C.id₂ (C.comp₁ Gf fa))) := by
          rw [C.leftUnitor_comp Gf fa, C.vcomp_assoc]
          refine congrArg (C.vcomp (C.hcomp (C.leftUnitorHom Gf) (C.id₂ fa))) ?_
          rw [C.assocInv_natural (e b).counitHom (C.id₂ Gf) (C.id₂ fa), C.hcomp_id]
        rw [← C.vcomp_assoc (C.hcomp (C.hcomp (e b).counitHom (C.id₂ Gf)) (C.id₂ fa)),
            ← C.vcomp_assoc (C.hcomp (C.leftUnitorHom Gf) (C.id₂ fa)), hCol1]
        simp only [C.vcomp_assoc]
        have hSwap : C.vcomp (C.hcomp (e b).counitHom (C.id₂ (C.comp₁ Gf fa)))
            (C.hcomp (C.id₂ (C.comp₁ fb gb)) (θ.natHom f)) =
            C.vcomp (C.hcomp (C.id₂ (C.id₁ (G.mapObj b))) (θ.natHom f))
              (C.hcomp (e b).counitHom (C.id₂ (C.comp₁ fb Ff))) := by
          rw [C.interchange, C.interchange, C.vcomp_id, C.id_vcomp, C.id_vcomp, C.vcomp_id]
        rw [← C.vcomp_assoc (C.hcomp (e b).counitHom _), hSwap]
        simp only [C.vcomp_assoc]
        erw [← C.vcomp_assoc (C.leftUnitorHom (C.comp₁ Gf fa)), ← C.leftUnitor_natural (θ.natHom f)]
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.hcomp (e b).counitHom _),
            ← C.vcomp_assoc (C.leftUnitorHom (C.comp₁ fb Ff)),
            ← (e b).whiskerL_counitMap Ff]
        have hCancelB :
            C.vcomp (C.hcomp (C.id₂ fb) (C.vcomp (C.leftUnitorHom Ff)
                (C.vcomp (C.hcomp (e b).unitInv (C.id₂ Ff)) (C.assocInv gb fb Ff))))
              (C.vcomp (C.hcomp (C.id₂ fb) (C.assocHom gb fb Ff))
                (C.hcomp (C.id₂ fb) (C.hcomp (e b).unitHom (C.id₂ Ff)))) =
            C.hcomp (C.id₂ fb) (C.leftUnitorHom Ff) := by
          rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.vcomp_assoc, C.vcomp_assoc,
              C.assoc_inv_hom, C.vcomp_id,
              C.interchange, C.id_vcomp, C.vcomp_assoc,
              C.interchange, (e b).unit_inv_hom, C.id_vcomp,
              C.hcomp_id, C.vcomp_id]
        erw [hCancelB]
        dsimp only [mateMHom]
        have hRsplit : ∀ {p q r : C.Obj} {u v w : C.Hom q r} (k : C.Hom p q)
            (x : C.Hom2 v w) (y : C.Hom2 u v),
            C.hcomp (C.vcomp x y) (C.id₂ k) = C.vcomp (C.hcomp x (C.id₂ k)) (C.hcomp y (C.id₂ k)) := by
          intro _ _ _ _ _ _ k x y; rw [C.interchange, C.id_vcomp]
        rw [hRsplit, hRsplit, hRsplit, hRsplit]
        simp only [C.vcomp_assoc]
        have hTriInvR : C.hcomp (C.rightUnitorInv Gf) (C.id₂ fa) =
            C.vcomp (C.assocInv Gf (C.id₁ (G.mapObj a)) fa) (C.hcomp (C.id₂ Gf) (C.leftUnitorInv fa)) := by
          have h0 := congrArg (fun t => C.vcomp (C.assocInv Gf (C.id₁ (G.mapObj a)) fa)
            (C.vcomp (C.hcomp (C.id₂ Gf) (C.leftUnitorInv fa)) (C.vcomp t (C.hcomp (C.rightUnitorInv Gf) (C.id₂ fa)))))
            (C.triangle Gf fa)
          simp only [C.vcomp_assoc] at h0
          rw [C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id,
              ← C.vcomp_assoc (C.hcomp (C.id₂ Gf) (C.leftUnitorInv fa)), C.interchange, C.id_vcomp,
              C.leftUnitor_inv_hom, C.hcomp_id, C.id_vcomp,
              ← C.vcomp_assoc (C.assocInv Gf _ fa), C.assoc_inv_hom, C.id_vcomp] at h0
          exact h0
        rw [hTriInvR]
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ Gf) (e a).counitInv) (C.id₂ fa)),
            C.assocInv_natural (C.id₂ Gf) (e a).counitInv (C.id₂ fa),
            ← C.vcomp_assoc (C.hcomp (C.assocInv Gf fa ga) (C.id₂ fa))]
        have hTriLInv : C.vcomp (C.assocHom fa ga fa)
            (C.vcomp (C.hcomp (e a).counitInv (C.id₂ fa)) (C.leftUnitorInv fa)) =
            C.vcomp (C.hcomp (C.id₂ fa) (e a).unitHom) (C.rightUnitorInv fa) := by
          have h0 := congrArg (fun t => C.vcomp (C.assocHom fa ga fa)
            (C.vcomp (C.hcomp (e a).counitInv (C.id₂ fa))
              (C.vcomp (C.leftUnitorInv fa) t))) (e a).triL
          rw [C.vcomp_id] at h0
          rw [← C.vcomp_assoc (C.leftUnitorInv fa), C.leftUnitor_inv_hom, C.id_vcomp,
              ← C.vcomp_assoc (C.hcomp (e a).counitInv _), C.interchange, (e a).counit_inv_hom,
              C.id_vcomp, C.hcomp_id, C.id_vcomp,
              ← C.vcomp_assoc (C.assocHom fa ga fa), C.assoc_hom_inv, C.id_vcomp] at h0
          exact h0.symm
        have hp_a : C.vcomp (C.hcomp (C.assocInv Gf fa ga) (C.id₂ fa)) (C.assocInv Gf (C.comp₁ fa ga) fa) =
            C.vcomp (C.assocInv (C.comp₁ Gf fa) ga fa)
              (C.vcomp (C.assocInv Gf fa (C.comp₁ ga fa)) (C.hcomp (C.id₂ Gf) (C.assocHom fa ga fa))) := by
          have hp := C.pentagon_inv Gf fa ga fa
          have h1 := congrArg (fun t => C.vcomp t (C.hcomp (C.id₂ Gf) (C.assocHom fa ga fa))) hp
          simp only [C.vcomp_assoc] at h1
          rw [C.interchange, C.id_vcomp, C.assoc_inv_hom, C.hcomp_id, C.vcomp_id] at h1
          exact h1
        erw [← C.vcomp_assoc (C.hcomp (C.assocInv Gf fa ga) (C.id₂ fa)), hp_a]
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.hcomp (C.id₂ Gf) (C.hcomp (e a).counitInv (C.id₂ fa))),
            ← C.vcomp_assoc (C.hcomp (C.id₂ Gf) (C.assocHom fa ga fa)),
            ← hLsplit Gf, ← hLsplit Gf, hTriLInv]
        rw [hLsplit, C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.assocInv Gf fa (C.comp₁ ga fa)),
            ← C.assocInv_natural (C.id₂ Gf) (C.id₂ fa) (e a).unitHom, C.hcomp_id]
        simp only [C.vcomp_assoc]
        rw [← C.vcomp_assoc (C.assocInv Gf fa (C.id₁ (F.mapObj a))),
            ← C.rightUnitorInv_comp Gf fa]
        rw [← C.vcomp_assoc (C.rightUnitorInv (C.comp₁ Gf fa)),
            ← C.rightUnitorInv_natural (θ.natHom f)]
        simp only [C.vcomp_assoc]
        have hSwapA : C.vcomp (C.hcomp (C.id₂ (C.comp₁ Gf fa)) (e a).unitHom)
            (C.hcomp (θ.natHom f) (C.id₂ (C.id₁ (F.mapObj a)))) =
            C.vcomp (C.hcomp (θ.natHom f) (C.id₂ (C.comp₁ ga fa)))
              (C.hcomp (C.id₂ (C.comp₁ fb Ff)) (e a).unitHom) := by
          rw [C.interchange, C.interchange, C.id_vcomp, C.vcomp_id, C.vcomp_id, C.id_vcomp]
        erw [← C.vcomp_assoc (C.hcomp (C.id₂ (C.comp₁ Gf fa)) (e a).unitHom), hSwapA]
        simp only [C.vcomp_assoc]
        erw [← C.vcomp_assoc (C.assocInv (C.comp₁ Gf fa) ga fa),
            ← C.hcomp_id ga fa,
            ← C.assocInv_natural (θ.natHom f) (C.id₂ ga) (C.id₂ fa)]
        simp only [C.vcomp_assoc]
        erw [← C.vcomp_assoc (C.hcomp (C.hcomp (θ.natInv f) (C.id₂ ga)) (C.id₂ fa)),
            ← hRsplit fa, ← hRsplit ga, θ.nat_inv_hom,
            C.hcomp_id, C.hcomp_id, C.id_vcomp]
        rw [← C.vcomp_assoc (C.assocHom fb (C.comp₁ Ff ga) fa),
            ← C.vcomp_assoc (C.hcomp (C.id₂ fb) (C.assocHom Ff ga fa)),
            C.pentagon fb Ff ga fa, C.vcomp_assoc,
            ← C.vcomp_assoc (C.assocHom (C.comp₁ fb Ff) ga fa), C.assoc_hom_inv, C.id_vcomp]
        rw [← C.vcomp_assoc (C.assocHom fb Ff (C.comp₁ ga fa)),
            ← C.hcomp_id fb Ff,
            ← C.assoc_natural (C.id₂ fb) (C.id₂ Ff) (e a).unitHom, C.vcomp_assoc,
            C.rightUnitorInv_comp fb Ff, C.vcomp_assoc,
            ← C.vcomp_assoc (C.assocHom fb Ff (C.id₁ (F.mapObj a))) (C.assocInv fb Ff (C.id₁ (F.mapObj a))),
            C.assoc_hom_inv, C.id_vcomp] }
    (fun a => (e a).unitInv) (fun a => (e a).unit_inv_hom) (fun a => (e a).unit_hom_inv)
  triangle_left a := (e a).triL
  triangle_right a := (e a).triR

end PointwiseAdjEquiv

/-! ## Section 3b: `BicatAdjEquiv` Combinators for `Strict2Cat` & `CubeCoh` Inverse Closure -/

section Strict2AdjEquivTools

private theorem s2_assoc_nat_hom {S : Strict2Cat} {a b c d : S.Obj}
    {h₁ h₂ : S.Hom c d} {g₁ g₂ : S.Hom b c} {f₁ f₂ : S.Hom a b}
    (γ : S.Hom2 h₁ h₂) (β : S.Hom2 g₁ g₂) (α : S.Hom2 f₁ f₂) :
    S.vcomp (S.hcomp γ (S.hcomp β α)) (S.eqToHom₂ (S.assoc₁ h₁ g₁ f₁)) =
      S.vcomp (S.eqToHom₂ (S.assoc₁ h₂ g₂ f₂)) (S.hcomp (S.hcomp γ β) α) :=
  (Bicategory.ofStrict2Cat S).assoc_natural γ β α

private theorem s2_assoc_nat_inv {S : Strict2Cat} {a b c d : S.Obj}
    {h₁ h₂ : S.Hom c d} {g₁ g₂ : S.Hom b c} {f₁ f₂ : S.Hom a b}
    (γ : S.Hom2 h₁ h₂) (β : S.Hom2 g₁ g₂) (α : S.Hom2 f₁ f₂) :
    S.vcomp (S.hcomp (S.hcomp γ β) α) (S.eqToHom₂ (S.assoc₁ h₁ g₁ f₁).symm) =
      S.vcomp (S.eqToHom₂ (S.assoc₁ h₂ g₂ f₂).symm) (S.hcomp γ (S.hcomp β α)) :=
  (Bicategory.ofStrict2Cat S).assocInv_natural γ β α

private theorem s2_leftUnitor_nat {S : Strict2Cat} {a b : S.Obj} {f₁ f₂ : S.Hom a b}
    (α : S.Hom2 f₁ f₂) :
    S.vcomp α (S.eqToHom₂ (S.id_comp₁ f₁)) =
      S.vcomp (S.eqToHom₂ (S.id_comp₁ f₂)) (S.hcomp (S.id₂ (S.id₁ b)) α) :=
  (Bicategory.ofStrict2Cat S).leftUnitor_natural α

private theorem s2_rightUnitor_nat {S : Strict2Cat} {a b : S.Obj} {f₁ f₂ : S.Hom a b}
    (α : S.Hom2 f₁ f₂) :
    S.vcomp α (S.eqToHom₂ (S.comp₁_id f₁)) =
      S.vcomp (S.eqToHom₂ (S.comp₁_id f₂)) (S.hcomp α (S.id₂ (S.id₁ a))) :=
  (Bicategory.ofStrict2Cat S).rightUnitor_natural α

/-- Identity adjoint equivalence in `Bicategory.ofStrict2Cat S`. -/
def BicatAdjEquiv.s2Id (S : Strict2Cat) (x : S.Obj) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat S) (S.id₁ x) where
  inv := S.id₁ x
  unitHom := S.eqToHom₂ (S.id_comp₁ (S.id₁ x)).symm
  unitInv := S.eqToHom₂ (S.id_comp₁ (S.id₁ x))
  unit_inv_hom := s2_eqToHom₂_symm_right S (S.id_comp₁ (S.id₁ x))
  unit_hom_inv := s2_eqToHom₂_symm_left S (S.id_comp₁ (S.id₁ x))
  counitHom := S.eqToHom₂ (S.id_comp₁ (S.id₁ x))
  counitInv := S.eqToHom₂ (S.id_comp₁ (S.id₁ x)).symm
  counit_inv_hom := s2_eqToHom₂_symm_left S (S.id_comp₁ (S.id₁ x))
  counit_hom_inv := s2_eqToHom₂_symm_right S (S.id_comp₁ (S.id₁ x))
  triL := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [s2_hcomp_eqToHom₂_id S (S.id_comp₁ (S.id₁ x)) (S.id₁ x),
        s2_hcomp_id_eqToHom₂ S (S.id₁ x) (S.id_comp₁ (S.id₁ x)).symm]
    simp only [s2_eqToHom₂_vcomp]; rfl
  triR := by
    dsimp only [Bicategory.ofStrict2Cat]
    rw [s2_hcomp_id_eqToHom₂ S (S.id₁ x) (S.id_comp₁ (S.id₁ x)),
        s2_hcomp_eqToHom₂_id S (S.id_comp₁ (S.id₁ x)).symm (S.id₁ x)]
    simp only [s2_eqToHom₂_vcomp]; rfl

/-- Map an adjoint equivalence along a `Strict2Functor`. -/
def BicatAdjEquiv.s2MapStrict2 {S₁ S₂ : Strict2Cat} (F : Strict2Functor S₁ S₂)
    {x y : S₁.Obj} {f : S₁.Hom x y}
    (ef : BicatAdjEquiv (Bicategory.ofStrict2Cat S₁) f) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat S₂) (F.mapHom f) where
  inv := F.mapHom ef.inv
  unitHom := S₂.vcomp (S₂.eqToHom₂ (F.map_comp₁ ef.inv f))
    (S₂.vcomp (F.mapHom2 ef.unitHom) (S₂.eqToHom₂ (F.map_id₁ x).symm))
  unitInv := S₂.vcomp (S₂.eqToHom₂ (F.map_id₁ x))
    (S₂.vcomp (F.mapHom2 ef.unitInv) (S₂.eqToHom₂ (F.map_comp₁ ef.inv f).symm))
  unit_inv_hom := by
    have hu : S₁.vcomp ef.unitInv ef.unitHom = S₁.id₂ (S₁.id₁ x) := ef.unit_inv_hom
    dsimp only [Bicategory.ofStrict2Cat]
    simp only [S₂.vcomp_assoc]
    rw [← S₂.vcomp_assoc (S₂.eqToHom₂ (F.map_comp₁ ef.inv f).symm), s2_eqToHom₂_symm_left S₂ _, S₂.id_vcomp,
        ← S₂.vcomp_assoc (F.mapHom2 ef.unitInv), ← F.map_vcomp, hu, F.map_id₂, S₂.id_vcomp,
        s2_eqToHom₂_symm_right S₂ _]
  unit_hom_inv := by
    have hu : S₁.vcomp ef.unitHom ef.unitInv = S₁.id₂ (S₁.comp₁ ef.inv f) := ef.unit_hom_inv
    dsimp only [Bicategory.ofStrict2Cat]
    simp only [S₂.vcomp_assoc]
    rw [← S₂.vcomp_assoc (S₂.eqToHom₂ (F.map_id₁ x).symm), s2_eqToHom₂_symm_left S₂ _, S₂.id_vcomp,
        ← S₂.vcomp_assoc (F.mapHom2 ef.unitHom), ← F.map_vcomp, hu, F.map_id₂, S₂.id_vcomp,
        s2_eqToHom₂_symm_right S₂ _]
  counitHom := S₂.vcomp (S₂.eqToHom₂ (F.map_id₁ y))
    (S₂.vcomp (F.mapHom2 ef.counitHom) (S₂.eqToHom₂ (F.map_comp₁ f ef.inv).symm))
  counitInv := S₂.vcomp (S₂.eqToHom₂ (F.map_comp₁ f ef.inv))
    (S₂.vcomp (F.mapHom2 ef.counitInv) (S₂.eqToHom₂ (F.map_id₁ y).symm))
  counit_inv_hom := by
    have hc : S₁.vcomp ef.counitInv ef.counitHom = S₁.id₂ (S₁.comp₁ f ef.inv) := ef.counit_inv_hom
    dsimp only [Bicategory.ofStrict2Cat]
    simp only [S₂.vcomp_assoc]
    rw [← S₂.vcomp_assoc (S₂.eqToHom₂ (F.map_id₁ y).symm), s2_eqToHom₂_symm_left S₂ _, S₂.id_vcomp,
        ← S₂.vcomp_assoc (F.mapHom2 ef.counitInv), ← F.map_vcomp, hc, F.map_id₂, S₂.id_vcomp,
        s2_eqToHom₂_symm_right S₂ _]
  counit_hom_inv := by
    have hc : S₁.vcomp ef.counitHom ef.counitInv = S₁.id₂ (S₁.id₁ y) := ef.counit_hom_inv
    dsimp only [Bicategory.ofStrict2Cat]
    simp only [S₂.vcomp_assoc]
    rw [← S₂.vcomp_assoc (S₂.eqToHom₂ (F.map_comp₁ f ef.inv).symm), s2_eqToHom₂_symm_left S₂ _, S₂.id_vcomp,
        ← S₂.vcomp_assoc (F.mapHom2 ef.counitHom), ← F.map_vcomp, hc, F.map_id₂, S₂.id_vcomp,
        s2_eqToHom₂_symm_right S₂ _]
  triL := by
    dsimp only [Bicategory.ofStrict2Cat]
    have hT := congrArg F.mapHom2 ef.triL
    dsimp only [Bicategory.ofStrict2Cat] at hT
    rw [F.map_vcomp, F.map_vcomp, F.map_vcomp, F.map_vcomp,
        F.map_eqToHom₂, F.map_eqToHom₂, F.map_eqToHom₂,
        F.map_hcomp, F.map_hcomp, F.map_id₂] at hT
    rw [s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp]
    simp only [S₂.vcomp_assoc, s2_hcomp_eqToHom₂_id, s2_hcomp_id_eqToHom₂] at hT ⊢
    simp only [← S₂.vcomp_assoc, s2_eqToHom₂_vcomp] at hT ⊢
    exact hT
  triR := by
    dsimp only [Bicategory.ofStrict2Cat]
    have hT := congrArg F.mapHom2 ef.triR
    dsimp only [Bicategory.ofStrict2Cat] at hT
    rw [F.map_vcomp, F.map_vcomp, F.map_vcomp, F.map_vcomp,
        F.map_eqToHom₂, F.map_eqToHom₂, F.map_eqToHom₂,
        F.map_hcomp, F.map_hcomp, F.map_id₂] at hT
    rw [s2_hcomp_id_vcomp, s2_hcomp_id_vcomp, s2_hcomp_vcomp_id, s2_hcomp_vcomp_id]
    simp only [S₂.vcomp_assoc, s2_hcomp_eqToHom₂_id, s2_hcomp_id_eqToHom₂] at hT ⊢
    simp only [← S₂.vcomp_assoc, s2_eqToHom₂_vcomp] at hT ⊢
    exact hT

/-- Any half-adjoint equivalence (with invertible `unit` and `counit` and `triL`) satisfies `triR`. -/
def BicatAdjEquiv.mkOfTriL {C : Bicategory} {x y : C.Obj} {to : C.Hom x y}
    (inv : C.Hom y x)
    (unitHom : C.Hom2 (C.id₁ x) (C.comp₁ inv to))
    (unitInv : C.Hom2 (C.comp₁ inv to) (C.id₁ x))
    (unit_inv_hom : C.vcomp unitInv unitHom = C.id₂ (C.id₁ x))
    (unit_hom_inv : C.vcomp unitHom unitInv = C.id₂ (C.comp₁ inv to))
    (counitHom : C.Hom2 (C.comp₁ to inv) (C.id₁ y))
    (counitInv : C.Hom2 (C.id₁ y) (C.comp₁ to inv))
    (counit_inv_hom : C.vcomp counitInv counitHom = C.id₂ (C.comp₁ to inv))
    (counit_hom_inv : C.vcomp counitHom counitInv = C.id₂ (C.id₁ y))
    (triL : C.vcomp (C.leftUnitorHom to)
      (C.vcomp (C.hcomp counitHom (C.id₂ to))
        (C.vcomp (C.assocInv to inv to)
          (C.vcomp (C.hcomp (C.id₂ to) unitHom) (C.rightUnitorInv to)))) = C.id₂ to) :
    BicatAdjEquiv C to where
  inv := inv
  unitHom := unitHom
  unitInv := unitInv
  unit_inv_hom := unit_inv_hom
  unit_hom_inv := unit_hom_inv
  counitHom := counitHom
  counitInv := counitInv
  counit_inv_hom := counit_inv_hom
  counit_hom_inv := counit_hom_inv
  triL := triL
  triR := by
    -- Cancel left whiskering by `to` using `unitInv` / `unitHom`
    suffices hW : C.hcomp (C.id₂ to)
        (C.vcomp (C.rightUnitorHom inv)
          (C.vcomp (C.hcomp (C.id₂ inv) counitHom)
            (C.vcomp (C.assocHom inv to inv)
              (C.vcomp (C.hcomp unitHom (C.id₂ inv)) (C.leftUnitorInv inv))))) =
        C.hcomp (C.id₂ to) (C.id₂ inv) by
      have h1 := congrArg (fun t =>
        C.vcomp (C.hcomp unitInv (C.id₂ inv))
          (C.vcomp (C.assocInv inv to inv)
            (C.vcomp (C.hcomp (C.id₂ inv) t)
              (C.vcomp (C.assocHom inv to inv) (C.hcomp unitHom (C.id₂ inv)))))) hW
      have hsimp : ∀ {w : C.Hom2 inv inv},
          C.vcomp (C.hcomp unitInv (C.id₂ inv))
            (C.vcomp (C.assocInv inv to inv)
              (C.vcomp (C.hcomp (C.id₂ inv) (C.hcomp (C.id₂ to) w))
                (C.vcomp (C.assocHom inv to inv) (C.hcomp unitHom (C.id₂ inv))))) =
          C.hcomp (C.id₂ (C.id₁ x)) w := by
        intro w
        rw [← C.vcomp_assoc (C.assocInv inv to inv),
            ← C.assocInv_natural (C.id₂ inv) (C.id₂ to) w, C.hcomp_id,
            C.vcomp_assoc, ← C.vcomp_assoc (C.assocInv inv to inv), C.assoc_inv_hom, C.id_vcomp,
            ← C.vcomp_assoc, C.interchange, C.id_vcomp, C.vcomp_id,
            C.interchange, unit_inv_hom, C.vcomp_id]
      rw [hsimp, hsimp] at h1
      exact C.cancel_whiskerL_id h1
    -- Key Eckmann-Hilton lemma for invertible `counitHom : to • inv → id y`:
    -- `ρ_{to•inv} • (id_{to•inv} ⋆ ε) = λ_{to•inv} • (ε ⋆ id_{to•inv})`
    have hEH : C.vcomp (C.rightUnitorHom (C.comp₁ to inv))
        (C.hcomp (C.id₂ (C.comp₁ to inv)) counitHom) =
        C.vcomp (C.leftUnitorHom (C.comp₁ to inv))
          (C.hcomp counitHom (C.id₂ (C.comp₁ to inv))) := by
      have h1 : C.vcomp counitHom (C.vcomp (C.rightUnitorHom (C.comp₁ to inv))
          (C.hcomp (C.id₂ (C.comp₁ to inv)) counitHom)) =
          C.vcomp counitHom (C.vcomp (C.leftUnitorHom (C.comp₁ to inv))
            (C.hcomp counitHom (C.id₂ (C.comp₁ to inv)))) := by
        rw [← C.vcomp_assoc counitHom (C.rightUnitorHom _), C.rightUnitor_natural counitHom,
            C.vcomp_assoc, C.interchange, C.vcomp_id, C.id_vcomp,
            ← C.vcomp_assoc counitHom (C.leftUnitorHom _), C.leftUnitor_natural counitHom,
            C.vcomp_assoc, C.interchange, C.id_vcomp, C.vcomp_id, C.leftUnitor_id_eq_rightUnitor_id]
      have h2 := congrArg (C.vcomp counitInv) h1
      rw [← C.vcomp_assoc counitInv counitHom, ← C.vcomp_assoc counitInv counitHom, counit_inv_hom, C.id_vcomp, C.id_vcomp] at h2
      exact h2
    -- Rewrite LHS to `(triL) ⋆ id_inv`!
    rw [bicat_hcomp_id_vcomp, bicat_hcomp_id_vcomp, bicat_hcomp_id_vcomp, bicat_hcomp_id_vcomp]
    have hR1 : C.vcomp (C.hcomp (C.id₂ to) (C.rightUnitorHom inv))
        (C.hcomp (C.id₂ to) (C.hcomp (C.id₂ inv) counitHom)) =
        C.vcomp (C.rightUnitorHom (C.comp₁ to inv))
          (C.vcomp (C.hcomp (C.id₂ (C.comp₁ to inv)) counitHom) (C.assocInv to inv (C.comp₁ to inv))) := by
      rw [← C.rightUnitor_comp to inv, C.vcomp_assoc,
          ← C.vcomp_assoc (C.assocHom to inv (C.id₁ y)),
          ← C.hcomp_id to inv, ← C.assoc_natural (C.id₂ to) (C.id₂ inv) counitHom,
          C.vcomp_assoc, C.assoc_hom_inv, C.vcomp_id]
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ to) (C.rightUnitorHom inv)), hR1,
        ← C.vcomp_assoc (C.rightUnitorHom (C.comp₁ to inv)), hEH]
    have hT := congrArg (fun t => C.hcomp t (C.id₂ inv)) triL
    rw [bicat_hcomp_vcomp_id, bicat_hcomp_vcomp_id, bicat_hcomp_vcomp_id, bicat_hcomp_vcomp_id] at hT
    rw [← hT]
    simp only [C.vcomp_assoc]
    rw [C.leftUnitor_comp to inv, C.vcomp_assoc]
    refine congrArg (C.vcomp (C.hcomp (C.leftUnitorHom to) (C.id₂ inv))) ?_
    rw [← C.vcomp_assoc (C.assocInv (C.id₁ y) to inv),
        ← C.hcomp_id to inv, ← C.assocInv_natural counitHom (C.id₂ to) (C.id₂ inv), C.vcomp_assoc]
    refine congrArg (C.vcomp (C.hcomp (C.hcomp counitHom (C.id₂ to)) (C.id₂ inv))) ?_
    have hp : C.vcomp (C.assocInv (C.comp₁ to inv) to inv)
        (C.vcomp (C.assocInv to inv (C.comp₁ to inv)) (C.hcomp (C.id₂ to) (C.assocHom inv to inv))) =
        C.vcomp (C.hcomp (C.assocInv to inv to) (C.id₂ inv)) (C.assocInv to (C.comp₁ inv to) inv) := by
      have h0 := C.pentagon_inv to inv to inv
      have h1 := congrArg (fun t => C.vcomp t (C.hcomp (C.id₂ to) (C.assocHom inv to inv))) h0
      simp only [C.vcomp_assoc] at h1
      rw [C.interchange, C.id_vcomp, C.assoc_inv_hom, C.hcomp_id, C.vcomp_id] at h1
      exact h1.symm
    rw [← C.vcomp_assoc (C.assocInv to inv (C.comp₁ to inv)),
        ← C.vcomp_assoc (C.assocInv (C.comp₁ to inv) to inv), hp, C.vcomp_assoc]
    refine congrArg (C.vcomp (C.hcomp (C.assocInv to inv to) (C.id₂ inv))) ?_
    rw [← C.vcomp_assoc (C.assocInv to (C.comp₁ inv to) inv),
        ← C.assocInv_natural (C.id₂ to) unitHom (C.id₂ inv), C.vcomp_assoc]
    refine congrArg (C.vcomp (C.hcomp (C.hcomp (C.id₂ to) unitHom) (C.id₂ inv))) ?_
    have hTri : C.vcomp (C.assocInv to (C.id₁ x) inv) (C.hcomp (C.id₂ to) (C.leftUnitorInv inv)) =
        C.hcomp (C.rightUnitorInv to) (C.id₂ inv) := by
      have h0 := congrArg (fun t => C.vcomp (C.assocInv to (C.id₁ x) inv)
        (C.vcomp (C.hcomp (C.id₂ to) (C.leftUnitorInv inv)) (C.vcomp t (C.hcomp (C.rightUnitorInv to) (C.id₂ inv)))))
        (C.triangle to inv)
      simp only [C.vcomp_assoc] at h0
      rw [C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id, C.vcomp_id,
          ← C.vcomp_assoc (C.hcomp (C.id₂ to) (C.leftUnitorInv inv)), C.interchange, C.id_vcomp,
          C.leftUnitor_inv_hom, C.hcomp_id, C.id_vcomp,
          ← C.vcomp_assoc (C.assocInv to _ inv), C.assoc_inv_hom, C.id_vcomp] at h0
      exact h0.symm
    exact hTri

/-- Composition of adjoint equivalences in `Bicategory.ofStrict2Cat S`. -/
def BicatAdjEquiv.s2Comp {S : Strict2Cat} {x y z : S.Obj}
    {g : S.Hom y z} {f : S.Hom x y}
    (eg : BicatAdjEquiv (Bicategory.ofStrict2Cat S) g)
    (ef : BicatAdjEquiv (Bicategory.ofStrict2Cat S) f) :
    BicatAdjEquiv (Bicategory.ofStrict2Cat S) (S.comp₁ g f) :=
  let g' := eg.inv
  let f' := ef.inv
  BicatAdjEquiv.mkOfTriL (C := Bicategory.ofStrict2Cat S)
    (S.comp₁ f' g')
    (S.vcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ f' g') g f))
      (S.vcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ f' g' g).symm) (S.id₂ f))
        (S.vcomp (S.hcomp (S.hcomp (S.id₂ f') eg.unitHom) (S.id₂ f))
          (S.vcomp (S.hcomp (S.eqToHom₂ (S.comp₁_id f').symm) (S.id₂ f)) ef.unitHom))))
    (S.vcomp ef.unitInv
      (S.vcomp (S.hcomp (S.eqToHom₂ (S.comp₁_id f')) (S.id₂ f))
        (S.vcomp (S.hcomp (S.hcomp (S.id₂ f') eg.unitInv) (S.id₂ f))
          (S.vcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ f' g' g)) (S.id₂ f))
            (S.eqToHom₂ (S.assoc₁ (S.comp₁ f' g') g f).symm)))))
    (by
      have hug1 : S.vcomp eg.unitInv eg.unitHom = S.id₂ (S.id₁ y) := eg.unit_inv_hom
      have huf1 : S.vcomp ef.unitInv ef.unitHom = S.id₂ (S.id₁ x) := ef.unit_inv_hom
      dsimp only [Bicategory.ofStrict2Cat]
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc (S.eqToHom₂ (S.assoc₁ (S.comp₁ f' g') g f).symm),
          s2_eqToHom₂_symm_left S _, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.assoc₁ f' g' g)) _),
          S.interchange, s2_eqToHom₂_symm_right S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.hcomp (S.id₂ f') eg.unitInv) _),
          S.interchange, S.interchange, S.id_vcomp, hug1, S.id_vcomp, S.hcomp_id, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.comp₁_id f')) _),
          S.interchange, s2_eqToHom₂_symm_right S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          huf1])
    (by
      have hug2 : S.vcomp eg.unitHom eg.unitInv = S.id₂ (S.comp₁ g' g) := eg.unit_hom_inv
      have huf2 : S.vcomp ef.unitHom ef.unitInv = S.id₂ (S.comp₁ f' f) := ef.unit_hom_inv
      dsimp only [Bicategory.ofStrict2Cat]
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc ef.unitHom, huf2, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.comp₁_id f').symm) _),
          S.interchange, s2_eqToHom₂_symm_left S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.hcomp (S.id₂ f') eg.unitHom) _),
          S.interchange, S.interchange, S.id_vcomp, hug2, S.id_vcomp, S.hcomp_id, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.assoc₁ f' g' g).symm) _),
          S.interchange, s2_eqToHom₂_symm_left S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          s2_eqToHom₂_symm_right S _])
    (S.vcomp eg.counitHom
      (S.vcomp (S.hcomp (S.eqToHom₂ (S.comp₁_id g)) (S.id₂ g'))
        (S.vcomp (S.hcomp (S.hcomp (S.id₂ g) ef.counitHom) (S.id₂ g'))
          (S.vcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ g f f')) (S.id₂ g'))
            (S.eqToHom₂ (S.assoc₁ (S.comp₁ g f) f' g').symm)))))
    (S.vcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ g f) f' g'))
      (S.vcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ g f f').symm) (S.id₂ g'))
        (S.vcomp (S.hcomp (S.hcomp (S.id₂ g) ef.counitInv) (S.id₂ g'))
          (S.vcomp (S.hcomp (S.eqToHom₂ (S.comp₁_id g).symm) (S.id₂ g')) eg.counitInv))))
    (by
      have hcg1 : S.vcomp eg.counitInv eg.counitHom = S.id₂ (S.comp₁ g g') := eg.counit_inv_hom
      have hcf1 : S.vcomp ef.counitInv ef.counitHom = S.id₂ (S.comp₁ f f') := ef.counit_inv_hom
      dsimp only [Bicategory.ofStrict2Cat]
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc eg.counitInv, hcg1, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.comp₁_id g).symm) _),
          S.interchange, s2_eqToHom₂_symm_left S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.hcomp (S.id₂ g) ef.counitInv) _),
          S.interchange, S.interchange, S.id_vcomp, hcf1, S.id_vcomp, S.hcomp_id, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.assoc₁ g f f').symm) _),
          S.interchange, s2_eqToHom₂_symm_left S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          s2_eqToHom₂_symm_right S _])
    (by
      have hcg2 : S.vcomp eg.counitHom eg.counitInv = S.id₂ (S.id₁ z) := eg.counit_hom_inv
      have hcf2 : S.vcomp ef.counitHom ef.counitInv = S.id₂ (S.id₁ y) := ef.counit_hom_inv
      dsimp only [Bicategory.ofStrict2Cat]
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc (S.eqToHom₂ (S.assoc₁ (S.comp₁ g f) f' g').symm),
          s2_eqToHom₂_symm_left S _, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.assoc₁ g f f')) _),
          S.interchange, s2_eqToHom₂_symm_right S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.hcomp (S.id₂ g) ef.counitHom) _),
          S.interchange, S.interchange, S.id_vcomp, hcf2, S.id_vcomp, S.hcomp_id, S.hcomp_id, S.id_vcomp,
          ← S.vcomp_assoc (S.hcomp (S.eqToHom₂ (S.comp₁_id g)) _),
          S.interchange, s2_eqToHom₂_symm_right S _, S.id_vcomp, S.hcomp_id, S.id_vcomp,
          hcg2])
    (by
      dsimp only [Bicategory.ofStrict2Cat]
      rw [s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_vcomp_id,
          s2_hcomp_id_vcomp, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp]
      simp only [S.vcomp_assoc]
      have hEq1 : S.vcomp (S.hcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ g f f')) (S.id₂ g')) (S.id₂ (S.comp₁ g f)))
          (S.vcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ g f) f' g').symm) (S.id₂ (S.comp₁ g f)))
            (S.vcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ g f) (S.comp₁ f' g') (S.comp₁ g f)).symm)
              (S.vcomp (S.hcomp (S.id₂ (S.comp₁ g f)) (S.eqToHom₂ (S.assoc₁ (S.comp₁ f' g') g f)))
                (S.hcomp (S.id₂ (S.comp₁ g f)) (S.hcomp (S.eqToHom₂ (S.assoc₁ f' g' g).symm) (S.id₂ f)))))) =
          S.eqToHom₂ (by simp only [S.assoc₁]) := by
        simp only [s2_hcomp_eqToHom₂_id, s2_hcomp_id_eqToHom₂, s2_eqToHom₂_vcomp]
      have hEq1' : ∀ {src : S.Hom x z}
          (tail : S.Hom2 src (S.comp₁ (S.comp₁ g f) (S.comp₁ (S.comp₁ f' (S.comp₁ g' g)) f))),
          S.vcomp (S.hcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ g f f')) (S.id₂ g')) (S.id₂ (S.comp₁ g f)))
            (S.vcomp (S.hcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ g f) f' g').symm) (S.id₂ (S.comp₁ g f)))
              (S.vcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ g f) (S.comp₁ f' g') (S.comp₁ g f)).symm)
                (S.vcomp (S.hcomp (S.id₂ (S.comp₁ g f)) (S.eqToHom₂ (S.assoc₁ (S.comp₁ f' g') g f)))
                  (S.vcomp (S.hcomp (S.id₂ (S.comp₁ g f)) (S.hcomp (S.eqToHom₂ (S.assoc₁ f' g' g).symm) (S.id₂ f)))
                    tail)))) =
          S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁])) tail := by
        intro src tail
        rw [← S.vcomp_assoc _ _ tail, ← S.vcomp_assoc _ _ tail, ← S.vcomp_assoc _ _ tail,
            ← S.vcomp_assoc _ _ tail, hEq1]
      rw [hEq1']
      have hSlideL :
          S.vcomp (S.hcomp (S.hcomp (S.hcomp (S.id₂ g) ef.counitHom) (S.id₂ g')) (S.id₂ (S.comp₁ g f)))
            (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f) =
              S.comp₁ (S.comp₁ (S.comp₁ g (S.comp₁ f f')) g') (S.comp₁ g f))) =
          S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.comp₁ g' g)) f) =
              S.comp₁ (S.comp₁ (S.comp₁ g (S.id₁ y)) g') (S.comp₁ g f)))
            (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp ef.counitHom (S.id₂ (S.comp₁ g' g))) (S.id₂ f))) := by
        have h1 := s2_assoc_nat_inv (S.hcomp (S.id₂ g) ef.counitHom) (S.id₂ g') (S.id₂ (S.comp₁ g f))
        rw [S.hcomp_id g' (S.comp₁ g f)] at h1
        have h2 := s2_assoc_nat_hom (S.id₂ g) ef.counitHom (S.id₂ (S.comp₁ g' (S.comp₁ g f)))
        have h3 := s2_assoc_nat_inv ef.counitHom (S.id₂ (S.comp₁ g' g)) (S.id₂ f)
        have ha : S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (ef.counitHom : S.Hom2 (S.comp₁ f f') (S.id₁ y)) (S.id₂ (S.comp₁ g' (S.comp₁ g f)))))
            (S.hcomp (S.id₂ g) (S.hcomp (S.id₂ (S.comp₁ f f')) (S.eqToHom₂ (S.assoc₁ g' g f)))) =
            S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (S.id₂ (S.id₁ y)) (S.eqToHom₂ (S.assoc₁ g' g f))))
              (S.hcomp (S.id₂ g) (S.hcomp (ef.counitHom : S.Hom2 (S.comp₁ f f') (S.id₁ y)) (S.id₂ (S.comp₁ (S.comp₁ g' g) f)))) := by
          rw [S.interchange, S.interchange, S.id_vcomp, S.id_vcomp,
              S.interchange, S.interchange, S.vcomp_id, S.id_vcomp, S.id_vcomp, S.vcomp_id]
        simp only [s2_hcomp_id_eqToHom₂] at ha
        have hb := congrArg (S.hcomp (S.id₂ g)) h3
        rw [s2_hcomp_id_vcomp, s2_hcomp_id_vcomp] at hb
        simp only [s2_hcomp_id_eqToHom₂] at hb
        have hb' : S.vcomp (S.hcomp (S.id₂ g) (S.hcomp ef.counitHom (S.id₂ (S.comp₁ (S.comp₁ g' g) f))))
            (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f) =
              S.comp₁ g (S.comp₁ (S.comp₁ f f') (S.comp₁ (S.comp₁ g' g) f)))) =
            S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.comp₁ g' g)) f) =
              S.comp₁ g (S.comp₁ (S.id₁ y) (S.comp₁ (S.comp₁ g' g) f))))
              (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp ef.counitHom (S.id₂ (S.comp₁ g' g))) (S.id₂ f))) := by
          have hb0 := congrArg (fun t => S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
            S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.comp₁ g' g)) f) =
            S.comp₁ g (S.comp₁ (S.id₁ y) (S.comp₁ (S.comp₁ g' g) f))))
            (S.vcomp t (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f) =
              S.comp₁ g (S.comp₁ (S.comp₁ f f') (S.comp₁ (S.comp₁ g' g) f)))))) hb
          simp only [S.vcomp_assoc] at hb0
          rw [← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp, S.hcomp_id] at hb0
          erw [S.id_vcomp, S.vcomp_id] at hb0
          exact hb0.symm
        have h2' : S.vcomp (S.hcomp (S.hcomp (S.id₂ g) ef.counitHom) (S.id₂ (S.comp₁ g' (S.comp₁ g f))))
            (S.eqToHom₂ (S.assoc₁ g (S.comp₁ f f') (S.comp₁ g' (S.comp₁ g f))).symm) =
            S.vcomp (S.eqToHom₂ (S.assoc₁ g (S.id₁ y) (S.comp₁ g' (S.comp₁ g f))).symm)
              (S.hcomp (S.id₂ g) (S.hcomp ef.counitHom (S.id₂ (S.comp₁ g' (S.comp₁ g f))))) := by
          have := congrArg (fun t => S.vcomp (S.eqToHom₂ (S.assoc₁ g (S.id₁ y) (S.comp₁ g' (S.comp₁ g f))).symm)
            (S.vcomp t (S.eqToHom₂ (S.assoc₁ g (S.comp₁ f f') (S.comp₁ g' (S.comp₁ g f))).symm))) h2
          simp only [S.vcomp_assoc] at this
          rw [← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp] at this
          erw [S.id_vcomp, S.vcomp_id] at this
          exact this.symm
        have hSpl : S.eqToHom₂ (by simp only [S.assoc₁] :
            S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f) =
            S.comp₁ (S.comp₁ (S.comp₁ g (S.comp₁ f f')) g') (S.comp₁ g f)) =
            S.vcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ g (S.comp₁ f f')) g' (S.comp₁ g f)).symm)
              (S.vcomp (S.eqToHom₂ (S.assoc₁ g (S.comp₁ f f') (S.comp₁ g' (S.comp₁ g f))).symm)
                (S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
                  S.comp₁ g (S.comp₁ (S.comp₁ f f') (S.comp₁ (S.comp₁ g' g) f)) =
                  S.comp₁ g (S.comp₁ (S.comp₁ f f') (S.comp₁ g' (S.comp₁ g f)))))
                  (S.eqToHom₂ (by simp only [S.assoc₁])))) := by
          simp only [s2_eqToHom₂_vcomp]
        rw [hSpl, ← S.vcomp_assoc, h1, S.vcomp_assoc, ← S.vcomp_assoc (S.hcomp (S.hcomp (S.id₂ g) ef.counitHom) _),
            h2', S.vcomp_assoc, ← S.vcomp_assoc (S.hcomp (S.id₂ g) _), ha, S.vcomp_assoc, hb',
            ← S.vcomp_assoc, ← S.vcomp_assoc, ← S.vcomp_assoc,
            s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp]
      have hSlideR :
          S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ (S.comp₁ g f) (S.comp₁ (S.comp₁ f' (S.comp₁ g' g)) f) =
              S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f)))
            (S.hcomp (S.id₂ (S.comp₁ g f)) (S.hcomp (S.hcomp (S.id₂ f') eg.unitHom) (S.id₂ f))) =
          S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp (S.id₂ (S.comp₁ f f')) eg.unitHom) (S.id₂ f)))
            (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ (S.comp₁ g f) (S.comp₁ (S.comp₁ f' (S.id₁ y)) f) =
              S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.id₁ y)) f))) := by
        have h1 := s2_assoc_nat_hom (S.id₂ g) (S.id₂ f) (S.hcomp (S.hcomp (S.id₂ f') eg.unitHom) (S.id₂ f))
        rw [S.hcomp_id g f] at h1
        have h2 := s2_assoc_nat_inv (S.id₂ f) (S.hcomp (S.id₂ f') eg.unitHom) (S.id₂ f)
        have h3 := s2_assoc_nat_inv (S.id₂ f) (S.id₂ f') eg.unitHom
        rw [S.hcomp_id f f'] at h3
        have h23 := congrArg (fun t => S.hcomp (S.id₂ g) (S.hcomp t (S.id₂ f))) h3
        rw [s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp] at h23
        simp only [s2_hcomp_eqToHom₂_id, s2_hcomp_id_eqToHom₂] at h23
        have h2' := congrArg (S.hcomp (S.id₂ g)) h2
        rw [s2_hcomp_id_vcomp, s2_hcomp_id_vcomp] at h2'
        simp only [s2_hcomp_id_eqToHom₂] at h2'
        have hSpl : S.eqToHom₂ (by simp only [S.assoc₁] :
            S.comp₁ (S.comp₁ g f) (S.comp₁ (S.comp₁ f' (S.comp₁ g' g)) f) =
            S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f)) =
            S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ f (S.comp₁ f' (S.comp₁ g' g))) f) =
              S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f)))
              (S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
                S.comp₁ g (S.comp₁ f (S.comp₁ (S.comp₁ f' (S.comp₁ g' g)) f)) =
                S.comp₁ g (S.comp₁ (S.comp₁ f (S.comp₁ f' (S.comp₁ g' g))) f)))
                (S.eqToHom₂ (S.assoc₁ g f (S.comp₁ (S.comp₁ f' (S.comp₁ g' g)) f)))) := by
          simp only [s2_eqToHom₂_vcomp]
        rw [hSpl, S.vcomp_assoc, S.vcomp_assoc, ← h1,
            ← S.vcomp_assoc (S.eqToHom₂ _) (S.hcomp (S.id₂ g) _), ← h2',
            S.vcomp_assoc (S.hcomp (S.id₂ g) _),
            ← S.vcomp_assoc (S.eqToHom₂ _) (S.hcomp (S.id₂ g) _), ← h23,
            S.vcomp_assoc]
        simp only [s2_eqToHom₂_vcomp]
      have hSplitEq : S.eqToHom₂ (by simp only [S.assoc₁] :
          S.comp₁ (S.comp₁ g f) (S.comp₁ (S.comp₁ f' (S.comp₁ g' g)) f) =
          S.comp₁ (S.comp₁ (S.comp₁ g (S.comp₁ f f')) g') (S.comp₁ g f)) =
          S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁] :
            S.comp₁ g (S.comp₁ (S.comp₁ (S.comp₁ f f') (S.comp₁ g' g)) f) =
            S.comp₁ (S.comp₁ (S.comp₁ g (S.comp₁ f f')) g') (S.comp₁ g f)))
            (S.eqToHom₂ (by simp only [S.assoc₁])) := by
        rw [s2_eqToHom₂_vcomp]
      rw [hSplitEq, S.vcomp_assoc (S.eqToHom₂ _),
          ← S.vcomp_assoc (S.hcomp (S.hcomp (S.hcomp (S.id₂ g) ef.counitHom) _) _),
          hSlideL, S.vcomp_assoc,
          ← S.vcomp_assoc (S.eqToHom₂ _) (S.hcomp (S.id₂ (S.comp₁ g f)) _), hSlideR]
      have hSwap :
          S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp ef.counitHom (S.id₂ (S.comp₁ g' g))) (S.id₂ f)))
            (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp (S.id₂ (S.comp₁ f f')) eg.unitHom) (S.id₂ f))) =
          S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp (S.id₂ (S.id₁ y)) eg.unitHom) (S.id₂ f)))
            (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp ef.counitHom (S.id₂ (S.id₁ y))) (S.id₂ f))) := by
        rw [S.interchange, S.interchange, S.id_vcomp, S.id_vcomp,
            S.interchange, S.interchange, S.id_vcomp, S.id_vcomp,
            S.interchange, S.interchange, S.vcomp_id, S.id_vcomp, S.id_vcomp, S.vcomp_id]
      simp only [S.vcomp_assoc]
      rw [← S.vcomp_assoc (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp ef.counitHom _) _)), hSwap]
      have hFoldG :
          S.vcomp (S.eqToHom₂ (S.id_comp₁ (S.comp₁ g f)))
            (S.vcomp (S.hcomp eg.counitHom (S.id₂ (S.comp₁ g f)))
              (S.vcomp (S.hcomp (S.hcomp (S.eqToHom₂ (S.comp₁_id g)) (S.id₂ g')) (S.id₂ (S.comp₁ g f)))
                (S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁]; rfl))
                  (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp (S.id₂ (S.id₁ y)) eg.unitHom) (S.id₂ f)))))) =
          S.eqToHom₂ (by simp only [S.id_comp₁] :
            S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f) = S.comp₁ g f) := by
        have hG := congrArg (fun t => S.hcomp t (S.id₂ f)) eg.triL
        dsimp only [Bicategory.ofStrict2Cat] at hG
        rw [s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, S.hcomp_id g f] at hG
        simp only [s2_hcomp_eqToHom₂_id] at hG
        have hC := s2_assoc_nat_inv eg.counitHom (S.id₂ g) (S.id₂ f)
        have hU1 := s2_assoc_nat_inv (S.id₂ g) eg.unitHom (S.id₂ f)
        have hLU := congrArg (fun t => S.hcomp (S.id₂ g) (S.hcomp t (S.id₂ f))) (s2_leftUnitor_nat eg.unitHom)
        rw [s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp] at hLU
        simp only [s2_hcomp_eqToHom₂_id, s2_hcomp_id_eqToHom₂] at hLU
        have hU2 : S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp (S.id₂ (S.id₁ y)) eg.unitHom) (S.id₂ f)))
            (S.eqToHom₂ (by simp only [S.id_comp₁] :
              S.comp₁ g (S.comp₁ (S.id₁ y) f) = S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f))) =
            S.vcomp (S.eqToHom₂ (by simp only [S.id_comp₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ g' g) f) = S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.comp₁ g' g)) f)))
              (S.hcomp (S.id₂ g) (S.hcomp eg.unitHom (S.id₂ f))) := by
          have := congrArg (fun t => S.vcomp (S.eqToHom₂ (by simp only [S.id_comp₁] :
            S.comp₁ g (S.comp₁ (S.comp₁ g' g) f) = S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.comp₁ g' g)) f)))
            (S.vcomp t (S.eqToHom₂ (by simp only [S.id_comp₁] :
              S.comp₁ g (S.comp₁ (S.id₁ y) f) = S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f))))) hLU
          simp only [S.vcomp_assoc] at this
          rw [← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp] at this
          erw [S.id_vcomp, S.vcomp_id] at this
          exact this.symm
        have hGoal : S.vcomp (S.vcomp (S.eqToHom₂ (S.id_comp₁ (S.comp₁ g f)))
            (S.vcomp (S.hcomp eg.counitHom (S.id₂ (S.comp₁ g f)))
              (S.vcomp (S.hcomp (S.hcomp (S.eqToHom₂ (S.comp₁_id g)) (S.id₂ g')) (S.id₂ (S.comp₁ g f)))
                (S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁]; rfl))
                  (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp (S.id₂ (S.id₁ y)) eg.unitHom) (S.id₂ f)))))))
            (S.eqToHom₂ (by simp only [S.id_comp₁] :
              S.comp₁ g f = S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f))) = S.id₂ (S.comp₁ g f) := by
          simp only [S.vcomp_assoc, s2_hcomp_eqToHom₂_id]
          have hSplitR : S.eqToHom₂ (by simp only [S.id_comp₁] :
              S.comp₁ g f = S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f)) =
              S.vcomp (S.eqToHom₂ (by simp only [S.id_comp₁] :
                S.comp₁ g (S.comp₁ (S.id₁ y) f) = S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f)))
                (S.eqToHom₂ (by simp only [S.id_comp₁])) := by
            rw [s2_eqToHom₂_vcomp]
          rw [hSplitR, ← S.vcomp_assoc (S.hcomp (S.id₂ g) _), hU2, S.vcomp_assoc,
              ← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp,
              ← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp]
          have hU1' : S.vcomp (S.hcomp (S.id₂ g) (S.hcomp eg.unitHom (S.id₂ f)))
              (S.eqToHom₂ (S.assoc₁ g (S.id₁ y) f)) =
              S.vcomp (S.eqToHom₂ (S.assoc₁ g (S.comp₁ g' g) f))
                (S.hcomp (S.hcomp (S.id₂ g) eg.unitHom) (S.id₂ f)) := by
            have := congrArg (fun t => S.vcomp (S.eqToHom₂ (S.assoc₁ g (S.comp₁ g' g) f))
              (S.vcomp t (S.eqToHom₂ (S.assoc₁ g (S.id₁ y) f)))) hU1
            simp only [S.vcomp_assoc] at this
            rw [← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp] at this
            erw [S.id_vcomp, S.vcomp_id] at this
            exact this.symm
          have hSplU : S.eqToHom₂ (by simp only [S.id_comp₁] :
              S.comp₁ g f = S.comp₁ g (S.comp₁ (S.id₁ y) f)) =
              S.vcomp (S.eqToHom₂ (S.assoc₁ g (S.id₁ y) f))
                (S.eqToHom₂ (by simp only [S.comp₁_id])) := by
            rw [s2_eqToHom₂_vcomp]
          rw [hSplU, ← S.vcomp_assoc (S.hcomp (S.id₂ g) _), hU1', S.vcomp_assoc,
              ← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp]
          have hSplC : S.eqToHom₂ (by simp only [S.assoc₁] :
              S.comp₁ (S.comp₁ g (S.comp₁ g' g)) f = S.comp₁ (S.comp₁ g g') (S.comp₁ g f)) =
              S.vcomp (S.eqToHom₂ (S.assoc₁ (S.comp₁ g g') g f))
                (S.eqToHom₂ (by simp only [S.assoc₁])) := by
            rw [s2_eqToHom₂_vcomp]
          rw [hSplC, S.vcomp_assoc (S.eqToHom₂ _), ← S.vcomp_assoc (S.hcomp eg.counitHom _)]
          have hC' : S.vcomp (S.hcomp eg.counitHom (S.id₂ (S.comp₁ g f)))
              (S.eqToHom₂ (S.assoc₁ (S.comp₁ g g') g f)) =
              S.vcomp (S.eqToHom₂ (S.assoc₁ (S.id₁ z) g f))
                (S.hcomp (S.hcomp eg.counitHom (S.id₂ g)) (S.id₂ f)) := by
            rw [← S.hcomp_id g f]
            have := congrArg (fun t => S.vcomp (S.eqToHom₂ (S.assoc₁ (S.id₁ z) g f))
              (S.vcomp t (S.eqToHom₂ (S.assoc₁ (S.comp₁ g g') g f)))) hC
            simp only [S.vcomp_assoc] at this
            rw [← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp] at this
            erw [S.id_vcomp, S.vcomp_id] at this
            exact this.symm
          rw [hC', S.vcomp_assoc, ← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp]
          exact hG
        have hDone := congrArg (fun t => S.vcomp t (S.eqToHom₂ (by simp only [S.id_comp₁] :
          S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f) = S.comp₁ g f))) hGoal
        rw [S.vcomp_assoc, s2_eqToHom₂_vcomp] at hDone
        erw [S.vcomp_id, S.id_vcomp] at hDone
        exact hDone
      have hFoldF :
          S.vcomp (S.eqToHom₂ (by simp only [S.id_comp₁] :
              S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f) = S.comp₁ g f))
            (S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp ef.counitHom (S.id₂ (S.id₁ y))) (S.id₂ f)))
              (S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁]; rfl))
                (S.vcomp (S.hcomp (S.id₂ (S.comp₁ g f)) (S.hcomp (S.eqToHom₂ (S.comp₁_id f').symm) (S.id₂ f)))
                  (S.vcomp (S.hcomp (S.id₂ (S.comp₁ g f)) ef.unitHom)
                    (S.eqToHom₂ (S.comp₁_id (S.comp₁ g f)).symm))))) = S.id₂ (S.comp₁ g f) := by
        have hF := congrArg (fun t => S.hcomp (S.id₂ g) t) ef.triL
        dsimp only [Bicategory.ofStrict2Cat] at hF
        rw [s2_hcomp_id_vcomp, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp, S.hcomp_id g f] at hF
        simp only [s2_hcomp_id_eqToHom₂] at hF
        have hRU := congrArg (fun t => S.hcomp (S.id₂ g) (S.hcomp t (S.id₂ f))) (s2_rightUnitor_nat ef.counitHom)
        rw [s2_hcomp_vcomp_id, s2_hcomp_vcomp_id, s2_hcomp_id_vcomp, s2_hcomp_id_vcomp] at hRU
        simp only [s2_hcomp_eqToHom₂_id, s2_hcomp_id_eqToHom₂] at hRU
        have hU := s2_assoc_nat_hom (S.id₂ g) (S.id₂ f) ef.unitHom
        rw [S.hcomp_id g f] at hU
        simp only [s2_hcomp_eqToHom₂_id, s2_hcomp_id_eqToHom₂]
        have hSplL : S.eqToHom₂ (by simp only [S.id_comp₁] :
            S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f) = S.comp₁ g f) =
            S.vcomp (S.eqToHom₂ (by simp only [S.id_comp₁]))
              (S.eqToHom₂ (by simp only [S.comp₁_id] :
                S.comp₁ g (S.comp₁ (S.comp₁ (S.id₁ y) (S.id₁ y)) f) = S.comp₁ g (S.comp₁ (S.id₁ y) f))) := by
          rw [s2_eqToHom₂_vcomp]
        rw [hSplL, S.vcomp_assoc, ← S.vcomp_assoc (S.eqToHom₂ _) (S.hcomp (S.id₂ g) _), ← hRU,
            S.vcomp_assoc,
            ← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp,
            ← S.vcomp_assoc (S.eqToHom₂ _) (S.eqToHom₂ _), s2_eqToHom₂_vcomp]
        have hSplU : S.eqToHom₂ (by simp only [S.assoc₁] :
            S.comp₁ (S.comp₁ g f) (S.comp₁ f' f) = S.comp₁ g (S.comp₁ (S.comp₁ f f') f)) =
            S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁]))
              (S.eqToHom₂ (S.assoc₁ g f (S.comp₁ f' f))) := by
          rw [s2_eqToHom₂_vcomp]
        rw [hSplU, S.vcomp_assoc, ← S.vcomp_assoc (S.eqToHom₂ (S.assoc₁ g f _)), ← hU,
            S.vcomp_assoc, s2_eqToHom₂_vcomp]
        exact hF
      have hG_app := congrArg (fun t => S.vcomp t
        (S.vcomp (S.hcomp (S.id₂ g) (S.hcomp (S.hcomp ef.counitHom (S.id₂ (S.id₁ y))) (S.id₂ f)))
          (S.vcomp (S.eqToHom₂ (by simp only [S.assoc₁]; rfl))
            (S.vcomp (S.hcomp (S.id₂ (S.comp₁ g f)) (S.hcomp (S.eqToHom₂ (S.comp₁_id f').symm) (S.id₂ f)))
              (S.vcomp (S.hcomp (S.id₂ (S.comp₁ g f)) ef.unitHom)
                (S.eqToHom₂ (S.comp₁_id (S.comp₁ g f)).symm)))))) hFoldG
      simp only [S.vcomp_assoc] at hG_app ⊢
      exact hG_app.trans hFoldF)

end Strict2AdjEquivTools

end TriDHTT
