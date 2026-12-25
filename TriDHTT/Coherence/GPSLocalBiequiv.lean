/-
  TriDHTT — Constructive Local Biequivalences for GPS Tricategory Strictification (`stLocalBiequiv`)
  Constructs, for every weak `T : GPSTricategory` and objects `a b : T.Obj`:
    `stLocalBiequiv T a b : Biequivalence (T.hom a b) (Bicategory.ofStrict2Cat ((st T).hom a b))`
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSStrictifyFinal

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 1: Yoneda 2-Cells & 3-Cells (`y₂`, `y₃`) and Forward Pseudofunctor `toFun` -/

section Yoneda2And3

/-- Pseudonatural transformation `fixLeft A B f ⇒ fixLeft A B f'` induced by `α : A.Hom f f'`. -/
def fixLeft₂ (A B : Bicategory) {f f' : A.Obj} (α : A.Hom f f') :
    PseudonaturalTrans (Pseudofunctor.fixLeft A B f) (Pseudofunctor.fixLeft A B f') where
  app x := (α, B.id₁ x)
  natHom β :=
    (A.vcomp (A.leftUnitorInv α) (A.rightUnitorHom α),
     B.vcomp (B.rightUnitorInv β) (B.leftUnitorHom β))
  natInv β :=
    (A.vcomp (A.rightUnitorInv α) (A.leftUnitorHom α),
     B.vcomp (B.leftUnitorInv β) (B.rightUnitorHom β))
  nat_inv_hom β := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        simp only [A.vcomp_assoc]
        rw [← A.vcomp_assoc (A.leftUnitorHom α), A.leftUnitor_hom_inv, A.id_vcomp, A.rightUnitor_inv_hom])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.rightUnitorHom β), B.rightUnitor_hom_inv, B.id_vcomp, B.leftUnitor_inv_hom])
  nat_hom_inv β := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        simp only [A.vcomp_assoc]
        rw [← A.vcomp_assoc (A.rightUnitorHom α), A.rightUnitor_hom_inv, A.id_vcomp, A.leftUnitor_inv_hom])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        simp only [B.vcomp_assoc]
        rw [← B.vcomp_assoc (B.leftUnitorHom β), B.leftUnitor_hom_inv, B.id_vcomp, B.rightUnitor_inv_hom])
  nat_naturality Φ := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        rw [A.hcomp_id, A.hcomp_id, A.id_vcomp, A.vcomp_id])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        rw [← B.vcomp_assoc, B.rightUnitorInv_natural Φ, B.vcomp_assoc, B.leftUnitor_natural Φ, ← B.vcomp_assoc])
  nat_id x := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        rw [A.hcomp_id, A.hcomp_id, A.id_vcomp, A.vcomp_id])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        rw [B.hcomp_id, B.id_vcomp, B.vcomp_id, B.leftUnitor_id_eq_rightUnitor_id, B.leftUnitorInv_id_eq_rightUnitorInv_id])
  nat_comp γ β := Prod.ext
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        have hsp1 : A.hcomp (A.id₂ (A.id₁ f')) (A.vcomp (A.leftUnitorInv α) (A.rightUnitorHom α)) =
            A.vcomp (A.hcomp (A.id₂ (A.id₁ f')) (A.leftUnitorInv α)) (A.hcomp (A.id₂ (A.id₁ f')) (A.rightUnitorHom α)) := by
          rw [A.interchange, A.id_vcomp]
        have hsp2 : A.hcomp (A.vcomp (A.leftUnitorInv α) (A.rightUnitorHom α)) (A.id₂ (A.id₁ f)) =
            A.vcomp (A.hcomp (A.leftUnitorInv α) (A.id₂ (A.id₁ f))) (A.hcomp (A.rightUnitorHom α) (A.id₂ (A.id₁ f))) := by
          rw [A.interchange, A.id_vcomp]
        have hL1 : A.vcomp (A.hcomp (A.leftUnitorHom (A.id₁ f')) (A.id₂ α)) (A.assocInv (A.id₁ f') (A.id₁ f') α) =
            A.leftUnitorHom (A.comp₁ (A.id₁ f') α) :=
          (A.leftUnitor_comp (A.id₁ f') α).symm
        have hR1 : A.vcomp (A.hcomp (A.rightUnitorHom α) (A.id₂ (A.id₁ f))) (A.assocInv α (A.id₁ f) (A.id₁ f)) =
            A.hcomp (A.id₂ α) (A.leftUnitorHom (A.id₁ f)) := by
          have h1 := A.triangle α (A.id₁ f)
          have h2 := congrArg (fun z => A.vcomp z (A.assocInv α (A.id₁ f) (A.id₁ f))) h1
          rw [A.vcomp_assoc, A.assoc_hom_inv, A.vcomp_id] at h2
          exact h2.symm
        rw [hsp1, hsp2]
        simp only [A.vcomp_assoc]
        rw [← A.vcomp_assoc (A.hcomp (A.leftUnitorHom (A.id₁ f')) (A.id₂ α)), hL1]
        rw [← A.vcomp_assoc (A.leftUnitorHom (A.comp₁ (A.id₁ f') α)), ← A.leftUnitor_natural (A.leftUnitorInv α),
            A.vcomp_assoc, ← A.vcomp_assoc (A.leftUnitorHom α), ← A.leftUnitor_natural (A.rightUnitorHom α),
            A.vcomp_assoc, ← A.vcomp_assoc (A.leftUnitorHom (A.comp₁ α (A.id₁ f))),
            A.leftUnitor_comp α (A.id₁ f)]
        simp only [A.vcomp_assoc]
        rw [← A.vcomp_assoc (A.assocInv (A.id₁ f') α (A.id₁ f)), A.assoc_inv_hom, A.id_vcomp,
            ← A.vcomp_assoc (A.hcomp (A.leftUnitorHom α) (A.id₂ (A.id₁ f))), A.interchange,
            A.leftUnitor_hom_inv, A.id_vcomp, A.hcomp_id, A.id_vcomp, hR1])
    (by dsimp only [Bicategory.prod, Pseudofunctor.fixLeft]
        rw [B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id]
        have hR : B.rightUnitorInv (B.comp₁ γ β) =
            B.vcomp (B.assocInv γ β (B.id₁ _)) (B.hcomp (B.id₂ γ) (B.rightUnitorInv β)) := by
          have h1 := B.rightUnitor_comp γ β
          have h2 := congrArg (fun z => B.vcomp (B.assocInv γ β (B.id₁ _))
              (B.vcomp (B.hcomp (B.id₂ γ) (B.rightUnitorInv β)) z)) h1
          rw [← B.vcomp_assoc (B.hcomp (B.id₂ γ) (B.rightUnitorInv β)), B.interchange, B.id_vcomp,
              B.rightUnitor_inv_hom, B.hcomp_id, B.id_vcomp, B.assoc_inv_hom] at h2
          have h3 := congrArg (fun z => B.vcomp z (B.rightUnitorInv (B.comp₁ γ β))) h2
          rw [B.id_vcomp, B.vcomp_assoc, B.vcomp_assoc, B.rightUnitor_hom_inv, B.vcomp_id] at h3
          exact h3
        have hL : B.leftUnitorHom (B.comp₁ γ β) =
            B.vcomp (B.hcomp (B.leftUnitorHom γ) (B.id₂ β)) (B.assocInv (B.id₁ _) γ β) :=
          B.leftUnitor_comp γ β
        rw [hR, hL]
        have hsp1 : B.hcomp (B.id₂ γ) (B.vcomp (B.rightUnitorInv β) (B.leftUnitorHom β)) =
            B.vcomp (B.hcomp (B.id₂ γ) (B.rightUnitorInv β)) (B.hcomp (B.id₂ γ) (B.leftUnitorHom β)) := by
          rw [B.interchange, B.id_vcomp]
        have hsp2 : B.hcomp (B.vcomp (B.rightUnitorInv γ) (B.leftUnitorHom γ)) (B.id₂ β) =
            B.vcomp (B.hcomp (B.rightUnitorInv γ) (B.id₂ β)) (B.hcomp (B.leftUnitorHom γ) (B.id₂ β)) := by
          rw [B.interchange, B.id_vcomp]
        rw [hsp1, hsp2]
        simp only [B.vcomp_assoc]
        congr 1; congr 1
        rw [← B.vcomp_assoc (B.hcomp (B.id₂ γ) (B.leftUnitorHom β)), B.triangle γ β,
            ← B.vcomp_assoc (B.hcomp (B.rightUnitorHom γ) (B.id₂ β)), B.interchange,
            B.rightUnitor_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp])

/-- Modification `fixLeft₂ A B α₁ ⇛ fixLeft₂ A B α₂` induced by `m : A.Hom2 α₁ α₂`. -/
def fixLeft₃ (A B : Bicategory) {f f' : A.Obj} {α₁ α₂ : A.Hom f f'} (m : A.Hom2 α₁ α₂) :
    Modification (fixLeft₂ A B α₁) (fixLeft₂ A B α₂) where
  app x := (m, B.id₂ (B.id₁ x))
  naturality β := Prod.ext
    (by dsimp only [Bicategory.prod, fixLeft₂, Pseudofunctor.fixLeft]
        rw [← A.vcomp_assoc, A.leftUnitorInv_natural m, A.vcomp_assoc, A.rightUnitor_natural m, ← A.vcomp_assoc])
    (by dsimp only [Bicategory.prod, fixLeft₂, Pseudofunctor.fixLeft]
        rw [B.hcomp_id, B.hcomp_id, B.id_vcomp, B.vcomp_id])

/-- Whiskering a `Modification` on the left by a `Pseudofunctor`. -/
def psNatWhiskerL_mod {A B C : Bicategory} (Q : Pseudofunctor B C)
    {P₁ P₂ : Pseudofunctor A B} {θ₁ θ₂ : PseudonaturalTrans P₁ P₂}
    (m : Modification θ₁ θ₂) :
    Modification (psNatWhiskerL Q θ₁) (psNatWhiskerL Q θ₂) where
  app x := Q.mapHom2 (m.app x)
  naturality {x y} f := by
    dsimp only [psNatWhiskerL, Pseudofunctor.comp]
    simp only [C.vcomp_assoc]
    rw [← Q.map_id₂ (P₂.mapHom f),
        ← C.vcomp_assoc (C.hcomp (Q.mapHom2 (B.id₂ (P₂.mapHom f))) (Q.mapHom2 (m.app x))),
        Q.mapCompInv_natural (B.id₂ (P₂.mapHom f)) (m.app x)]
    simp only [C.vcomp_assoc]
    rw [← C.vcomp_assoc (Q.mapHom2 (B.hcomp (B.id₂ (P₂.mapHom f)) (m.app x))), ← Q.map_vcomp,
        m.naturality f, Q.map_vcomp]
    simp only [C.vcomp_assoc]
    rw [← Q.map_id₂ (P₁.mapHom f), Q.mapComp_natural (m.app y) (B.id₂ (P₁.mapHom f))]

/-- Left-composition pseudonatural transformation `α ⊗ - : gpsCompL f ⇒ gpsCompL f'`. -/
def gpsCompL₂ (T : GPSTricategory) (z a b : T.Obj) {f f' : T.Hom₁ a b} (α : T.Hom₂ f f') :
    PseudonaturalTrans (gpsCompL T z a b f) (gpsCompL T z a b f') :=
  psNatWhiskerL (T.comp z a b) (fixLeft₂ (T.hom a b) (T.hom z a) α)

/-- Left-composition modification `m ⊗ - : gpsCompL₂ α₁ ⇛ gpsCompL₂ α₂`. -/
def gpsCompL₃ (T : GPSTricategory) (z a b : T.Obj) {f f' : T.Hom₁ a b}
    {α₁ α₂ : T.Hom₂ f f'} (m : T.Hom₃ α₁ α₂) :
    Modification (gpsCompL₂ T z a b α₁) (gpsCompL₂ T z a b α₂) :=
  psNatWhiskerL_mod (T.comp z a b) (fixLeft₃ (T.hom a b) (T.hom z a) m)

/-- `strictifyPsNat` commutes with right-whiskering and `strictifyMapCompFrom`. -/
def strictifyPsNat_whiskerR_compFrom {A B C : Bicategory}
    {Q₁ Q₂ : Pseudofunctor B C} (η : PseudonaturalTrans Q₁ Q₂) (P : Pseudofunctor A B) :
    Strict2Mod
      ((strictifyMapCompFrom Q₂ P).vcomp (strictifyPsNat (η.whiskerR P)))
      (((strictifyPsNat η).whiskerR (strictifyMap P)).vcomp (strictifyMapCompFrom Q₁ P)) :=
  let sP := strictifyMap P
  let sη := strictifyPsNat η
  let sW := strictifyPsNat (η.whiskerR P)
  let cTo₁ := strictifyMapCompTo Q₁ P
  let cTo₂ := strictifyMapCompTo Q₂ P
  let cFrom₁ := strictifyMapCompFrom Q₁ P
  let cFrom₂ := strictifyMapCompFrom Q₂ P
  let S := PsNat2Cat (strictifyBicat A) (strictifyBicat C)
  let s1 : S.Hom2 (cFrom₂.vcomp sW) ((cFrom₂.vcomp sW).vcomp (cTo₁.vcomp cFrom₁)) :=
    S.vcomp (S.hcomp (S.id₂ (cFrom₂.vcomp sW)) (strictifyMapComp_to_from_inv Q₁ P))
      (S.eqToHom₂ (S.comp₁_id (cFrom₂.vcomp sW)).symm)
  let s2 : S.Hom2 ((cFrom₂.vcomp sW).vcomp (cTo₁.vcomp cFrom₁))
                  (cFrom₂.vcomp ((cTo₂.vcomp (sη.whiskerR sP)).vcomp cFrom₁)) :=
    S.vcomp (S.hcomp (S.id₂ cFrom₂) (S.hcomp (strictifyPsNat_whiskerR_compTo η P) (S.id₂ cFrom₁)))
      (S.vcomp (S.hcomp (S.id₂ cFrom₂) (S.eqToHom₂ (S.assoc₁ sW cTo₁ cFrom₁).symm))
        (S.eqToHom₂ (S.assoc₁ cFrom₂ sW (cTo₁.vcomp cFrom₁))))
  let s3 : S.Hom2 (cFrom₂.vcomp ((cTo₂.vcomp (sη.whiskerR sP)).vcomp cFrom₁))
                  ((sη.whiskerR sP).vcomp cFrom₁) :=
    S.vcomp (S.eqToHom₂ (S.id_comp₁ ((sη.whiskerR sP).vcomp cFrom₁)))
      (S.vcomp (S.hcomp (strictifyMapComp_from_to Q₂ P) (S.id₂ ((sη.whiskerR sP).vcomp cFrom₁)))
        (S.vcomp (S.eqToHom₂ (S.assoc₁ cFrom₂ cTo₂ ((sη.whiskerR sP).vcomp cFrom₁)).symm)
          (S.hcomp (S.id₂ cFrom₂) (S.eqToHom₂ (S.assoc₁ cTo₂ (sη.whiskerR sP) cFrom₁)))))
  S.vcomp s3 (S.vcomp s2 s1)

private def y2Nat_mId (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    (T.hom z' b).Hom2
      ((T.comp z' a b).mapHom
        (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (α, (T.hom z' a).id₁ (T.comp₁ x k)))
      ((T.comp z' a b).mapHom
        (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k))) :=
  (T.comp z' a b).mapHom2
    (f := ((α, (T.hom z' a).id₁ (T.comp₁ x k)) :
      ((T.hom a b).prod (T.hom z' a)).Hom (f, T.comp₁ x k) (g, T.comp₁ x k)))
    (g := ((α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)) :
      ((T.hom a b).prod (T.hom z' a)).Hom (f, T.comp₁ x k) (g, T.comp₁ x k)))
    ((T.hom a b).id₂ α, (T.comp z' z a).mapIdHom (x, k))

private def y2Nat_mIdInv (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (x : T.Hom₁ z a) (k : T.Hom₁ z' z) :
    (T.hom z' b).Hom2
      ((T.comp z' a b).mapHom
        (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)))
      ((T.comp z' a b).mapHom
        (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (α, (T.hom z' a).id₁ (T.comp₁ x k))) :=
  (T.comp z' a b).mapHom2
    (f := ((α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)) :
      ((T.hom a b).prod (T.hom z' a)).Hom (f, T.comp₁ x k) (g, T.comp₁ x k)))
    (g := ((α, (T.hom z' a).id₁ (T.comp₁ x k)) :
      ((T.hom a b).prod (T.hom z' a)).Hom (f, T.comp₁ x k) (g, T.comp₁ x k)))
    ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k))

private theorem y2Nat_F_lem (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (k : T.Hom₁ z' z) {x y : T.Hom₁ z a} (β : T.Hom₂ x y) :
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let F_assoc := (T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))
    let u₁ : B.Hom ((f, x), k) ((g, x), k) := ((α, T.id₂ x), T.id₂ k)
    let u₂ : B.Hom ((g, x), k) ((g, y), k) := ((T.id₂ g, β), T.id₂ k)
    let v₁ : B.Hom ((f, x), k) ((f, y), k) := ((T.id₂ f, β), T.id₂ k)
    let v₂ : B.Hom ((f, y), k) ((g, y), k) := ((α, T.id₂ y), T.id₂ k)
    let ψ : B.Hom2 (B.comp₁ v₂ v₁) (B.comp₁ u₂ u₁) :=
      (((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
        (T.hom z a).vcomp ((T.hom z a).rightUnitorInv β) ((T.hom z a).leftUnitorHom β)),
       (T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv (T.id₂ k)) ((T.hom z' z).rightUnitorHom (T.id₂ k)))
    C.vcomp (F_assoc.mapCompInv u₂ u₁)
      (C.vcomp (F_assoc.mapHom2 ψ) (F_assoc.mapCompHom v₂ v₁)) =
    (psNatWhiskerL (gpsCompR T z' z b k) (gpsCompL₂ T z a b α)).natHom β := by
  intro B C F_assoc u₁ u₂ v₁ v₂ ψ
  dsimp only [F_assoc, gpsCompL₂, gpsCompL, gpsCompR, psNatWhiskerL, fixLeft₂,
    Pseudofunctor.comp, Pseudofunctor.fixLeft, Pseudofunctor.fixRight,
    Pseudofunctor.prod, Pseudofunctor.id, u₁, u₂, v₁, v₂, ψ, C]
  simp only [(T.hom z' b).vcomp_assoc]
  refine congrArg ((T.hom z' b).vcomp _) ?_
  simp only [← (T.hom z' b).vcomp_assoc]
  refine congrArg (fun m => (T.hom z' b).vcomp m _) ?_
  rw [← (T.comp z' z b).map_vcomp, ← (T.comp z' z b).map_vcomp,
      ← (T.comp z' z b).map_vcomp, ← (T.comp z' z b).map_vcomp]
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom z b).id_vcomp, (T.hom z b).vcomp_id, (T.hom z b).vcomp_assoc]
  · dsimp only [Bicategory.prod]
    simp only [(T.hom z' z).id_vcomp, (T.hom z' z).vcomp_id, (T.hom z' z).leftUnitor_id_eq_rightUnitor_id]

private theorem prod_map_unitor_swap {A B C : Bicategory} (Q : Pseudofunctor (A.prod B) C)
    {x y : A.Obj} (β : A.Hom x y) (k : B.Obj) :
    C.vcomp (Q.mapCompInv (a := (x, k)) (b := (x, k)) (c := (y, k)) (β, B.id₁ k) (A.id₁ x, B.id₁ k))
      (C.vcomp
        (Q.mapHom2 (a := (x, k)) (b := (y, k))
          (f := (A.comp₁ (A.id₁ y) β, B.comp₁ (B.id₁ k) (B.id₁ k)))
          (g := (A.comp₁ β (A.id₁ x), B.comp₁ (B.id₁ k) (B.id₁ k)))
          (A.vcomp (A.rightUnitorInv β) (A.leftUnitorHom β),
           B.vcomp (B.leftUnitorInv (B.id₁ k)) (B.rightUnitorHom (B.id₁ k))))
        (Q.mapCompHom (a := (x, k)) (b := (y, k)) (c := (y, k)) (A.id₁ y, B.id₁ k) (β, B.id₁ k))) =
    C.vcomp (C.hcomp (C.id₂ (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k))) (Q.mapIdHom (x, k)))
      (C.vcomp (C.rightUnitorInv (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k)))
        (C.vcomp (C.leftUnitorHom (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k)))
          (C.hcomp (Q.mapIdInv (y, k)) (C.id₂ (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k)))))) := by
  have hL := Q.map_leftUnitor (a := (x, k)) (b := (y, k)) (β, B.id₁ k)
  have hR := Q.map_rightUnitor (a := (x, k)) (b := (y, k)) (β, B.id₁ k)
  have hRinv :
      C.vcomp (Q.mapCompInv (a := (x, k)) (b := (x, k)) (c := (y, k)) (β, B.id₁ k) (A.id₁ x, B.id₁ k))
        (Q.mapHom2 (a := (x, k)) (b := (y, k)) (A.rightUnitorInv β, B.rightUnitorInv (B.id₁ k))) =
      C.vcomp (C.hcomp (C.id₂ (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k))) (Q.mapIdHom (x, k)))
        (C.rightUnitorInv (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k))) := by
    have h1 := congrArg (fun m => C.vcomp (Q.mapCompInv (a := (x, k)) (b := (x, k)) (c := (y, k)) (β, B.id₁ k) (A.id₁ x, B.id₁ k))
      (C.vcomp (Q.mapHom2 (a := (x, k)) (b := (y, k)) (A.rightUnitorInv β, B.rightUnitorInv (B.id₁ k)))
        (C.vcomp m (C.rightUnitorInv (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k)))))) hR
    dsimp only [Bicategory.prod] at h1
    rw [C.rightUnitor_hom_inv, C.vcomp_id] at h1
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (Q.mapHom2 _) (Q.mapHom2 _), ← Q.map_vcomp] at h1
    have hProdInv := (A.prod B).rightUnitor_inv_hom (a := (x, k)) (b := (y, k)) (β, B.id₁ k)
    rw [hProdInv, Q.map_id₂, C.id_vcomp, ← C.vcomp_assoc (Q.mapCompInv _ _),
        Q.mapComp_inv_hom, C.id_vcomp] at h1
    exact h1.symm
  have hLinv :
      C.vcomp (Q.mapHom2 (a := (x, k)) (b := (y, k)) (A.leftUnitorHom β, B.leftUnitorHom (B.id₁ k)))
        (Q.mapCompHom (a := (x, k)) (b := (y, k)) (c := (y, k)) (A.id₁ y, B.id₁ k) (β, B.id₁ k)) =
      C.vcomp (C.leftUnitorHom (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k)))
        (C.hcomp (Q.mapIdInv (y, k)) (C.id₂ (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k)))) := by
    have h1 := congrArg (fun m => C.vcomp m
      (C.hcomp (Q.mapIdInv (y, k)) (C.id₂ (Q.mapHom (a := (x, k)) (b := (y, k)) (β, B.id₁ k))))) hL
    dsimp only [Bicategory.prod] at h1
    simp only [C.vcomp_assoc] at h1
    rw [C.interchange, C.vcomp_id, Q.mapId_hom_inv, C.hcomp_id, C.vcomp_id] at h1
    exact h1
  have hIdK :
      B.vcomp (B.leftUnitorInv (B.id₁ k)) (B.rightUnitorHom (B.id₁ k)) =
      B.vcomp (B.rightUnitorInv (B.id₁ k)) (B.leftUnitorHom (B.id₁ k)) := by
    rw [B.leftUnitor_id_eq_rightUnitor_id, B.leftUnitorInv_id_eq_rightUnitorInv_id]
  have hSplit :
      (A.vcomp (A.rightUnitorInv β) (A.leftUnitorHom β),
       B.vcomp (B.leftUnitorInv (B.id₁ k)) (B.rightUnitorHom (B.id₁ k))) =
      ((A.prod B).vcomp
        (a := (x, k)) (b := (y, k))
        (f := (A.comp₁ (A.id₁ y) β, B.comp₁ (B.id₁ k) (B.id₁ k)))
        (g := (β, B.id₁ k))
        (h := (A.comp₁ β (A.id₁ x), B.comp₁ (B.id₁ k) (B.id₁ k)))
        (A.rightUnitorInv β, B.rightUnitorInv (B.id₁ k))
        (A.leftUnitorHom β, B.leftUnitorHom (B.id₁ k))) := by
    dsimp only [Bicategory.prod]
    exact Prod.ext rfl hIdK
  rw [hSplit, Q.map_vcomp]
  simp only [C.vcomp_assoc]
  rw [hLinv, ← C.vcomp_assoc (Q.mapCompInv _ _), hRinv]
  simp only [C.vcomp_assoc]

private theorem y2Nat_G_lem (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (k : T.Hom₁ z' z) {x y : T.Hom₁ z a} (β : T.Hom₂ x y) :
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let G_assoc := (T.comp z' a b).comp
      (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
        (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))
    let u₁ : B.Hom ((f, x), k) ((g, x), k) := ((α, T.id₂ x), T.id₂ k)
    let u₂ : B.Hom ((g, x), k) ((g, y), k) := ((T.id₂ g, β), T.id₂ k)
    let v₁ : B.Hom ((f, x), k) ((f, y), k) := ((T.id₂ f, β), T.id₂ k)
    let v₂ : B.Hom ((f, y), k) ((g, y), k) := ((α, T.id₂ y), T.id₂ k)
    let ψ : B.Hom2 (B.comp₁ v₂ v₁) (B.comp₁ u₂ u₁) :=
      (((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
        (T.hom z a).vcomp ((T.hom z a).rightUnitorInv β) ((T.hom z a).leftUnitorHom β)),
       (T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv (T.id₂ k)) ((T.hom z' z).rightUnitorHom (T.id₂ k)))
    let mIdX := y2Nat_mId T z' z a b α x k
    let mIdYInv := y2Nat_mIdInv T z' z a b α y k
    C.vcomp (G_assoc.mapCompInv u₂ u₁)
      (C.vcomp (G_assoc.mapHom2 ψ) (G_assoc.mapCompHom v₂ v₁)) =
    C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) mIdX)
      (C.vcomp (((gpsCompL₂ T z' a b α).whiskerR (gpsCompR T z' z a k)).natHom β)
        (C.hcomp mIdYInv (C.id₂ (G_assoc.mapHom v₁)))) := by
  intro B C G_assoc u₁ u₂ v₁ v₂ ψ mIdX mIdYInv
  dsimp only [G_assoc, gpsCompL₂, gpsCompR, gpsCompL, psNatWhiskerL, fixLeft₂,
    PseudonaturalTrans.whiskerR, Pseudofunctor.comp, Pseudofunctor.fixLeft,
    Pseudofunctor.fixRight, Pseudofunctor.prod, Pseudofunctor.id,
    Pseudofunctor.prodAssoc, u₁, u₂, v₁, v₂, ψ, mIdX, mIdYInv, y2Nat_mId, y2Nat_mIdInv, C]
  simp only [(T.hom z' b).vcomp_assoc]
  rw [← (T.comp z' a b).map_id₂ ((T.id₂ g, (T.comp z' z a).mapHom (β, T.id₂ k)) :
        ((T.hom a b).prod (T.hom z' a)).Hom (g, T.comp₁ x k) (g, T.comp₁ y k))]
  rw [← (T.hom z' b).vcomp_assoc _ ((T.comp z' a b).mapCompInv _ _),
      (T.comp z' a b).mapCompInv_natural, (T.hom z' b).vcomp_assoc]
  rw [← (T.comp z' a b).map_id₂ ((T.id₂ f, (T.comp z' z a).mapHom (β, T.id₂ k)) :
        ((T.hom a b).prod (T.hom z' a)).Hom (f, T.comp₁ x k) (f, T.comp₁ y k))]
  rw [← (T.comp z' a b).mapComp_natural]
  refine congrArg ((T.hom z' b).vcomp _) ?_
  simp only [← (T.hom z' b).vcomp_assoc]
  refine congrArg (fun m => (T.hom z' b).vcomp m _) ?_
  rw [← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp,
      ← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp]
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom a b).hcomp_id, (T.hom a b).hcomp_id, (T.hom a b).id_vcomp, (T.hom a b).vcomp_id]
  · dsimp only [Bicategory.prod]
    let Q := T.comp z' z a
    let H := T.hom z' a
    let P := (T.hom z a).prod (T.hom z' z)
    have hId1 :
        (T.comp z' z a).mapHom2
          ((T.hom z a).id₂ ((T.hom z a).comp₁ β (T.id₂ x)),
           (T.hom z' z).id₂ ((T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k))) =
        H.id₂ (Q.mapHom (P.comp₁ (a := (x, k)) (b := (x, k)) (c := (y, k)) (β, T.id₂ k) (T.id₂ x, T.id₂ k))) :=
      Q.map_id₂ (a := (x, k)) (b := (y, k)) (P.comp₁ (a := (x, k)) (b := (x, k)) (c := (y, k)) (β, T.id₂ k) (T.id₂ x, T.id₂ k))
    have hId2 :
        (T.comp z' z a).mapHom2
          ((T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ y) β),
           (T.hom z' z).id₂ ((T.hom z' z).comp₁ (T.id₂ k) (T.id₂ k))) =
        H.id₂ (Q.mapHom (P.comp₁ (a := (x, k)) (b := (y, k)) (c := (y, k)) (T.id₂ y, T.id₂ k) (β, T.id₂ k))) :=
      Q.map_id₂ (a := (x, k)) (b := (y, k)) (P.comp₁ (a := (x, k)) (b := (y, k)) (c := (y, k)) (T.id₂ y, T.id₂ k) (β, T.id₂ k))
    rw [hId1, hId2, H.vcomp_id, H.id_vcomp]
    simpa only [(T.hom z' a).vcomp_assoc] using prod_map_unitor_swap (T.comp z' z a) β k

/-- `strictifyPsNat` commutes with left-whiskering and `strictifyMapCompFrom` (inverse). -/
def strictifyPsNat_whiskerL_compFrom_inv {A B C : Bicategory}
    (Q : Pseudofunctor B C) {P₁ P₂ : Pseudofunctor A B} (α : PseudonaturalTrans P₁ P₂) :
    Strict2Mod
      (((strictifyPsNat α).whiskerL (strictifyMap Q)).vcomp (strictifyMapCompFrom Q P₁))
      ((strictifyMapCompFrom Q P₂).vcomp (strictifyPsNat (psNatWhiskerL Q α))) :=
  Strict2Mod.inv (strictifyPsNat_whiskerL_compFrom Q α)
    (fun x => (strictifyBicat C).eqToHom₂ (BicatPath1.append_nil (.cons (Q.mapHom (α.app x)) .nil)))
    (fun x => by
      dsimp only [strictifyPsNat_whiskerL_compFrom]
      exact s2_eqToHom₂_symm_right (strictifyBicat C) (BicatPath1.append_nil (.cons (Q.mapHom (α.app x)) .nil)))
    (fun x => by
      dsimp only [strictifyPsNat_whiskerL_compFrom]
      exact s2_eqToHom₂_symm_left (strictifyBicat C) (BicatPath1.append_nil (.cons (Q.mapHom (α.app x)) .nil)))

/-- Inverse of `strictifyMapComp_from_to`. -/
def strictifyMapComp_from_to_inv {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    Strict2Mod
      (Strict2PsNat.id ((strictifyMap Q).comp (strictifyMap P)))
      ((strictifyMapCompFrom Q P).vcomp (strictifyMapCompTo Q P)) :=
  Strict2Mod.inv (strictifyMapComp_from_to Q P)
    (fun x => C.id₂ (C.id₁ (Q.mapObj (P.mapObj x))))
    (fun _ => C.id_vcomp _)
    (fun _ => C.id_vcomp _)

/-- Naturality modification `Ak_g • (Rb ◁ Lα_z) ⇛ (Lα_z' ▷ Ra) • Ak_f` for `y₂ T α`. -/
def y2NatMod (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (k : T.Hom₁ z' z) :
    Modification
      ((gpsAssocPsNat T z' z a b g k).vcomp (psNatWhiskerL (gpsCompR T z' z b k) (gpsCompL₂ T z a b α)))
      (((gpsCompL₂ T z' a b α).whiskerR (gpsCompR T z' z a k)).vcomp (gpsAssocPsNat T z' z a b f k)) where
  app x :=
    (T.hom z' b).vcomp
      ((T.hom z' b).hcomp (y2Nat_mIdInv T z' z a b α x k)
        ((T.hom z' b).id₂ ((T.assoc z' z a b).toFun.app ((f, x), k))))
      ((T.assoc z' z a b).toFun.natHom
        (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k))
  naturality {x y} β := by
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let F_assoc := (T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))
    let G_assoc := (T.comp z' a b).comp
      (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
        (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))
    let M := (T.assoc z' z a b).toFun
    let u₁ : B.Hom ((f, x), k) ((g, x), k) := ((α, T.id₂ x), T.id₂ k)
    let u₂ : B.Hom ((g, x), k) ((g, y), k) := ((T.id₂ g, β), T.id₂ k)
    let v₁ : B.Hom ((f, x), k) ((f, y), k) := ((T.id₂ f, β), T.id₂ k)
    let v₂ : B.Hom ((f, y), k) ((g, y), k) := ((α, T.id₂ y), T.id₂ k)
    let ψ : B.Hom2 (B.comp₁ v₂ v₁) (B.comp₁ u₂ u₁) :=
      (((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
        (T.hom z a).vcomp ((T.hom z a).rightUnitorInv β) ((T.hom z a).leftUnitorHom β)),
       (T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv (T.id₂ k)) ((T.hom z' z).rightUnitorHom (T.id₂ k)))
    let mIdX := y2Nat_mId T z' z a b α x k
    let mIdXInv := y2Nat_mIdInv T z' z a b α x k
    let mIdYInv := y2Nat_mIdInv T z' z a b α y k
    have hNat :
        C.vcomp (C.hcomp (G_assoc.mapHom2 ψ) (C.id₂ (M.app ((f, x), k)))) (M.natHom (B.comp₁ v₂ v₁)) =
        C.vcomp (M.natHom (B.comp₁ u₂ u₁)) (C.hcomp (C.id₂ (M.app ((g, y), k))) (F_assoc.mapHom2 ψ)) :=
      M.nat_naturality ψ
    have hCompV :
        C.vcomp (M.natHom (B.comp₁ v₂ v₁)) (C.hcomp (C.id₂ (M.app ((g, y), k))) (F_assoc.mapCompHom v₂ v₁)) =
        C.vcomp (C.hcomp (G_assoc.mapCompHom v₂ v₁) (C.id₂ (M.app ((f, x), k))))
          (C.vcomp (C.assocInv (G_assoc.mapHom v₂) (G_assoc.mapHom v₁) (M.app ((f, x), k)))
            (C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom v₂)) (M.natHom v₁))
              (C.vcomp (C.assocHom (G_assoc.mapHom v₂) (M.app ((f, y), k)) (F_assoc.mapHom v₁))
                (C.vcomp (C.hcomp (M.natHom v₂) (C.id₂ (F_assoc.mapHom v₁)))
                  (C.assocInv (M.app ((g, y), k)) (F_assoc.mapHom v₂) (F_assoc.mapHom v₁)))))) :=
      M.nat_comp v₂ v₁
    have hCompU :
        C.vcomp (M.natHom (B.comp₁ u₂ u₁)) (C.hcomp (C.id₂ (M.app ((g, y), k))) (F_assoc.mapCompHom u₂ u₁)) =
        C.vcomp (C.hcomp (G_assoc.mapCompHom u₂ u₁) (C.id₂ (M.app ((f, x), k))))
          (C.vcomp (C.assocInv (G_assoc.mapHom u₂) (G_assoc.mapHom u₁) (M.app ((f, x), k)))
            (C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (M.natHom u₁))
              (C.vcomp (C.assocHom (G_assoc.mapHom u₂) (M.app ((g, x), k)) (F_assoc.mapHom u₁))
                (C.vcomp (C.hcomp (M.natHom u₂) (C.id₂ (F_assoc.mapHom u₁)))
                  (C.assocInv (M.app ((g, y), k)) (F_assoc.mapHom u₂) (F_assoc.mapHom u₁)))))) :=
      M.nat_comp u₂ u₁
    have h1 := congrArg (fun t =>
      C.vcomp (C.hcomp (G_assoc.mapCompInv u₂ u₁) (C.id₂ (M.app ((f, x), k))))
        (C.vcomp t (C.hcomp (C.id₂ (M.app ((g, y), k))) (F_assoc.mapCompHom v₂ v₁)))) hNat
    simp only [C.vcomp_assoc] at h1
    rw [hCompV] at h1
    rw [← C.vcomp_assoc (C.hcomp (G_assoc.mapCompInv u₂ u₁) _), C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (C.vcomp (G_assoc.mapCompInv u₂ u₁) _) _), C.interchange, C.id_vcomp,
        C.vcomp_assoc (G_assoc.mapCompInv u₂ u₁)] at h1
    have hR_ins :
        C.vcomp (M.natHom (B.comp₁ u₂ u₁))
          (C.vcomp (C.hcomp (C.id₂ (M.app ((g, y), k))) (F_assoc.mapHom2 ψ))
            (C.hcomp (C.id₂ (M.app ((g, y), k))) (F_assoc.mapCompHom v₂ v₁))) =
        C.vcomp (C.vcomp (M.natHom (B.comp₁ u₂ u₁))
                  (C.hcomp (C.id₂ (M.app ((g, y), k))) (F_assoc.mapCompHom u₂ u₁)))
          (C.hcomp (C.id₂ (M.app ((g, y), k)))
            (C.vcomp (F_assoc.mapCompInv u₂ u₁) (C.vcomp (F_assoc.mapHom2 ψ) (F_assoc.mapCompHom v₂ v₁)))) := by
      rw [C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
          ← C.vcomp_assoc (F_assoc.mapCompHom u₂ u₁), F_assoc.mapComp_hom_inv, C.id_vcomp]
    rw [hR_ins, hCompU] at h1
    simp only [C.vcomp_assoc] at h1
    rw [← C.vcomp_assoc (C.hcomp (G_assoc.mapCompInv u₂ u₁) _), C.interchange, C.id_vcomp,
        G_assoc.mapComp_inv_hom, C.hcomp_id, C.id_vcomp] at h1
    let natF : C.Hom2 (C.comp₁ (F_assoc.mapHom v₂) (F_assoc.mapHom v₁))
                      (C.comp₁ (F_assoc.mapHom u₂) (F_assoc.mapHom u₁)) :=
      (psNatWhiskerL (gpsCompR T z' z b k) (gpsCompL₂ T z a b α)).natHom β
    have hF_lem :
        C.vcomp (F_assoc.mapCompInv u₂ u₁)
          (C.vcomp (F_assoc.mapHom2 ψ) (F_assoc.mapCompHom v₂ v₁)) = natF :=
      y2Nat_F_lem T z' z a b α k β
    rw [hF_lem] at h1
    let natG : C.Hom2
        (C.comp₁ ((gpsCompL₂ T z' a b α).app (T.comp₁ y k)) (G_assoc.mapHom v₁))
        (C.comp₁ (G_assoc.mapHom u₂) ((gpsCompL₂ T z' a b α).app (T.comp₁ x k))) :=
      ((gpsCompL₂ T z' a b α).whiskerR (gpsCompR T z' z a k)).natHom β
    have hG_lem :
        C.vcomp (G_assoc.mapCompInv u₂ u₁)
          (C.vcomp (G_assoc.mapHom2 ψ) (G_assoc.mapCompHom v₂ v₁)) =
        C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) mIdX)
          (C.vcomp natG (C.hcomp mIdYInv (C.id₂ (G_assoc.mapHom v₁)))) :=
      y2Nat_G_lem T z' z a b α k β
    rw [hG_lem] at h1
    have h2 := congrArg (fun t =>
      C.vcomp (C.assocHom (G_assoc.mapHom u₂) ((gpsCompL₂ T z' a b α).app (T.comp₁ x k)) (M.app ((f, x), k)))
        (C.vcomp (C.hcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) mIdXInv) (C.id₂ (M.app ((f, x), k))))
          (C.vcomp t (C.assocHom (M.app ((g, y), k)) (F_assoc.mapHom v₂) (F_assoc.mapHom v₁))))) h1
    have hCancelX :
        C.vcomp (C.hcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) mIdXInv) (C.id₂ (M.app ((f, x), k))))
          (C.hcomp (C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) mIdX)
            (C.vcomp natG (C.hcomp mIdYInv (C.id₂ (G_assoc.mapHom v₁))))) (C.id₂ (M.app ((f, x), k)))) =
        C.vcomp (C.hcomp natG (C.id₂ (M.app ((f, x), k))))
          (C.hcomp (C.hcomp mIdYInv (C.id₂ (G_assoc.mapHom v₁))) (C.id₂ (M.app ((f, x), k)))) := by
      have hmX : C.vcomp mIdXInv mIdX = C.id₂ ((gpsCompL₂ T z' a b α).app (T.comp₁ x k)) := by
        dsimp only [mIdXInv, mIdX, y2Nat_mIdInv, y2Nat_mId]
        rw [← (T.comp z' a b).map_vcomp]
        have hEq :
            ((T.hom a b).prod (T.hom z' a)).vcomp
              (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
              (f := (α, (T.hom z' a).id₁ (T.comp₁ x k)))
              (g := (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)))
              (h := (α, (T.hom z' a).id₁ (T.comp₁ x k)))
              ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k))
              ((T.hom a b).id₂ α, (T.comp z' z a).mapIdHom (x, k)) =
            ((T.hom a b).prod (T.hom z' a)).id₂
              (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
              (α, (T.hom z' a).id₁ (T.comp₁ x k)) := by
          dsimp only [Bicategory.prod]
          exact Prod.ext ((T.hom a b).id_vcomp _) ((T.comp z' z a).mapId_inv_hom (x, k))
        rw [hEq, (T.comp z' a b).map_id₂]; rfl
      rw [C.interchange, C.id_vcomp, ← C.vcomp_assoc, C.interchange, C.id_vcomp, hmX]
      erw [C.hcomp_id, C.id_vcomp]
      exact ((C.interchange natG (C.hcomp mIdYInv (C.id₂ (G_assoc.mapHom v₁)))
        (C.id₂ (M.app ((f, x), k))) (C.id₂ (M.app ((f, x), k)))).trans (by rw [C.id_vcomp]; rfl)).symm
    have h2' : ∀ {u v : C.Obj} {p q r s t : C.Hom u v} (a₁ : C.Hom2 s t) (a₂ : C.Hom2 r s) (a₃ : C.Hom2 q r) (a₄ : C.Hom2 p q),
        C.vcomp a₁ (C.vcomp (C.vcomp a₂ a₃) a₄) = C.vcomp (C.vcomp a₁ a₂) (C.vcomp a₃ a₄) := fun a₁ a₂ a₃ a₄ => by
      simp only [C.vcomp_assoc]
    erw [h2', hCancelX] at h2
    erw [C.vcomp_assoc (C.hcomp natG _)] at h2
    simp only [C.vcomp_assoc] at h2
    erw [← C.vcomp_assoc (C.hcomp (C.hcomp mIdYInv (C.id₂ (G_assoc.mapHom v₁))) (C.id₂ (M.app ((f, x), k)))),
        C.assocInv_natural mIdYInv (C.id₂ (G_assoc.mapHom v₁)) (C.id₂ (M.app ((f, x), k))),
        C.vcomp_assoc] at h2
    have hSwapY1 :
        C.vcomp (C.hcomp mIdYInv (C.hcomp (C.id₂ (G_assoc.mapHom v₁)) (C.id₂ (M.app ((f, x), k)))))
          (C.hcomp (C.id₂ (G_assoc.mapHom v₂)) (M.natHom v₁)) =
        C.vcomp (C.hcomp (C.id₂ ((gpsCompL₂ T z' a b α).app (T.comp₁ y k))) (M.natHom v₁))
          (C.hcomp mIdYInv (C.hcomp (C.id₂ (M.app ((f, y), k))) (C.id₂ (F_assoc.mapHom v₁)))) := by
      erw [C.hcomp_id, C.hcomp_id, C.interchange, C.vcomp_id, C.id_vcomp,
           C.interchange, C.id_vcomp, C.vcomp_id]; rfl
    erw [← C.vcomp_assoc (C.hcomp mIdYInv _), hSwapY1, C.vcomp_assoc] at h2
    erw [← C.vcomp_assoc (C.hcomp mIdYInv _),
        C.assoc_natural mIdYInv (C.id₂ (M.app ((f, y), k))) (C.id₂ (F_assoc.mapHom v₁)),
        C.vcomp_assoc] at h2
    erw [← C.vcomp_assoc (C.hcomp (C.hcomp mIdYInv (C.id₂ (M.app ((f, y), k)))) _),
        C.interchange, C.id_vcomp] at h2
    erw [C.assoc_inv_hom, C.vcomp_id] at h2
    erw [C.vcomp_assoc (C.assocInv (G_assoc.mapHom u₂) _ _)] at h2
    erw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) mIdXInv) (C.id₂ (M.app ((f, x), k)))),
        C.assocInv_natural (C.id₂ (G_assoc.mapHom u₂)) mIdXInv (C.id₂ (M.app ((f, x), k)))] at h2
    have hCancelA : ∀ {u v : C.Obj} {p q r s : C.Hom u v}
        (a : C.Hom2 r s) (b : C.Hom2 s r) (c : C.Hom2 q s) (d : C.Hom2 p q),
        C.vcomp a b = C.id₂ s →
        C.vcomp a (C.vcomp (C.vcomp b c) d) = C.vcomp c d := by
      intro u v p q r s a b c d hab
      rw [← C.vcomp_assoc, ← C.vcomp_assoc, hab, C.id_vcomp]
    erw [hCancelA _ _ _ _ (C.assoc_hom_inv (G_assoc.mapHom u₂) ((gpsCompL₂ T z' a b α).app (T.comp₁ x k)) (M.app ((f, x), k)))] at h2
    have hMergeX :
        C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (C.hcomp mIdXInv (C.id₂ (M.app ((f, x), k)))))
          (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (M.natHom u₁)) =
        C.hcomp (C.id₂ (G_assoc.mapHom u₂))
          (C.vcomp (C.hcomp mIdXInv (C.id₂ (M.app ((f, x), k)))) (M.natHom u₁)) := by
      erw [C.interchange, C.id_vcomp]
    simp only [C.vcomp_assoc] at h2
    erw [← C.vcomp_assoc (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (C.hcomp mIdXInv (C.id₂ (M.app ((f, x), k))))),
         hMergeX] at h2
    dsimp only [PseudonaturalTrans.vcomp, gpsAssocPsNat, PseudonaturalTrans.whiskerR]
    simp only [(T.hom z' b).vcomp_assoc]
    exact h2.symm

/-- Invertible 2-cell in a `Strict2Cat`. -/
structure S2Iso (P : Strict2Cat) {a b : P.Obj} (f g : P.Hom a b) where
  hom : P.Hom2 f g
  inv : P.Hom2 g f
  inv_hom : P.vcomp inv hom = P.id₂ f
  hom_inv : P.vcomp hom inv = P.id₂ g

namespace S2Iso

def id (P : Strict2Cat) {a b : P.Obj} (f : P.Hom a b) : S2Iso P f f where
  hom := P.id₂ f
  inv := P.id₂ f
  inv_hom := P.id_vcomp (P.id₂ f)
  hom_inv := P.id_vcomp (P.id₂ f)

def eqToHom₂ (P : Strict2Cat) {a b : P.Obj} {f g : P.Hom a b} (h : f = g) : S2Iso P f g where
  hom := P.eqToHom₂ h
  inv := P.eqToHom₂ h.symm
  inv_hom := s2_eqToHom₂_symm_left P h
  hom_inv := s2_eqToHom₂_symm_right P h

def symm {P : Strict2Cat} {a b : P.Obj} {f g : P.Hom a b} (e : S2Iso P f g) : S2Iso P g f where
  hom := e.inv
  inv := e.hom
  inv_hom := e.hom_inv
  hom_inv := e.inv_hom

def vcomp {P : Strict2Cat} {a b : P.Obj} {f g h : P.Hom a b}
    (e₂ : S2Iso P g h) (e₁ : S2Iso P f g) : S2Iso P f h where
  hom := P.vcomp e₂.hom e₁.hom
  inv := P.vcomp e₁.inv e₂.inv
  inv_hom := by
    rw [P.vcomp_assoc, ← P.vcomp_assoc e₂.inv, e₂.inv_hom, P.id_vcomp, e₁.inv_hom]
  hom_inv := by
    rw [P.vcomp_assoc, ← P.vcomp_assoc e₁.hom, e₁.hom_inv, P.id_vcomp, e₂.hom_inv]

def hcomp {P : Strict2Cat} {a b c : P.Obj} {g₁ g₂ : P.Hom b c} {f₁ f₂ : P.Hom a b}
    (e₂ : S2Iso P g₁ g₂) (e₁ : S2Iso P f₁ f₂) : S2Iso P (P.comp₁ g₁ f₁) (P.comp₁ g₂ f₂) where
  hom := P.hcomp e₂.hom e₁.hom
  inv := P.hcomp e₂.inv e₁.inv
  inv_hom := by
    rw [P.interchange, e₂.inv_hom, e₁.inv_hom, P.hcomp_id]
  hom_inv := by
    rw [P.interchange, e₂.hom_inv, e₁.hom_inv, P.hcomp_id]

end S2Iso

/-- `S2Iso` for `strictifyMapComp_to_from`. -/
def strictifyMapComp_to_from_iso {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    S2Iso (PsNat2Cat (strictifyBicat A) (strictifyBicat C))
      ((strictifyMapCompTo Q P).vcomp (strictifyMapCompFrom Q P))
      (Strict2PsNat.id (strictifyMap (Q.comp P))) where
  hom := strictifyMapComp_to_from Q P
  inv := strictifyMapComp_to_from_inv Q P
  inv_hom := Strict2Mod.ext fun _ => C.id_vcomp _
  hom_inv := Strict2Mod.ext fun _ => C.id_vcomp _

/-- `S2Iso` for `strictifyMapComp_from_to`. -/
def strictifyMapComp_from_to_iso {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    S2Iso (PsNat2Cat (strictifyBicat A) (strictifyBicat C))
      ((strictifyMapCompFrom Q P).vcomp (strictifyMapCompTo Q P))
      (Strict2PsNat.id ((strictifyMap Q).comp (strictifyMap P))) where
  hom := strictifyMapComp_from_to Q P
  inv := strictifyMapComp_from_to_inv Q P
  inv_hom := Strict2Mod.ext fun _ => C.id_vcomp _
  hom_inv := Strict2Mod.ext fun _ => C.id_vcomp _

/-- `S2Iso` for `strictifyPsNat_whiskerL_compFrom`. -/
def strictifyPsNat_whiskerL_compFrom_iso {A B C : Bicategory}
    (Q : Pseudofunctor B C) {P₁ P₂ : Pseudofunctor A B} (α : PseudonaturalTrans P₁ P₂) :
    S2Iso (PsNat2Cat (strictifyBicat A) (strictifyBicat C))
      ((strictifyMapCompFrom Q P₂).vcomp (strictifyPsNat (psNatWhiskerL Q α)))
      (((strictifyPsNat α).whiskerL (strictifyMap Q)).vcomp (strictifyMapCompFrom Q P₁)) where
  hom := strictifyPsNat_whiskerL_compFrom Q α
  inv := strictifyPsNat_whiskerL_compFrom_inv Q α
  inv_hom := Strict2Mod.ext fun x =>
    s2_eqToHom₂_symm_right (strictifyBicat C) (BicatPath1.append_nil (.cons (Q.mapHom (α.app x)) .nil))
  hom_inv := Strict2Mod.ext fun x =>
    s2_eqToHom₂_symm_left (strictifyBicat C) (BicatPath1.append_nil (.cons (Q.mapHom (α.app x)) .nil))

/-- `S2Iso` for `strictifyPsNat_whiskerL_compTo`. -/
def strictifyPsNat_whiskerL_compTo_iso {A B C : Bicategory}
    (Q : Pseudofunctor B C) {P₁ P₂ : Pseudofunctor A B} (α : PseudonaturalTrans P₁ P₂) :
    S2Iso (PsNat2Cat (strictifyBicat A) (strictifyBicat C))
      ((strictifyMapCompTo Q P₂).vcomp ((strictifyPsNat α).whiskerL (strictifyMap Q)))
      ((strictifyPsNat (psNatWhiskerL Q α)).vcomp (strictifyMapCompTo Q P₁)) :=
  let P := PsNat2Cat (strictifyBicat A) (strictifyBicat C)
  let sQ := strictifyMap Q
  let sα := strictifyPsNat α
  let sW := strictifyPsNat (psNatWhiskerL Q α)
  let cTo₁ := strictifyMapCompTo Q P₁
  let cTo₂ := strictifyMapCompTo Q P₂
  let cFrom₁ := strictifyMapCompFrom Q P₁
  let cFrom₂ := strictifyMapCompFrom Q P₂
  let s1 :=
    S2Iso.hcomp (S2Iso.id P cTo₂)
      (S2Iso.vcomp (S2Iso.eqToHom₂ P (P.assoc₁ (sα.whiskerL sQ) cFrom₁ cTo₁).symm)
        (S2Iso.vcomp (S2Iso.hcomp (S2Iso.id P (sα.whiskerL sQ)) (strictifyMapComp_from_to_iso Q P₁).symm)
          (S2Iso.eqToHom₂ P (P.comp₁_id (sα.whiskerL sQ)).symm)))
  let s2 :=
    S2Iso.vcomp (S2Iso.eqToHom₂ P (P.assoc₁ cTo₂ cFrom₂ (sW.vcomp cTo₁)).symm)
      (S2Iso.vcomp (S2Iso.hcomp (S2Iso.id P cTo₂) (S2Iso.eqToHom₂ P (P.assoc₁ cFrom₂ sW cTo₁)))
        (S2Iso.hcomp (S2Iso.id P cTo₂) (S2Iso.hcomp (strictifyPsNat_whiskerL_compFrom_iso Q α).symm (S2Iso.id P cTo₁))))
  let s3 :=
    S2Iso.vcomp (S2Iso.eqToHom₂ P (P.id_comp₁ (sW.vcomp cTo₁)))
      (S2Iso.hcomp (strictifyMapComp_to_from_iso Q P₂) (S2Iso.id P (sW.vcomp cTo₁)))
  S2Iso.vcomp s3 (S2Iso.vcomp s2 s1)

/-- `S2Iso` for `strictifyPsNat_whiskerR_compTo`. -/
def strictifyPsNat_whiskerR_compTo_iso {A B C : Bicategory}
    {Q₁ Q₂ : Pseudofunctor B C} (η : PseudonaturalTrans Q₁ Q₂) (P : Pseudofunctor A B) :
    S2Iso (PsNat2Cat (strictifyBicat A) (strictifyBicat C))
      ((strictifyPsNat (η.whiskerR P)).vcomp (strictifyMapCompTo Q₁ P))
      ((strictifyMapCompTo Q₂ P).vcomp ((strictifyPsNat η).whiskerR (strictifyMap P))) where
  hom := strictifyPsNat_whiskerR_compTo η P
  inv := strictifyPsNat_whiskerR_compTo_inv η P
  inv_hom := Strict2Mod.ext fun x =>
    s2_eqToHom₂_symm_left (strictifyBicat C) (BicatPath1.append_nil (.cons (η.app (P.mapObj x)) .nil))
  hom_inv := Strict2Mod.ext fun x =>
    s2_eqToHom₂_symm_right (strictifyBicat C) (BicatPath1.append_nil (.cons (η.app (P.mapObj x)) .nil))

/-- `S2Iso` for `strictifyPsNat_whiskerR_compFrom`. -/
def strictifyPsNat_whiskerR_compFrom_iso {A B C : Bicategory}
    {Q₁ Q₂ : Pseudofunctor B C} (η : PseudonaturalTrans Q₁ Q₂) (P : Pseudofunctor A B) :
    S2Iso (PsNat2Cat (strictifyBicat A) (strictifyBicat C))
      ((strictifyMapCompFrom Q₂ P).vcomp (strictifyPsNat (η.whiskerR P)))
      (((strictifyPsNat η).whiskerR (strictifyMap P)).vcomp (strictifyMapCompFrom Q₁ P)) :=
  let sP := strictifyMap P
  let sη := strictifyPsNat η
  let sW := strictifyPsNat (η.whiskerR P)
  let cTo₁ := strictifyMapCompTo Q₁ P
  let cTo₂ := strictifyMapCompTo Q₂ P
  let cFrom₁ := strictifyMapCompFrom Q₁ P
  let cFrom₂ := strictifyMapCompFrom Q₂ P
  let S := PsNat2Cat (strictifyBicat A) (strictifyBicat C)
  let s1 :=
    S2Iso.vcomp (S2Iso.hcomp (S2Iso.id S (cFrom₂.vcomp sW)) (strictifyMapComp_to_from_iso Q₁ P).symm)
      (S2Iso.eqToHom₂ S (S.comp₁_id (cFrom₂.vcomp sW)).symm)
  let s2 :=
    S2Iso.vcomp (S2Iso.hcomp (S2Iso.id S cFrom₂) (S2Iso.hcomp (strictifyPsNat_whiskerR_compTo_iso η P) (S2Iso.id S cFrom₁)))
      (S2Iso.vcomp (S2Iso.hcomp (S2Iso.id S cFrom₂) (S2Iso.eqToHom₂ S (S.assoc₁ sW cTo₁ cFrom₁).symm))
        (S2Iso.eqToHom₂ S (S.assoc₁ cFrom₂ sW (cTo₁.vcomp cFrom₁))))
  let s3 :=
    S2Iso.vcomp (S2Iso.eqToHom₂ S (S.id_comp₁ ((sη.whiskerR sP).vcomp cFrom₁)))
      (S2Iso.vcomp (S2Iso.hcomp (strictifyMapComp_from_to_iso Q₂ P) (S2Iso.id S ((sη.whiskerR sP).vcomp cFrom₁)))
        (S2Iso.vcomp (S2Iso.eqToHom₂ S (S.assoc₁ cFrom₂ cTo₂ ((sη.whiskerR sP).vcomp cFrom₁)).symm)
          (S2Iso.hcomp (S2Iso.id S cFrom₂) (S2Iso.eqToHom₂ S (S.assoc₁ cTo₂ (sη.whiskerR sP) cFrom₁)))))
  S2Iso.vcomp s3 (S2Iso.vcomp s2 s1)

/-- `S2Iso` for `strictifyPsNat_vcomp_to` / `strictifyPsNat_vcomp_from`. -/
def strictifyPsNat_vcomp_iso {B C : Bicategory} {P₁ P₂ P₃ : Pseudofunctor B C}
    (η : PseudonaturalTrans P₂ P₃) (θ : PseudonaturalTrans P₁ P₂) :
    S2Iso (PsNat2Cat (strictifyBicat B) (strictifyBicat C))
      ((strictifyPsNat η).vcomp (strictifyPsNat θ))
      (strictifyPsNat (η.vcomp θ)) where
  hom := strictifyPsNat_vcomp_to η θ
  inv := strictifyPsNat_vcomp_from η θ
  inv_hom := Strict2Mod.ext fun x => C.assoc_hom_inv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))
  hom_inv := Strict2Mod.ext fun x => C.assoc_inv_hom (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x))

/-- `S2Iso` for `strictifyMod` of an `InvertibleModification`. -/
def strictifyMod_iso {B C : Bicategory} {P Q : Pseudofunctor B C}
    {θ η : PseudonaturalTrans P Q} (m : InvertibleModification θ η) :
    S2Iso (PsNat2Cat (strictifyBicat B) (strictifyBicat C))
      (strictifyPsNat θ) (strictifyPsNat η) where
  hom := strictifyMod m.hom
  inv := strictifyMod m.inv
  inv_hom := Strict2Mod.ext fun x => by
    dsimp only [PsNat2Cat, strictifyMod, Strict2Mod.vcomp, Strict2Mod.id, strictifyBicat, strictifyBicatCore]
    erw [C.interchange, m.inv_hom x, C.id_vcomp, C.hcomp_id]; rfl
  hom_inv := Strict2Mod.ext fun x => by
    dsimp only [PsNat2Cat, strictifyMod, Strict2Mod.vcomp, Strict2Mod.id, strictifyBicat, strictifyBicatCore]
    erw [C.interchange, m.hom_inv x, C.id_vcomp, C.hcomp_id]; rfl

/-- Invertible naturality modification for `y₂ T α`. -/
def y2NatModIso (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (k : T.Hom₁ z' z) :
    InvertibleModification
      ((gpsAssocPsNat T z' z a b g k).vcomp (psNatWhiskerL (gpsCompR T z' z b k) (gpsCompL₂ T z a b α)))
      (((gpsCompL₂ T z' a b α).whiskerR (gpsCompR T z' z a k)).vcomp (gpsAssocPsNat T z' z a b f k)) :=
  let C := T.hom z' b
  let M := (T.assoc z' z a b).toFun
  let hom := y2NatMod T z' z a b α k
  let invApp : ∀ x : T.Hom₁ z a, C.Hom2
      ((((gpsCompL₂ T z' a b α).whiskerR (gpsCompR T z' z a k)).vcomp (gpsAssocPsNat T z' z a b f k)).app x)
      (((gpsAssocPsNat T z' z a b g k).vcomp (psNatWhiskerL (gpsCompR T z' z b k) (gpsCompL₂ T z a b α))).app x) :=
    fun x =>
      C.vcomp (M.natInv (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k))
        (C.hcomp (y2Nat_mId T z' z a b α x k) (C.id₂ (M.app ((f, x), k))))
  have hmIH : ∀ x, C.vcomp (y2Nat_mId T z' z a b α x k) (y2Nat_mIdInv T z' z a b α x k) =
      C.id₂ ((T.comp z' a b).mapHom (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k))) := fun x => by
    dsimp only [y2Nat_mId, y2Nat_mIdInv]
    rw [← (T.comp z' a b).map_vcomp]
    have hEq :
        ((T.hom a b).prod (T.hom z' a)).vcomp
          (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
          (f := (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)))
          (g := (α, (T.hom z' a).id₁ (T.comp₁ x k)))
          (h := (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)))
          ((T.hom a b).id₂ α, (T.comp z' z a).mapIdHom (x, k))
          ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k)) =
        ((T.hom a b).prod (T.hom z' a)).id₂
          (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
          (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)) := by
      dsimp only [Bicategory.prod]
      exact Prod.ext ((T.hom a b).id_vcomp _) ((T.comp z' z a).mapId_hom_inv (x, k))
    rw [hEq, (T.comp z' a b).map_id₂]
  have hmHI : ∀ x, C.vcomp (y2Nat_mIdInv T z' z a b α x k) (y2Nat_mId T z' z a b α x k) =
      C.id₂ ((T.comp z' a b).mapHom (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
        (α, (T.hom z' a).id₁ (T.comp₁ x k))) := fun x => by
    dsimp only [y2Nat_mId, y2Nat_mIdInv]
    rw [← (T.comp z' a b).map_vcomp]
    have hEq :
        ((T.hom a b).prod (T.hom z' a)).vcomp
          (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
          (f := (α, (T.hom z' a).id₁ (T.comp₁ x k)))
          (g := (α, (T.comp z' z a).mapHom (a := (x, k)) (b := (x, k)) (T.id₂ x, T.id₂ k)))
          (h := (α, (T.hom z' a).id₁ (T.comp₁ x k)))
          ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k))
          ((T.hom a b).id₂ α, (T.comp z' z a).mapIdHom (x, k)) =
        ((T.hom a b).prod (T.hom z' a)).id₂
          (a := (f, T.comp₁ x k)) (b := (g, T.comp₁ x k))
          (α, (T.hom z' a).id₁ (T.comp₁ x k)) := by
      dsimp only [Bicategory.prod]
      exact Prod.ext ((T.hom a b).id_vcomp _) ((T.comp z' z a).mapId_inv_hom (x, k))
    rw [hEq, (T.comp z' a b).map_id₂]
  have hIH : ∀ x, C.vcomp (invApp x) (hom.app x) = C.id₂ _ := fun x => by
    dsimp only [invApp, hom, y2NatMod, C, M]
    erw [(T.hom z' b).vcomp_assoc,
        ← (T.hom z' b).vcomp_assoc ((T.hom z' b).hcomp (y2Nat_mId T z' z a b α x k) _),
        (T.hom z' b).interchange, hmIH x, (T.hom z' b).id_vcomp, (T.hom z' b).hcomp_id,
        (T.hom z' b).id_vcomp,
        (T.assoc z' z a b).toFun.nat_inv_hom (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k)]
    rfl
  have hHI : ∀ x, C.vcomp (hom.app x) (invApp x) = C.id₂ _ := fun x => by
    dsimp only [invApp, hom, y2NatMod, C, M]
    have hMid :
        (T.hom z' b).vcomp ((T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k))
          ((T.hom z' b).vcomp ((T.assoc z' z a b).toFun.natInv (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k))
            ((T.hom z' b).hcomp (y2Nat_mId T z' z a b α x k) ((T.hom z' b).id₂ ((T.assoc z' z a b).toFun.app ((f, x), k))))) =
        (T.hom z' b).hcomp (y2Nat_mId T z' z a b α x k) ((T.hom z' b).id₂ ((T.assoc z' z a b).toFun.app ((f, x), k))) := by
      rw [← (T.hom z' b).vcomp_assoc,
          (T.assoc z' z a b).toFun.nat_hom_inv (a := ((f, x), k)) (b := ((g, x), k)) ((α, T.id₂ x), T.id₂ k),
          (T.hom z' b).id_vcomp]
    erw [(T.hom z' b).vcomp_assoc, hMid, (T.hom z' b).interchange, hmHI x, (T.hom z' b).id_vcomp, (T.hom z' b).hcomp_id]
    rfl
  { hom := hom
    inv := {
      app := invApp
      naturality := fun {x y} β => by
        have h := congrArg (fun t =>
          C.vcomp (C.hcomp (C.id₂ _) (invApp x))
            (C.vcomp t (C.hcomp (invApp y) (C.id₂ _)))) (hom.naturality β)
        dsimp only [C] at h ⊢
        simp only [(T.hom z' b).vcomp_assoc] at h
        rw [← (T.hom z' b).vcomp_assoc ((T.hom z' b).hcomp ((T.hom z' b).id₂ _) (invApp x)),
            (T.hom z' b).interchange, (T.hom z' b).id_vcomp,
            hIH x, (T.hom z' b).hcomp_id, (T.hom z' b).id_vcomp,
            (T.hom z' b).interchange, hHI y, (T.hom z' b).id_vcomp,
            (T.hom z' b).hcomp_id, (T.hom z' b).vcomp_id] at h
        exact h.symm
    }
    inv_hom := hIH
    hom_inv := hHI }

/-- Naturality `S2Iso` for `y₂ T α` along `k : T.Hom₁ z' z`. -/
def y2NatIso (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (k : T.Hom₁ z' z) :
    S2Iso (PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z' b)))
      (((y₁ T g).nat k).vcomp ((strictifyPsNat (gpsCompL₂ T z a b α)).whiskerL ((gpsDiagData T).D b k)))
      (((strictifyPsNat (gpsCompL₂ T z' a b α)).whiskerR ((gpsDiagData T).D a k)).vcomp ((y₁ T f).nat k)) :=
  let P := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z' b))
  let Lf := gpsCompL T z a b f
  let Lg := gpsCompL T z a b g
  let Lf' := gpsCompL T z' a b f
  let Lg' := gpsCompL T z' a b g
  let Ra := gpsCompR T z' z a k
  let Rb := gpsCompR T z' z b k
  let αz := gpsCompL₂ T z a b α
  let αz' := gpsCompL₂ T z' a b α
  let Akf := gpsAssocPsNat T z' z a b f k
  let Akg := gpsAssocPsNat T z' z a b g k
  let cFromf := strictifyMapCompFrom Lf' Ra
  let cFromg := strictifyMapCompFrom Lg' Ra
  let cTof := strictifyMapCompTo Rb Lf
  let cTog := strictifyMapCompTo Rb Lg
  let sαz := strictifyPsNat αz
  let sαz' := strictifyPsNat αz'
  let sAkf := strictifyPsNat Akf
  let sAkg := strictifyPsNat Akg
  let sWL := strictifyPsNat (psNatWhiskerL Rb αz)
  let sWR := strictifyPsNat (αz'.whiskerR Ra)
  let step1 :=
    S2Iso.vcomp
      (S2Iso.hcomp (S2Iso.id P cFromg) (S2Iso.eqToHom₂ P (P.assoc₁ sAkg sWL cTof).symm))
      (S2Iso.vcomp
        (S2Iso.hcomp (S2Iso.id P cFromg) (S2Iso.hcomp (S2Iso.id P sAkg) (strictifyPsNat_whiskerL_compTo_iso Rb αz)))
        (S2Iso.vcomp
          (S2Iso.hcomp (S2Iso.id P cFromg) (S2Iso.eqToHom₂ P (P.assoc₁ sAkg cTog (sαz.whiskerL (strictifyMap Rb)))))
          (S2Iso.eqToHom₂ P (P.assoc₁ cFromg (sAkg.vcomp cTog) (sαz.whiskerL (strictifyMap Rb))))))
  let mid :=
    S2Iso.vcomp (strictifyPsNat_vcomp_iso (αz'.whiskerR Ra) Akf).symm
      (S2Iso.vcomp (strictifyMod_iso (y2NatModIso T z' z a b α k))
        (strictifyPsNat_vcomp_iso Akg (psNatWhiskerL Rb αz)))
  let step2 :=
    S2Iso.hcomp (S2Iso.id P cFromg) (S2Iso.hcomp mid (S2Iso.id P cTof))
  let step3 :=
    S2Iso.vcomp
      (S2Iso.eqToHom₂ P (P.assoc₁ (sαz'.whiskerR (strictifyMap Ra)) cFromf (sAkf.vcomp cTof)))
      (S2Iso.vcomp
        (S2Iso.hcomp (strictifyPsNat_whiskerR_compFrom_iso αz' Ra) (S2Iso.id P (sAkf.vcomp cTof)))
        (S2Iso.vcomp
          (S2Iso.eqToHom₂ P (P.assoc₁ cFromg sWR (sAkf.vcomp cTof)).symm)
          (S2Iso.hcomp (S2Iso.id P cFromg) (S2Iso.eqToHom₂ P (P.assoc₁ sWR sAkf cTof)))))
  S2Iso.vcomp step3 (S2Iso.vcomp step2 step1)

/-- Representable diagram 2-cell `y₂ T α : Diag2Cell (y₁ T f) (y₁ T g)` for `α : T.Hom₂ f g`. -/
def y₂ (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    Diag2Cell (y₁ T f) (y₁ T g) where
  app z := strictifyPsNat (gpsCompL₂ T z a b α)
  nat {z' z} k := (y2NatIso T z' z a b α k).hom
  natInv {z' z} k := (y2NatIso T z' z a b α k).inv
  nat_inv_hom {z' z} k := (y2NatIso T z' z a b α k).inv_hom
  nat_hom_inv {z' z} k := (y2NatIso T z' z a b α k).hom_inv

/-- Path-lifted representable diagram 2-cell on singleton paths `[f] ⇒ [g]`. -/
def y₂_path (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    Diag2Cell (eval1G T (.cons f .nil)) (eval1G T (.cons g .nil)) :=
  Diag2Cell.whiskerR (y₂ T α) (eval1G T .nil)

/-! ### 1b. Generic `lift2` toolkit for pointwise `CubeCoh` reductions in `strictifyBicat` -/

section Lift2Toolkit

/-- Canonical 2-edge lift from `C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')` to
`(strictifyBicat C).Hom2 (.cons u (.cons v .nil)) (.cons u' (.cons v' .nil))`. -/
def lift2 (C : Bicategory) {x y₁ y₂ z : C.Obj}
    {u : C.Hom y₁ z} {v : C.Hom x y₁} {u' : C.Hom y₂ z} {v' : C.Hom x y₂}
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    (strictifyBicat C).Hom2 (.cons u (.cons v .nil)) (.cons u' (.cons v' .nil)) :=
  C.vcomp (C.assocHom u' v' (C.id₁ x))
    (C.vcomp (C.hcomp m (C.id₂ (C.id₁ x))) (C.assocInv u v (C.id₁ x)))

/-- Equivalent characterization of `lift2` via `C.rightUnitorHom`/`C.rightUnitorInv` on the right edge. -/
theorem lift2_eq_rightUnitor (C : Bicategory) {x y₁ y₂ z : C.Obj}
    {u : C.Hom y₁ z} {v : C.Hom x y₁} {u' : C.Hom y₂ z} {v' : C.Hom x y₂}
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    lift2 C m =
      C.vcomp (C.hcomp (C.id₂ u') (C.rightUnitorInv v'))
        (C.vcomp m (C.hcomp (C.id₂ u) (C.rightUnitorHom v))) := by
  dsimp only [lift2]
  have h1 : C.vcomp (C.hcomp (C.id₂ u') (C.rightUnitorHom v')) (C.assocHom u' v' (C.id₁ x)) =
      C.rightUnitorHom (C.comp₁ u' v') := C.rightUnitor_comp u' v'
  have h2 : C.vcomp (C.hcomp (C.id₂ u) (C.rightUnitorHom v)) (C.assocHom u v (C.id₁ x)) =
      C.rightUnitorHom (C.comp₁ u v) := C.rightUnitor_comp u v
  have h1' : C.assocHom u' v' (C.id₁ x) =
      C.vcomp (C.hcomp (C.id₂ u') (C.rightUnitorInv v')) (C.rightUnitorHom (C.comp₁ u' v')) := by
    have h := congrArg (C.vcomp (C.hcomp (C.id₂ u') (C.rightUnitorInv v'))) h1
    rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.rightUnitor_inv_hom, C.hcomp_id, C.id_vcomp] at h
    exact h
  have h2' : C.vcomp (C.rightUnitorHom (C.comp₁ u v)) (C.assocInv u v (C.id₁ x)) =
      C.hcomp (C.id₂ u) (C.rightUnitorHom v) := by
    have h := congrArg (fun t => C.vcomp t (C.assocInv u v (C.id₁ x))) h2
    rw [C.vcomp_assoc, C.assoc_hom_inv, C.vcomp_id] at h
    exact h.symm
  rw [h1', C.vcomp_assoc, ← C.vcomp_assoc (C.rightUnitorHom (C.comp₁ u' v')),
      ← C.rightUnitor_natural m, C.vcomp_assoc, h2']

/-- Right-unitor stripping isomorphism on a 3-edge path `u ∘ (v ∘ (w ∘ id)) ⇒ u ∘ (v ∘ w)`. -/
def r3Hom (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    (u : C.Hom w2 w3) (v : C.Hom w1 w2) (w : C.Hom w0 w1) :
    C.Hom2 (BicatPath1.cons u (.cons v (.cons w .nil))).eval₁ (C.comp₁ u (C.comp₁ v w)) :=
  C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorHom w))

/-- Inverse of `r3Hom`. -/
def r3Inv (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    (u : C.Hom w2 w3) (v : C.Hom w1 w2) (w : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ u (C.comp₁ v w)) (BicatPath1.cons u (.cons v (.cons w .nil))).eval₁ :=
  C.hcomp (C.id₂ u) (C.hcomp (C.id₂ v) (C.rightUnitorInv w))

theorem r3_hom_inv (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    (u : C.Hom w2 w3) (v : C.Hom w1 w2) (w : C.Hom w0 w1) :
    C.vcomp (r3Hom C u v w) (r3Inv C u v w) = C.id₂ (C.comp₁ u (C.comp₁ v w)) := by
  dsimp only [r3Hom, r3Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv,
      C.hcomp_id, C.hcomp_id]

theorem r3_inv_hom (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    (u : C.Hom w2 w3) (v : C.Hom w1 w2) (w : C.Hom w0 w1) :
    C.vcomp (r3Inv C u v w) (r3Hom C u v w) =
      C.id₂ (BicatPath1.cons u (.cons v (.cons w .nil))).eval₁ := by
  dsimp only [r3Hom, r3Inv]
  rw [C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.rightUnitor_inv_hom,
      C.hcomp_id, C.hcomp_id]

/-- Conjugating `(strictifyBicat C).hcomp (id₂ [u]) (lift2 C m)` by `r3Hom`/`r3Inv`
gives `C.hcomp (C.id₂ u) m`. -/
theorem r3_conj_hcomp_id_lift2 (C : Bicategory) {w0 w1 w1' w2 w3 : C.Obj}
    (u : C.Hom w2 w3) {v : C.Hom w1 w2} {w : C.Hom w0 w1}
    {v' : C.Hom w1' w2} {w' : C.Hom w0 w1'}
    (m : C.Hom2 (C.comp₁ v w) (C.comp₁ v' w')) :
    C.vcomp (r3Hom C u v' w')
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons u .nil)) (lift2 C m))
        (r3Inv C u v w)) =
      C.hcomp (C.id₂ u) m := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r3Hom, r3Inv]
  rw [lift2_eq_rightUnitor]
  have hTriR : C.vcomp (C.hcomp (C.id₂ u) (C.leftUnitorHom (C.comp₁ v' (C.comp₁ w' (C.id₁ w0)))))
      (C.assocHom u (C.id₁ w2) (C.comp₁ v' (C.comp₁ w' (C.id₁ w0)))) =
      C.hcomp (C.rightUnitorHom u) (C.id₂ _) := C.triangle u _
  have hTriL : C.vcomp (C.assocInv u (C.id₁ w2) (C.comp₁ v (C.comp₁ w (C.id₁ w0))))
      (C.hcomp (C.id₂ u) (C.leftUnitorInv (C.comp₁ v (C.comp₁ w (C.id₁ w0))))) =
      C.hcomp (C.rightUnitorInv u) (C.id₂ _) := by
    have h0 := C.triangle u (C.comp₁ v (C.comp₁ w (C.id₁ w0)))
    have hInv : C.vcomp (C.hcomp (C.rightUnitorHom u) (C.id₂ (C.comp₁ v (C.comp₁ w (C.id₁ w0)))))
        (C.vcomp (C.assocInv u (C.id₁ w2) (C.comp₁ v (C.comp₁ w (C.id₁ w0))))
          (C.hcomp (C.id₂ u) (C.leftUnitorInv (C.comp₁ v (C.comp₁ w (C.id₁ w0)))))) =
        C.id₂ (C.comp₁ u (C.comp₁ v (C.comp₁ w (C.id₁ w0)))) := by
      rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom u _ _), C.assoc_hom_inv,
          C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
    have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv u) (C.id₂ _))) hInv
    rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
        C.id_vcomp, C.vcomp_id] at hFinal
    exact hFinal
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.leftUnitorHom _)), hTriR]
  rw [← C.vcomp_assoc (C.assocInv u (C.id₁ w2) _), hTriL]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom u) _), C.interchange, C.vcomp_id,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom u) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]
  congr 1
  simp only [C.vcomp_assoc, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ v') (C.rightUnitorHom w')),
      C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.id_vcomp,
      C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id]

/-- Conjugating `(strictifyBicat C).hcomp (lift2 C m) (id₂ [w])` by `r3Hom`/`r3Inv`
gives `C.vcomp (C.assocHom u' v' w) (C.vcomp (C.hcomp m (C.id₂ w)) (C.assocInv u v w))`. -/
theorem r3_conj_hcomp_lift2_id (C : Bicategory) {w0 w1 w2 w2' w3 : C.Obj}
    {u : C.Hom w2 w3} {v : C.Hom w1 w2} {u' : C.Hom w2' w3} {v' : C.Hom w1 w2'} (w : C.Hom w0 w1)
    (m : C.Hom2 (C.comp₁ u v) (C.comp₁ u' v')) :
    C.vcomp (r3Hom C u' v' w)
      (C.vcomp ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ (.cons w .nil)))
        (r3Inv C u v w)) =
      C.vcomp (C.assocHom u' v' w) (C.vcomp (C.hcomp m (C.id₂ w)) (C.assocInv u v w)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv,
    r3Hom, r3Inv]
  rw [lift2_eq_rightUnitor]
  have hStep : ∀ {m1 : C.Obj} (a : C.Hom m1 w3) (b : C.Hom w1 m1),
      C.vcomp (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) (C.rightUnitorHom w)))
        (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom (C.comp₁ w (C.id₁ w0))))
          (C.assocHom b (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))))
          (C.assocHom a (C.comp₁ b (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))) =
      C.vcomp (C.assocHom a b w)
        (C.hcomp (C.hcomp (C.id₂ a) (C.rightUnitorHom b)) (C.rightUnitorHom w)) := by
    intro m1 a b
    rw [C.triangle b (C.comp₁ w (C.id₁ w0)),
        ← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ a) (C.rightUnitorHom b) (C.rightUnitorHom w)
  have hStepInv : ∀ {m1 : C.Obj} (a : C.Hom m1 w3) (b : C.Hom w1 m1),
      C.vcomp (C.assocInv a (C.comp₁ b (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))
        (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.assocInv b (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))
          (C.hcomp (C.id₂ b) (C.leftUnitorInv (C.comp₁ w (C.id₁ w0))))))
          (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) (C.rightUnitorInv w)))) =
      C.vcomp (C.hcomp (C.hcomp (C.id₂ a) (C.rightUnitorInv b)) (C.rightUnitorInv w))
        (C.assocInv a b w) := by
    intro m1 a b
    have hF := hStep a b
    have hInvL : C.vcomp
        (C.vcomp (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) (C.rightUnitorHom w)))
          (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom (C.comp₁ w (C.id₁ w0))))
            (C.assocHom b (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))))
            (C.assocHom a (C.comp₁ b (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))))
        (C.vcomp (C.assocInv a (C.comp₁ b (C.id₁ w1)) (C.comp₁ w (C.id₁ w0)))
          (C.vcomp (C.hcomp (C.id₂ a) (C.vcomp (C.assocInv b (C.id₁ w1) (C.comp₁ w (C.id₁ w0)))
            (C.hcomp (C.id₂ b) (C.leftUnitorInv (C.comp₁ w (C.id₁ w0))))))
            (C.hcomp (C.id₂ a) (C.hcomp (C.id₂ b) (C.rightUnitorInv w))))) =
        C.id₂ (C.comp₁ a (C.comp₁ b w)) := by
      simp only [C.vcomp_assoc]
      rw [← C.vcomp_assoc (C.assocHom a _ _), C.assoc_hom_inv, C.id_vcomp,
          ← C.vcomp_assoc (C.hcomp (C.id₂ a) (C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom _)) _)),
          C.interchange, C.id_vcomp,
          C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom b _ _), C.assoc_hom_inv, C.id_vcomp,
          C.interchange, C.id_vcomp, C.vcomp_assoc,
          ← C.vcomp_assoc (C.hcomp (C.id₂ b) (C.leftUnitorHom _))]
      have hL : C.vcomp (C.hcomp (C.id₂ b) (C.leftUnitorHom (C.comp₁ w (C.id₁ w0))))
          (C.hcomp (C.id₂ b) (C.leftUnitorInv (C.comp₁ w (C.id₁ w0)))) =
          C.id₂ (C.comp₁ b (C.comp₁ w (C.id₁ w0))) := by
        rw [C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
      rw [hL, C.id_vcomp, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
          C.rightUnitor_hom_inv, C.hcomp_id, C.hcomp_id]
    rw [hF] at hInvL
    have hM := congrArg (C.vcomp (C.vcomp (C.hcomp (C.hcomp (C.id₂ a) (C.rightUnitorInv b)) (C.rightUnitorInv w))
      (C.assocInv a b w))) hInvL
    rw [C.vcomp_id, ← C.vcomp_assoc, C.vcomp_assoc (C.hcomp _ _),
        ← C.vcomp_assoc (C.assocInv a b w), C.assoc_inv_hom, C.id_vcomp,
        C.interchange, C.interchange, C.id_vcomp, C.rightUnitor_inv_hom, C.rightUnitor_inv_hom,
        C.hcomp_id, C.hcomp_id, C.id_vcomp] at hM
    exact hM
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u') (C.hcomp (C.id₂ v') (C.rightUnitorHom w))),
      ← C.vcomp_assoc (C.vcomp (C.hcomp (C.id₂ u') (C.hcomp (C.id₂ v') (C.rightUnitorHom w))) _),
      C.vcomp_assoc (C.hcomp (C.id₂ u') (C.hcomp (C.id₂ v') (C.rightUnitorHom w))),
      hStep u' v']
  rw [hStepInv u v]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.hcomp (C.id₂ u') (C.rightUnitorHom v')) (C.rightUnitorHom w)),
      C.interchange, C.vcomp_id,
      ← C.vcomp_assoc (C.hcomp _ (C.rightUnitorHom w)), C.interchange, C.rightUnitor_hom_inv]
  congr 1
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u') (C.rightUnitorHom v')),
      C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.id_vcomp,
      C.vcomp_assoc, C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id, C.vcomp_id]

/-- On a 1-edge path `.cons h .nil`, `evalMapHom P (.cons h .nil)` reduces to
`C.vcomp (P.mapHom2 (B.rightUnitorInv h)) (C.rightUnitorHom (P.mapHom h))`. -/
theorem evalMapHom_single {B C : Bicategory} (P : Pseudofunctor B C)
    {x y : B.Obj} (h : B.Hom x y) :
    evalMapHom P (.cons h .nil) =
      C.vcomp (P.mapHom2 (B.rightUnitorInv h)) (C.rightUnitorHom (P.mapHom h)) := by
  dsimp only [evalMapHom, BicatPath1.eval₁]
  have hr := P.map_rightUnitor h
  have h1 := congrArg (C.vcomp (P.mapHom2 (B.rightUnitorInv h))) hr
  rw [← C.vcomp_assoc, ← P.map_vcomp, B.rightUnitor_inv_hom, P.map_id₂, C.id_vcomp] at h1
  exact h1

/-- On a 1-edge path `.cons h .nil`, `evalMapInv Q (.cons h .nil)` reduces to
`C.vcomp (C.rightUnitorInv (Q.mapHom h)) (Q.mapHom2 (B.rightUnitorHom h))`. -/
theorem evalMapInv_single {B C : Bicategory} (Q : Pseudofunctor B C)
    {x y : B.Obj} (h : B.Hom x y) :
    evalMapInv Q (.cons h .nil) =
      C.vcomp (C.rightUnitorInv (Q.mapHom h)) (Q.mapHom2 (B.rightUnitorHom h)) := by
  have h1 := evalMap_inv_hom Q (.cons h .nil)
  rw [evalMapHom_single Q h] at h1
  have h2 := congrArg (fun t => C.vcomp t (C.vcomp (C.rightUnitorInv (Q.mapHom h)) (Q.mapHom2 (B.rightUnitorHom h)))) h1
  rw [C.id_vcomp, C.vcomp_assoc, C.vcomp_assoc, ← C.vcomp_assoc (C.rightUnitorHom (Q.mapHom h)),
      C.rightUnitor_hom_inv, C.id_vcomp, ← Q.map_vcomp, B.rightUnitor_inv_hom, Q.map_id₂,
      C.vcomp_id] at h2
  exact h2

/-- `(Strict2Mod.inter (strictifyPsNat η) (strictifyPsNat θ)).app x` equals
`lift2 C (η.natHom (θ.app x))`. -/
theorem strictifyPsNat_inter_app {A B C : Bicategory}
    {G₁ G₂ : Pseudofunctor B C} {F₁ F₂ : Pseudofunctor A B}
    (η : PseudonaturalTrans G₁ G₂) (θ : PseudonaturalTrans F₁ F₂) (x : A.Obj) :
    (Strict2Mod.inter (strictifyPsNat η) (strictifyPsNat θ)).app x =
      (lift2 C (η.natHom (θ.app x)) :
        (strictifyBicat C).Hom2
          ((((strictifyPsNat η).whiskerR (strictifyMap F₂)).vcomp
            (Strict2PsNat.whiskerL (strictifyMap G₁) (strictifyPsNat θ))).app x)
          (((Strict2PsNat.whiskerL (strictifyMap G₂) (strictifyPsNat θ)).vcomp
            ((strictifyPsNat η).whiskerR (strictifyMap F₁))).app x)) := by
  change
    C.vcomp (BicatPath1.evalCompHom C (.cons (G₂.mapHom (θ.app x)) .nil) (.cons (η.app (F₁.mapObj x)) .nil))
      (C.vcomp (C.hcomp (evalMapInv G₂ (.cons (θ.app x) .nil)) (C.rightUnitorInv (η.app (F₁.mapObj x))))
        (C.vcomp (η.natHom (B.comp₁ (θ.app x) (B.id₁ (F₁.mapObj x))))
          (C.vcomp (C.hcomp (C.rightUnitorHom (η.app (F₂.mapObj x))) (evalMapHom G₁ (.cons (θ.app x) .nil)))
            (BicatPath1.evalCompInv C (.cons (η.app (F₂.mapObj x)) .nil) (.cons (G₁.mapHom (θ.app x)) .nil))))) =
      lift2 C (η.natHom (θ.app x))
  dsimp only [BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
  rw [evalMapInv_single G₂ (θ.app x), evalMapHom_single G₁ (θ.app x), lift2_eq_rightUnitor]
  have hTri2 : C.vcomp (C.hcomp (C.id₂ (G₂.mapHom (θ.app x))) (C.leftUnitorHom (C.comp₁ (η.app (F₁.mapObj x)) (C.id₁ (G₁.mapObj (F₁.mapObj x))))))
      (C.assocHom (G₂.mapHom (θ.app x)) (C.id₁ (G₂.mapObj (F₁.mapObj x))) (C.comp₁ (η.app (F₁.mapObj x)) (C.id₁ (G₁.mapObj (F₁.mapObj x))))) =
      C.hcomp (C.rightUnitorHom (G₂.mapHom (θ.app x))) (C.id₂ _) := C.triangle _ _
  have hTri1 : C.vcomp (C.assocInv (η.app (F₂.mapObj x)) (C.id₁ (G₁.mapObj (F₂.mapObj x))) (C.comp₁ (G₁.mapHom (θ.app x)) (C.id₁ (G₁.mapObj (F₁.mapObj x)))))
      (C.hcomp (C.id₂ (η.app (F₂.mapObj x))) (C.leftUnitorInv (C.comp₁ (G₁.mapHom (θ.app x)) (C.id₁ (G₁.mapObj (F₁.mapObj x)))))) =
      C.hcomp (C.rightUnitorInv (η.app (F₂.mapObj x))) (C.id₂ _) := by
    have h0 := C.triangle (η.app (F₂.mapObj x)) (C.comp₁ (G₁.mapHom (θ.app x)) (C.id₁ (G₁.mapObj (F₁.mapObj x))))
    have hInv : C.vcomp (C.hcomp (C.rightUnitorHom (η.app (F₂.mapObj x))) (C.id₂ (C.comp₁ (G₁.mapHom (θ.app x)) (C.id₁ (G₁.mapObj (F₁.mapObj x))))))
        (C.vcomp (C.assocInv (η.app (F₂.mapObj x)) (C.id₁ (G₁.mapObj (F₂.mapObj x))) (C.comp₁ (G₁.mapHom (θ.app x)) (C.id₁ (G₁.mapObj (F₁.mapObj x)))))
          (C.hcomp (C.id₂ (η.app (F₂.mapObj x))) (C.leftUnitorInv (C.comp₁ (G₁.mapHom (θ.app x)) (C.id₁ (G₁.mapObj (F₁.mapObj x))))))) =
        C.id₂ _ := by
      rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom _ _ _), C.assoc_hom_inv,
          C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
    have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv (η.app (F₂.mapObj x))) (C.id₂ _))) hInv
    rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
        C.id_vcomp, C.vcomp_id] at hFinal
    exact hFinal
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ (G₂.mapHom (θ.app x))) (C.leftUnitorHom _)), hTri2]
  rw [hTri1]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom (G₂.mapHom (θ.app x))) _),
      C.interchange, ← C.vcomp_assoc (C.rightUnitorHom (G₂.mapHom (θ.app x))),
      C.rightUnitor_hom_inv, C.id_vcomp, C.id_vcomp]
  rw [C.interchange, C.vcomp_assoc, C.rightUnitor_hom_inv, C.vcomp_id]
  have hL : C.hcomp (G₂.mapHom2 (B.rightUnitorHom (θ.app x))) (C.rightUnitorInv (η.app (F₁.mapObj x))) =
      C.vcomp (C.hcomp (C.id₂ (G₂.mapHom (θ.app x))) (C.rightUnitorInv (η.app (F₁.mapObj x))))
        (C.hcomp (G₂.mapHom2 (B.rightUnitorHom (θ.app x))) (C.id₂ (η.app (F₁.mapObj x)))) := by
    rw [C.interchange, C.id_vcomp, C.vcomp_id]
  have hR : C.hcomp (C.id₂ (η.app (F₂.mapObj x)))
      (C.vcomp (G₁.mapHom2 (B.rightUnitorInv (θ.app x))) (C.rightUnitorHom (G₁.mapHom (θ.app x)))) =
      C.vcomp (C.hcomp (C.id₂ (η.app (F₂.mapObj x))) (G₁.mapHom2 (B.rightUnitorInv (θ.app x))))
        (C.hcomp (C.id₂ (η.app (F₂.mapObj x))) (C.rightUnitorHom (G₁.mapHom (θ.app x)))) := by
    rw [C.interchange, C.id_vcomp]
  rw [hL, hR]
  simp only [C.vcomp_assoc]
  congr 1
  have hNat := η.nat_naturality (B.rightUnitorHom (θ.app x))
  have hNat' : C.vcomp (C.hcomp (G₂.mapHom2 (B.rightUnitorHom (θ.app x))) (C.id₂ (η.app (F₁.mapObj x))))
      (C.vcomp (η.natHom (B.comp₁ (θ.app x) (B.id₁ (F₁.mapObj x))))
        (C.hcomp (C.id₂ (η.app (F₂.mapObj x))) (G₁.mapHom2 (B.rightUnitorInv (θ.app x))))) =
      η.natHom (θ.app x) := by
    rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp,
        ← G₁.map_vcomp, B.rightUnitor_hom_inv, G₁.map_id₂, C.hcomp_id, C.vcomp_id]
  rw [← C.vcomp_assoc (η.natHom (B.comp₁ (θ.app x) (B.id₁ (F₁.mapObj x)))),
      ← C.vcomp_assoc (C.hcomp (G₂.mapHom2 (B.rightUnitorHom (θ.app x))) _),
      hNat']

/-- Generic `strictifyBicat` helper: horizontal composition with `id₂ .nil` on the left is the identity. -/
theorem s2_hcomp_nil_left (C : Bicategory) {x y : C.Obj} {p q : BicatPath1 C x y}
    (Φ : (strictifyBicat C).Hom2 p q) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.nil : BicatPath1 C y y)) Φ = Φ := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
  rw [← C.vcomp_assoc, ← C.leftUnitor_natural Φ, C.vcomp_assoc, C.leftUnitor_hom_inv, C.vcomp_id]

/-- Generic `strictifyBicat` helper: horizontal composition with `id₂ .nil` on the right is the identity
(up to `append_nil`). -/
theorem s2_hcomp_nil_right (C : Bicategory) {x y : C.Obj} {p q : BicatPath1 C x y}
    (Φ : (strictifyBicat C).Hom2 p q) :
    (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil q))
      ((strictifyBicat C).vcomp
        ((strictifyBicat C).hcomp Φ ((strictifyBicat C).id₂ (.nil : BicatPath1 C x x)))
        ((strictifyBicat C).eqToHom₂ (BicatPath1.append_nil p).symm)) = Φ := by
  let S := strictifyBicat C
  have h := S.hcomp_id_right Φ
  have h1 := congrArg (fun t => S.vcomp t (S.eqToHom₂ (BicatPath1.append_nil p).symm)) h
  rw [S.vcomp_assoc, S.vcomp_assoc] at h1
  have hT : S.vcomp (S.eqToHom₂ (BicatPath1.append_nil p)) (S.eqToHom₂ (BicatPath1.append_nil p).symm) = S.id₂ p :=
    S.toStrict2CatCore.eqToHom₂_trans (BicatPath1.append_nil p).symm (BicatPath1.append_nil p)
  rw [hT, S.vcomp_id] at h1
  exact h1

/-- Generic `strictifyBicat` helper: `hcomp Φ (id₂ .nil)` on a 2-edge path `.cons u (.cons v .nil)`
is literally `Φ`. -/
theorem s2_hcomp_nil_right_2 (C : Bicategory) {x y₁ y₂ z : C.Obj}
    {u : C.Hom y₁ z} {v : C.Hom x y₁} {u' : C.Hom y₂ z} {v' : C.Hom x y₂}
    (Φ : (strictifyBicat C).Hom2 (.cons u (.cons v .nil)) (.cons u' (.cons v' .nil))) :
    (strictifyBicat C).hcomp Φ ((strictifyBicat C).id₂ (.nil : BicatPath1 C x x)) = Φ := by
  have h := s2_hcomp_nil_right C Φ
  have h1 : BicatPath1.append_nil (.cons u' (.cons v' .nil)) = rfl := rfl
  have h2 : BicatPath1.append_nil (.cons u (.cons v .nil)) = rfl := rfl
  rw [h1, h2] at h
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂] at h
  rw [C.id_vcomp, C.vcomp_id] at h
  exact h

/-- Generic `strictifyBicat` helper: `hcomp (id₂ .nil) (hcomp mid (id₂ .nil)) = mid`. -/
theorem s2_nil_sandwich_app (C : Bicategory) {x y₁ y₂ z : C.Obj}
    {u : C.Hom y₁ z} {v : C.Hom x y₁} {u' : C.Hom y₂ z} {v' : C.Hom x y₂}
    (mid : (strictifyBicat C).Hom2 (.cons u (.cons v .nil)) (.cons u' (.cons v' .nil))) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.nil : BicatPath1 C z z))
      ((strictifyBicat C).hcomp mid ((strictifyBicat C).id₂ (.nil : BicatPath1 C x x))) = mid := by
  rw [s2_hcomp_nil_right_2 C mid, s2_hcomp_nil_left C mid]

/-- Pointwise evaluation of `(PsNat2Cat A B).eqToHom₂ h` at `x`. -/
theorem psNat_eqToHom₂_app_eq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {η₁ η₂ : Strict2PsNat F G} {x : A.Obj} {h : η₁ = η₂} {hp : η₁.app x = η₂.app x} :
    ((PsNat2Cat A B).eqToHom₂ h).app x = B.eqToHom₂ hp := by
  cases h; rfl

theorem s2mod_vcomp_app_eq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {η₁ η₂ η₃ : Strict2PsNat F G} {m₂ : Strict2Mod η₂ η₃} {m₁ : Strict2Mod η₁ η₂}
    {x : A.Obj} {h : η₁.app x = η₃.app x}
    (h12 : η₁.app x = η₂.app x) (h23 : η₂.app x = η₃.app x)
    (hm₂ : m₂.app x = B.eqToHom₂ h23) (hm₁ : m₁.app x = B.eqToHom₂ h12) :
    (Strict2Mod.vcomp m₂ m₁).app x = B.eqToHom₂ h := by
  change B.vcomp (m₂.app x) (m₁.app x) = _
  rw [hm₂, hm₁]
  exact B.toStrict2CatCore.eqToHom₂_trans h12 h23

theorem s2mod_hcomp_app_eq {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {θ₁ θ₂ : Strict2PsNat G H} {η₁ η₂ : Strict2PsNat F G}
    {m₂ : Strict2Mod θ₁ θ₂} {m₁ : Strict2Mod η₁ η₂} {x : A.Obj}
    {h : B.comp₁ (θ₁.app x) (η₁.app x) = B.comp₁ (θ₂.app x) (η₂.app x)}
    (hq : θ₁.app x = θ₂.app x) (hp : η₁.app x = η₂.app x)
    (hm₂ : m₂.app x = B.eqToHom₂ hq) (hm₁ : m₁.app x = B.eqToHom₂ hp) :
    (Strict2Mod.hcomp m₂ m₁).app x = B.eqToHom₂ h := by
  change B.hcomp (m₂.app x) (m₁.app x) = _
  rw [hm₂, hm₁]
  clear hm₂ hm₁ m₂ m₁
  revert h hq hp
  generalize θ₁.app x = q1; generalize θ₂.app x = q2
  generalize η₁.app x = p1; generalize η₂.app x = p2
  intro h hq hp; cases hq; cases hp; exact B.hcomp_id _ _

theorem s2mod_id_app_eq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {η : Strict2PsNat F G} {x : A.Obj} {h : η.app x = η.app x} :
    (Strict2Mod.id η).app x = B.eqToHom₂ h := rfl

theorem s2_vcomp_eq_left_right_trans {A B : Strict2Cat} {F G : Strict2Functor A B}
    {η₁ η₂ η₃ η₄ : Strict2PsNat F G}
    {m₃ : Strict2Mod η₃ η₄} {m₂ : Strict2Mod η₂ η₃} {m₁ : Strict2Mod η₁ η₂}
    {x : A.Obj}
    (h12 : η₁.app x = η₂.app x) (h34 : η₃.app x = η₄.app x)
    (hm₃ : m₃.app x = B.eqToHom₂ h34) (hm₁ : m₁.app x = B.eqToHom₂ h12)
    {val : B.Hom2 (η₁.app x) (η₄.app x)}
    (hval : B.vcomp (B.eqToHom₂ h34) (B.vcomp (m₂.app x) (B.eqToHom₂ h12)) = val) :
    (Strict2Mod.vcomp m₃ (Strict2Mod.vcomp m₂ m₁)).app x = val := by
  change B.vcomp (m₃.app x) (B.vcomp (m₂.app x) (m₁.app x)) = val
  rw [hm₃, hm₁]
  exact hval

theorem s2_vcomp_id_left_right {B : Strict2Cat} {a b : B.Obj} {f g : B.Hom a b}
    {m val : B.Hom2 f g} (h : m = val) :
    B.vcomp (B.eqToHom₂ (rfl : g = g)) (B.vcomp m (B.eqToHom₂ (rfl : f = f))) = val := by
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂]
  rw [B.id_vcomp, B.vcomp_id]
  exact h

/-- Pointwise evaluation of `(strictifyPsNat_whiskerL_compTo_iso Q α).hom` at `x`. -/
theorem strictifyPsNat_whiskerL_compTo_iso_app {A B C : Bicategory}
    (Q : Pseudofunctor B C) {P₁ P₂ : Pseudofunctor A B} (α : PseudonaturalTrans P₁ P₂) (x : A.Obj)
    {hp : (.cons (Q.mapHom (α.app x)) .nil : BicatPath1 C _ _) = .cons (Q.mapHom (α.app x)) .nil} :
    ((strictifyPsNat_whiskerL_compTo_iso Q α).hom.app x :
      (strictifyBicat C).Hom2 (.cons (Q.mapHom (α.app x)) .nil) (.cons (Q.mapHom (α.app x)) .nil)) =
    (strictifyBicat C).eqToHom₂ hp := by
  dsimp only [strictifyPsNat_whiskerL_compTo_iso, S2Iso.vcomp, S2Iso.hcomp, S2Iso.id, S2Iso.eqToHom₂, S2Iso.symm]
  repeat'
    first
    | apply s2mod_vcomp_app_eq
    | apply s2mod_hcomp_app_eq
    | apply s2mod_id_app_eq
    | apply psNat_eqToHom₂_app_eq
    | rfl
  all_goals rfl

/-- Pointwise evaluation of `(strictifyPsNat_whiskerR_compFrom_iso η P).hom` at `x`. -/
theorem strictifyPsNat_whiskerR_compFrom_iso_app {A B C : Bicategory}
    {Q₁ Q₂ : Pseudofunctor B C} (η : PseudonaturalTrans Q₁ Q₂) (P : Pseudofunctor A B) (x : A.Obj)
    {hp : (.cons (η.app (P.mapObj x)) .nil : BicatPath1 C _ _) = .cons (η.app (P.mapObj x)) .nil} :
    ((strictifyPsNat_whiskerR_compFrom_iso η P).hom.app x :
      (strictifyBicat C).Hom2 (.cons (η.app (P.mapObj x)) .nil) (.cons (η.app (P.mapObj x)) .nil)) =
    (strictifyBicat C).eqToHom₂ hp := by
  dsimp only [strictifyPsNat_whiskerR_compFrom_iso, S2Iso.vcomp, S2Iso.hcomp, S2Iso.id, S2Iso.eqToHom₂, S2Iso.symm]
  repeat'
    first
    | apply s2mod_vcomp_app_eq
    | apply s2mod_hcomp_app_eq
    | apply s2mod_id_app_eq
    | apply psNat_eqToHom₂_app_eq
    | rfl
  all_goals rfl

/-- Pointwise evaluation of `(y₂ T α).nat k` at `x`: reduces cleanly to `lift2` of `y2NatMod`. -/
theorem y2_nat_app (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (k : T.Hom₁ z' z) (x : T.Hom₁ z a) :
    (((y₂ T α).nat k).app x :
      (strictifyBicat (T.hom z' b)).Hom2
        (.cons ((gpsAssocPsNat T z' z a b g k).app x) (.cons ((gpsCompR T z' z b k).mapHom ((gpsCompL₂ T z a b α).app x)) .nil))
        (.cons ((gpsCompL₂ T z' a b α).app ((gpsCompR T z' z a k).mapObj x)) (.cons ((gpsAssocPsNat T z' z a b f k).app x) .nil))) =
      lift2 (T.hom z' b) ((y2NatMod T z' z a b α k).app x :
        (T.hom z' b).Hom2
          ((T.hom z' b).comp₁ ((gpsAssocPsNat T z' z a b g k).app x) ((gpsCompR T z' z b k).mapHom ((gpsCompL₂ T z a b α).app x)))
          ((T.hom z' b).comp₁ ((gpsCompL₂ T z' a b α).app ((gpsCompR T z' z a k).mapObj x)) ((gpsAssocPsNat T z' z a b f k).app x))) := by
  let C := T.hom z' b
  dsimp only [y₂, y2NatIso, S2Iso.vcomp, S2Iso.hcomp, S2Iso.id, S2Iso.eqToHom₂, S2Iso.symm]
  apply s2_vcomp_eq_left_right_trans (B := strictifyBicat C)
  case h12 => rfl
  case h34 => rfl
  case hm₃ =>
    repeat'
      first
      | apply s2mod_vcomp_app_eq
      | apply s2mod_hcomp_app_eq
      | apply s2mod_id_app_eq
      | apply psNat_eqToHom₂_app_eq
      | rfl
    all_goals rfl
  case hm₁ =>
    apply s2mod_vcomp_app_eq
    · apply s2mod_hcomp_app_eq
      · apply s2mod_id_app_eq
      · apply psNat_eqToHom₂_app_eq
      all_goals rfl
    · apply s2mod_vcomp_app_eq
      · apply s2mod_hcomp_app_eq
        · apply s2mod_id_app_eq
        · apply s2mod_hcomp_app_eq
          · apply s2mod_id_app_eq
          · exact strictifyPsNat_whiskerL_compTo_iso_app (gpsCompR T z' z b k) (gpsCompL₂ T z a b α) x (hp := rfl)
          all_goals rfl
        all_goals rfl
      · apply s2mod_vcomp_app_eq
        · apply s2mod_hcomp_app_eq
          · apply s2mod_id_app_eq
          · apply psNat_eqToHom₂_app_eq
          all_goals rfl
        · apply psNat_eqToHom₂_app_eq
        all_goals rfl
      all_goals rfl
    all_goals rfl
  case hval =>
    exact s2_vcomp_id_left_right (s2_nil_sandwich_app C (lift2 C ((y2NatMod T z' z a b α k).app x :
      C.Hom2 (C.comp₁ ((gpsAssocPsNat T z' z a b g k).app x) ((gpsCompR T z' z b k).mapHom ((gpsCompL₂ T z a b α).app x)))
             (C.comp₁ ((gpsCompL₂ T z' a b α).app ((gpsCompR T z' z a k).mapObj x)) ((gpsAssocPsNat T z' z a b f k).app x)))))

/-- Pointwise evaluation of `gpsNat2CellPhi_y1 T z' z Φ f` at `x`: reduces cleanly to `lift2` of `gpsNat2CellMod`. -/
theorem gpsNat2CellPhi_y1_app (T : GPSTricategory) (z' z a b : T.Obj)
    {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    ((gpsNat2CellPhi_y1 T z' z Φ f).app x :
      (strictifyBicat (T.hom z' b)).Hom2
        (.cons ((gpsAssocPsNat T z' z a b f k').app x) (.cons ((gpsCompR₂ T z' z b Φ).app ((gpsCompL T z a b f).mapObj x)) .nil))
        (.cons ((gpsCompL T z' a b f).mapHom ((gpsCompR₂ T z' z a Φ).app x)) (.cons ((gpsAssocPsNat T z' z a b f k).app x) .nil))) =
      lift2 (T.hom z' b) ((gpsNat2CellMod T z' z a b f Φ).app x :
        (T.hom z' b).Hom2
          ((T.hom z' b).comp₁ ((gpsAssocPsNat T z' z a b f k').app x) ((gpsCompR₂ T z' z b Φ).app ((gpsCompL T z a b f).mapObj x)))
          ((T.hom z' b).comp₁ ((gpsCompL T z' a b f).mapHom ((gpsCompR₂ T z' z a Φ).app x)) ((gpsAssocPsNat T z' z a b f k).app x))) := by
  let C := T.hom z' b
  dsimp only [gpsNat2CellPhi_y1]
  apply s2_vcomp_eq_left_right_trans (B := strictifyBicat C)
  case h12 => rfl
  case h34 => rfl
  case hm₃ =>
    repeat'
      first
      | apply s2mod_vcomp_app_eq
      | apply s2mod_hcomp_app_eq
      | apply s2mod_id_app_eq
      | apply psNat_eqToHom₂_app_eq
      | rfl
    all_goals rfl
  case hm₁ =>
    repeat'
      first
      | apply s2mod_vcomp_app_eq
      | apply s2mod_hcomp_app_eq
      | apply s2mod_id_app_eq
      | apply psNat_eqToHom₂_app_eq
      | rfl
    all_goals rfl
  case hval =>
    exact s2_vcomp_id_left_right (s2_nil_sandwich_app C (lift2 C ((gpsNat2CellMod T z' z a b f Φ).app x :
      C.Hom2 (C.comp₁ ((gpsAssocPsNat T z' z a b f k').app x) ((gpsCompR₂ T z' z b Φ).app ((gpsCompL T z a b f).mapObj x)))
             (C.comp₁ ((gpsCompL T z' a b f).mapHom ((gpsCompR₂ T z' z a Φ).app x)) ((gpsAssocPsNat T z' z a b f k).app x)))))

/-- Generic bridge: lift a 6-face bicategory coherence equation in `C` to the corresponding
3-edge `strictifyBicat C` equation on `lift2` faces. -/
theorem r3_cube_of_bicat (C : Bicategory)
    {w0 w1 w2 w3 w4 w5 w6 w7 : C.Obj}
    {a1 : C.Hom w5 w7} {a2 : C.Hom w1 w5} {a3 : C.Hom w0 w1}
    {b1 : C.Hom w6 w7} {b2 : C.Hom w2 w6} {b3 : C.Hom w0 w2}
    {c1 : C.Hom w2 w5} {d1 : C.Hom w4 w7} {d2 : C.Hom w1 w4}
    {e1 : C.Hom w3 w4} {e2 : C.Hom w0 w3} {f1 : C.Hom w3 w6}
    (m1 : C.Hom2 (C.comp₁ c1 b3) (C.comp₁ a2 a3))
    (φ2 : C.Hom2 (C.comp₁ b1 b2) (C.comp₁ a1 c1))
    (iA : C.Hom2 (C.comp₁ d1 d2) (C.comp₁ a1 a2))
    (φ1 : C.Hom2 (C.comp₁ e1 e2) (C.comp₁ d2 a3))
    (m2 : C.Hom2 (C.comp₁ b1 f1) (C.comp₁ d1 e1))
    (iB : C.Hom2 (C.comp₁ b2 b3) (C.comp₁ f1 e2))
    (hBicat :
      C.vcomp (C.hcomp (C.id₂ a1) m1)
        (C.vcomp (C.assocHom a1 c1 b3) (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))) =
      C.vcomp (C.assocHom a1 a2 a3)
        (C.vcomp (C.hcomp iA (C.id₂ a3))
          (C.vcomp (C.assocInv d1 d2 a3)
            (C.vcomp (C.hcomp (C.id₂ d1) φ1)
              (C.vcomp (C.assocHom d1 e1 e2)
                (C.vcomp (C.hcomp m2 (C.id₂ e2))
                  (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB)))))))) :
    (((strictifyBicat C).vcomp
        (((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a1 .nil)) (lift2 C m1)) :
          (strictifyBicat C).Hom2 (.cons a1 (.cons c1 (.cons b3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))))
        (((strictifyBicat C).hcomp (lift2 C φ2) ((strictifyBicat C).id₂ (.cons b3 .nil))) :
          (strictifyBicat C).Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons c1 (.cons b3 .nil))))) :
      (strictifyBicat C).Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil)))) =
    (((strictifyBicat C).vcomp
        (((strictifyBicat C).hcomp (lift2 C iA) ((strictifyBicat C).id₂ (.cons a3 .nil))) :
          (strictifyBicat C).Hom2 (.cons d1 (.cons d2 (.cons a3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))))
        ((strictifyBicat C).vcomp
          (((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons d1 .nil)) (lift2 C φ1)) :
            (strictifyBicat C).Hom2 (.cons d1 (.cons e1 (.cons e2 .nil))) (.cons d1 (.cons d2 (.cons a3 .nil))))
          ((strictifyBicat C).vcomp
            (((strictifyBicat C).hcomp (lift2 C m2) ((strictifyBicat C).id₂ (.cons e2 .nil))) :
              (strictifyBicat C).Hom2 (.cons b1 (.cons f1 (.cons e2 .nil))) (.cons d1 (.cons e1 (.cons e2 .nil))))
            (((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons b1 .nil)) (lift2 C iB)) :
              (strictifyBicat C).Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons b1 (.cons f1 (.cons e2 .nil))))))) :
      (strictifyBicat C).Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil)))) := by
  let S := strictifyBicat C
  let fL1 : S.Hom2 (.cons a1 (.cons c1 (.cons b3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))) :=
    S.hcomp (S.id₂ (.cons a1 .nil)) (lift2 C m1)
  let fL2 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons c1 (.cons b3 .nil))) :=
    S.hcomp (lift2 C φ2) (S.id₂ (.cons b3 .nil))
  let fR1 : S.Hom2 (.cons d1 (.cons d2 (.cons a3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))) :=
    S.hcomp (lift2 C iA) (S.id₂ (.cons a3 .nil))
  let fR2 : S.Hom2 (.cons d1 (.cons e1 (.cons e2 .nil))) (.cons d1 (.cons d2 (.cons a3 .nil))) :=
    S.hcomp (S.id₂ (.cons d1 .nil)) (lift2 C φ1)
  let fR3 : S.Hom2 (.cons b1 (.cons f1 (.cons e2 .nil))) (.cons d1 (.cons e1 (.cons e2 .nil))) :=
    S.hcomp (lift2 C m2) (S.id₂ (.cons e2 .nil))
  let fR4 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons b1 (.cons f1 (.cons e2 .nil))) :=
    S.hcomp (S.id₂ (.cons b1 .nil)) (lift2 C iB)
  have hLHS :
      C.vcomp (r3Hom C a1 a2 a3) (C.vcomp (C.vcomp fL1 fL2) (r3Inv C b1 b2 b3)) =
      C.vcomp (C.hcomp (C.id₂ a1) m1)
        (C.vcomp (C.assocHom a1 c1 b3)
          (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))) := by
    calc C.vcomp (r3Hom C a1 a2 a3) (C.vcomp (C.vcomp fL1 fL2) (r3Inv C b1 b2 b3))
        = C.vcomp (r3Hom C a1 a2 a3)
            (C.vcomp fL1 (C.vcomp (C.id₂ _) (C.vcomp fL2 (r3Inv C b1 b2 b3)))) := by
            rw [C.id_vcomp, C.vcomp_assoc]
      _ = C.vcomp (C.vcomp (r3Hom C a1 a2 a3) (C.vcomp fL1 (r3Inv C a1 c1 b3)))
            (C.vcomp (r3Hom C a1 c1 b3) (C.vcomp fL2 (r3Inv C b1 b2 b3))) := by
            rw [← r3_inv_hom C a1 c1 b3]; simp only [C.vcomp_assoc]
      _ = C.vcomp (C.hcomp (C.id₂ a1) m1)
            (C.vcomp (C.assocHom a1 c1 b3)
              (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))) := by
            rw [r3_conj_hcomp_id_lift2 C a1 m1, r3_conj_hcomp_lift2_id C b3 φ2]
  have hRHS :
      C.vcomp (r3Hom C a1 a2 a3)
        (C.vcomp (C.vcomp fR1 (C.vcomp fR2 (C.vcomp fR3 fR4))) (r3Inv C b1 b2 b3)) =
      C.vcomp (C.assocHom a1 a2 a3)
        (C.vcomp (C.hcomp iA (C.id₂ a3))
          (C.vcomp (C.assocInv d1 d2 a3)
            (C.vcomp (C.hcomp (C.id₂ d1) φ1)
              (C.vcomp (C.assocHom d1 e1 e2)
                (C.vcomp (C.hcomp m2 (C.id₂ e2))
                  (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB))))))) := by
    calc C.vcomp (r3Hom C a1 a2 a3)
            (C.vcomp (C.vcomp fR1 (C.vcomp fR2 (C.vcomp fR3 fR4))) (r3Inv C b1 b2 b3))
        = C.vcomp (C.vcomp (r3Hom C a1 a2 a3) (C.vcomp fR1 (r3Inv C d1 d2 a3)))
            (C.vcomp (C.vcomp (r3Hom C d1 d2 a3) (C.vcomp fR2 (r3Inv C d1 e1 e2)))
              (C.vcomp (C.vcomp (r3Hom C d1 e1 e2) (C.vcomp fR3 (r3Inv C b1 f1 e2)))
                (C.vcomp (r3Hom C b1 f1 e2) (C.vcomp fR4 (r3Inv C b1 b2 b3))))) := by
            simp only [C.vcomp_assoc]
            rw [← C.vcomp_assoc (r3Inv C d1 d2 a3) (r3Hom C d1 d2 a3), r3_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C d1 e1 e2) (r3Hom C d1 e1 e2), r3_inv_hom, C.id_vcomp,
                ← C.vcomp_assoc (r3Inv C b1 f1 e2) (r3Hom C b1 f1 e2), r3_inv_hom, C.id_vcomp]
      _ = _ := by
            rw [r3_conj_hcomp_lift2_id C a3 iA, r3_conj_hcomp_id_lift2 C d1 φ1,
                r3_conj_hcomp_lift2_id C e2 m2, r3_conj_hcomp_id_lift2 C b1 iB]
            simp only [C.vcomp_assoc]
  have hEq := hLHS.trans (hBicat.trans hRHS.symm)
  have hL1 := congrArg (fun t => C.vcomp (r3Inv C a1 a2 a3) (C.vcomp t (r3Hom C b1 b2 b3))) hEq
  simp only [C.vcomp_assoc] at hL1
  rw [← C.vcomp_assoc (r3Inv C a1 a2 a3) (r3Hom C a1 a2 a3),
      r3_inv_hom C a1 a2 a3, C.id_vcomp,
      r3_inv_hom C b1 b2 b3, C.vcomp_id] at hL1
  rw [← C.vcomp_assoc (r3Inv C a1 a2 a3) (r3Hom C a1 a2 a3),
      r3_inv_hom C a1 a2 a3, C.id_vcomp, C.vcomp_id] at hL1
  exact hL1

end Lift2Toolkit

/-! ### Section 1B: `y₂` satisfies `gpsNat2CellPred` -/

section Y2Nat2Cell

private abbrev y2_nat2Cell_mId (T : GPSTricategory) (z' z a b : T.Obj)
    (f : T.Hom₁ a b) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k') (x : T.Hom₁ z a) :=
  (T.comp z' z b).mapHom2
    (f := (((T.hom z b).id₁ ((T.comp z a b).mapObj (f, x)), Φ) :
      ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, x), k')))
    (g := (((T.comp z a b).mapHom (T.id₂ f, T.id₂ x), Φ) :
      ((T.hom z b).prod (T.hom z' z)).Hom ((T.comp z a b).mapObj (f, x), k) ((T.comp z a b).mapObj (f, x), k')))
    ((T.comp z a b).mapIdHom (f, x), (T.hom z' z).id₂ Φ)

private theorem y2_nat2Cell_G_lem (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    (x : T.Hom₁ z a) :
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let G_assoc := (T.comp z' a b).comp
      (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
        (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))
    let u₁ : B.Hom ((f, x), k) ((f, x), k') := ((T.id₂ f, T.id₂ x), Φ)
    let u₂ : B.Hom ((f, x), k') ((g, x), k') := ((α, T.id₂ x), T.id₂ k')
    let v₁ : B.Hom ((f, x), k) ((g, x), k) := ((α, T.id₂ x), T.id₂ k)
    let v₂ : B.Hom ((g, x), k) ((g, x), k') := ((T.id₂ g, T.id₂ x), Φ)
    let ψ : B.Hom2 (B.comp₁ u₂ u₁) (B.comp₁ v₂ v₁) :=
      (((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
        (T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))),
       (T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv Φ) ((T.hom z' z).leftUnitorHom Φ))
    let mIdK := y2Nat_mId T z' z a b α x k
    let mIdK'Inv := y2Nat_mIdInv T z' z a b α x k'
    C.vcomp (G_assoc.mapCompInv v₂ v₁)
      (C.vcomp (G_assoc.mapHom2 ψ) (G_assoc.mapCompHom u₂ u₁)) =
    C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom v₂)) mIdK)
      (C.vcomp ((gpsCompL₂ T z' a b α).natHom ((gpsCompR₂ T z' z a Φ).app x))
        (C.hcomp mIdK'Inv (C.id₂ (G_assoc.mapHom u₁)))) := by
  intro B C G_assoc u₁ u₂ v₁ v₂ ψ mIdK mIdK'Inv
  dsimp only [G_assoc, gpsCompL₂, gpsCompR₂, gpsCompL, gpsCompR, fixLeft₂, psNatWhiskerL, fixRight₂,
    Pseudofunctor.comp, Pseudofunctor.fixLeft, Pseudofunctor.fixRight,
    Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc,
    u₁, u₂, v₁, v₂, ψ, mIdK, mIdK'Inv, y2Nat_mId, y2Nat_mIdInv, C]
  simp only [(T.hom z' b).vcomp_assoc]
  rw [← (T.comp z' a b).map_id₂ ((T.id₂ g, (T.comp z' z a).mapHom (T.id₂ x, Φ)) :
        ((T.hom a b).prod (T.hom z' a)).Hom (g, T.comp₁ x k) (g, T.comp₁ x k'))]
  rw [← (T.hom z' b).vcomp_assoc _ ((T.comp z' a b).mapCompInv _ _),
      (T.comp z' a b).mapCompInv_natural, (T.hom z' b).vcomp_assoc]
  rw [← (T.comp z' a b).map_id₂ ((T.id₂ f, (T.comp z' z a).mapHom (T.id₂ x, Φ)) :
        ((T.hom a b).prod (T.hom z' a)).Hom (f, T.comp₁ x k) (f, T.comp₁ x k'))]
  rw [← (T.comp z' a b).mapComp_natural]
  refine congrArg ((T.hom z' b).vcomp _) ?_
  simp only [← (T.hom z' b).vcomp_assoc]
  refine congrArg (fun m => (T.hom z' b).vcomp m _) ?_
  rw [← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp,
      ← (T.comp z' a b).map_vcomp, ← (T.comp z' a b).map_vcomp]
  congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom a b).hcomp_id, (T.hom a b).hcomp_id, (T.hom a b).id_vcomp, (T.hom a b).vcomp_id]
  · dsimp only [Bicategory.prod]
    let Q := T.comp z' z a
    let H := T.hom z' a
    let P := (T.hom z a).prod (T.hom z' z)
    have hId1 :
        Q.mapHom2 ((T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)),
          (T.hom z' z).id₂ ((T.hom z' z).comp₁ (T.id₂ k') Φ)) =
        H.id₂ (Q.mapHom (P.comp₁ (a := (x, k)) (b := (x, k')) (c := (x, k')) (T.id₂ x, T.id₂ k') (T.id₂ x, Φ))) :=
      Q.map_id₂ (a := (x, k)) (b := (x, k')) (P.comp₁ (a := (x, k)) (b := (x, k')) (c := (x, k')) (T.id₂ x, T.id₂ k') (T.id₂ x, Φ))
    have hId2 :
        Q.mapHom2 ((T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)),
          (T.hom z' z).id₂ ((T.hom z' z).comp₁ Φ (T.id₂ k))) =
        H.id₂ (Q.mapHom (P.comp₁ (a := (x, k)) (b := (x, k)) (c := (x, k')) (T.id₂ x, Φ) (T.id₂ x, T.id₂ k))) :=
      Q.map_id₂ (a := (x, k)) (b := (x, k')) (P.comp₁ (a := (x, k)) (b := (x, k)) (c := (x, k')) (T.id₂ x, Φ) (T.id₂ x, T.id₂ k))
    rw [hId1, hId2, H.id_vcomp, H.vcomp_id]
    have hMid :
        ((T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x)),
          (T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv Φ) ((T.hom z' z).leftUnitorHom Φ)) =
        P.vcomp
          (P.rightUnitorInv (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))
          (P.leftUnitorHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)) := by
      dsimp only [P, Bicategory.prod]
      refine Prod.ext ?_ rfl
      have hRU := (T.hom z a).rightUnitor_inv_hom (T.id₂ x)
      have hEq := (T.hom z a).leftUnitor_id_eq_rightUnitor_id x
      rw [hEq]; exact hRU.symm
    rw [hMid, Q.map_vcomp]
    have hR1 :
        H.vcomp (Q.mapCompInv (a := (x, k)) (b := (x, k)) (c := (x, k')) (T.id₂ x, Φ) (T.id₂ x, T.id₂ k))
          (Q.mapHom2 (P.rightUnitorInv (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))) =
        H.vcomp (H.hcomp (H.id₂ (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))) (Q.mapIdHom (x, k)))
          (H.rightUnitorInv (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))) := by
      have h0 := Q.map_rightUnitor (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)
      have h1 := congrArg (fun t => H.vcomp (Q.mapCompInv (a := (x, k)) (b := (x, k)) (c := (x, k')) (T.id₂ x, Φ) (T.id₂ x, T.id₂ k))
        (H.vcomp (Q.mapHom2 (P.rightUnitorInv (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))) t)) h0
      rw [← H.vcomp_assoc (Q.mapHom2 (P.rightUnitorInv (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))), ← Q.map_vcomp,
          P.rightUnitor_inv_hom, Q.map_id₂, H.id_vcomp,
          ← H.vcomp_assoc (Q.mapCompInv _ _), Q.mapComp_inv_hom, H.id_vcomp] at h1
      have h2 := congrArg (fun t => H.vcomp t (H.rightUnitorInv (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)))) h1
      simp only [H.vcomp_assoc] at h2
      rw [H.rightUnitor_hom_inv, H.vcomp_id] at h2
      exact h2.symm
    have hL1 :
        H.vcomp (Q.mapHom2 (P.leftUnitorHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)))
          (Q.mapCompHom (a := (x, k)) (b := (x, k')) (c := (x, k')) (T.id₂ x, T.id₂ k') (T.id₂ x, Φ)) =
        H.vcomp (H.leftUnitorHom (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)))
          (H.hcomp (Q.mapIdInv (x, k')) (H.id₂ (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)))) := by
      have h0 : H.vcomp (Q.mapHom2 (P.leftUnitorHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))) (H.vcomp (Q.mapCompHom (a := (x, k)) (b := (x, k')) (c := (x, k')) (T.id₂ x, T.id₂ k') (T.id₂ x, Φ)) (H.hcomp (Q.mapIdHom (x, k')) (H.id₂ (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))))) = H.leftUnitorHom (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)) := Q.map_leftUnitor (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ)
      have h1 := congrArg (fun t => H.vcomp t (H.hcomp (Q.mapIdInv (x, k')) (H.id₂ (Q.mapHom (a := (x, k)) (b := (x, k')) (T.id₂ x, Φ))))) h0
      simp only [H.vcomp_assoc] at h1
      rw [H.interchange, Q.mapId_hom_inv, H.id_vcomp, H.hcomp_id, H.vcomp_id] at h1
      exact h1
    rw [← H.vcomp_assoc (Q.mapCompInv _ _), hR1, H.vcomp_assoc, H.vcomp_assoc, hL1]
    dsimp only [H]
    simp only [(T.hom z' a).vcomp_assoc]
    rfl

set_option maxHeartbeats 400000 in
private theorem y2_nat2Cell_F_lem (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    (x : T.Hom₁ z a) :
    let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
    let C := T.hom z' b
    let F_assoc := (T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))
    let u₁ : B.Hom ((f, x), k) ((f, x), k') := ((T.id₂ f, T.id₂ x), Φ)
    let u₂ : B.Hom ((f, x), k') ((g, x), k') := ((α, T.id₂ x), T.id₂ k')
    let v₁ : B.Hom ((f, x), k) ((g, x), k) := ((α, T.id₂ x), T.id₂ k)
    let v₂ : B.Hom ((g, x), k) ((g, x), k') := ((T.id₂ g, T.id₂ x), Φ)
    let ψ : B.Hom2 (B.comp₁ u₂ u₁) (B.comp₁ v₂ v₁) :=
      (((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
        (T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))),
       (T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv Φ) ((T.hom z' z).leftUnitorHom Φ))
    let mIdF := y2_nat2Cell_mId T z' z a b f Φ x
    let mIdG := y2_nat2Cell_mId T z' z a b g Φ x
    C.vcomp (C.vcomp (F_assoc.mapCompInv v₂ v₁)
        (C.vcomp (F_assoc.mapHom2 ψ) (F_assoc.mapCompHom u₂ u₁)))
      (C.vcomp (C.hcomp (C.id₂ (F_assoc.mapHom u₂)) mIdF)
        ((gpsCompR₂ T z' z b Φ).natHom ((gpsCompL₂ T z a b α).app x))) =
    C.hcomp mIdG (C.id₂ (F_assoc.mapHom v₁)) := by
  intro B C F_assoc u₁ u₂ v₁ v₂ ψ mIdF mIdG
  dsimp only [F_assoc, gpsCompL₂, gpsCompR₂, gpsCompL, gpsCompR, fixLeft₂, psNatWhiskerL, fixRight₂,
    Pseudofunctor.comp, Pseudofunctor.fixLeft, Pseudofunctor.fixRight,
    Pseudofunctor.prod, Pseudofunctor.id,
    u₁, u₂, v₁, v₂, ψ, mIdF, mIdG, y2_nat2Cell_mId, C]
  simp only [(T.hom z' b).vcomp_assoc]
  rw [← (T.comp z' z b).map_id₂ (((T.comp z a b).mapHom (α, T.id₂ x), T.id₂ k') :
        ((T.hom z b).prod (T.hom z' z)).Hom (T.comp₁ f x, k') (T.comp₁ g x, k'))]
  rw [← (T.hom z' b).vcomp_assoc ((T.comp z' z b).mapCompHom _ _),
      ← (T.comp z' z b).mapComp_natural, (T.hom z' b).vcomp_assoc]
  rw [← (T.hom z' b).vcomp_assoc ((T.comp z' z b).mapCompHom _ _) ((T.comp z' z b).mapCompInv _ _),
      (T.comp z' z b).mapComp_hom_inv, (T.hom z' b).id_vcomp]
  -- Combine the 4 interior `mapHom2` factors after `mapHom2 (mapCompInv, id)`
  dsimp only [Bicategory.prod]
  have hGroup5 : ∀ {A₁ B₁ : (T.hom z b).Obj} {A₂ B₂ : (T.hom z' z).Obj}
      {p0₁ p1₁ p2₁ p3₁ p4₁ p5₁ : (T.hom z b).Hom A₁ B₁}
      {p0₂ p1₂ p2₂ p3₂ p4₂ p5₂ : (T.hom z' z).Hom A₂ B₂}
      (h₁ : (T.hom z b).Hom2 p4₁ p5₁) (h₂ : (T.hom z' z).Hom2 p4₂ p5₂)
      (a₁ : (T.hom z b).Hom2 p3₁ p4₁) (a₂ : (T.hom z' z).Hom2 p3₂ p4₂)
      (b₁ : (T.hom z b).Hom2 p2₁ p3₁) (b₂ : (T.hom z' z).Hom2 p2₂ p3₂)
      (c₁ : (T.hom z b).Hom2 p1₁ p2₁) (c₂ : (T.hom z' z).Hom2 p1₂ p2₂)
      (d₁ : (T.hom z b).Hom2 p0₁ p1₁) (d₂ : (T.hom z' z).Hom2 p0₂ p1₂)
      {q : (T.hom z' b).Hom ((T.comp z' z b).mapObj (A₁, A₂)) ((T.comp z' z b).mapObj (B₁, B₂))}
      (tail : (T.hom z' b).Hom2 q ((T.comp z' z b).mapHom (a := (A₁, A₂)) (b := (B₁, B₂)) (p0₁, p0₂))),
      (T.hom z' b).vcomp ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (p4₁, p4₂)) (g := (p5₁, p5₂)) (h₁, h₂))
        ((T.hom z' b).vcomp ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (p3₁, p3₂)) (g := (p4₁, p4₂)) (a₁, a₂))
          ((T.hom z' b).vcomp ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (p2₁, p2₂)) (g := (p3₁, p3₂)) (b₁, b₂))
            ((T.hom z' b).vcomp ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (p1₁, p1₂)) (g := (p2₁, p2₂)) (c₁, c₂))
              ((T.hom z' b).vcomp ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (p0₁, p0₂)) (g := (p1₁, p1₂)) (d₁, d₂)) tail)))) =
      (T.hom z' b).vcomp ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (p4₁, p4₂)) (g := (p5₁, p5₂)) (h₁, h₂))
        ((T.hom z' b).vcomp ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂))
          (f := (p0₁, p0₂)) (g := (p4₁, p4₂))
          ((T.hom z b).vcomp a₁ ((T.hom z b).vcomp b₁ ((T.hom z b).vcomp c₁ d₁)),
           (T.hom z' z).vcomp a₂ ((T.hom z' z).vcomp b₂ ((T.hom z' z).vcomp c₂ d₂)))) tail) := by
    intro A₁ B₁ A₂ B₂ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ _ tail
    have hV : ∀ {u₁ v₁ w₁ : (T.hom z b).Hom A₁ B₁} {u₂ v₂ w₂ : (T.hom z' z).Hom A₂ B₂}
        (x₁ : (T.hom z b).Hom2 v₁ w₁) (x₂ : (T.hom z' z).Hom2 v₂ w₂)
        (y₁ : (T.hom z b).Hom2 u₁ v₁) (y₂ : (T.hom z' z).Hom2 u₂ v₂),
        (T.hom z' b).vcomp
          ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (v₁, v₂)) (g := (w₁, w₂)) (x₁, x₂))
          ((T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (u₁, u₂)) (g := (v₁, v₂)) (y₁, y₂)) =
        (T.comp z' z b).mapHom2 (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (u₁, u₂)) (g := (w₁, w₂))
          ((T.hom z b).vcomp x₁ y₁, (T.hom z' z).vcomp x₂ y₂) := fun {u₁' v₁' w₁' u₂' v₂' w₂'} x₁ x₂ y₁ y₂ =>
      ((T.comp z' z b).map_vcomp (a := (A₁, A₂)) (b := (B₁, B₂)) (f := (u₁', u₂')) (g := (v₁', v₂')) (h := (w₁', w₂')) (x₁, x₂) (y₁, y₂)).symm
    congr 1
    rw [← hV a₁ a₂, ← hV b₁ b₂, ← hV c₁ c₂]
    simp only [(T.hom z' b).vcomp_assoc]
  rw [hGroup5]
  have hInner1 :
      (T.hom z b).vcomp
        ((T.comp z a b).mapHom2 (a := (f, x)) (b := (g, x))
          ((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
            (T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))))
        ((T.hom z b).vcomp
          ((T.comp z a b).mapCompHom (a := (f, x)) (b := (f, x)) (c := (g, x)) (α, T.id₂ x) (T.id₂ f, T.id₂ x))
          ((T.hom z b).vcomp
            ((T.hom z b).hcomp ((T.hom z b).id₂ ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x))) ((T.comp z a b).mapIdHom (f, x)))
            ((T.hom z b).vcomp
              ((T.hom z b).rightUnitorInv ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)))
              ((T.hom z b).leftUnitorHom ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)))))) =
      (T.hom z b).vcomp
        ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x))
        ((T.hom z b).hcomp ((T.comp z a b).mapIdHom (g, x))
          ((T.hom z b).id₂ ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)))) := by
    let Q := T.comp z a b
    let H := T.hom z b
    let P := (T.hom a b).prod (T.hom z a)
    have hMid :
        ((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
          (T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))) =
        P.vcomp
          (P.leftUnitorInv (a := (f, x)) (b := (g, x)) (α, T.id₂ x))
          (P.rightUnitorHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)) := by
      dsimp only [P, Bicategory.prod]
      refine Prod.ext rfl ?_
      have hLU := (T.hom z a).leftUnitor_inv_hom (T.id₂ x)
      have hEq := (T.hom z a).leftUnitor_id_eq_rightUnitor_id x
      rw [← hEq]; exact hLU.symm
    change H.vcomp (Q.mapHom2 _) (H.vcomp (Q.mapCompHom _ _) (H.vcomp (H.hcomp (H.id₂ _) (Q.mapIdHom _)) (H.vcomp (H.rightUnitorInv _) (H.leftUnitorHom _)))) = _
    rw [hMid, Q.map_vcomp]
    change H.vcomp (H.vcomp (Q.mapHom2 (P.leftUnitorInv (a := (f, x)) (b := (g, x)) (α, T.id₂ x))) (Q.mapHom2 (P.rightUnitorHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)))) _ = _
    rw [H.vcomp_assoc]
    have hR : H.vcomp (Q.mapHom2 (P.rightUnitorHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)))
        (H.vcomp (Q.mapCompHom (a := (f, x)) (b := (f, x)) (c := (g, x)) (α, T.id₂ x) (T.id₂ f, T.id₂ x))
          (H.hcomp (H.id₂ (Q.mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x))) (Q.mapIdHom (f, x)))) =
        H.rightUnitorHom (Q.mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)) :=
      Q.map_rightUnitor (a := (f, x)) (b := (g, x)) (α, T.id₂ x)
    have hR' := congrArg (fun t => H.vcomp t (H.vcomp (H.rightUnitorInv (Q.mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x))) (H.leftUnitorHom (Q.mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x))))) hR
    simp only [H.vcomp_assoc] at hR'
    rw [← H.vcomp_assoc (H.rightUnitorHom _), H.rightUnitor_hom_inv, H.id_vcomp] at hR'
    rw [hR']
    have hL1 : H.vcomp (Q.mapHom2 (P.leftUnitorHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)))
        (H.vcomp (Q.mapCompHom (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x))
          (H.hcomp (Q.mapIdHom (g, x)) (H.id₂ (Q.mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x))))) =
        H.leftUnitorHom (Q.mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)) :=
      Q.map_leftUnitor (a := (f, x)) (b := (g, x)) (α, T.id₂ x)
    have h1 := congrArg (fun t => H.vcomp (Q.mapHom2 (P.leftUnitorInv (a := (f, x)) (b := (g, x)) (α, T.id₂ x))) t) hL1
    rw [← H.vcomp_assoc, ← Q.map_vcomp, P.leftUnitor_inv_hom, Q.map_id₂, H.id_vcomp] at h1
    exact h1.symm
  have hInner2 :
      (T.hom z' z).vcomp
        ((T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv Φ) ((T.hom z' z).leftUnitorHom Φ))
        ((T.hom z' z).vcomp
          ((T.hom z' z).id₂ ((T.hom z' z).comp₁ (T.id₂ k') Φ))
          ((T.hom z' z).vcomp
            ((T.hom z' z).id₂ ((T.hom z' z).comp₁ (T.id₂ k') Φ))
            ((T.hom z' z).vcomp ((T.hom z' z).leftUnitorInv Φ) ((T.hom z' z).rightUnitorHom Φ)))) =
      (T.hom z' z).id₂ ((T.hom z' z).comp₁ Φ (T.id₂ k)) := by
    simp only [(T.hom z' z).id_vcomp, (T.hom z' z).vcomp_assoc]
    rw [← (T.hom z' z).vcomp_assoc ((T.hom z' z).leftUnitorHom Φ), (T.hom z' z).leftUnitor_hom_inv,
        (T.hom z' z).id_vcomp, (T.hom z' z).rightUnitor_inv_hom]
  rw [hInner1, (T.hom z' z).hcomp_id, hInner2]
  have hSplit :
      (T.comp z' z b).mapHom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ g x, k'))
        (f := ((T.hom z b).comp₁ ((T.hom z b).id₁ (T.comp₁ g x)) ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
               (T.hom z' z).comp₁ Φ (T.id₂ k)))
        (g := ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (((T.hom a b).prod (T.hom z a)).comp₁ (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x)),
               (T.hom z' z).comp₁ Φ (T.id₂ k)))
        ((T.hom z b).vcomp
            ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x))
            ((T.hom z b).hcomp ((T.comp z a b).mapIdHom (g, x))
              ((T.hom z b).id₂ ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)))),
          (T.hom z' z).id₂ ((T.hom z' z).comp₁ Φ (T.id₂ k))) =
      (T.hom z' b).vcomp
        ((T.comp z' z b).mapHom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ g x, k'))
          (f := ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (g, x)) (T.id₂ g, T.id₂ x)) ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          (g := ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (((T.hom a b).prod (T.hom z a)).comp₁ (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x),
           (T.hom z' z).id₂ ((T.hom z' z).comp₁ Φ (T.id₂ k))))
        ((T.comp z' z b).mapHom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ g x, k'))
          (f := ((T.hom z b).comp₁ ((T.hom z b).id₁ (T.comp₁ g x)) ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          (g := ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (g, x)) (T.id₂ g, T.id₂ x)) ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          ((T.hom z b).hcomp ((T.comp z a b).mapIdHom (g, x))
            ((T.hom z b).id₂ ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x))),
           (T.hom z' z).id₂ ((T.hom z' z).comp₁ Φ (T.id₂ k)))) := by
    rw [← (T.comp z' z b).map_vcomp]
    congr 1; dsimp only [Bicategory.prod]; exact Prod.ext rfl ((T.hom z' z).id_vcomp _).symm
  rw [hSplit]
  simp only [(T.hom z' b).vcomp_assoc]
  have hCancel :
      (T.hom z' b).vcomp
        ((T.comp z' z b).mapHom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ g x, k'))
          (f := ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (((T.hom a b).prod (T.hom z a)).comp₁ (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          (g := ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (g, x)) (T.id₂ g, T.id₂ x)) ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          ((T.comp z a b).mapCompInv (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x),
            (T.hom z' z).id₂ ((T.hom z' z).comp₁ Φ (T.id₂ k))))
        ((T.comp z' z b).mapHom2 (a := (T.comp₁ f x, k)) (b := (T.comp₁ g x, k'))
          (f := ((T.hom z b).comp₁ ((T.comp z a b).mapHom (a := (g, x)) (b := (g, x)) (T.id₂ g, T.id₂ x)) ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          (g := ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (((T.hom a b).prod (T.hom z a)).comp₁ (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x)),
                 (T.hom z' z).comp₁ Φ (T.id₂ k)))
          ((T.comp z a b).mapCompHom (a := (f, x)) (b := (g, x)) (c := (g, x)) (T.id₂ g, T.id₂ x) (α, T.id₂ x),
            (T.hom z' z).id₂ ((T.hom z' z).comp₁ Φ (T.id₂ k)))) =
      (T.hom z' b).id₂ _ := by
    rw [← (T.comp z' z b).map_vcomp, ← (T.comp z' z b).map_id₂]
    congr 1
    dsimp only [Bicategory.prod]
    exact Prod.ext ((T.comp z a b).mapComp_inv_hom _ _) ((T.hom z' z).id_vcomp _)
  have hCancelTail : ∀ {A B : (T.hom z' b).Obj} {p q r : (T.hom z' b).Hom A B}
      (u : (T.hom z' b).Hom2 r q) (v : (T.hom z' b).Hom2 q r) (w : (T.hom z' b).Hom2 p q),
      (T.hom z' b).vcomp u v = (T.hom z' b).id₂ q →
      (T.hom z' b).vcomp u ((T.hom z' b).vcomp v w) = w := fun u v w h => by
    rw [← (T.hom z' b).vcomp_assoc, h, (T.hom z' b).id_vcomp]
  rw [hCancelTail _ _ _ hCancel]
  rw [← (T.hom z' b).vcomp_assoc ((T.comp z' z b).mapCompInv _ _),
      ← (T.hom z' z).hcomp_id Φ (T.id₂ k)]
  have hNat := (T.comp z' z b).mapCompInv_natural
    (a := (T.comp₁ f x, k)) (b := (T.comp₁ g x, k)) (c := (T.comp₁ g x, k'))
    (g₁ := ((T.hom z b).id₁ (T.comp₁ g x), Φ))
    (g₂ := ((T.comp z a b).mapHom (a := (g, x)) (b := (g, x)) (T.id₂ g, T.id₂ x), Φ))
    (f₁ := ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x), T.id₂ k))
    (f₂ := ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x), T.id₂ k))
    ((T.comp z a b).mapIdHom (g, x), (T.hom z' z).id₂ Φ)
    ((T.hom z b).id₂ ((T.comp z a b).mapHom (a := (f, x)) (b := (g, x)) (α, T.id₂ x)), (T.hom z' z).id₂ (T.id₂ k))
  dsimp only [Bicategory.prod] at hNat
  rw [← hNat, (T.hom z' b).vcomp_assoc, (T.comp z' z b).mapComp_inv_hom, (T.hom z' b).vcomp_id]
  rw [(T.comp z' z b).map_id₂]


/-- Pure bicategory algebra for the 6-face coherence equation in `y2_nat2Cell_bicat`. -/
private theorem bicat_nat2Cell_bridge (C : Bicategory)
    {X0 X1 X2 X3 X4 X5 X6 X7 : C.Obj}
    {a1 : C.Hom X2 X3} {a2 gv1 : C.Hom X1 X2} {a3 : C.Hom X0 X1}
    {b1 : C.Hom X5 X3} {b2 fv2 : C.Hom X4 X5} {b3 : C.Hom X0 X4}
    {c1 : C.Hom X4 X2} {d1 gu2 : C.Hom X6 X3} {d2 : C.Hom X1 X6}
    {e1 : C.Hom X7 X6} {e2 fu1 : C.Hom X0 X7} {f1 : C.Hom X7 X5}
    (mIdK : C.Hom2 a2 gv1) (mIdKInv : C.Hom2 gv1 a2)
    (hmIdK_inv_hom : C.vcomp mIdKInv mIdK = C.id₂ a2)
    (mIdK'Inv : C.Hom2 gu2 d1) (mIdF : C.Hom2 e2 fu1) (mIdG : C.Hom2 b2 fv2)
    (iA : C.Hom2 (C.comp₁ d1 d2) (C.comp₁ a1 a2))
    (iB : C.Hom2 (C.comp₁ b2 b3) (C.comp₁ f1 e2))
    (natU1 : C.Hom2 (C.comp₁ e1 fu1) (C.comp₁ d2 a3))
    (natU2 : C.Hom2 (C.comp₁ b1 f1) (C.comp₁ gu2 e1))
    (natV1 : C.Hom2 (C.comp₁ c1 b3) (C.comp₁ gv1 a3))
    (natV2 : C.Hom2 (C.comp₁ b1 fv2) (C.comp₁ a1 c1))
    (fGlue : C.Hom2 (C.comp₁ f1 fu1) (C.comp₁ fv2 b3))
    (hF : C.vcomp fGlue (C.vcomp (C.hcomp (C.id₂ f1) mIdF) iB) = C.hcomp mIdG (C.id₂ b3))
    (h1 :
      C.vcomp (C.hcomp (C.vcomp (C.hcomp (C.id₂ a1) mIdK)
          (C.vcomp iA (C.hcomp mIdK'Inv (C.id₂ d2)))) (C.id₂ a3))
        (C.vcomp (C.assocInv gu2 d2 a3)
          (C.vcomp (C.hcomp (C.id₂ gu2) natU1)
            (C.vcomp (C.assocHom gu2 e1 fu1)
              (C.vcomp (C.hcomp natU2 (C.id₂ fu1))
                (C.assocInv b1 f1 fu1))))) =
      C.vcomp (C.assocInv a1 gv1 a3)
        (C.vcomp (C.hcomp (C.id₂ a1) natV1)
          (C.vcomp (C.assocHom a1 c1 b3)
            (C.vcomp (C.hcomp natV2 (C.id₂ b3))
              (C.vcomp (C.assocInv b1 fv2 b3)
                (C.hcomp (C.id₂ b1) fGlue)))))) :
    let m1 := C.vcomp (C.hcomp mIdKInv (C.id₂ a3)) natV1
    let φ2 := C.vcomp natV2 (C.hcomp (C.id₂ b1) mIdG)
    let φ1 := C.vcomp natU1 (C.hcomp (C.id₂ e1) mIdF)
    let m2 := C.vcomp (C.hcomp mIdK'Inv (C.id₂ e1)) natU2
    C.vcomp (C.hcomp (C.id₂ a1) m1)
      (C.vcomp (C.assocHom a1 c1 b3) (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))) =
    C.vcomp (C.assocHom a1 a2 a3)
      (C.vcomp (C.hcomp iA (C.id₂ a3))
        (C.vcomp (C.assocInv d1 d2 a3)
          (C.vcomp (C.hcomp (C.id₂ d1) φ1)
            (C.vcomp (C.assocHom d1 e1 e2)
              (C.vcomp (C.hcomp m2 (C.id₂ e2))
                (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB))))))) := by
  intro m1 φ2 φ1 m2
  have h2 := congrArg (fun t =>
    C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp mIdKInv (C.id₂ a3)))
      (C.vcomp (C.assocHom a1 gv1 a3)
        (C.vcomp t
          (C.hcomp (C.id₂ b1) (C.vcomp (C.hcomp (C.id₂ f1) mIdF) iB))))) h1
  simp only [C.vcomp_assoc] at h2
  -- Simplify RHS of h2 -> becomes LHS of goal
  rw [← C.vcomp_assoc (C.assocHom a1 gv1 a3) (C.assocInv a1 gv1 a3),
      C.assoc_hom_inv, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.id₂ a1) (C.hcomp mIdKInv (C.id₂ a3))) (C.hcomp (C.id₂ a1) natV1),
      C.interchange (C.id₂ a1) (C.id₂ a1) (C.hcomp mIdKInv (C.id₂ a3)) natV1, C.id_vcomp] at h2
  rw [C.interchange (C.id₂ b1) (C.id₂ b1) fGlue, C.id_vcomp, hF] at h2
  have hPushG :
      C.vcomp (C.hcomp natV2 (C.id₂ b3))
        (C.vcomp (C.assocInv b1 fv2 b3) (C.hcomp (C.id₂ b1) (C.hcomp mIdG (C.id₂ b3)))) =
      C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3) := by
    rw [← C.assocInv_natural (C.id₂ b1) mIdG (C.id₂ b3),
        ← C.vcomp_assoc, C.interchange, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp natV2 (C.id₂ b3)),
      C.vcomp_assoc (C.hcomp natV2 (C.id₂ b3)), hPushG] at h2
  -- Simplify LHS of h2 -> becomes RHS of goal
  have hLeftCancel :
      C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp mIdKInv (C.id₂ a3)))
        (C.vcomp (C.assocHom a1 gv1 a3)
          (C.hcomp (C.vcomp (C.hcomp (C.id₂ a1) mIdK)
            (C.vcomp iA (C.hcomp mIdK'Inv (C.id₂ d2)))) (C.id₂ a3))) =
      C.vcomp (C.assocHom a1 a2 a3)
        (C.vcomp (C.hcomp iA (C.id₂ a3))
          (C.hcomp (C.hcomp mIdK'Inv (C.id₂ d2)) (C.id₂ a3))) := by
    rw [← C.vcomp_assoc, C.assoc_natural (C.id₂ a1) mIdKInv (C.id₂ a3)]
    rw [C.vcomp_assoc, C.interchange, C.id_vcomp, ← C.vcomp_assoc (C.hcomp (C.id₂ a1) mIdKInv),
        C.interchange, C.id_vcomp, hmIdK_inv_hom, C.hcomp_id, C.id_vcomp]
    rw [C.interchange, C.id_vcomp]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ a1) (C.hcomp mIdKInv (C.id₂ a3))),
      ← C.vcomp_assoc (C.vcomp (C.hcomp (C.id₂ a1) (C.hcomp mIdKInv (C.id₂ a3))) (C.assocHom a1 gv1 a3)),
      C.vcomp_assoc (C.hcomp (C.id₂ a1) (C.hcomp mIdKInv (C.id₂ a3))) (C.assocHom a1 gv1 a3),
      hLeftCancel] at h2
  simp only [C.vcomp_assoc] at h2
  have hPushK' :
      C.vcomp (C.hcomp (C.hcomp mIdK'Inv (C.id₂ d2)) (C.id₂ a3))
        (C.vcomp (C.assocInv gu2 d2 a3)
          (C.vcomp (C.hcomp (C.id₂ gu2) natU1)
            (C.vcomp (C.assocHom gu2 e1 fu1) (C.hcomp natU2 (C.id₂ fu1))))) =
      C.vcomp (C.assocInv d1 d2 a3)
        (C.vcomp (C.hcomp (C.id₂ d1) natU1)
          (C.vcomp (C.assocHom d1 e1 fu1) (C.hcomp m2 (C.id₂ fu1)))) := by
    rw [← C.vcomp_assoc (C.hcomp (C.hcomp mIdK'Inv (C.id₂ d2)) (C.id₂ a3)),
        C.assocInv_natural mIdK'Inv (C.id₂ d2) (C.id₂ a3), C.vcomp_assoc,
        ← C.vcomp_assoc (C.hcomp mIdK'Inv (C.hcomp (C.id₂ d2) (C.id₂ a3))),
        C.interchange, C.vcomp_id, C.hcomp_id, C.id_vcomp]
    have hSwap :
        C.hcomp mIdK'Inv natU1 =
        C.vcomp (C.hcomp (C.id₂ d1) natU1) (C.hcomp mIdK'Inv (C.id₂ (C.comp₁ e1 fu1))) := by
      rw [C.interchange, C.id_vcomp, C.vcomp_id]
    rw [hSwap, C.vcomp_assoc,
        ← C.vcomp_assoc (C.hcomp mIdK'Inv (C.id₂ (C.comp₁ e1 fu1))),
        ← C.hcomp_id e1 fu1,
        C.assoc_natural mIdK'Inv (C.id₂ e1) (C.id₂ fu1), C.vcomp_assoc,
        C.interchange, C.id_vcomp]
  have hPushK'_tail :
      ∀ {p : C.Hom X0 X3} (tail : C.Hom2 p (C.comp₁ (C.comp₁ b1 f1) fu1)),
      C.vcomp (C.hcomp (C.hcomp mIdK'Inv (C.id₂ d2)) (C.id₂ a3))
        (C.vcomp (C.assocInv gu2 d2 a3)
          (C.vcomp (C.hcomp (C.id₂ gu2) natU1)
            (C.vcomp (C.assocHom gu2 e1 fu1)
              (C.vcomp (C.hcomp natU2 (C.id₂ fu1)) tail)))) =
      C.vcomp (C.assocInv d1 d2 a3)
        (C.vcomp (C.hcomp (C.id₂ d1) natU1)
          (C.vcomp (C.assocHom d1 e1 fu1)
            (C.vcomp (C.hcomp m2 (C.id₂ fu1)) tail))) := fun tail => by
    have hT := congrArg (fun t => C.vcomp t tail) hPushK'
    simp only [C.vcomp_assoc] at hT
    exact hT
  rw [hPushK'_tail] at h2
  have hPushF :
      C.vcomp (C.hcomp (C.id₂ d1) natU1)
        (C.vcomp (C.assocHom d1 e1 fu1)
          (C.vcomp (C.hcomp m2 (C.id₂ fu1))
            (C.vcomp (C.assocInv b1 f1 fu1)
              (C.hcomp (C.id₂ b1) (C.vcomp (C.hcomp (C.id₂ f1) mIdF) iB))))) =
      C.vcomp (C.hcomp (C.id₂ d1) φ1)
        (C.vcomp (C.assocHom d1 e1 e2)
          (C.vcomp (C.hcomp m2 (C.id₂ e2))
            (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB)))) := by
    have hSplitB :
        C.hcomp (C.id₂ b1) (C.vcomp (C.hcomp (C.id₂ f1) mIdF) iB) =
        C.vcomp (C.hcomp (C.id₂ b1) (C.hcomp (C.id₂ f1) mIdF)) (C.hcomp (C.id₂ b1) iB) := by
      rw [C.interchange, C.id_vcomp]
    rw [hSplitB,
        ← C.vcomp_assoc (C.assocInv b1 f1 fu1),
        ← C.assocInv_natural (C.id₂ b1) (C.id₂ f1) mIdF,
        C.vcomp_assoc,
        ← C.vcomp_assoc (C.hcomp m2 (C.id₂ fu1)),
        C.hcomp_id b1 f1,
        C.interchange, C.vcomp_id, C.id_vcomp]
    have hSwapM2 :
        C.hcomp m2 mIdF =
        C.vcomp (C.hcomp (C.id₂ (C.comp₁ d1 e1)) mIdF) (C.hcomp m2 (C.id₂ e2)) := by
      rw [C.interchange, C.id_vcomp, C.vcomp_id]
    rw [hSwapM2, C.vcomp_assoc,
        ← C.vcomp_assoc (C.assocHom d1 e1 fu1),
        ← C.hcomp_id d1 e1,
        ← C.assoc_natural (C.id₂ d1) (C.id₂ e1) mIdF,
        C.vcomp_assoc,
        ← C.vcomp_assoc (C.hcomp (C.id₂ d1) natU1),
        C.interchange, C.id_vcomp]
  rw [hPushF] at h2
  exact h2.symm

/-- Bicategory-level 6-face coherence equation in `T.hom z' b` for `y₂ T α` against `gpsNat2CellMod`. -/
private theorem y2_nat2Cell_bicat (T : GPSTricategory) (z' z a b : T.Obj)
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    (x : T.Hom₁ z a) :
    let C := T.hom z' b
    let a1 := (gpsCompL T z' a b g).mapHom ((gpsCompR₂ T z' z a Φ).app x)
    let a2 := (gpsCompL₂ T z' a b α).app ((gpsCompR T z' z a k).mapObj x)
    let a3 := (gpsAssocPsNat T z' z a b f k).app x
    let b1 := (gpsAssocPsNat T z' z a b g k').app x
    let b2 := (gpsCompR₂ T z' z b Φ).app ((gpsCompL T z a b g).mapObj x)
    let b3 := (gpsCompR T z' z b k).mapHom ((gpsCompL₂ T z a b α).app x)
    let c1 := (gpsAssocPsNat T z' z a b g k).app x
    let d1 := (gpsCompL₂ T z' a b α).app ((gpsCompR T z' z a k').mapObj x)
    let d2 := (gpsCompL T z' a b f).mapHom ((gpsCompR₂ T z' z a Φ).app x)
    let e1 := (gpsAssocPsNat T z' z a b f k').app x
    let e2 := (gpsCompR₂ T z' z b Φ).app ((gpsCompL T z a b f).mapObj x)
    let f1 := (gpsCompR T z' z b k').mapHom ((gpsCompL₂ T z a b α).app x)
    let m1 : C.Hom2 (C.comp₁ c1 b3) (C.comp₁ a2 a3) := (y2NatMod T z' z a b α k).app x
    let φ2 : C.Hom2 (C.comp₁ b1 b2) (C.comp₁ a1 c1) := (gpsNat2CellMod T z' z a b g Φ).app x
    let iA : C.Hom2 (C.comp₁ d1 d2) (C.comp₁ a1 a2) := (gpsCompL₂ T z' a b α).natHom ((gpsCompR₂ T z' z a Φ).app x)
    let φ1 : C.Hom2 (C.comp₁ e1 e2) (C.comp₁ d2 a3) := (gpsNat2CellMod T z' z a b f Φ).app x
    let m2 : C.Hom2 (C.comp₁ b1 f1) (C.comp₁ d1 e1) := (y2NatMod T z' z a b α k').app x
    let iB : C.Hom2 (C.comp₁ b2 b3) (C.comp₁ f1 e2) := (gpsCompR₂ T z' z b Φ).natHom ((gpsCompL₂ T z a b α).app x)
    C.vcomp (C.hcomp (C.id₂ a1) m1)
      (C.vcomp (C.assocHom a1 c1 b3) (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))) =
    C.vcomp (C.assocHom a1 a2 a3)
      (C.vcomp (C.hcomp iA (C.id₂ a3))
        (C.vcomp (C.assocInv d1 d2 a3)
          (C.vcomp (C.hcomp (C.id₂ d1) φ1)
            (C.vcomp (C.assocHom d1 e1 e2)
              (C.vcomp (C.hcomp m2 (C.id₂ e2))
                (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB))))))) := by
  intro C a1 a2 a3 b1 b2 b3 c1 d1 d2 e1 e2 f1 m1 φ2 iA φ1 m2 iB
  let B := ((T.hom a b).prod (T.hom z a)).prod (T.hom z' z)
  let M := (T.assoc z' z a b).toFun
  let F_assoc := (T.comp z' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z' z)))
  let G_assoc := (T.comp z' a b).comp
    (((Pseudofunctor.id (T.hom a b)).prod (T.comp z' z a)).comp
      (Pseudofunctor.prodAssoc (T.hom a b) (T.hom z a) (T.hom z' z)))
  let u₁ : B.Hom ((f, x), k) ((f, x), k') := ((T.id₂ f, T.id₂ x), Φ)
  let u₂ : B.Hom ((f, x), k') ((g, x), k') := ((α, T.id₂ x), T.id₂ k')
  let v₁ : B.Hom ((f, x), k) ((g, x), k) := ((α, T.id₂ x), T.id₂ k)
  let v₂ : B.Hom ((g, x), k) ((g, x), k') := ((T.id₂ g, T.id₂ x), Φ)
  let ψ : B.Hom2 (B.comp₁ u₂ u₁) (B.comp₁ v₂ v₁) :=
    (((T.hom a b).vcomp ((T.hom a b).leftUnitorInv α) ((T.hom a b).rightUnitorHom α),
      (T.hom z a).id₂ ((T.hom z a).comp₁ (T.id₂ x) (T.id₂ x))),
     (T.hom z' z).vcomp ((T.hom z' z).rightUnitorInv Φ) ((T.hom z' z).leftUnitorHom Φ))
  let mIdK : C.Hom2 a2 (G_assoc.mapHom v₁) := y2Nat_mId T z' z a b α x k
  let mIdKInv : C.Hom2 (G_assoc.mapHom v₁) a2 := y2Nat_mIdInv T z' z a b α x k
  let mIdK'Inv : C.Hom2 (G_assoc.mapHom u₂) d1 := y2Nat_mIdInv T z' z a b α x k'
  let mIdF : C.Hom2 e2 (F_assoc.mapHom u₁) := y2_nat2Cell_mId T z' z a b f Φ x
  let mIdG : C.Hom2 b2 (F_assoc.mapHom v₂) := y2_nat2Cell_mId T z' z a b g Φ x
  have hmIdK_inv_hom : C.vcomp mIdKInv mIdK = C.id₂ a2 := by
    let Q := T.comp z' a b
    let P := (T.hom a b).prod (T.hom z' a)
    let f0 : P.Hom (f, T.comp₁ x k) (g, T.comp₁ x k) := (α, (T.hom z' a).id₁ (T.comp₁ x k))
    let f1' : P.Hom (f, T.comp₁ x k) (g, T.comp₁ x k) :=
      (α, (T.comp z' z a).mapHom (((T.hom z a).prod (T.hom z' z)).id₁ (x, k)))
    let α₁ : P.Hom2 f0 f1' := ((T.hom a b).id₂ α, (T.comp z' z a).mapIdHom (x, k))
    let α₂ : P.Hom2 f1' f0 := ((T.hom a b).id₂ α, (T.comp z' z a).mapIdInv (x, k))
    have hEq : P.vcomp α₂ α₁ = P.id₂ f0 :=
      Prod.ext ((T.hom a b).id_vcomp ((T.hom a b).id₂ α)) ((T.comp z' z a).mapId_inv_hom (x, k))
    change (T.hom z' b).vcomp (Q.mapHom2 α₂) (Q.mapHom2 α₁) = (T.hom z' b).id₂ (Q.mapHom f0)
    rw [← Q.map_vcomp, hEq, Q.map_id₂]
  have hNat :
      C.vcomp (C.hcomp (G_assoc.mapHom2 ψ) (C.id₂ (M.app ((f, x), k)))) (M.natHom (B.comp₁ u₂ u₁)) =
      C.vcomp (M.natHom (B.comp₁ v₂ v₁)) (C.hcomp (C.id₂ (M.app ((g, x), k'))) (F_assoc.mapHom2 ψ)) :=
    M.nat_naturality ψ
  have hCompU :
      C.vcomp (M.natHom (B.comp₁ u₂ u₁)) (C.hcomp (C.id₂ (M.app ((g, x), k'))) (F_assoc.mapCompHom u₂ u₁)) =
      C.vcomp (C.hcomp (G_assoc.mapCompHom u₂ u₁) (C.id₂ (M.app ((f, x), k))))
        (C.vcomp (C.assocInv (G_assoc.mapHom u₂) (G_assoc.mapHom u₁) (M.app ((f, x), k)))
          (C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom u₂)) (M.natHom u₁))
            (C.vcomp (C.assocHom (G_assoc.mapHom u₂) (M.app ((f, x), k')) (F_assoc.mapHom u₁))
              (C.vcomp (C.hcomp (M.natHom u₂) (C.id₂ (F_assoc.mapHom u₁)))
                (C.assocInv (M.app ((g, x), k')) (F_assoc.mapHom u₂) (F_assoc.mapHom u₁)))))) :=
    M.nat_comp u₂ u₁
  have hCompV :
      C.vcomp (M.natHom (B.comp₁ v₂ v₁)) (C.hcomp (C.id₂ (M.app ((g, x), k'))) (F_assoc.mapCompHom v₂ v₁)) =
      C.vcomp (C.hcomp (G_assoc.mapCompHom v₂ v₁) (C.id₂ (M.app ((f, x), k))))
        (C.vcomp (C.assocInv (G_assoc.mapHom v₂) (G_assoc.mapHom v₁) (M.app ((f, x), k)))
          (C.vcomp (C.hcomp (C.id₂ (G_assoc.mapHom v₂)) (M.natHom v₁))
            (C.vcomp (C.assocHom (G_assoc.mapHom v₂) (M.app ((g, x), k)) (F_assoc.mapHom v₁))
              (C.vcomp (C.hcomp (M.natHom v₂) (C.id₂ (F_assoc.mapHom v₁)))
                (C.assocInv (M.app ((g, x), k')) (F_assoc.mapHom v₂) (F_assoc.mapHom v₁)))))) :=
    M.nat_comp v₂ v₁
  have h1 := congrArg (fun t =>
    C.vcomp (C.hcomp (G_assoc.mapCompInv v₂ v₁) (C.id₂ (M.app ((f, x), k))))
      (C.vcomp t (C.hcomp (C.id₂ (M.app ((g, x), k'))) (F_assoc.mapCompHom u₂ u₁)))) hNat
  simp only [C.vcomp_assoc] at h1
  rw [hCompU] at h1
  rw [← C.vcomp_assoc (C.hcomp (G_assoc.mapCompInv v₂ v₁) _), C.interchange, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.vcomp (G_assoc.mapCompInv v₂ v₁) _) _), C.interchange, C.id_vcomp,
      C.vcomp_assoc (G_assoc.mapCompInv v₂ v₁)] at h1
  have hR_ins :
      C.vcomp (M.natHom (B.comp₁ v₂ v₁))
        (C.vcomp (C.hcomp (C.id₂ (M.app ((g, x), k'))) (F_assoc.mapHom2 ψ))
          (C.hcomp (C.id₂ (M.app ((g, x), k'))) (F_assoc.mapCompHom u₂ u₁))) =
      C.vcomp (C.vcomp (M.natHom (B.comp₁ v₂ v₁)) (C.hcomp (C.id₂ (M.app ((g, x), k'))) (F_assoc.mapCompHom v₂ v₁)))
        (C.hcomp (C.id₂ (M.app ((g, x), k')))
          (C.vcomp (F_assoc.mapCompInv v₂ v₁) (C.vcomp (F_assoc.mapHom2 ψ) (F_assoc.mapCompHom u₂ u₁)))) := by
    rw [C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (F_assoc.mapCompHom v₂ v₁), F_assoc.mapComp_hom_inv, C.id_vcomp]
  rw [hR_ins, hCompV] at h1
  simp only [C.vcomp_assoc] at h1
  rw [← C.vcomp_assoc (C.hcomp (G_assoc.mapCompInv v₂ v₁) _), C.interchange, C.id_vcomp,
      G_assoc.mapComp_inv_hom, C.hcomp_id, C.id_vcomp] at h1
  have hG := y2_nat2Cell_G_lem T z' z a b α Φ x
  have hF := y2_nat2Cell_F_lem T z' z a b α Φ x
  rw [hG] at h1
  exact bicat_nat2Cell_bridge C mIdK mIdKInv hmIdK_inv_hom mIdK'Inv mIdF mIdG
    iA iB (M.natHom u₁) (M.natHom u₂) (M.natHom v₁) (M.natHom v₂)
    (C.vcomp (F_assoc.mapCompInv v₂ v₁) (C.vcomp (F_assoc.mapHom2 ψ) (F_assoc.mapCompHom u₂ u₁)))
    hF h1

/-- Pointwise elimination of `CubeCoh`: strips `PsNat2Cat` associators to raw `Δ.K b z''` 2-cells. -/
theorem cubeCoh_of_app {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    (φ₁ : CubePhi S F₁) (φ₂ : CubePhi S F₂) (θ : Diag2Cell F₁ F₂)
    (h : ∀ x : (Δ.K a z).Obj,
      let B := Δ.K b z''
      B.vcomp (B.hcomp (B.id₂ (((S.σ a).whiskerL (F₂.app z'')).app x)) ((S.m₁ θ).app x))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
          (B.vcomp (B.hcomp (φ₂.app x) (B.id₂ (((θ.app z).whiskerL (S.D₁ b)).app x)))
            (B.eqToHom₂ (B.assoc₁ _ _ _).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
        (B.vcomp (B.hcomp ((Strict2Mod.inter (θ.app z'') (S.σ a)).app x) (B.id₂ ((S.nat₁ F₁).app x)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
            (B.vcomp (B.hcomp (B.id₂ (((θ.app z'').whiskerR (S.D₂ a)).app x)) (φ₁.app x))
              (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _))
                (B.vcomp (B.hcomp ((S.m₂ θ).app x) (B.id₂ (((S.σ b).whiskerR (F₁.app z)).app x)))
                  (B.vcomp (B.eqToHom₂ (B.assoc₁ _ _ _).symm)
                    (B.hcomp (B.id₂ ((S.nat₂ F₂).app x)) ((Strict2Mod.inter (S.σ b) (θ.app z)).app x))))))))) :
    CubeCoh S φ₁ φ₂ θ := by
  refine Strict2Mod.ext fun x => ?_
  dsimp only [CubeCoh, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, PsNat2Cat]
  simp only [PsNat2Cat_eqToHom₂_app]
  exact h x

/-- Abstract bridge lifting `r3_cube_of_bicat` into the exact `cubeCoh_of_app` goal shape
without `erw` on unfolded `y₁`/`y₂`. -/
private theorem s2_cube3_of_lift2 (C : Bicategory)
    {X0 X1 X2 X3 X4 X5 X6 X7 : C.Obj}
    {a1 : C.Hom X2 X3} {a2 : C.Hom X1 X2} {a3 : C.Hom X0 X1}
    {b1 : C.Hom X5 X3} {b2 : C.Hom X4 X5} {b3 : C.Hom X0 X4}
    {c1 : C.Hom X4 X2} {d1 : C.Hom X6 X3} {d2 : C.Hom X1 X6}
    {e1 : C.Hom X7 X6} {e2 : C.Hom X0 X7} {f1 : C.Hom X7 X5}
    (m1 : C.Hom2 (C.comp₁ c1 b3) (C.comp₁ a2 a3))
    (φ2 : C.Hom2 (C.comp₁ b1 b2) (C.comp₁ a1 c1))
    (iA : C.Hom2 (C.comp₁ d1 d2) (C.comp₁ a1 a2))
    (φ1 : C.Hom2 (C.comp₁ e1 e2) (C.comp₁ d2 a3))
    (m2 : C.Hom2 (C.comp₁ b1 f1) (C.comp₁ d1 e1))
    (iB : C.Hom2 (C.comp₁ b2 b3) (C.comp₁ f1 e2))
    {m1S : (strictifyBicat C).Hom2 (.cons c1 (.cons b3 .nil)) (.cons a2 (.cons a3 .nil))}
    {φ2S : (strictifyBicat C).Hom2 (.cons b1 (.cons b2 .nil)) (.cons a1 (.cons c1 .nil))}
    {iAS : (strictifyBicat C).Hom2 (.cons d1 (.cons d2 .nil)) (.cons a1 (.cons a2 .nil))}
    {φ1S : (strictifyBicat C).Hom2 (.cons e1 (.cons e2 .nil)) (.cons d2 (.cons a3 .nil))}
    {m2S : (strictifyBicat C).Hom2 (.cons b1 (.cons f1 .nil)) (.cons d1 (.cons e1 .nil))}
    {iBS : (strictifyBicat C).Hom2 (.cons b2 (.cons b3 .nil)) (.cons f1 (.cons e2 .nil))}
    (hm1 : m1S = lift2 C m1) (hφ2 : φ2S = lift2 C φ2)
    (hiA : iAS = lift2 C iA) (hφ1 : φ1S = lift2 C φ1)
    (hm2 : m2S = lift2 C m2) (hiB : iBS = lift2 C iB)
    (hBicat :
      C.vcomp (C.hcomp (C.id₂ a1) m1)
        (C.vcomp (C.assocHom a1 c1 b3) (C.vcomp (C.hcomp φ2 (C.id₂ b3)) (C.assocInv b1 b2 b3))) =
      C.vcomp (C.assocHom a1 a2 a3)
        (C.vcomp (C.hcomp iA (C.id₂ a3))
          (C.vcomp (C.assocInv d1 d2 a3)
            (C.vcomp (C.hcomp (C.id₂ d1) φ1)
              (C.vcomp (C.assocHom d1 e1 e2)
                (C.vcomp (C.hcomp m2 (C.id₂ e2))
                  (C.vcomp (C.assocInv b1 f1 e2) (C.hcomp (C.id₂ b1) iB)))))))) :
    let B := strictifyBicat C
    B.vcomp (B.hcomp (B.id₂ (.cons a1 .nil)) m1S)
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons a1 .nil) (.cons c1 .nil) (.cons b3 .nil)))
        (B.vcomp (B.hcomp φ2S (B.id₂ (.cons b3 .nil)))
          (B.eqToHom₂ (B.assoc₁ (.cons b1 .nil) (.cons b2 .nil) (.cons b3 .nil)).symm))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons a1 .nil) (.cons a2 .nil) (.cons a3 .nil)))
      (B.vcomp (B.hcomp iAS (B.id₂ (.cons a3 .nil)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons d1 .nil) (.cons d2 .nil) (.cons a3 .nil)).symm)
          (B.vcomp (B.hcomp (B.id₂ (.cons d1 .nil)) φ1S)
            (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons d1 .nil) (.cons e1 .nil) (.cons e2 .nil)))
              (B.vcomp (B.hcomp m2S (B.id₂ (.cons e2 .nil)))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ (.cons b1 .nil) (.cons f1 .nil) (.cons e2 .nil)).symm)
                  (B.hcomp (B.id₂ (.cons b1 .nil)) iBS))))))) := by
  subst hm1 hφ2 hiA hφ1 hm2 hiB
  let S := strictifyBicat C
  let fL1 : S.Hom2 (.cons a1 (.cons c1 (.cons b3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))) :=
    S.hcomp (S.id₂ (.cons a1 .nil)) (lift2 C m1)
  let fL2 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons a1 (.cons c1 (.cons b3 .nil))) :=
    S.hcomp (lift2 C φ2) (S.id₂ (.cons b3 .nil))
  let fR1 : S.Hom2 (.cons d1 (.cons d2 (.cons a3 .nil))) (.cons a1 (.cons a2 (.cons a3 .nil))) :=
    S.hcomp (lift2 C iA) (S.id₂ (.cons a3 .nil))
  let fR2 : S.Hom2 (.cons d1 (.cons e1 (.cons e2 .nil))) (.cons d1 (.cons d2 (.cons a3 .nil))) :=
    S.hcomp (S.id₂ (.cons d1 .nil)) (lift2 C φ1)
  let fR3 : S.Hom2 (.cons b1 (.cons f1 (.cons e2 .nil))) (.cons d1 (.cons e1 (.cons e2 .nil))) :=
    S.hcomp (lift2 C m2) (S.id₂ (.cons e2 .nil))
  let fR4 : S.Hom2 (.cons b1 (.cons b2 (.cons b3 .nil))) (.cons b1 (.cons f1 (.cons e2 .nil))) :=
    S.hcomp (S.id₂ (.cons b1 .nil)) (lift2 C iB)
  change S.vcomp fL1 (S.vcomp (S.id₂ _) (S.vcomp fL2 (S.id₂ _))) =
    S.vcomp (S.id₂ _) (S.vcomp fR1 (S.vcomp (S.id₂ _)
      (S.vcomp fR2 (S.vcomp (S.id₂ _) (S.vcomp fR3 (S.vcomp (S.id₂ _) fR4))))))
  simp only [S.id_vcomp, S.vcomp_id]
  exact r3_cube_of_bicat C m1 φ2 iA φ1 m2 iB hBicat

/-- Core `CubeCoh` for `y₂ T α` against `gpsNat2CellSpec T z' z Φ`. -/
theorem y2_nat2Cell_core (T : GPSTricategory) (z' z a b : T.Obj)
    {k k' : T.Hom₁ z' z} (Φ : T.Hom₂ k k')
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    CubeCoh (gpsNat2CellSpec T z' z Φ)
      (gpsNat2CellPhi_y1 T z' z Φ f)
      (gpsNat2CellPhi_y1 T z' z Φ g)
      (y₂ T α) := by
  refine cubeCoh_of_app (gpsNat2CellSpec T z' z Φ) (gpsNat2CellPhi_y1 T z' z Φ f)
    (gpsNat2CellPhi_y1 T z' z Φ g) (y₂ T α) fun x => ?_
  exact s2_cube3_of_lift2 (T.hom z' b)
    ((y2NatMod T z' z a b α k).app x)
    ((gpsNat2CellMod T z' z a b g Φ).app x)
    ((gpsCompL₂ T z' a b α).natHom ((gpsCompR₂ T z' z a Φ).app x))
    ((gpsNat2CellMod T z' z a b f Φ).app x)
    ((y2NatMod T z' z a b α k').app x)
    ((gpsCompR₂ T z' z b Φ).natHom ((gpsCompL₂ T z a b α).app x))
    (y2_nat_app T z' z a b α k x)
    (gpsNat2CellPhi_y1_app T z' z a b Φ g x)
    (strictifyPsNat_inter_app (gpsCompL₂ T z' a b α) (gpsCompR₂ T z' z a Φ) x)
    (gpsNat2CellPhi_y1_app T z' z a b Φ f x)
    (y2_nat_app T z' z a b α k' x)
    (strictifyPsNat_inter_app (gpsCompR₂ T z' z b Φ) (gpsCompL₂ T z a b α) x)
    (y2_nat2Cell_bicat T z' z a b α Φ x)

/-- `y₂_path T α` satisfies `gpsNat2CellPred T`. -/
theorem y₂_nat2Cell (T : GPSTricategory) {a b : T.Obj} {f g : T.Hom₁ a b} (α : T.Hom₂ f g) :
    (gpsNat2CellPred T).P (y₂_path T α) := by
  intro z' z k k' Φ
  exact cubeEdgeCoh_whiskerR (Δ := gpsDiagData T) k k'
    (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ))
    (y₂ T α) (eval1G T (.nil : Path₁ T a a))
    (gpsNat2CellPhi_y1 T z' z Φ f)
    (gpsNat2CellPhi_y1 T z' z Φ g)
    (cubeEdgePhiId (Δ := gpsDiagData T) k k' (fun c => strictifyPsNat (gpsCompR₂ T z' z c Φ)) a)
    (y2_nat2Cell_core T z' z a b Φ α)

end Y2Nat2Cell

/-! ### Section 1C: Composition Naturality (`y₂_natComp`) & `stToFun` -/

section Y2NatComp

/-- Right-unitor reduction from 2-edge `eval₁` to `C.comp₁ f1 f2`. -/
def r2Hom (C : Bicategory) {w0 w1 w2 : C.Obj} (f1 : C.Hom w1 w2) (f2 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.id₁ w0))) (C.comp₁ f1 f2) :=
  C.hcomp (C.id₂ f1) (C.rightUnitorHom f2)

/-- Right-unitor expansion from `C.comp₁ f1 f2` to 2-edge `eval₁`. -/
def r2Inv (C : Bicategory) {w0 w1 w2 : C.Obj} (f1 : C.Hom w1 w2) (f2 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 f2) (C.comp₁ f1 (C.comp₁ f2 (C.id₁ w0))) :=
  C.hcomp (C.id₂ f1) (C.rightUnitorInv f2)

theorem r2_hom_inv (C : Bicategory) {w0 w1 w2 : C.Obj} (f1 : C.Hom w1 w2) (f2 : C.Hom w0 w1) :
    C.vcomp (r2Hom C f1 f2) (r2Inv C f1 f2) = C.id₂ (C.comp₁ f1 f2) := by
  dsimp only [r2Hom, r2Inv]
  rw [C.interchange, C.id_vcomp, C.rightUnitor_hom_inv, C.hcomp_id]

theorem r2_inv_hom (C : Bicategory) {w0 w1 w2 : C.Obj} (f1 : C.Hom w1 w2) (f2 : C.Hom w0 w1) :
    C.vcomp (r2Inv C f1 f2) (r2Hom C f1 f2) = C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.id₁ w0))) := by
  dsimp only [r2Hom, r2Inv]
  rw [C.interchange, C.id_vcomp, C.rightUnitor_inv_hom, C.hcomp_id]

/-- Lift a bicategory 2-cell `a1 ∘ a2 ⇒ b1 ∘ (b2 ∘ b3)` to a 2-cell in `strictifyBicat C`. -/
def lift23 (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3))) :
    (strictifyBicat C).Hom2 (.cons a1 (.cons a2 .nil)) (.cons b1 (.cons b2 (.cons b3 .nil))) :=
  C.vcomp (r3Inv C b1 b2 b3) (C.vcomp m (r2Hom C a1 a2))

/-- Associator presentation of `lift23`, matching `(gpsNatCompPhi_y1 ...).app x`. -/
theorem lift23_eq_assoc (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3))) :
    C.vcomp (C.hcomp (C.id₂ b1) (C.assocHom b2 b3 (C.id₁ w0)))
      (C.vcomp (C.assocHom b1 (C.comp₁ b2 b3) (C.id₁ w0))
        (C.vcomp (C.hcomp m (C.id₂ (C.id₁ w0)))
          (C.assocInv a1 a2 (C.id₁ w0)))) =
    lift23 C m := by
  have h1 : C.vcomp (C.assocInv a1 a2 (C.id₁ w0)) (r2Inv C a1 a2) =
      C.rightUnitorInv (C.comp₁ a1 a2) :=
    (C.rightUnitorInv_comp a1 a2).symm
  have h2 : C.vcomp (C.hcomp (C.id₂ b1) (C.assocHom b2 b3 (C.id₁ w0)))
      (C.vcomp (C.assocHom b1 (C.comp₁ b2 b3) (C.id₁ w0))
        (C.rightUnitorInv (C.comp₁ b1 (C.comp₁ b2 b3)))) =
      r3Inv C b1 b2 b3 := by
    rw [C.rightUnitorInv_comp b1 (C.comp₁ b2 b3),
        ← C.vcomp_assoc (C.assocHom b1 (C.comp₁ b2 b3) (C.id₁ w0)),
        C.assoc_hom_inv, C.id_vcomp,
        C.rightUnitorInv_comp b2 b3,
        C.interchange, C.id_vcomp,
        ← C.vcomp_assoc (C.assocHom b2 b3 (C.id₁ w0)),
        C.assoc_hom_inv, C.id_vcomp]
    rfl
  have h3 : C.vcomp (C.vcomp (C.hcomp (C.id₂ b1) (C.assocHom b2 b3 (C.id₁ w0)))
      (C.vcomp (C.assocHom b1 (C.comp₁ b2 b3) (C.id₁ w0))
        (C.vcomp (C.hcomp m (C.id₂ (C.id₁ w0)))
          (C.assocInv a1 a2 (C.id₁ w0))))) (r2Inv C a1 a2) =
      C.vcomp (r3Inv C b1 b2 b3) m := by
    simp only [C.vcomp_assoc]
    rw [h1, C.rightUnitorInv_natural m, ← C.vcomp_assoc (C.assocHom b1 _ _) _ m,
        ← C.vcomp_assoc (C.hcomp (C.id₂ b1) _) _ m, h2]
  have h4 := congrArg (fun t => C.vcomp t (r2Hom C a1 a2)) h3
  rw [C.vcomp_assoc _ (r2Inv C a1 a2) (r2Hom C a1 a2), r2_inv_hom, C.vcomp_id] at h4
  rw [C.vcomp_assoc] at h4
  exact h4

/-- Right-unitor reduction from 4-edge `eval₁` to `C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 f4))`. -/
def r4Hom (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    (f1 : C.Hom w3 w4) (f2 : C.Hom w2 w3) (f3 : C.Hom w1 w2) (f4 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.id₁ w0)))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 f4))) :=
  C.hcomp (C.id₂ f1) (r3Hom C f2 f3 f4)

/-- Right-unitor expansion from `C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 f4))` to 4-edge `eval₁`. -/
def r4Inv (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    (f1 : C.Hom w3 w4) (f2 : C.Hom w2 w3) (f3 : C.Hom w1 w2) (f4 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 f4)))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.id₁ w0))))) :=
  C.hcomp (C.id₂ f1) (r3Inv C f2 f3 f4)

theorem r4_hom_inv (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    (f1 : C.Hom w3 w4) (f2 : C.Hom w2 w3) (f3 : C.Hom w1 w2) (f4 : C.Hom w0 w1) :
    C.vcomp (r4Hom C f1 f2 f3 f4) (r4Inv C f1 f2 f3 f4) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 f4))) := by
  dsimp only [r4Hom, r4Inv]
  rw [C.interchange, C.id_vcomp, r3_hom_inv, C.hcomp_id]

theorem r4_inv_hom (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    (f1 : C.Hom w3 w4) (f2 : C.Hom w2 w3) (f3 : C.Hom w1 w2) (f4 : C.Hom w0 w1) :
    C.vcomp (r4Inv C f1 f2 f3 f4) (r4Hom C f1 f2 f3 f4) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.id₁ w0))))) := by
  dsimp only [r4Hom, r4Inv]
  rw [C.interchange, C.id_vcomp, r3_inv_hom, C.hcomp_id]

private def IsEqToHom2 {B : Strict2Cat} {a b : B.Obj} {f g : B.Hom a b} (m : B.Hom2 f g) : Prop :=
  ∃ h : f = g, m = B.eqToHom₂ h

private theorem isEqToHom2_vcomp {A B : Strict2Cat} {F G : Strict2Functor A B}
    {η₁ η₂ η₃ : Strict2PsNat F G} {m₂ : Strict2Mod η₂ η₃} {m₁ : Strict2Mod η₁ η₂} {x : A.Obj}
    (h₂ : IsEqToHom2 (m₂.app x)) (h₁ : IsEqToHom2 (m₁.app x)) :
    IsEqToHom2 ((Strict2Mod.vcomp m₂ m₁).app x) := by
  rcases h₂ with ⟨e2, h2⟩; rcases h₁ with ⟨e1, h1⟩
  refine ⟨e1.trans e2, ?_⟩; change B.vcomp (m₂.app x) (m₁.app x) = _; rw [h2, h1]
  exact B.toStrict2CatCore.eqToHom₂_trans e1 e2

private theorem s2_hcomp_eqToHom₂ {B : Strict2Cat} {a b c : B.Obj}
    {q1 q2 : B.Hom b c} {p1 p2 : B.Hom a b} (e2 : q1 = q2) (e1 : p1 = p2) :
    B.hcomp (B.eqToHom₂ e2) (B.eqToHom₂ e1) = B.eqToHom₂ (congr (congrArg B.comp₁ e2) e1) := by
  cases e2; cases e1; exact B.hcomp_id _ _

private theorem isEqToHom2_hcomp {A B : Strict2Cat} {F G H : Strict2Functor A B}
    {θ₁ θ₂ : Strict2PsNat G H} {η₁ η₂ : Strict2PsNat F G}
    {m₂ : Strict2Mod θ₁ θ₂} {m₁ : Strict2Mod η₁ η₂} {x : A.Obj}
    (h₂ : IsEqToHom2 (m₂.app x)) (h₁ : IsEqToHom2 (m₁.app x)) :
    IsEqToHom2 ((Strict2Mod.hcomp m₂ m₁).app x) := by
  rcases h₂ with ⟨e2, h2⟩; rcases h₁ with ⟨e1, h1⟩
  refine ⟨congr (congrArg B.comp₁ e2) e1, ?_⟩; change B.hcomp (m₂.app x) (m₁.app x) = _; rw [h2, h1]
  exact s2_hcomp_eqToHom₂ e2 e1

private theorem isEqToHom2_psNat_eq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {η₁ η₂ : Strict2PsNat F G} (h : η₁ = η₂) (x : A.Obj) :
    IsEqToHom2 (((PsNat2Cat A B).eqToHom₂ h).app x) := by
  cases h; exact ⟨rfl, rfl⟩

private theorem isEqToHom2_psNat_id {A B : Strict2Cat} {F G : Strict2Functor A B}
    (η : Strict2PsNat F G) (x : A.Obj) :
    IsEqToHom2 ((Strict2Mod.id η).app x) := ⟨rfl, rfl⟩

private theorem s2_mapHom2_eqToHom₂ {B C : Strict2Cat} (K : Strict2Functor B C)
    {a b : B.Obj} {f1 f2 : B.Hom a b} (e : f1 = f2) :
    K.mapHom2 (B.eqToHom₂ e) = C.eqToHom₂ (congrArg K.mapHom e) := by
  cases e; exact K.map_id₂ _

private theorem isEqToHom2_whiskerL {A B C : Strict2Cat} (K : Strict2Functor B C)
    {F G : Strict2Functor A B} {η₁ η₂ : Strict2PsNat F G} (m : Strict2Mod η₁ η₂) (x : A.Obj)
    (hm : IsEqToHom2 (m.app x)) :
    IsEqToHom2 ((m.whiskerL K).app x) := by
  rcases hm with ⟨e, h⟩
  refine ⟨congrArg K.mapHom e, ?_⟩; change K.mapHom2 (m.app x) = _; rw [h]
  exact s2_mapHom2_eqToHom₂ K e

private theorem isEqToHom2_whiskerR {A B C : Strict2Cat}
    {F G : Strict2Functor B C} {η₁ η₂ : Strict2PsNat F G} (m : Strict2Mod η₁ η₂)
    (K : Strict2Functor A B) (x : A.Obj)
    (hm : IsEqToHom2 (m.app (K.mapObj x))) :
    IsEqToHom2 ((m.whiskerR K).app x) := hm

private theorem isEqToHom2_mapCompTo_assoc {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B) (x : A.Obj) :
    IsEqToHom2 ((strictifyMapCompTo_assoc H G F).app x) := ⟨_, rfl⟩

private theorem isEqToHom2_mapCompTo_assoc_inv {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B) (x : A.Obj) :
    IsEqToHom2 ((strictifyMapCompTo_assoc_inv H G F).app x) := ⟨_, rfl⟩

private theorem isEqToHom2_mapComp_from_to {A B C : Bicategory}
    (G : Pseudofunctor B C) (F : Pseudofunctor A B) (x : A.Obj) :
    IsEqToHom2 ((strictifyMapComp_from_to G F).app x) := ⟨rfl, rfl⟩

private theorem isEqToHom2_mapComp_to_from_inv {A B C : Bicategory}
    (G : Pseudofunctor B C) (F : Pseudofunctor A B) (x : A.Obj) :
    IsEqToHom2 ((strictifyMapComp_to_from_inv G F).app x) := ⟨rfl, rfl⟩

private theorem isEqToHom2_whiskerL_compFrom {A B C : Bicategory}
    (H : Pseudofunctor B C) {F₁ F₂ : Pseudofunctor A B} (α : PseudonaturalTrans F₁ F₂) (x : A.Obj) :
    IsEqToHom2 ((strictifyPsNat_whiskerL_compFrom H α).app x) := ⟨rfl, rfl⟩

private theorem isEqToHom2_whiskerR_compTo {A B C : Bicategory}
    {G₁ G₂ : Pseudofunctor B C} (η : PseudonaturalTrans G₁ G₂) (F : Pseudofunctor A B) (x : A.Obj) :
    IsEqToHom2 ((strictifyPsNat_whiskerR_compTo η F).app x) := ⟨rfl, rfl⟩

private theorem isEqToHom2_whiskerR_compTo_inv {A B C : Bicategory}
    {G₁ G₂ : Pseudofunctor B C} (η : PseudonaturalTrans G₁ G₂) (F : Pseudofunctor A B) (x : A.Obj) :
    IsEqToHom2 ((strictifyPsNat_whiskerR_compTo_inv η F).app x) := ⟨rfl, rfl⟩

private theorem isEqToHom2_whiskerL_compTo_inv {A B C : Bicategory}
    (H : Pseudofunctor B C) {F₁ F₂ : Pseudofunctor A B} (α : PseudonaturalTrans F₁ F₂) (x : A.Obj) :
    IsEqToHom2 ((strictifyPsNat_whiskerL_compTo_inv H α).app x) := by
  dsimp only [strictifyPsNat_whiskerL_compTo_inv]
  repeat' first | apply isEqToHom2_vcomp | apply isEqToHom2_hcomp
  all_goals first
    | exact isEqToHom2_psNat_eq _ _ | exact isEqToHom2_psNat_id _ _
    | exact isEqToHom2_mapComp_from_to _ _ _ | exact isEqToHom2_mapComp_to_from_inv _ _ _
    | exact isEqToHom2_whiskerL_compFrom _ _ _

private theorem hCast_R_eq {A D : Bicategory}
    (hCast : ∀ {L₁ L₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        (hL : L₁ = L₂)
        {X₁ X₂ Y : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {u : Strict2PsNat X₁ Y} {v : Strict2PsNat X₁ X₂}
        {w₁ : Strict2PsNat Y L₁} {w₂ : Strict2PsNat Y L₂}
        {z : Strict2PsNat X₂ L₂},
        HEq w₂ w₁ →
        Strict2Mod (w₁.vcomp u) ((hL.symm ▸ z).vcomp v) →
        Strict2Mod (w₂.vcomp u) (z.vcomp v))
    (hCast_eq : ∀ {L : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {X₁ X₂ Y : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {u : Strict2PsNat X₁ Y} {v : Strict2PsNat X₁ X₂}
        {w : Strict2PsNat Y L} {z : Strict2PsNat X₂ L}
        (m : Strict2Mod (w.vcomp u) (z.vcomp v)),
        hCast rfl HEq.rfl m = m)
    {L₁ L₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
    (hL : L₁ = L₂)
    {X₁ X₂ Y : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
    {u : Strict2PsNat X₁ Y} {v : Strict2PsNat X₁ X₂}
    {w₁ : Strict2PsNat Y L₁} {w₂ : Strict2PsNat Y L₂}
    {z : Strict2PsNat X₂ L₂}
    (hw : HEq w₂ w₁)
    (m : Strict2Mod (w₁.vcomp u) ((hL.symm ▸ z).vcomp v))
    (x : A.Obj)
    (hm : IsEqToHom2 (m.app x)) :
    IsEqToHom2 ((hCast hL hw m).app x) := by
  cases hL; cases eq_of_heq hw; rw [hCast_eq]; exact hm

private theorem hCast_LR_eq {A D : Bicategory}
    (hCast : ∀ {K₁ K₁' K₂ K₂' : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        (hK₁ : K₁ = K₁') (hK₂ : K₂ = K₂')
        {X₁ X₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {u₁ : Strict2PsNat X₁ K₁'} {u₂ : Strict2PsNat X₂ K₂'}
        {v : Strict2PsNat X₁ X₂}
        {w : Strict2PsNat K₁ K₂} {w' : Strict2PsNat K₁' K₂'},
        HEq w w' →
        Strict2Mod (w'.vcomp u₁) (u₂.vcomp v) →
        Strict2Mod (w.vcomp (hK₁.symm ▸ u₁)) ((hK₂.symm ▸ u₂).vcomp v))
    (hCast_eq : ∀ {K₁ K₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {X₁ X₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {u₁ : Strict2PsNat X₁ K₁} {u₂ : Strict2PsNat X₂ K₂}
        {v : Strict2PsNat X₁ X₂}
        {w : Strict2PsNat K₁ K₂}
        (m : Strict2Mod (w.vcomp u₁) (u₂.vcomp v)),
        hCast rfl rfl HEq.rfl m = m)
    {K₁ K₁' K₂ K₂' : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
    (hK₁ : K₁ = K₁') (hK₂ : K₂ = K₂')
    {X₁ X₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
    {u₁ : Strict2PsNat X₁ K₁'} {u₂ : Strict2PsNat X₂ K₂'}
    {v : Strict2PsNat X₁ X₂}
    {w : Strict2PsNat K₁ K₂} {w' : Strict2PsNat K₁' K₂'}
    (hw : HEq w w')
    (m : Strict2Mod (w'.vcomp u₁) (u₂.vcomp v))
    (x : A.Obj)
    (hm : IsEqToHom2 (m.app x)) :
    IsEqToHom2 ((hCast hK₁ hK₂ hw m).app x) := by
  cases hK₁; cases hK₂; cases eq_of_heq hw; rw [hCast_eq]; exact hm

private theorem s2_vcomp4_app_isEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {α₀ α₁ α₂ α₃ α₄ : Strict2PsNat F G}
    (m4 : Strict2Mod α₃ α₄) (m3 : Strict2Mod α₂ α₃) (m2 : Strict2Mod α₁ α₂) (m1 : Strict2Mod α₀ α₁)
    (x : A.Obj)
    {v2 : B.Hom2 (α₁.app x) (α₂.app x)} {v1 : B.Hom2 (α₀.app x) (α₁.app x)}
    (hm4 : IsEqToHom2 (m4.app x)) (hm3 : IsEqToHom2 (m3.app x))
    (hm2 : m2.app x = v2) (hm1 : m1.app x = v1)
    {rhs : B.Hom2 (α₀.app x) (α₄.app x)}
    (hval : ∀ (h34 : α₃.app x = α₄.app x) (h23 : α₂.app x = α₃.app x),
      B.vcomp (B.eqToHom₂ h34) (B.vcomp (B.eqToHom₂ h23) (B.vcomp v2 v1)) = rhs) :
    (m4.vcomp (m3.vcomp (m2.vcomp m1))).app x = rhs := by
  rcases hm4 with ⟨h34, h4⟩; rcases hm3 with ⟨h23, h3⟩
  dsimp only [Strict2Mod.vcomp]; rw [h4, h3, hm2, hm1]; exact hval h34 h23

private theorem s2_vcomp_left_isEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {α₀ α₁ α₂ : Strict2PsNat F G}
    (m2 : Strict2Mod α₁ α₂) (m1 : Strict2Mod α₀ α₁) (x : A.Obj)
    {v1 : B.Hom2 (α₀.app x) (α₁.app x)}
    (hm2 : IsEqToHom2 (m2.app x)) (hm1 : m1.app x = v1)
    {rhs : B.Hom2 (α₀.app x) (α₂.app x)}
    (hval : ∀ (h12 : α₁.app x = α₂.app x), B.vcomp (B.eqToHom₂ h12) v1 = rhs) :
    (m2.vcomp m1).app x = rhs := by
  rcases hm2 with ⟨h12, h2⟩
  dsimp only [Strict2Mod.vcomp]; rw [h2, hm1]; exact hval h12

private theorem s2_vcomp_right_isEq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {α₀ α₁ α₂ : Strict2PsNat F G}
    (m2 : Strict2Mod α₁ α₂) (m1 : Strict2Mod α₀ α₁) (x : A.Obj)
    {v2 : B.Hom2 (α₁.app x) (α₂.app x)}
    (hm2 : m2.app x = v2) (hm1 : IsEqToHom2 (m1.app x))
    {rhs : B.Hom2 (α₀.app x) (α₂.app x)}
    (hval : ∀ (h01 : α₀.app x = α₁.app x), B.vcomp v2 (B.eqToHom₂ h01) = rhs) :
    (m2.vcomp m1).app x = rhs := by
  rcases hm1 with ⟨h01, h1⟩
  dsimp only [Strict2Mod.vcomp]; rw [hm2, h1]; exact hval h01

private theorem s2_hcomp_nil_left_eq (C : Bicategory) {x y : C.Obj} {p q : BicatPath1 C x y}
    {Φ rhs : (strictifyBicat C).Hom2 p q} (h : Φ = rhs) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.nil : BicatPath1 C y y)) Φ = rhs :=
  (s2_hcomp_nil_left C Φ).trans h

private theorem s2_hcomp_nil_right_12_eq (C : Bicategory) {w0 w2 w3 w4 : C.Obj}
    {a1 : C.Hom w0 w4}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {Φ rhs : (strictifyBicat C).Hom2 (.cons a1 .nil) (.cons b1 (.cons b2 (.cons b3 .nil)))}
    (h : Φ = rhs) :
    (strictifyBicat C).hcomp Φ ((strictifyBicat C).id₂ (.nil : BicatPath1 C w0 w0)) = rhs := by
  have h0 := s2_hcomp_nil_right C Φ
  have h1 : BicatPath1.append_nil (.cons b1 (.cons b2 (.cons b3 .nil))) = rfl := rfl
  have h2 : BicatPath1.append_nil (.cons a1 .nil) = rfl := rfl
  rw [h1, h2] at h0
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂] at h0
  rw [C.id_vcomp, C.vcomp_id] at h0
  exact h0.trans h

private theorem s2_hcomp_nil_right_21_eq (C : Bicategory) {w0 w1 w2 : C.Obj}
    {a1 : C.Hom w1 w2} {a2 : C.Hom w0 w1}
    {Φ rhs : (strictifyBicat C).Hom2 (.cons a1 (.cons a2 .nil)) (.cons (C.comp₁ a1 a2) .nil)}
    (h : Φ = rhs) :
    (strictifyBicat C).hcomp Φ ((strictifyBicat C).id₂ (.nil : BicatPath1 C w0 w0)) = rhs := by
  have h0 := s2_hcomp_nil_right C Φ
  have h1 : BicatPath1.append_nil (.cons (C.comp₁ a1 a2) .nil) = rfl := rfl
  have h2 : BicatPath1.append_nil (.cons a1 (.cons a2 .nil)) = rfl := rfl
  rw [h1, h2] at h0
  dsimp only [Strict2Cat.eqToHom₂, Strict2CatCore.eqToHom₂] at h0
  rw [C.id_vcomp, C.vcomp_id] at h0
  exact h0.trans h

private theorem s2_hcomp_id_single_assoc (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    (u : C.Hom w2 w3) (v : C.Hom w1 w2) (w : C.Hom w0 w1) :
    let a : (strictifyBicat C).Hom2 (.cons (C.comp₁ v w) .nil) (.cons v (.cons w .nil)) := C.assocHom v w (C.id₁ w0)
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons u .nil)) a =
    C.hcomp (C.id₂ u) (C.assocHom v w (C.id₁ w0)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv, BicatPath1.eval₁]
  have hTriR : C.vcomp (C.hcomp (C.id₂ u) (C.leftUnitorHom (C.comp₁ v (C.comp₁ w (C.id₁ w0)))))
      (C.assocHom u (C.id₁ w2) (C.comp₁ v (C.comp₁ w (C.id₁ w0)))) =
      C.hcomp (C.rightUnitorHom u) (C.id₂ _) := C.triangle u _
  have hTriL : C.vcomp (C.assocInv u (C.id₁ w2) (C.comp₁ (C.comp₁ v w) (C.id₁ w0)))
      (C.hcomp (C.id₂ u) (C.leftUnitorInv (C.comp₁ (C.comp₁ v w) (C.id₁ w0)))) =
      C.hcomp (C.rightUnitorInv u) (C.id₂ _) := by
    have h0 := C.triangle u (C.comp₁ (C.comp₁ v w) (C.id₁ w0))
    have hInv : C.vcomp (C.hcomp (C.rightUnitorHom u) (C.id₂ (C.comp₁ (C.comp₁ v w) (C.id₁ w0))))
        (C.vcomp (C.assocInv u (C.id₁ w2) (C.comp₁ (C.comp₁ v w) (C.id₁ w0)))
          (C.hcomp (C.id₂ u) (C.leftUnitorInv (C.comp₁ (C.comp₁ v w) (C.id₁ w0))))) =
        C.id₂ _ := by
      rw [← h0, C.vcomp_assoc, ← C.vcomp_assoc (C.assocHom u _ _), C.assoc_hom_inv,
          C.id_vcomp, C.interchange, C.id_vcomp, C.leftUnitor_hom_inv, C.hcomp_id]
    have hFinal := congrArg (C.vcomp (C.hcomp (C.rightUnitorInv u) (C.id₂ _))) hInv
    rw [← C.vcomp_assoc, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id,
        C.id_vcomp, C.vcomp_id] at hFinal
    exact hFinal
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ u) (C.leftUnitorHom _)), hTriR, hTriL,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom u) _), C.interchange, C.vcomp_id,
      C.interchange, C.rightUnitor_hom_inv, C.vcomp_id, C.id_vcomp]

private theorem strictifyPsNat_vcomp_to_app {B C : Bicategory} {P₁ P₂ P₃ : Pseudofunctor B C}
    (η : PseudonaturalTrans P₂ P₃) (θ : PseudonaturalTrans P₁ P₂) (x : B.Obj) :
    (strictifyPsNat_vcomp_to η θ).app x = C.assocInv (η.app x) (θ.app x) (C.id₁ (P₁.mapObj x)) := rfl

set_option maxHeartbeats 400000 in
/-- Pointwise formula for `(gpsNatCompPhi_y1 T z'' z' z k' k f).app x` in `strictifyBicat (T.hom z'' b)`. -/
theorem gpsNatCompPhi_y1_app (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) (f : T.Hom₁ a b) (x : T.Hom₁ z a) :
    (gpsNatCompPhi_y1 T z'' z' z k' k f).app x =
    lift23 (T.hom z'' b) (T.pentInv f x k k') := by
  let C := T.hom z'' b
  dsimp only [gpsNatCompPhi_y1]
  apply s2_vcomp4_app_isEq
  · -- step4
    apply isEqToHom2_vcomp
    · apply isEqToHom2_hcomp
      · exact isEqToHom2_psNat_eq _ _
      · apply isEqToHom2_hcomp
        · repeat' first | apply isEqToHom2_vcomp | apply isEqToHom2_hcomp
          all_goals first | exact isEqToHom2_psNat_eq _ _ | exact isEqToHom2_psNat_id _ _
        · exact isEqToHom2_psNat_id _ _
    · apply isEqToHom2_vcomp
      · exact isEqToHom2_psNat_eq _ _
      · apply isEqToHom2_hcomp
        · exact isEqToHom2_psNat_id _ _
        · apply isEqToHom2_vcomp
          · apply isEqToHom2_hcomp
            · exact isEqToHom2_psNat_id _ _
            · exact isEqToHom2_psNat_eq _ _
          · apply isEqToHom2_vcomp
            · exact isEqToHom2_psNat_eq _ _
            · apply isEqToHom2_hcomp
              · apply isEqToHom2_vcomp
                · exact isEqToHom2_psNat_eq _ _
                · apply isEqToHom2_vcomp
                  · apply isEqToHom2_hcomp
                    · exact isEqToHom2_mapComp_from_to _ _ _
                    · exact isEqToHom2_psNat_id _ _
                  · apply isEqToHom2_vcomp
                    · exact isEqToHom2_psNat_eq _ _
                    · apply isEqToHom2_vcomp
                      · apply isEqToHom2_hcomp
                        · exact isEqToHom2_psNat_id _ _
                        · exact isEqToHom2_psNat_eq _ _
                      · apply isEqToHom2_hcomp
                        · exact isEqToHom2_psNat_id _ _
                        · refine hCast_R_eq (fun {L₁ L₂} hL {X₁ X₂ Y} {u} {v} {w₁} {w₂} {z} hw m => by cases hL; cases eq_of_heq hw; exact m) ?_ _ _ _ _ ?_
                          · intro _ _ _ _ _ _ _ _ m; rfl
                          · apply isEqToHom2_vcomp
                            · apply isEqToHom2_hcomp
                              · exact isEqToHom2_mapCompTo_assoc _ _ _ _
                              · exact isEqToHom2_psNat_id _ _
                            · apply isEqToHom2_vcomp
                              · apply isEqToHom2_vcomp
                                · exact isEqToHom2_psNat_eq _ _
                                · apply isEqToHom2_hcomp
                                  · exact isEqToHom2_psNat_id _ _
                                  · apply isEqToHom2_vcomp
                                    · exact isEqToHom2_psNat_eq _ _
                                    · apply isEqToHom2_whiskerR
                                      apply isEqToHom2_vcomp
                                      · exact isEqToHom2_psNat_eq _ _
                                      · apply isEqToHom2_vcomp
                                        · apply isEqToHom2_hcomp
                                          · exact isEqToHom2_mapComp_to_from_inv _ _ _
                                          · exact isEqToHom2_psNat_id _ _
                                        · exact isEqToHom2_psNat_eq _ _
                              · exact isEqToHom2_whiskerR_compTo _ _ _
              · exact isEqToHom2_psNat_id _ _
  · -- step3
    apply isEqToHom2_vcomp
    · apply isEqToHom2_hcomp
      · exact isEqToHom2_psNat_id _ _
      · apply isEqToHom2_vcomp
        · exact isEqToHom2_psNat_eq _ _
        · apply isEqToHom2_hcomp
          · exact isEqToHom2_psNat_id _ _
          · apply isEqToHom2_vcomp
            · exact isEqToHom2_psNat_eq _ _
            · apply isEqToHom2_hcomp
              · exact isEqToHom2_psNat_id _ _
              · exact isEqToHom2_psNat_eq _ _
    · apply isEqToHom2_vcomp
      · exact isEqToHom2_psNat_eq _ _
      · apply isEqToHom2_hcomp
        · exact isEqToHom2_whiskerL_compFrom _ _ _
        · apply isEqToHom2_hcomp
          · exact isEqToHom2_psNat_id _ _
          · apply isEqToHom2_vcomp
            · apply isEqToHom2_hcomp
              · exact isEqToHom2_mapCompTo_assoc_inv _ _ _ _
              · exact isEqToHom2_psNat_id _ _
            · apply isEqToHom2_vcomp
              · refine hCast_LR_eq (fun {K₁ K₁' K₂ K₂'} hK₁ hK₂ {X₁ X₂} {u₁} {u₂} {v} {w} {w'} hw m => by cases hK₁; cases hK₂; cases eq_of_heq hw; exact m) ?_ _ _ _ _ _ ?_
                · intro _ _ _ _ _ _ _ _ m; rfl
                · apply isEqToHom2_vcomp
                  · apply isEqToHom2_vcomp
                    · exact isEqToHom2_psNat_eq _ _
                    · apply isEqToHom2_hcomp
                      · exact isEqToHom2_psNat_id _ _
                      · apply isEqToHom2_vcomp
                        · exact isEqToHom2_psNat_eq _ _
                        · apply isEqToHom2_whiskerL
                          apply isEqToHom2_vcomp
                          · exact isEqToHom2_psNat_eq _ _
                          · apply isEqToHom2_vcomp
                            · apply isEqToHom2_hcomp
                              · exact isEqToHom2_mapComp_to_from_inv _ _ _
                              · exact isEqToHom2_psNat_id _ _
                            · exact isEqToHom2_psNat_eq _ _
                  · apply isEqToHom2_vcomp
                    · apply isEqToHom2_hcomp
                      · exact isEqToHom2_psNat_id _ _
                      · exact isEqToHom2_psNat_eq _ _
                    · apply isEqToHom2_vcomp
                      · exact isEqToHom2_psNat_eq _ _
                      · apply isEqToHom2_vcomp
                        · apply isEqToHom2_hcomp
                          · exact isEqToHom2_whiskerL_compTo_inv _ _ _
                          · exact isEqToHom2_psNat_id _ _
                        · exact isEqToHom2_psNat_eq _ _
              · apply isEqToHom2_hcomp
                · exact isEqToHom2_psNat_id _ _
                · exact isEqToHom2_mapCompTo_assoc _ _ _ _
  · -- step2
    let rhs2 : (strictifyBicat C).Hom2
        (.cons ((gpsNatCompSrc T z'' z' z a b f k' k).app x) .nil)
        (.cons ((gpsCompL T z'' a b f).mapHom ((gpsCompRComp T z'' z' z a k' k).app x))
          (.cons ((gpsAssocPsNat T z'' z' a b f k').app (T.comp₁ x k))
            (.cons ((gpsCompR T z'' z' b k').mapHom ((gpsAssocPsNat T z' z a b f k).app x)) .nil))) :=
      C.vcomp
        (C.hcomp (C.id₂ ((gpsCompL T z'' a b f).mapHom ((gpsCompRComp T z'' z' z a k' k).app x)))
          (C.assocHom ((gpsAssocPsNat T z'' z' a b f k').app (T.comp₁ x k))
            ((gpsCompR T z'' z' b k').mapHom ((gpsAssocPsNat T z' z a b f k).app x)) (C.id₁ _)))
        (C.vcomp (C.assocHom ((gpsCompL T z'' a b f).mapHom ((gpsCompRComp T z'' z' z a k' k).app x))
            (C.comp₁ ((gpsAssocPsNat T z'' z' a b f k').app (T.comp₁ x k))
              ((gpsCompR T z'' z' b k').mapHom ((gpsAssocPsNat T z' z a b f k).app x))) (C.id₁ _))
          (C.hcomp (T.pentInv f x k k') (C.id₂ (C.id₁ _))))
    show _ = rhs2
    apply s2_vcomp_left_isEq (B := strictifyBicat C) (v1 := rhs2)
    · exact isEqToHom2_psNat_eq _ _
    · refine s2_hcomp_nil_left_eq C ?_
      apply s2_vcomp_left_isEq (B := strictifyBicat C) (v1 := rhs2)
      · apply isEqToHom2_hcomp
        · exact isEqToHom2_psNat_id _ _
        · exact isEqToHom2_psNat_eq _ _
      · apply s2_vcomp_left_isEq (B := strictifyBicat C) (v1 := rhs2)
        · exact isEqToHom2_psNat_eq _ _
        · refine s2_hcomp_nil_right_12_eq C ?_
          exact congrArg (fun m => C.vcomp m _) (s2_hcomp_id_single_assoc C _ _ _)
        · intro h; cases h; exact C.id_vcomp _
      · intro h; cases h; exact C.id_vcomp _
    · intro h; cases h; exact C.id_vcomp _
  · -- step1
    let rhs1 : (strictifyBicat C).Hom2
        (.cons ((gpsAssocPsNat T z'' z a b f (T.comp₁ k k')).app x)
          (.cons ((gpsCompRComp T z'' z' z b k' k).app (T.comp₁ f x)) .nil))
        (.cons ((gpsNatCompSrc T z'' z' z a b f k' k).app x) .nil) :=
      C.assocInv
        ((gpsAssocPsNat T z'' z a b f (T.comp₁ k k')).app x)
        ((gpsCompRComp T z'' z' z b k' k).app (T.comp₁ f x)) (C.id₁ _)
    show _ = rhs1
    apply s2_vcomp_right_isEq (B := strictifyBicat C) (v2 := rhs1)
    · refine s2_hcomp_nil_left_eq C ?_
      apply s2_vcomp_left_isEq (B := strictifyBicat C) (v1 := rhs1)
      · exact isEqToHom2_psNat_eq _ _
      · refine s2_hcomp_nil_right_21_eq C ?_
        apply s2_vcomp_right_isEq (B := strictifyBicat C) (v2 := rhs1)
        · exact s2_hcomp_nil_right_21_eq C (strictifyPsNat_vcomp_to_app _ _ _)
        · apply isEqToHom2_vcomp
          · exact isEqToHom2_psNat_eq _ _
          · apply isEqToHom2_vcomp
            · apply isEqToHom2_hcomp
              · exact isEqToHom2_psNat_id _ _
              · exact isEqToHom2_whiskerR_compTo_inv _ _ _
            · exact isEqToHom2_psNat_eq _ _
        · intro h; cases h; exact C.vcomp_id _
      · intro h; cases h; exact C.id_vcomp _
    · apply isEqToHom2_vcomp
      · apply isEqToHom2_hcomp
        · exact isEqToHom2_psNat_id _ _
        · exact isEqToHom2_psNat_eq _ _
      · apply isEqToHom2_vcomp
        · exact isEqToHom2_psNat_eq _ _
        · apply isEqToHom2_hcomp
          · exact isEqToHom2_psNat_id _ _
          · exact isEqToHom2_psNat_eq _ _
    · intro h; cases h; exact C.vcomp_id _
  · intro h34 h23
    have e34 : h34 = rfl := rfl
    have e23 : h23 = rfl := rfl
    rw [e34, e23]
    refine (C.id_vcomp _).trans ((C.id_vcomp _).trans ?_)
    exact (C.vcomp_assoc _ _ _).trans
      ((congrArg (C.vcomp _) (C.vcomp_assoc _ _ _)).trans (lift23_eq_assoc C (T.pentInv f x k k')))

end Y2NatComp

end Yoneda2And3

end TriDHTT
