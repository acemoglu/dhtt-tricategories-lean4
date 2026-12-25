/-
  TriDHTT — GPS Tricategory Strictification Final Assembly (`gpsNatCompPred` & `TriDHTT.st`)
  Constructs:
  - Section 1: Pseudofunctor composition associativity (`psfun_comp_assoc`) and
    3-fold `strictifyMapCompTo` associativity (`strictifyMapCompTo_assoc`).
  - Section 2: Right-composition associator pseudonatural transformation `gpsCompRComp`
    and its strictified version `gpsCompRCompStrict`.
  - Section 3: Pentagonator modification `gpsNatCompMod` (from `T.pentInv` and `T.pent_nat`),
    `gpsNatCompSpec`, `gpsNatCompPhi_y1`, `gpsNatCompPhiPath`, `gpsNatCompPhiPath_append`.
  - Section 4: `gpsNatCompPred : GraySub2Pred (gpsRawGray T)` and the strictified
    Gray-category `st (T : GPSTricategory) : GrayCategory`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free, strictly `Type 0`).
-/
import TriDHTT.Coherence.GPSStrictifySt

set_option autoImplicit false

namespace TriDHTT

/-! ### Section 1: Pseudofunctor Associativity & Strictification Bridges -/

section PsFunAssocAndTransport

/-- Strict equality `(H.comp G).comp F = H.comp (G.comp F)` of pseudofunctors. -/
theorem psfun_comp_assoc {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  have hCH : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b),
      ((H.comp G).comp F).mapCompHom g f = (H.comp (G.comp F)).mapCompHom g f := fun g f => by
    dsimp only [Pseudofunctor.comp]
    rw [H.map_vcomp, D.vcomp_assoc]
  have hCI : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b),
      ((H.comp G).comp F).mapCompInv g f = (H.comp (G.comp F)).mapCompInv g f := fun g f => by
    dsimp only [Pseudofunctor.comp]
    rw [H.map_vcomp, ← D.vcomp_assoc]
  have hIH : ∀ (a : A.Obj),
      ((H.comp G).comp F).mapIdHom a = (H.comp (G.comp F)).mapIdHom a := fun a => by
    dsimp only [Pseudofunctor.comp]
    rw [H.map_vcomp, D.vcomp_assoc]
  have hII : ∀ (a : A.Obj),
      ((H.comp G).comp F).mapIdInv a = (H.comp (G.comp F)).mapIdInv a := fun a => by
    dsimp only [Pseudofunctor.comp]
    rw [H.map_vcomp, ← D.vcomp_assoc]
  have hExt : ∀ (P Q : Pseudofunctor A D),
      P.mapObj = Q.mapObj →
      (∀ {a b : A.Obj} (f : A.Hom a b), HEq (P.mapHom f) (Q.mapHom f)) →
      (∀ {a b : A.Obj} {f g : A.Hom a b} (α : A.Hom2 f g), HEq (P.mapHom2 α) (Q.mapHom2 α)) →
      (∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b), HEq (P.mapCompHom g f) (Q.mapCompHom g f)) →
      (∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b), HEq (P.mapCompInv g f) (Q.mapCompInv g f)) →
      (∀ (a : A.Obj), HEq (P.mapIdHom a) (Q.mapIdHom a)) →
      (∀ (a : A.Obj), HEq (P.mapIdInv a) (Q.mapIdInv a)) →
      P = Q := by
    intro P Q hObj hHom hHom2 hC1 hC2 hI1 hI2
    cases P with | mk o1 h1 h2_1 _ _ c1 ci1 _ _ _ i1 ii1 _ _ _ _ _ =>
    cases Q with | mk o2 h2 h2_2 _ _ c2 ci2 _ _ _ i2 ii2 _ _ _ _ _ =>
    dsimp only at hObj hHom hHom2 hC1 hC2 hI1 hI2
    subst hObj
    have hHomEq : @h1 = @h2 := funext fun _ => funext fun _ => funext fun f => eq_of_heq (hHom f)
    subst hHomEq
    have hHom2Eq : @h2_1 = @h2_2 :=
      funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun α => eq_of_heq (hHom2 α)
    subst hHom2Eq
    have hC1Eq : @c1 = @c2 :=
      funext fun _ => funext fun _ => funext fun _ => funext fun g => funext fun f => eq_of_heq (hC1 g f)
    have hC2Eq : @ci1 = @ci2 :=
      funext fun _ => funext fun _ => funext fun _ => funext fun g => funext fun f => eq_of_heq (hC2 g f)
    have hI1Eq : @i1 = @i2 := funext fun a => eq_of_heq (hI1 a)
    have hI2Eq : @ii1 = @ii2 := funext fun a => eq_of_heq (hI2 a)
    subst hC1Eq; subst hC2Eq; subst hI1Eq; subst hI2Eq
    rfl
  exact hExt _ _ rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)
    (fun g f => heq_of_eq (hCH g f)) (fun g f => heq_of_eq (hCI g f))
    (fun a => heq_of_eq (hIH a)) (fun a => heq_of_eq (hII a))

/-- Inverse of `strictifyMapComp_to_from` (`id ⇛ to • from`). -/
def strictifyMapComp_to_from_inv {A B C : Bicategory}
    (Q : Pseudofunctor B C) (P : Pseudofunctor A B) :
    Strict2Mod
      (Strict2PsNat.id (strictifyMap (Q.comp P)))
      ((strictifyMapCompTo Q P).vcomp (strictifyMapCompFrom Q P)) :=
  Strict2Mod.inv (strictifyMapComp_to_from Q P)
    (fun x => C.id₂ (C.id₁ (Q.mapObj (P.mapObj x))))
    (fun _ => C.id_vcomp _)
    (fun _ => C.id_vcomp _)

/-- `strictifyPsNat` commutes with left-whiskering and `strictifyMapCompTo` (inverted direction). -/
def strictifyPsNat_whiskerL_compTo_inv {A B C : Bicategory}
    (Q : Pseudofunctor B C) {P₁ P₂ : Pseudofunctor A B} (α : PseudonaturalTrans P₁ P₂) :
    Strict2Mod
      ((strictifyPsNat (psNatWhiskerL Q α)).vcomp (strictifyMapCompTo Q P₁))
      ((strictifyMapCompTo Q P₂).vcomp ((strictifyPsNat α).whiskerL (strictifyMap Q))) :=
  let P := PsNat2Cat (strictifyBicat A) (strictifyBicat C)
  let sQ := strictifyMap Q
  let sα := strictifyPsNat α
  let sW := strictifyPsNat (psNatWhiskerL Q α)
  let cTo₁ := strictifyMapCompTo Q P₁
  let cTo₂ := strictifyMapCompTo Q P₂
  let cFrom₁ := strictifyMapCompFrom Q P₁
  let cFrom₂ := strictifyMapCompFrom Q P₂
  let s1 : P.Hom2 (sW.vcomp cTo₁) ((cTo₂.vcomp cFrom₂).vcomp (sW.vcomp cTo₁)) :=
    P.vcomp (P.hcomp (strictifyMapComp_to_from_inv Q P₂) (P.id₂ (sW.vcomp cTo₁)))
      (P.eqToHom₂ (P.id_comp₁ (sW.vcomp cTo₁)).symm)
  let s2 : P.Hom2 ((cTo₂.vcomp cFrom₂).vcomp (sW.vcomp cTo₁))
                  (cTo₂.vcomp (((sα.whiskerL sQ).vcomp cFrom₁).vcomp cTo₁)) :=
    P.vcomp (P.hcomp (P.id₂ cTo₂) (P.hcomp (strictifyPsNat_whiskerL_compFrom Q α) (P.id₂ cTo₁)))
      (P.vcomp (P.hcomp (P.id₂ cTo₂) (P.eqToHom₂ (P.assoc₁ cFrom₂ sW cTo₁).symm))
        (P.eqToHom₂ (P.assoc₁ cTo₂ cFrom₂ (sW.vcomp cTo₁))))
  let s3 : P.Hom2 (cTo₂.vcomp (((sα.whiskerL sQ).vcomp cFrom₁).vcomp cTo₁))
                  (cTo₂.vcomp (sα.whiskerL sQ)) :=
    P.hcomp (P.id₂ cTo₂)
      (P.vcomp (P.eqToHom₂ (P.comp₁_id (sα.whiskerL sQ)))
        (P.vcomp (P.hcomp (P.id₂ (sα.whiskerL sQ)) (strictifyMapComp_from_to Q P₁))
          (P.eqToHom₂ (P.assoc₁ (sα.whiskerL sQ) cFrom₁ cTo₁))))
  P.vcomp s3 (P.vcomp s2 s1)

private theorem eq_of_heq_hom2 {D : Bicategory} {u v : D.Obj}
    {f₁ g₁ f₂ g₂ : D.Hom u v} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α : D.Hom2 f₁ g₁} {β : D.Hom2 f₂ g₂} (h : HEq α β) :
    α = D.vcomp (eqToHom2B D hg.symm) (D.vcomp β (eqToHom2B D hf)) := by
  cases hf; cases hg; cases eq_of_heq h
  simp only [eqToHom2B_refl, D.id_vcomp, D.vcomp_id]

private theorem path_map_comp_assoc {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    p.map ((H.comp G).comp F) = p.map (H.comp (G.comp F)) := by
  induction p with
  | nil => rfl
  | cons f q ih => exact congrArg (BicatPath1.cons _) ih

private theorem evalMapInv_heq {A D : Bicategory} {K₁ K₂ : Pseudofunctor A D}
    (h : K₁ = K₂) {x y : A.Obj} (p : BicatPath1 A x y) :
    HEq (evalMapInv K₁ p) (evalMapInv K₂ p) := by
  cases h; exact HEq.rfl

/-- 3-fold `compEvalHom` associativity in `D`. -/
private theorem compEvalHom_assoc {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    D.vcomp (compEvalHom (H.comp G) F p) (compEvalHom H G (p.map F)) =
    D.vcomp (eqToHom2B D (congrArg BicatPath1.eval₁ (path_map_comp_assoc H G F p)).symm)
      (D.vcomp (compEvalHom H (G.comp F) p)
        (D.vcomp (evalMapInv H (p.map (G.comp F)))
          (D.vcomp (H.mapHom2 (compEvalHom G F p)) (evalMapHom H ((p.map F).map G))))) := by
  unfold compEvalHom
  dsimp only [Pseudofunctor.comp]
  simp only [D.vcomp_assoc]
  rw [← D.vcomp_assoc (evalMapHom (H.comp G) (p.map F)) (evalMapInv (H.comp G) (p.map F)),
      evalMap_hom_inv (H.comp G) (p.map F), D.id_vcomp]
  rw [← D.vcomp_assoc (evalMapHom H (p.map (G.comp F))) (evalMapInv H (p.map (G.comp F))),
      evalMap_hom_inv H (p.map (G.comp F)), D.id_vcomp]
  rw [H.map_vcomp, H.map_vcomp]
  simp only [D.vcomp_assoc]
  rw [← D.vcomp_assoc (H.mapHom2 (evalMapHom (G.comp F) p)) (H.mapHom2 (evalMapInv (G.comp F) p)),
      ← H.map_vcomp, evalMap_hom_inv (G.comp F) p, H.map_id₂, D.id_vcomp]
  have hE := eq_of_heq_hom2 rfl (congrArg BicatPath1.eval₁ (path_map_comp_assoc H G F p))
    (evalMapInv_heq (psfun_comp_assoc H G F) p)
  rw [hE]
  simp only [eqToHom2B_refl, D.vcomp_id, D.vcomp_assoc]

private theorem eqToHom2B_vcomp_mid_id (D : Bicategory) {u v : D.Obj}
    {f g h : D.Hom u v} (β : D.Hom2 g h) (α : D.Hom2 f g) (e : g = g) :
    D.vcomp β (D.vcomp (eqToHom2B D e) α) = D.vcomp β α := by
  cases e; rw [eqToHom2B_refl, D.id_vcomp]

private theorem eqToHom2B_bracket2_eq (D : Bicategory) {u v : D.Obj}
    {f g₁ g₂ h₁ h₂ a b c d : D.Hom u v} (hg : g₁ = g₂)
    (α : D.Hom2 f g₁) (β : D.Hom2 f g₂)
    (hαβ : α = D.vcomp (eqToHom2B D hg.symm) β)
    (e1 : g₂ = a) (e2 : a = h₂) (e3 : b = f) (e4 : c = b) (e5 : h₁ = c)
    (d1 : g₁ = d) (d2 : d = h₂) (d3 : h₁ = f) :
    D.vcomp (D.vcomp (eqToHom2B D e2) (D.vcomp (D.vcomp (eqToHom2B D e1) (D.vcomp β (eqToHom2B D e3))) (eqToHom2B D e4))) (eqToHom2B D e5) =
    D.vcomp (eqToHom2B D d2) (D.vcomp (eqToHom2B D d1) (D.vcomp α (eqToHom2B D d3))) := by
  cases hg; cases e1; cases e2; cases e3; cases e4; cases e5; cases d1
  simp only [eqToHom2B_refl, D.id_vcomp, D.vcomp_id] at hαβ ⊢
  exact hαβ.symm

private theorem eqToHom2B_vcomp_left' (C : Bicategory) {x y : C.Obj} {f g h : C.Hom x y}
    (h1 : g = h) (h2 : f = g) :
    C.vcomp (eqToHom2B C h1) (eqToHom2B C h2) = eqToHom2B C (h2.trans h1) := by
  cases h1; cases h2; exact C.id_vcomp _

private theorem eqToHom2B_vcomp_assoc' (C : Bicategory) {x y : C.Obj} {f g h k : C.Hom x y}
    (h1 : h = k) (h2 : g = h) (α : C.Hom2 f g) :
    C.vcomp (eqToHom2B C h1) (C.vcomp (eqToHom2B C h2) α) = C.vcomp (eqToHom2B C (h2.trans h1)) α := by
  cases h1; cases h2; exact (C.id_vcomp _).symm ▸ rfl

private theorem strictifyBicat_hcomp_id_left' (C : Bicategory) {x y : C.Obj}
    {p₁ p₂ : BicatPath1 C x y} (α : (strictifyBicat C).Hom2 p₁ p₂) :
    C.vcomp (BicatPath1.evalCompHom C (.nil : BicatPath1 C y y) p₂)
      (C.vcomp (C.hcomp (C.id₂ BicatPath1.nil.eval₁) α) (BicatPath1.evalCompInv C (.nil : BicatPath1 C y y) p₁)) = α := by
  change C.vcomp (C.leftUnitorHom p₂.eval₁)
    (C.vcomp (C.hcomp (C.id₂ (C.id₁ y)) α) (C.leftUnitorInv p₁.eval₁)) = α
  rw [← C.vcomp_assoc, ← C.leftUnitor_natural α, C.vcomp_assoc, C.leftUnitor_hom_inv, C.vcomp_id]

private theorem strictifyBicat_hcomp_id_right_nil' (C : Bicategory) {x y : C.Obj}
    {q₁ q₂ : BicatPath1 C x y} (β : (strictifyBicat C).Hom2 q₁ q₂) :
    C.vcomp (BicatPath1.evalCompHom C q₂ (.nil : BicatPath1 C x x))
      (C.vcomp (C.hcomp β (C.id₂ BicatPath1.nil.eval₁)) (BicatPath1.evalCompInv C q₁ (.nil : BicatPath1 C x x))) =
    C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q₂).symm))
      (C.vcomp β (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q₁)))) := by
  have hsymm : ∀ {u v : C.Obj} {f g : C.Hom u v} (hf : f = g),
      C.vcomp (eqToHom2B C hf.symm) (eqToHom2B C hf) = C.id₂ f := by
    intro u v f g hf; cases hf; exact C.id_vcomp _
  have h : ∀ (q : BicatPath1 C x y),
      BicatPath1.evalCompHom C q (.nil : BicatPath1 C x x) =
      C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm))
        (C.rightUnitorHom q.eval₁) := by
    intro q
    have hr := evalComp_rightUnit C q
    have h1 := congrArg (fun m => C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm)) m) hr
    rw [← C.vcomp_assoc, hsymm, C.id_vcomp] at h1
    exact h1
  have hinv : ∀ (q : BicatPath1 C x y),
      BicatPath1.evalCompInv C q (.nil : BicatPath1 C x x) =
      C.vcomp (C.rightUnitorInv q.eval₁)
        (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q))) := by
    intro q
    have h1 := BicatPath1.evalComp_inv_hom C q (.nil : BicatPath1 C x x)
    rw [h q] at h1
    have h2 := congrArg (fun m => C.vcomp m (C.vcomp (C.rightUnitorInv q.eval₁)
      (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q))))) h1
    simp only [C.vcomp_assoc] at h2
    rw [C.id_vcomp] at h2
    have h3 : C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q).symm))
        (C.vcomp (C.rightUnitorHom q.eval₁)
          (C.vcomp (C.rightUnitorInv q.eval₁) (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil q))))) =
        C.id₂ (q.append .nil).eval₁ := by
      rw [← C.vcomp_assoc (C.rightUnitorHom _), C.rightUnitor_hom_inv, C.id_vcomp]
      exact hsymm _
    rw [h3, C.vcomp_id] at h2
    exact h2
  change C.vcomp (BicatPath1.evalCompHom C q₂ .nil)
    (C.vcomp (C.hcomp β (C.id₂ (C.id₁ x))) (BicatPath1.evalCompInv C q₁ .nil)) = _
  rw [h q₂, hinv q₁]
  simp only [C.vcomp_assoc]
  congr 1
  rw [← C.vcomp_assoc (C.rightUnitorHom q₂.eval₁), ← C.rightUnitor_natural β,
      C.vcomp_assoc, ← C.vcomp_assoc (C.rightUnitorHom q₁.eval₁), C.rightUnitor_hom_inv, C.id_vcomp]

private theorem s2_cast_app_nil {A D : Bicategory}
    {S : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
    {K₁ K₂ : Pseudofunctor A D} (h : K₁ = K₂)
    (η : Strict2PsNat S (strictifyMap K₂)) (x : A.Obj)
    (hS : S.mapObj x = K₂.mapObj x)
    (hApp : η.app x = (hS.symm ▸ (.nil : BicatPath1 D (S.mapObj x) (S.mapObj x)))) :
    ((congrArg strictifyMap h).symm ▸ η : Strict2PsNat S (strictifyMap K₁)).app x =
      ((hS.trans (congrArg (fun (K : Pseudofunctor A D) => K.mapObj x) h).symm).symm ▸
        (.nil : BicatPath1 D (S.mapObj x) (S.mapObj x))) := by
  cases h; exact hApp

private theorem cast_strictifyMap_natHom {A D : Bicategory}
    {S : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
    {K₁ K₂ : Pseudofunctor A D} (h : K₁ = K₂)
    (η : Strict2PsNat S (strictifyMap K₂))
    {x y : A.Obj} (p : BicatPath1 A x y) :
    HEq (((congrArg strictifyMap h).symm ▸ η : Strict2PsNat S (strictifyMap K₁)).natHom p) (η.natHom p) := by
  cases h; exact HEq.rfl

private theorem eqToHom2B_whiskerR_norm (D : Bicategory) {u v : D.Obj}
    {f g h a b c d : D.Hom u v} (α : D.Hom2 g h) (β : D.Hom2 f g)
    (e1 : a = b) (e2 : h = a) (e3 : c = g) (e4 : g = c) (e5 : d = f)
    (e6 : h = b) (e7 : d = f) :
    D.vcomp (eqToHom2B D e1) (D.vcomp (eqToHom2B D e2) (D.vcomp α (D.vcomp (eqToHom2B D e3) (D.vcomp (eqToHom2B D e4) (D.vcomp β (eqToHom2B D e5)))))) =
    D.vcomp (eqToHom2B D e6) (D.vcomp α (D.vcomp β (eqToHom2B D e7))) := by
  cases e1; cases e2; cases e3; cases e5
  simp only [eqToHom2B_refl, D.id_vcomp, D.vcomp_id]

private theorem eqToHom2B_whiskerL_norm (D : Bicategory) {u v : D.Obj}
    {f1 f2 f3 f4 f5 a b c d : D.Hom u v}
    (α : D.Hom2 f4 f5) (β : D.Hom2 f3 f4) (γ : D.Hom2 f2 f3) (δ : D.Hom2 f1 f2)
    (e1 : a = b) (e2 : f5 = a) (e3 : f4 = f4) (e4 : c = f1) (e5 : d = c)
    (e6 : f5 = b) (e7 : d = f1) :
    D.vcomp (eqToHom2B D e1) (D.vcomp (eqToHom2B D e2) (D.vcomp α (D.vcomp (eqToHom2B D e3) (D.vcomp β (D.vcomp γ (D.vcomp δ (D.vcomp (eqToHom2B D e4) (eqToHom2B D e5)))))))) =
    D.vcomp (eqToHom2B D e6) (D.vcomp α (D.vcomp β (D.vcomp γ (D.vcomp δ (eqToHom2B D e7))))) := by
  cases e1; cases e2; cases e3; cases e4; cases e5
  simp only [eqToHom2B_refl, D.id_vcomp, D.vcomp_id]

private theorem strictifyMapCompTo_vcomp_whiskerR_natHom {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    ((strictifyMapCompTo (H.comp G) F).vcomp ((strictifyMapCompTo H G).whiskerR (strictifyMap F))).natHom p =
    D.vcomp (eqToHom2B D (congrArg BicatPath1.eval₁
      (BicatPath1.append_nil (p.map ((H.comp G).comp F))).symm))
      (D.vcomp (D.vcomp (compEvalHom (H.comp G) F p) (compEvalHom H G (p.map F)))
        (eqToHom2B D rfl)) := by
  dsimp only [Strict2PsNat.vcomp, Strict2PsNat.whiskerR, strictifyMapCompTo, strictifyMap, Strict2Functor.comp]
  erw [strictifyBicat_hcomp_id_right_nil' D, strictifyBicat_hcomp_id_left' D]
  simp only [strictifyBicat_eqToHom₂', D.vcomp_assoc]
  rw [eqToHom2B_vcomp_assoc' D, eqToHom2B_vcomp_assoc' D]
  exact eqToHom2B_whiskerR_norm D (compEvalHom (H.comp G) F p) (compEvalHom H G (p.map F)) _ _ _ _ _ _ _

private theorem strictifyMapCompTo_vcomp_whiskerL_natHom {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B)
    {x y : A.Obj} (p : BicatPath1 A x y) :
    ((strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL (strictifyMap H))).natHom p =
    D.vcomp (eqToHom2B D (congrArg BicatPath1.eval₁
      (BicatPath1.append_nil (p.map (H.comp (G.comp F)))).symm))
      (D.vcomp (D.vcomp (compEvalHom H (G.comp F) p)
        (D.vcomp (evalMapInv H (p.map (G.comp F)))
          (D.vcomp (H.mapHom2 (compEvalHom G F p)) (evalMapHom H ((p.map F).map G)))))
        (eqToHom2B D rfl)) := by
  dsimp only [Strict2PsNat.vcomp, Strict2PsNat.whiskerL, strictifyMapCompTo, strictifyMap, Strict2Functor.comp]
  erw [strictifyBicat_hcomp_id_right_nil' D, strictifyBicat_hcomp_id_left' D]
  simp only [strictifyBicat_eqToHom₂']
  have hMapH :
      (strictifyMap H).mapHom2 (C.vcomp (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (G.comp F))).symm)) (compEvalHom G F p)) =
      D.vcomp (eqToHom2B D (congrArg BicatPath1.eval₁ (congrArg (fun r => r.map H) (BicatPath1.append_nil (p.map (G.comp F))).symm)))
        (D.vcomp (evalMapInv H (p.map (G.comp F)))
          (D.vcomp (H.mapHom2 (compEvalHom G F p)) (evalMapHom H ((p.map F).map G)))) := by
    have h1 := (strictifyMap H).map_vcomp
      (eqToHom2B C (congrArg BicatPath1.eval₁ (BicatPath1.append_nil (p.map (G.comp F))).symm))
      (compEvalHom G F p)
    have h2 := (strictifyMap H).map_eqToHom₂ (BicatPath1.append_nil (p.map (G.comp F))).symm
    rw [strictifyBicat_eqToHom₂' C, strictifyBicat_eqToHom₂' D] at h2
    rw [h1, h2]; rfl
  dsimp only [strictifyMap] at hMapH
  rw [hMapH]
  simp only [D.vcomp_assoc]
  rw [eqToHom2B_vcomp_assoc' D, eqToHom2B_vcomp_assoc' D, eqToHom2B_vcomp_assoc' D, eqToHom2B_vcomp_assoc' D]
  exact eqToHom2B_whiskerL_norm D (compEvalHom H (G.comp F) p)
    (evalMapInv H (p.map (G.comp F))) (H.mapHom2 (compEvalHom G F p)) (evalMapHom H ((p.map F).map G))
    _ _ _ _ _ _ _

/-- Associativity modification for 3-fold `strictifyMapCompTo`. -/
def strictifyMapCompTo_assoc {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B) :
    Strict2Mod
      ((strictifyMapCompTo (H.comp G) F).vcomp ((strictifyMapCompTo H G).whiskerR (strictifyMap F)))
      ((congrArg strictifyMap (psfun_comp_assoc H G F)).symm ▸
        ((strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL (strictifyMap H)))) where
  app x := (strictifyBicat D).eqToHom₂
    (s2_cast_app_nil (psfun_comp_assoc H G F)
      ((strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL (strictifyMap H))) x rfl rfl).symm
  naturality {x y} p := by
    let η := (strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL (strictifyMap H))
    let η' : Strict2PsNat ((strictifyMap H).comp ((strictifyMap G).comp (strictifyMap F)))
        (strictifyMap ((H.comp G).comp F)) := (congrArg strictifyMap (psfun_comp_assoc H G F)).symm ▸ η
    have hAppX : η'.app x = .nil := s2_cast_app_nil (psfun_comp_assoc H G F) η x rfl rfl
    have hAppY : η'.app y = .nil := s2_cast_app_nil (psfun_comp_assoc H G F) η y rfl rfl
    have hNH : η'.natHom p =
        D.vcomp (eqToHom2B D (congrArg BicatPath1.eval₁
            (congr (congrArg BicatPath1.append (path_map_comp_assoc H G F p)) hAppX)).symm)
          (D.vcomp (η.natHom p) (eqToHom2B D (congrArg BicatPath1.eval₁
            (congrArg (fun r => r.append (((p.map F).map G).map H)) hAppY)))) :=
      eq_of_heq_hom2
        (congrArg BicatPath1.eval₁ (congrArg (fun r => r.append (((p.map F).map G).map H)) hAppY))
        (congrArg BicatPath1.eval₁ (congr (congrArg BicatPath1.append (path_map_comp_assoc H G F p)) hAppX))
        (cast_strictifyMap_natHom (psfun_comp_assoc H G F) η p)
    change (strictifyBicat D).vcomp (η'.natHom p)
        ((strictifyBicat D).hcomp ((strictifyBicat D).eqToHom₂ hAppY.symm) ((strictifyBicat D).id₂ (((p.map F).map G).map H))) =
      (strictifyBicat D).vcomp
        ((strictifyBicat D).hcomp ((strictifyBicat D).id₂ (p.map ((H.comp G).comp F))) ((strictifyBicat D).eqToHom₂ hAppX.symm))
        (((strictifyMapCompTo (H.comp G) F).vcomp ((strictifyMapCompTo H G).whiskerR (strictifyMap F))).natHom p)
    erw [s2_hcomp_eqToHom₂_id (strictifyBicat D), s2_hcomp_id_eqToHom₂ (strictifyBicat D)]
    rw [hNH, strictifyMapCompTo_vcomp_whiskerL_natHom H G F p, strictifyMapCompTo_vcomp_whiskerR_natHom H G F p]
    simp only [strictifyBicat_eqToHom₂']
    exact eqToHom2B_bracket2_eq D (congrArg BicatPath1.eval₁ (path_map_comp_assoc H G F p))
      _ _ (compEvalHom_assoc H G F p) _ _ _ _ _ _ _ _

/-- Inverse of `strictifyMapCompTo_assoc`. -/
def strictifyMapCompTo_assoc_inv {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B) :
    Strict2Mod
      ((congrArg strictifyMap (psfun_comp_assoc H G F)).symm ▸
        ((strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL (strictifyMap H))))
      ((strictifyMapCompTo (H.comp G) F).vcomp ((strictifyMapCompTo H G).whiskerR (strictifyMap F))) :=
  Strict2Mod.inv (strictifyMapCompTo_assoc H G F)
    (fun x => (strictifyBicat D).eqToHom₂
      (s2_cast_app_nil (psfun_comp_assoc H G F)
        ((strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL (strictifyMap H))) x rfl rfl))
    (fun _ => s2_eqToHom₂_symm_left (strictifyBicat D) _)
    (fun _ => s2_eqToHom₂_symm_right (strictifyBicat D) _)

end PsFunAssocAndTransport

/-! ### Section 2: Right-Composition Associator (`gpsCompRComp` & `gpsCompRCompStrict`) -/

section GPSCompRComp

/-- Double right-currying `x ↦ ((x, k), k')` into `((T.hom z c × T.hom z' z) × T.hom z'' z')`. -/
def gpsFixKK' (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    Pseudofunctor (T.hom z c) (((T.hom z c).prod (T.hom z' z)).prod (T.hom z'' z')) :=
  Pseudofunctor.comp
    (Pseudofunctor.fixRight ((T.hom z c).prod (T.hom z' z)) (T.hom z'' z') k')
    (Pseudofunctor.fixRight (T.hom z c) (T.hom z' z) k)

/-- Left-side `mapIdHom` equality for `gpsCompRComp`. -/
private theorem gpsCompRCompL_mapIdHom (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) (x : T.Hom₁ z c) :
    (((T.comp z'' z' c).comp ((T.comp z' z c).prod (Pseudofunctor.id (T.hom z'' z')))).comp
      (gpsFixKK' T z'' z' z c k' k)).mapIdHom x =
    ((gpsCompR T z'' z' c k').comp (gpsCompR T z' z c k)).mapIdHom x := by
  dsimp only [gpsCompR, gpsFixKK', Pseudofunctor.comp, Pseudofunctor.fixRight,
    Pseudofunctor.prod, Pseudofunctor.id]
  rw [(T.comp z'' z' c).map_id₂, (T.hom z'' c).id_vcomp]
  rw [← (T.hom z'' c).vcomp_assoc, ← (T.comp z'' z' c).map_vcomp]
  congr 1; congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]; rw [(T.hom z c).id_vcomp, (T.hom z' z).id_vcomp]
  · dsimp only [Bicategory.prod]; rw [(T.hom z'' z').id_vcomp, (T.hom z'' z').id_vcomp]

/-- Left-side `mapCompHom` equality for `gpsCompRComp`. -/
private theorem gpsCompRCompL_mapCompHom (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {x y w : T.Hom₁ z c} (γ : T.Hom₂ y w) (β : T.Hom₂ x y) :
    (((T.comp z'' z' c).comp ((T.comp z' z c).prod (Pseudofunctor.id (T.hom z'' z')))).comp
      (gpsFixKK' T z'' z' z c k' k)).mapCompHom γ β =
    ((gpsCompR T z'' z' c k').comp (gpsCompR T z' z c k)).mapCompHom γ β := by
  dsimp only [gpsCompR, gpsFixKK', Pseudofunctor.comp, Pseudofunctor.fixRight,
    Pseudofunctor.prod, Pseudofunctor.id]
  rw [← (T.hom z'' c).vcomp_assoc, ← (T.comp z'' z' c).map_vcomp,
      ← (T.hom z'' c).vcomp_assoc, ← (T.comp z'' z' c).map_vcomp]
  congr 1; congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom z c).id_vcomp, (T.hom z' z).vcomp_id, (T.hom z' c).vcomp_id]
  · dsimp only [Bicategory.prod]
    rw [(T.hom z'' z').id_vcomp, (T.hom z'' z').vcomp_id]

/-- Right-side `mId` 2-cell bridging `gpsCompR (k ⊗ k')` and `G_assoc ∘ gpsFixKK'`. -/
private def gpsCompRComp_mId (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z c} (β : T.Hom₂ x y) :
    T.Hom₃ ((gpsCompR T z'' z c (T.comp₁ k k')).mapHom β)
           ((((T.comp z'' z c).comp (((Pseudofunctor.id (T.hom z c)).prod (T.comp z'' z' z)).comp
             (Pseudofunctor.prodAssoc (T.hom z c) (T.hom z' z) (T.hom z'' z')))).comp
               (gpsFixKK' T z'' z' z c k' k)).mapHom β) :=
  (T.comp z'' z c).mapHom2 ((T.hom z c).id₂ β, (T.comp z'' z' z).mapIdHom (k, k'))

private def gpsCompRComp_mIdInv (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z c} (β : T.Hom₂ x y) :
    T.Hom₃ ((((T.comp z'' z c).comp (((Pseudofunctor.id (T.hom z c)).prod (T.comp z'' z' z)).comp
             (Pseudofunctor.prodAssoc (T.hom z c) (T.hom z' z) (T.hom z'' z')))).comp
               (gpsFixKK' T z'' z' z c k' k)).mapHom β)
           ((gpsCompR T z'' z c (T.comp₁ k k')).mapHom β) :=
  (T.comp z'' z c).mapHom2 ((T.hom z c).id₂ β, (T.comp z'' z' z).mapIdInv (k, k'))

private theorem gpsCompRComp_mId_inv_hom (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) {x y : T.Hom₁ z c} (β : T.Hom₂ x y) :
    (T.hom z'' c).vcomp (gpsCompRComp_mIdInv T z'' z' z c k' k β) (gpsCompRComp_mId T z'' z' z c k' k β) =
      (T.hom z'' c).id₂ _ := by
  dsimp only [gpsCompRComp_mIdInv, gpsCompRComp_mId, gpsCompR, gpsFixKK',
    Pseudofunctor.comp, Pseudofunctor.fixRight, Pseudofunctor.prod, Pseudofunctor.id,
    Pseudofunctor.prodAssoc]
  rw [← (T.comp z'' z c).map_vcomp]
  have hP : (((T.hom z c).prod (T.hom z'' z)).vcomp
      (a := (x, (T.comp z'' z' z).mapObj (k, k'))) (b := (y, (T.comp z'' z' z).mapObj (k, k')))
      (f := (β, (T.hom z'' z).id₁ ((T.comp z'' z' z).mapObj (k, k'))))
      (g := (β, (T.comp z'' z' z).mapHom (((T.hom z' z).prod (T.hom z'' z')).id₁ (k, k'))))
      (h := (β, (T.hom z'' z).id₁ ((T.comp z'' z' z).mapObj (k, k'))))
      ((T.hom z c).id₂ β, (T.comp z'' z' z).mapIdInv (k, k'))
      ((T.hom z c).id₂ β, (T.comp z'' z' z).mapIdHom (k, k'))) =
      ((T.hom z c).prod (T.hom z'' z)).id₂
        (a := (x, (T.comp z'' z' z).mapObj (k, k'))) (b := (y, (T.comp z'' z' z).mapObj (k, k')))
        (β, (T.hom z'' z).id₁ ((T.comp z'' z' z).mapObj (k, k'))) := by
    refine Prod.ext ?_ ?_
    · dsimp only [Bicategory.prod]; exact (T.hom z c).id_vcomp _
    · dsimp only [Bicategory.prod]; exact (T.comp z'' z' z).mapId_inv_hom (k, k')
  rw [hP, (T.comp z'' z c).map_id₂]

private theorem gpsCompRComp_mId_hom_inv (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) {x y : T.Hom₁ z c} (β : T.Hom₂ x y) :
    (T.hom z'' c).vcomp (gpsCompRComp_mId T z'' z' z c k' k β) (gpsCompRComp_mIdInv T z'' z' z c k' k β) =
      (T.hom z'' c).id₂ _ := by
  dsimp only [gpsCompRComp_mIdInv, gpsCompRComp_mId, gpsCompR, gpsFixKK',
    Pseudofunctor.comp, Pseudofunctor.fixRight, Pseudofunctor.prod, Pseudofunctor.id,
    Pseudofunctor.prodAssoc]
  rw [← (T.comp z'' z c).map_vcomp]
  have hP : (((T.hom z c).prod (T.hom z'' z)).vcomp
      (a := (x, (T.comp z'' z' z).mapObj (k, k'))) (b := (y, (T.comp z'' z' z).mapObj (k, k')))
      (f := (β, (T.comp z'' z' z).mapHom (((T.hom z' z).prod (T.hom z'' z')).id₁ (k, k'))))
      (g := (β, (T.hom z'' z).id₁ ((T.comp z'' z' z).mapObj (k, k'))))
      (h := (β, (T.comp z'' z' z).mapHom (((T.hom z' z).prod (T.hom z'' z')).id₁ (k, k'))))
      ((T.hom z c).id₂ β, (T.comp z'' z' z).mapIdHom (k, k'))
      ((T.hom z c).id₂ β, (T.comp z'' z' z).mapIdInv (k, k'))) =
      ((T.hom z c).prod (T.hom z'' z)).id₂
        (a := (x, (T.comp z'' z' z).mapObj (k, k'))) (b := (y, (T.comp z'' z' z).mapObj (k, k')))
        (β, (T.comp z'' z' z).mapHom (((T.hom z' z).prod (T.hom z'' z')).id₁ (k, k'))) := by
    refine Prod.ext ?_ ?_
    · dsimp only [Bicategory.prod]; exact (T.hom z c).id_vcomp _
    · dsimp only [Bicategory.prod]; exact (T.comp z'' z' z).mapId_hom_inv (k, k')
  rw [hP, (T.comp z'' z c).map_id₂]

private theorem gpsCompRComp_mId_comp (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {x y w : T.Hom₁ z c} (γ : T.Hom₂ y w) (β : T.Hom₂ x y) :
    let Q := ((T.comp z'' z c).comp (((Pseudofunctor.id (T.hom z c)).prod (T.comp z'' z' z)).comp
               (Pseudofunctor.prodAssoc (T.hom z c) (T.hom z' z) (T.hom z'' z')))).comp
               (gpsFixKK' T z'' z' z c k' k)
    let Q' := gpsCompR T z'' z c (T.comp₁ k k')
    (T.hom z'' c).vcomp (gpsCompRComp_mId T z'' z' z c k' k ((T.hom z c).comp₁ γ β)) (Q'.mapCompHom γ β) =
    (T.hom z'' c).vcomp (Q.mapCompHom γ β)
      ((T.hom z'' c).hcomp (gpsCompRComp_mId T z'' z' z c k' k γ) (gpsCompRComp_mId T z'' z' z c k' k β)) := by
  intro Q Q'
  dsimp only [Q, Q', gpsCompRComp_mId, gpsCompR, gpsFixKK',
    Pseudofunctor.comp, Pseudofunctor.fixRight, Pseudofunctor.prod, Pseudofunctor.id,
    Pseudofunctor.prodAssoc]
  simp only [(T.hom z'' c).vcomp_assoc]
  rw [← (T.comp z'' z c).mapComp_natural,
      ← (T.hom z'' c).vcomp_assoc ((T.comp z'' z c).mapHom2 _),
      ← (T.comp z'' z c).map_vcomp,
      ← (T.hom z'' c).vcomp_assoc ((T.comp z'' z c).mapHom2 _),
      ← (T.comp z'' z c).map_vcomp,
      ← (T.hom z'' c).vcomp_assoc ((T.comp z'' z c).mapHom2 _),
      ← (T.comp z'' z c).map_vcomp]
  congr 1; congr 1
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom z c).id_vcomp, (T.hom z c).hcomp_id, (T.hom z c).id_vcomp, (T.hom z c).id_vcomp]
  · dsimp only [Bicategory.prod]
    rw [(T.comp z'' z' z).map_id₂, (T.hom z'' z).id_vcomp,
        (T.hom z' z).vcomp_id, (T.hom z'' z').id_vcomp]
    let P := (T.hom z' z).prod (T.hom z'' z')
    let idKK : P.Hom (k, k') (k, k') := P.id₁ (k, k')
    have hL := (T.comp z'' z' z).map_leftUnitor (a := (k, k')) (b := (k, k')) idKK
    rw [(T.hom z'' z).leftUnitor_natural ((T.comp z'' z' z).mapIdHom (k, k')),
        ← hL, (T.hom z'' z).vcomp_assoc, (T.hom z'' z).vcomp_assoc,
        (T.hom z'' z).interchange, (T.hom z'' z).vcomp_id, (T.hom z'' z).id_vcomp,
        ← (T.hom z'' z).vcomp_assoc]

/-- Right-composition associator pseudonatural transformation
`(gpsCompR T z'' z' c k') ∘ (gpsCompR T z' z c k) ⇒ gpsCompR T z'' z c (T.comp₁ k k')`. -/
def gpsCompRComp (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    PseudonaturalTrans
      ((gpsCompR T z'' z' c k').comp (gpsCompR T z' z c k))
      (gpsCompR T z'' z c (T.comp₁ k k')) where
  app x := ((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).app x
  natHom {x y} β :=
    (T.hom z'' c).vcomp
      ((T.hom z'' c).hcomp (gpsCompRComp_mIdInv T z'' z' z c k' k β)
        ((T.hom z'' c).id₂ (T.assoc₂ x k k')))
      (((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).natHom β)
  natInv {x y} β :=
    (T.hom z'' c).vcomp
      (((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).natInv β)
      ((T.hom z'' c).hcomp (gpsCompRComp_mId T z'' z' z c k' k β)
        ((T.hom z'' c).id₂ (T.assoc₂ x k k')))
  nat_inv_hom {x y} β := by
    erw [(T.hom z'' c).vcomp_assoc,
         ← (T.hom z'' c).vcomp_assoc ((T.hom z'' c).hcomp (gpsCompRComp_mId T z'' z' z c k' k β) _),
         (T.hom z'' c).interchange, gpsCompRComp_mId_hom_inv, (T.hom z'' c).id_vcomp, (T.hom z'' c).hcomp_id, (T.hom z'' c).id_vcomp]
    exact ((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).nat_inv_hom β
  nat_hom_inv {x y} β := by
    erw [(T.hom z'' c).vcomp_assoc,
         ← (T.hom z'' c).vcomp_assoc (((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).natHom β),
         ((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).nat_hom_inv β,
         (T.hom z'' c).id_vcomp, (T.hom z'' c).interchange, gpsCompRComp_mId_inv_hom, (T.hom z'' c).id_vcomp, (T.hom z'' c).hcomp_id]
  nat_naturality {x y} {β₁ β₂} Φ := by
    let B := T.hom z'' c
    have hNat :
        B.vcomp ((gpsCompR T z'' z c (T.comp₁ k k')).mapHom2 Φ) (gpsCompRComp_mIdInv T z'' z' z c k' k β₁) =
        B.vcomp (gpsCompRComp_mIdInv T z'' z' z c k' k β₂)
          ((((T.comp z'' z c).comp (((Pseudofunctor.id (T.hom z c)).prod (T.comp z'' z' z)).comp
            (Pseudofunctor.prodAssoc (T.hom z c) (T.hom z' z) (T.hom z'' z')))).comp
              (gpsFixKK' T z'' z' z c k' k)).mapHom2 Φ) := by
      dsimp only [B, gpsCompRComp_mIdInv, gpsCompR, gpsFixKK',
        Pseudofunctor.comp, Pseudofunctor.fixRight, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc]
      rw [← (T.comp z'' z c).map_vcomp, ← (T.comp z'' z c).map_vcomp]
      congr 1
      refine Prod.ext ?_ ?_
      · dsimp only [Bicategory.prod]; rw [(T.hom z c).vcomp_id, (T.hom z c).id_vcomp]
      · dsimp only [Bicategory.prod]; rw [(T.comp z'' z' z).map_id₂, (T.hom z'' z).id_vcomp, (T.hom z'' z).vcomp_id]
    erw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp ((gpsCompR T z'' z c (T.comp₁ k k')).mapHom2 Φ) _),
         B.interchange, B.id_vcomp, hNat, ← B.id_vcomp (B.id₂ (T.assoc₂ x k k')),
         ← B.interchange, B.vcomp_assoc,
         ((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).nat_naturality Φ,
         ← B.vcomp_assoc]
    erw [B.id_vcomp, B.vcomp_assoc]; rfl
  nat_id x := by
    let B := T.hom z'' c
    have hId :
        B.vcomp (gpsCompRComp_mIdInv T z'' z' z c k' k ((T.hom z c).id₁ x))
          ((((T.comp z'' z c).comp (((Pseudofunctor.id (T.hom z c)).prod (T.comp z'' z' z)).comp
            (Pseudofunctor.prodAssoc (T.hom z c) (T.hom z' z) (T.hom z'' z')))).comp
              (gpsFixKK' T z'' z' z c k' k)).mapIdHom x) =
        (gpsCompR T z'' z c (T.comp₁ k k')).mapIdHom x := by
      dsimp only [B, gpsCompRComp_mIdInv, gpsCompR, gpsFixKK',
        Pseudofunctor.comp, Pseudofunctor.fixRight, Pseudofunctor.prod, Pseudofunctor.id, Pseudofunctor.prodAssoc]
      rw [← (T.hom z'' c).vcomp_assoc, ← (T.comp z'' z c).map_vcomp,
          ← (T.hom z'' c).vcomp_assoc, ← (T.comp z'' z c).map_vcomp]
      congr 1; congr 1
      refine Prod.ext ?_ ?_
      · dsimp only [Bicategory.prod]
        rw [(T.hom z c).id_vcomp, (T.hom z c).id_vcomp, (T.hom z c).id_vcomp]
      · dsimp only [Bicategory.prod]
        rw [(T.hom z' z).id_vcomp, (T.hom z'' z').id_vcomp,
            (T.comp z'' z' z).map_id₂,
            (T.hom z'' z).id_vcomp, (T.hom z'' z).vcomp_id, (T.comp z'' z' z).mapId_inv_hom]
    have h0 := ((T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)).nat_id x
    rw [gpsCompRCompL_mapIdHom T z'' z' z c k' k x] at h0
    erw [B.vcomp_assoc, ← h0, ← B.vcomp_assoc (B.hcomp (gpsCompRComp_mIdInv T z'' z' z c k' k _) _), B.interchange, hId, B.id_vcomp]
    rfl
  nat_comp {x y w} γ β := by
    let B := T.hom z'' c
    let η := (T.assoc z'' z' z c).toFun.whiskerR (gpsFixKK' T z'' z' z c k' k)
    let Q := ((T.comp z'' z c).comp (((Pseudofunctor.id (T.hom z c)).prod (T.comp z'' z' z)).comp
               (Pseudofunctor.prodAssoc (T.hom z c) (T.hom z' z) (T.hom z'' z')))).comp
               (gpsFixKK' T z'' z' z c k' k)
    let Q' := gpsCompR T z'' z c (T.comp₁ k k')
    let P := (gpsCompR T z'' z' c k').comp (gpsCompR T z' z c k)
    let mγ := gpsCompRComp_mIdInv T z'' z' z c k' k γ
    let mβ := gpsCompRComp_mIdInv T z'' z' z c k' k β
    let mγβ := gpsCompRComp_mIdInv T z'' z' z c k' k ((T.hom z c).comp₁ γ β)
    have hCompInv :
        B.vcomp mγβ (Q.mapCompHom γ β) = B.vcomp (Q'.mapCompHom γ β) (B.hcomp mγ mβ) := by
      have h1 := congrArg (fun m => B.vcomp mγβ (B.vcomp m (B.hcomp mγ mβ)))
        (gpsCompRComp_mId_comp T z'' z' z c k' k γ β)
      have hL : B.vcomp mγβ (B.vcomp (B.vcomp (gpsCompRComp_mId T z'' z' z c k' k ((T.hom z c).comp₁ γ β)) (Q'.mapCompHom γ β)) (B.hcomp mγ mβ)) =
          B.vcomp (Q'.mapCompHom γ β) (B.hcomp mγ mβ) := by
        erw [B.vcomp_assoc, ← B.vcomp_assoc mγβ, gpsCompRComp_mId_inv_hom, B.id_vcomp]; rfl
      have hR : B.vcomp mγβ (B.vcomp (B.vcomp (Q.mapCompHom γ β) (B.hcomp (gpsCompRComp_mId T z'' z' z c k' k γ) (gpsCompRComp_mId T z'' z' z c k' k β))) (B.hcomp mγ mβ)) =
          B.vcomp mγβ (Q.mapCompHom γ β) := by
        erw [B.vcomp_assoc (Q.mapCompHom γ β), B.interchange, gpsCompRComp_mId_hom_inv, gpsCompRComp_mId_hom_inv, B.hcomp_id, B.vcomp_id]
      exact hR.symm.trans (h1.symm.trans hL)
    have h0 := η.nat_comp γ β
    rw [gpsCompRCompL_mapCompHom T z'' z' z c k' k γ β] at h0
    -- Goal: B.vcomp (B.vcomp (B.hcomp mγβ id) (η.natHom (γ ∘ β))) (B.hcomp id (P.mapCompHom γ β)) = ...
    change B.vcomp (B.vcomp (B.hcomp mγβ (B.id₂ (η.app x))) (η.natHom ((T.hom z c).comp₁ γ β)))
        (B.hcomp (B.id₂ (η.app w)) (P.mapCompHom γ β)) =
      B.vcomp (B.hcomp (Q'.mapCompHom γ β) (B.id₂ (η.app x)))
        (B.vcomp (B.assocInv (Q'.mapHom γ) (Q'.mapHom β) (η.app x))
          (B.vcomp (B.hcomp (B.id₂ (Q'.mapHom γ)) (B.vcomp (B.hcomp mβ (B.id₂ (η.app x))) (η.natHom β)))
            (B.vcomp (B.assocHom (Q'.mapHom γ) (η.app y) (P.mapHom β))
              (B.vcomp (B.hcomp (B.vcomp (B.hcomp mγ (B.id₂ (η.app y))) (η.natHom γ)) (B.id₂ (P.mapHom β)))
                (B.assocInv (η.app w) (P.mapHom γ) (P.mapHom β))))))
    erw [B.vcomp_assoc, h0]
    -- Step 1: push mγβ past Q.mapCompHom
    have hStep1 :
        B.vcomp (B.hcomp mγβ (B.id₂ (η.app x))) (B.hcomp (Q.mapCompHom γ β) (B.id₂ (η.app x))) =
        B.vcomp (B.hcomp (Q'.mapCompHom γ β) (B.id₂ (η.app x))) (B.hcomp (B.hcomp mγ mβ) (B.id₂ (η.app x))) := by
      erw [B.interchange, B.id_vcomp, hCompInv, B.interchange, B.id_vcomp]; rfl
    erw [← B.vcomp_assoc (B.hcomp mγβ (B.id₂ (η.app x))), hStep1, B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    -- Step 2: push (mγ ⊗ mβ) ⊗ id past assocInv
    erw [← B.vcomp_assoc (B.hcomp (B.hcomp mγ mβ) (B.id₂ (η.app x))),
         B.assocInv_natural mγ mβ (B.id₂ (η.app x)), B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    -- Step 3 & 4: combine mβ with η.natHom β and swap mγ past it
    have hStep34 :
        B.vcomp (B.hcomp mγ (B.hcomp mβ (B.id₂ (η.app x))))
          (B.vcomp (B.hcomp (B.id₂ (Q.mapHom γ)) (η.natHom β))
            (B.vcomp (B.assocHom (Q.mapHom γ) (η.app y) (P.mapHom β))
              (B.vcomp (B.hcomp (η.natHom γ) (B.id₂ (P.mapHom β)))
                (B.assocInv (η.app w) (P.mapHom γ) (P.mapHom β))))) =
        B.vcomp (B.hcomp (B.id₂ (Q'.mapHom γ)) (B.vcomp (B.hcomp mβ (B.id₂ (η.app x))) (η.natHom β)))
          (B.vcomp (B.hcomp mγ (B.id₂ (B.comp₁ (η.app y) (P.mapHom β))))
            (B.vcomp (B.assocHom (Q.mapHom γ) (η.app y) (P.mapHom β))
              (B.vcomp (B.hcomp (η.natHom γ) (B.id₂ (P.mapHom β)))
                (B.assocInv (η.app w) (P.mapHom γ) (P.mapHom β))))) := by
      erw [← B.vcomp_assoc (B.hcomp mγ _), B.interchange,
           ← B.vcomp_assoc (B.hcomp (B.id₂ (Q'.mapHom γ)) _), B.interchange,
           B.vcomp_id, B.id_vcomp, B.vcomp_id]; rfl
    erw [hStep34]
    refine congrArg (B.vcomp _) ?_
    -- Step 5: push mγ ⊗ (id ⊗ id) past assocHom
    erw [← B.vcomp_assoc (B.hcomp mγ _),
         ← B.hcomp_id (η.app y) (P.mapHom β),
         B.assoc_natural mγ (B.id₂ (η.app y)) (B.id₂ (P.mapHom β)), B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    -- Step 6: combine (mγ ⊗ id) ⊗ id with η.natHom γ ⊗ id
    erw [← B.vcomp_assoc (B.hcomp (B.hcomp mγ (B.id₂ (η.app y))) (B.id₂ (P.mapHom β))),
         B.interchange, B.id_vcomp]
    rfl

/-- Strictified right-composition associator
`((gpsDiagData T).D c k') ∘ ((gpsDiagData T).D c k) ⇒ (gpsDiagData T).D c (T.comp₁ k k')`. -/
def gpsCompRCompStrict (T : GPSTricategory) (z'' z' z c : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    Strict2PsNat
      (((gpsDiagData T).D c k').comp ((gpsDiagData T).D c k))
      ((gpsDiagData T).D c (T.comp₁ k k')) :=
  (strictifyPsNat (gpsCompRComp T z'' z' z c k' k)).vcomp
    (strictifyMapCompTo (gpsCompR T z'' z' c k') (gpsCompR T z' z c k))

end GPSCompRComp

/-! ### Section 3: Pentagonator Modification (`gpsNatCompMod`) & 1-Cell Prism (`gpsNatCompPhi_y1`) -/

section GPSNatCompModAndPhi

/-- Reassociate target of a pseudonatural transformation from `(H ∘ G) ∘ F` to `H ∘ (G ∘ F)`. -/
def psNatReassocR {A B C D : Bicategory}
    {H : Pseudofunctor C D} {G : Pseudofunctor B C} {F : Pseudofunctor A B}
    {K : Pseudofunctor A D}
    (η : PseudonaturalTrans K ((H.comp G).comp F)) :
    PseudonaturalTrans K (H.comp (G.comp F)) where
  app := η.app
  natHom := η.natHom
  natInv := η.natInv
  nat_inv_hom := η.nat_inv_hom
  nat_hom_inv := η.nat_hom_inv
  nat_naturality := η.nat_naturality
  nat_id x := by
    have h := η.nat_id x
    have hEq : ((H.comp G).comp F).mapIdHom x = (H.comp (G.comp F)).mapIdHom x := by
      dsimp only [Pseudofunctor.comp]; rw [H.map_vcomp, D.vcomp_assoc]
    rw [hEq] at h; exact h
  nat_comp g f := by
    have h := η.nat_comp g f
    have hEq : ((H.comp G).comp F).mapCompHom g f = (H.comp (G.comp F)).mapCompHom g f := by
      dsimp only [Pseudofunctor.comp]; rw [H.map_vcomp, D.vcomp_assoc]
    rw [hEq] at h; exact h

/-- Reassociate both domain and codomain of a pseudonatural transformation from
`H₁ ∘ (G₁ ∘ F₁) ⇒ H₂ ∘ (G₂ ∘ F₂)` to `(H₁ ∘ G₁) ∘ F₁ ⇒ (H₂ ∘ G₂) ∘ F₂`. -/
def psNatReassocLR {A B₁ B₂ C₁ C₂ D : Bicategory}
    {H₁ : Pseudofunctor C₁ D} {G₁ : Pseudofunctor B₁ C₁} {F₁ : Pseudofunctor A B₁}
    {H₂ : Pseudofunctor C₂ D} {G₂ : Pseudofunctor B₂ C₂} {F₂ : Pseudofunctor A B₂}
    (η : PseudonaturalTrans (H₁.comp (G₁.comp F₁)) (H₂.comp (G₂.comp F₂))) :
    PseudonaturalTrans ((H₁.comp G₁).comp F₁) ((H₂.comp G₂).comp F₂) where
  app := η.app
  natHom := η.natHom
  natInv := η.natInv
  nat_inv_hom := η.nat_inv_hom
  nat_hom_inv := η.nat_hom_inv
  nat_naturality := η.nat_naturality
  nat_id x := by
    have h := η.nat_id x
    have hEq1 : ((H₁.comp G₁).comp F₁).mapIdHom x = (H₁.comp (G₁.comp F₁)).mapIdHom x := by
      dsimp only [Pseudofunctor.comp]; rw [H₁.map_vcomp, D.vcomp_assoc]
    have hEq2 : ((H₂.comp G₂).comp F₂).mapIdHom x = (H₂.comp (G₂.comp F₂)).mapIdHom x := by
      dsimp only [Pseudofunctor.comp]; rw [H₂.map_vcomp, D.vcomp_assoc]
    rw [hEq1, hEq2]; exact h
  nat_comp g f := by
    have h := η.nat_comp g f
    have hEq1 : ((H₁.comp G₁).comp F₁).mapCompHom g f = (H₁.comp (G₁.comp F₁)).mapCompHom g f := by
      dsimp only [Pseudofunctor.comp]; rw [H₁.map_vcomp, D.vcomp_assoc]
    have hEq2 : ((H₂.comp G₂).comp F₂).mapCompHom g f = (H₂.comp (G₂.comp F₂)).mapCompHom g f := by
      dsimp only [Pseudofunctor.comp]; rw [H₂.map_vcomp, D.vcomp_assoc]
    rw [hEq1, hEq2]; exact h

private theorem psNat_heq_ext {A D : Bicategory}
    {F₁ F₂ G₁ G₂ : Pseudofunctor A D}
    (hF : F₁ = F₂) (hG : G₁ = G₂)
    (η₁ : PseudonaturalTrans F₁ G₁) (η₂ : PseudonaturalTrans F₂ G₂)
    (hApp : ∀ x, HEq (η₁.app x) (η₂.app x))
    (hNH : ∀ {x y} (f : A.Hom x y), HEq (η₁.natHom f) (η₂.natHom f))
    (hNI : ∀ {x y} (f : A.Hom x y), HEq (η₁.natInv f) (η₂.natInv f)) :
    HEq η₁ η₂ := by
  cases hF; cases hG
  cases η₁ with | mk a1 nh1 ni1 _ _ _ _ _ =>
  cases η₂ with | mk a2 nh2 ni2 _ _ _ _ _ =>
  dsimp only at hApp hNH hNI
  have ha : @a1 = @a2 := funext fun x => eq_of_heq (hApp x)
  subst ha
  have hnh : @nh1 = @nh2 := funext fun _ => funext fun _ => funext fun f => eq_of_heq (hNH f)
  have hni : @ni1 = @ni2 := funext fun _ => funext fun _ => funext fun f => eq_of_heq (hNI f)
  subst hnh; subst hni
  exact HEq.rfl

private theorem psNatReassocR_heq {A B C D : Bicategory}
    {H : Pseudofunctor C D} {G : Pseudofunctor B C} {F : Pseudofunctor A B}
    {K : Pseudofunctor A D}
    (η : PseudonaturalTrans K ((H.comp G).comp F)) :
    HEq (psNatReassocR η) η :=
  psNat_heq_ext rfl (psfun_comp_assoc H G F).symm (psNatReassocR η) η
    (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

private theorem psNatReassocLR_heq {A B₁ B₂ C₁ C₂ D : Bicategory}
    {H₁ : Pseudofunctor C₁ D} {G₁ : Pseudofunctor B₁ C₁} {F₁ : Pseudofunctor A B₁}
    {H₂ : Pseudofunctor C₂ D} {G₂ : Pseudofunctor B₂ C₂} {F₂ : Pseudofunctor A B₂}
    (η : PseudonaturalTrans (H₁.comp (G₁.comp F₁)) (H₂.comp (G₂.comp F₂))) :
    HEq (psNatReassocLR η) η :=
  psNat_heq_ext (psfun_comp_assoc H₁ G₁ F₁) (psfun_comp_assoc H₂ G₂ F₂) (psNatReassocLR η) η
    (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

private theorem strictifyPsNat_heq {A D : Bicategory}
    {F₁ F₂ G₁ G₂ : Pseudofunctor A D}
    (hF : F₁ = F₂) (hG : G₁ = G₂)
    {η₁ : PseudonaturalTrans F₁ G₁} {η₂ : PseudonaturalTrans F₂ G₂}
    (hη : HEq η₁ η₂) :
    HEq (strictifyPsNat η₁) (strictifyPsNat η₂) := by
  cases hF; cases hG; cases eq_of_heq hη; exact HEq.rfl

private theorem leftUnitorInv_id_eq_rightUnitorInv_id (B : Bicategory) (a : B.Obj) :
    B.leftUnitorInv (B.id₁ a) = B.rightUnitorInv (B.id₁ a) := by
  have hL := B.leftUnitor_id_eq_rightUnitor_id a
  have h1 := congrArg (fun m => B.vcomp (B.leftUnitorInv (B.id₁ a))
    (B.vcomp m (B.rightUnitorInv (B.id₁ a)))) hL
  rw [← B.vcomp_assoc, B.leftUnitor_inv_hom, B.id_vcomp,
      B.rightUnitor_hom_inv, B.vcomp_id] at h1
  exact h1.symm

private theorem gpsCompL_whiskerL_natHom (T : GPSTricategory) (z a b : T.Obj)
    (f : T.Hom₁ a b) {A : Bicategory} {P₁ P₂ : Pseudofunctor A (T.hom z a)}
    (η : PseudonaturalTrans P₁ P₂) {x y : A.Obj} (β : A.Hom x y) :
    (psNatWhiskerL (gpsCompL T z a b f) η).natHom β =
    T.comp2NatL (η.app x) (η.app y) (T.id₂ f) (P₁.mapHom β) (P₂.mapHom β) (η.natHom β) := by
  dsimp only [psNatWhiskerL, gpsCompL, Pseudofunctor.comp, Pseudofunctor.fixLeft,
    GPSTricategoryData.comp2NatL, GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃]
  simp only [(T.hom z b).vcomp_assoc]
  refine congrArg ((T.hom z b).vcomp _) ?_
  rw [← (T.hom z b).vcomp_assoc, ← (T.hom z b).vcomp_assoc,
      ← (T.comp z a b).map_vcomp, ← (T.comp z a b).map_vcomp]
  refine congrArg (fun m => (T.hom z b).vcomp ((T.comp z a b).mapHom2 m) _) ?_
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom a b).vcomp_id, leftUnitorInv_id_eq_rightUnitorInv_id (T.hom a b) f]
  · dsimp only [Bicategory.prod]
    rw [(T.hom z a).id_vcomp, (T.hom z a).vcomp_id]

private theorem gpsCompR_whiskerL_natHom (T : GPSTricategory) (z' z b : T.Obj)
    (k : T.Hom₁ z' z) {A : Bicategory} {P₁ P₂ : Pseudofunctor A (T.hom z b)}
    (η : PseudonaturalTrans P₁ P₂) {x y : A.Obj} (β : A.Hom x y) :
    (psNatWhiskerL (gpsCompR T z' z b k) η).natHom β =
    T.comp2NatR (η.app x) (η.app y) (P₁.mapHom β) (P₂.mapHom β) (T.id₂ k) (η.natHom β) := by
  dsimp only [psNatWhiskerL, gpsCompR, Pseudofunctor.comp, Pseudofunctor.fixRight,
    GPSTricategoryData.comp2NatR, GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃]
  simp only [(T.hom z' b).vcomp_assoc]
  refine congrArg ((T.hom z' b).vcomp _) ?_
  rw [← (T.hom z' b).vcomp_assoc, ← (T.hom z' b).vcomp_assoc,
      ← (T.comp z' z b).map_vcomp, ← (T.comp z' z b).map_vcomp]
  refine congrArg (fun m => (T.hom z' b).vcomp ((T.comp z' z b).mapHom2 m) _) ?_
  refine Prod.ext ?_ ?_
  · dsimp only [Bicategory.prod]
    rw [(T.hom z b).id_vcomp, (T.hom z b).vcomp_id]
  · dsimp only [Bicategory.prod]
    rw [(T.hom z' z).vcomp_id, leftUnitorInv_id_eq_rightUnitorInv_id (T.hom z' z) k]

/-- Source pseudonatural transformation of `gpsNatCompMod` (evaluates to `T.pentTgt f x k k'`). -/
def gpsNatCompSrc (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    PseudonaturalTrans
      (((gpsCompR T z'' z' b k').comp (gpsCompR T z' z b k)).comp (gpsCompL T z a b f))
      ((gpsCompL T z'' a b f).comp (gpsCompR T z'' z a (T.comp₁ k k'))) :=
  (gpsAssocPsNat T z'' z a b f (T.comp₁ k k')).vcomp
    ((gpsCompRComp T z'' z' z b k' k).whiskerR (gpsCompL T z a b f))

/-- Target pseudonatural transformation of `gpsNatCompMod` (evaluates to `T.pentSrc f x k k'`). -/
def gpsNatCompTgt (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    PseudonaturalTrans
      (((gpsCompR T z'' z' b k').comp (gpsCompR T z' z b k)).comp (gpsCompL T z a b f))
      ((gpsCompL T z'' a b f).comp (gpsCompR T z'' z a (T.comp₁ k k'))) :=
  (psNatWhiskerL (gpsCompL T z'' a b f) (gpsCompRComp T z'' z' z a k' k)).vcomp
    ((psNatReassocR ((gpsAssocPsNat T z'' z' a b f k').whiskerR (gpsCompR T z' z a k))).vcomp
      (psNatReassocLR (psNatWhiskerL (gpsCompR T z'' z' b k') (gpsAssocPsNat T z' z a b f k))))

private theorem gpsNatCompSrc_natHom (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z a} (β : T.Hom₂ x y) :
    (gpsNatCompSrc T z'' z' z a b f k' k).natHom β =
    (T.hom z'' b).vcomp
      ((T.hom z'' b).hcomp
        ((gpsCompL T z'' a b f).mapHom2 (gpsCompRComp_mIdInv T z'' z' z a k' k β))
        ((T.hom z'' b).id₂ (T.pentTgt f x k k')))
      (T.pentTgtNat (T.id₂ f) β (T.id₂ k) (T.id₂ k')) := by
  let B := T.hom z'' b
  let a2y := T.assoc₂ f y (T.comp₁ k k')
  let a2x := T.assoc₂ f x (T.comp₁ k k')
  let a1x := T.assoc₂ (T.comp₁ f x) k k'
  let a1y := T.assoc₂ (T.comp₁ f y) k k'
  let u0 := T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) β) (T.id₂ k)) (T.id₂ k')
  let v1 := T.comp₂ (T.comp₂ (T.id₂ f) β) (T.comp₂ (T.id₂ k) (T.id₂ k'))
  let v2 := T.comp₂ (T.comp₂ (T.id₂ f) β) (T.id₂ (T.comp₁ k k'))
  let u3 := T.comp₂ (T.id₂ f) (T.comp₂ β (T.comp₂ (T.id₂ k) (T.id₂ k')))
  let u4 := T.comp₂ (T.id₂ f) (T.comp₂ β (T.id₂ (T.comp₁ k k')))
  let mMid : B.Hom2 v1 v2 := gpsCompRComp_mIdInv T z'' z' z b k' k ((gpsCompL T z a b f).mapHom β)
  let mOut : B.Hom2 u3 u4 := (gpsCompL T z'' a b f).mapHom2 (gpsCompRComp_mIdInv T z'' z' z a k' k β)
  let nh2 : B.Hom2 (B.comp₁ a2y v1) (B.comp₁ u3 a2x) := (T.assoc z'' z a b).toFun.natHom
    (a := ((f, x), T.comp₁ k k')) (b := ((f, y), T.comp₁ k k'))
    ((T.id₂ f, β), T.comp₂ (T.id₂ k) (T.id₂ k'))
  let nh2' : B.Hom2 (B.comp₁ a2y v2) (B.comp₁ u4 a2x) := (T.assoc z'' z a b).toFun.natHom
    (a := ((f, x), T.comp₁ k k')) (b := ((f, y), T.comp₁ k k'))
    ((T.id₂ f, β), T.id₂ (T.comp₁ k k'))
  let nh1 : B.Hom2 (B.comp₁ a1y u0) (B.comp₁ v1 a1x) := (T.assoc z'' z' z b).toFun.natHom
    (a := ((T.comp₁ f x, k), k')) (b := ((T.comp₁ f y, k), k'))
    ((T.comp₂ (T.id₂ f) β, T.id₂ k), T.id₂ k')
  have hNat :
      B.vcomp nh2' (B.hcomp (B.id₂ a2y) mMid) =
      B.vcomp (B.hcomp mOut (B.id₂ a2x)) nh2 := by
    have h0 := ((T.assoc z'' z a b).toFun.nat_naturality
      (a := ((f, x), T.comp₁ k k')) (b := ((f, y), T.comp₁ k k'))
      (f₁ := ((T.id₂ f, β), T.comp₂ (T.id₂ k) (T.id₂ k')))
      (f₂ := ((T.id₂ f, β), T.id₂ (T.comp₁ k k')))
      (((T.hom a b).id₂ (T.id₂ f), (T.hom z a).id₂ β), (T.comp z'' z' z).mapIdInv (k, k'))).symm
    have hMidEq :
        (((T.comp z'' z b).comp ((T.comp z a b).prod (Pseudofunctor.id (T.hom z'' z)))).mapHom2
          (a := ((f, x), T.comp₁ k k')) (b := ((f, y), T.comp₁ k k'))
          (f := ((T.id₂ f, β), T.comp₂ (T.id₂ k) (T.id₂ k')))
          (g := ((T.id₂ f, β), T.id₂ (T.comp₁ k k')))
          (((T.hom a b).id₂ (T.id₂ f), (T.hom z a).id₂ β), (T.comp z'' z' z).mapIdInv (k, k'))) = mMid :=
      congrArg (fun u => (T.comp z'' z b).mapHom2
          (a := (T.comp₁ f x, T.comp₁ k k')) (b := (T.comp₁ f y, T.comp₁ k k'))
          (f := (T.comp₂ (T.id₂ f) β, T.comp₂ (T.id₂ k) (T.id₂ k')))
          (g := (T.comp₂ (T.id₂ f) β, T.id₂ (T.comp₁ k k')))
          (u, (T.comp z'' z' z).mapIdInv (k, k')))
        ((T.comp z a b).map_id₂ (a := (f, x)) (b := (f, y)) (T.id₂ f, β))
    rw [hMidEq] at h0
    exact h0
  change B.vcomp (B.assocHom u4 a2x a1x)
      (B.vcomp (B.hcomp nh2' (B.id₂ a1x))
        (B.vcomp (B.assocInv a2y v2 a1x)
          (B.vcomp (B.hcomp (B.id₂ a2y) (B.vcomp (B.hcomp mMid (B.id₂ a1x)) nh1))
            (B.assocHom a2y a1y u0)))) =
    B.vcomp (B.hcomp mOut (B.id₂ (B.comp₁ a2x a1x)))
      (B.vcomp (B.assocHom u3 a2x a1x)
        (B.vcomp (B.hcomp nh2 (B.id₂ a1x))
          (B.vcomp (B.assocInv a2y v1 a1x)
            (B.vcomp (B.hcomp (B.id₂ a2y) nh1)
              (B.assocHom a2y a1y u0)))))
  have hSplit :
      B.hcomp (B.id₂ a2y) (B.vcomp (B.hcomp mMid (B.id₂ a1x)) nh1) =
      B.vcomp (B.hcomp (B.id₂ a2y) (B.hcomp mMid (B.id₂ a1x))) (B.hcomp (B.id₂ a2y) nh1) := by
    rw [B.interchange, B.id_vcomp]
  have hS2 :
      B.hcomp (B.vcomp (B.hcomp mOut (B.id₂ a2x)) nh2) (B.id₂ a1x) =
      B.vcomp (B.hcomp (B.hcomp mOut (B.id₂ a2x)) (B.id₂ a1x)) (B.hcomp nh2 (B.id₂ a1x)) := by
    rw [B.interchange, B.id_vcomp]
  rw [hSplit, ← B.vcomp_assoc (B.assocInv a2y v2 a1x),
      ← B.vcomp_assoc (B.assocInv a2y v2 a1x),
      ← B.assocInv_natural (B.id₂ a2y) mMid (B.id₂ a1x)]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp nh2' (B.id₂ a1x)), B.interchange, B.id_vcomp,
      hNat, hS2, B.vcomp_assoc, ← B.vcomp_assoc (B.assocHom u4 a2x a1x),
      ← B.assoc_natural mOut (B.id₂ a2x) (B.id₂ a1x), B.hcomp_id, B.vcomp_assoc]

private theorem gpsNatCompTgt_natHom (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {x y : T.Hom₁ z a} (β : T.Hom₂ x y) :
    (gpsNatCompTgt T z'' z' z a b f k' k).natHom β =
    (T.hom z'' b).vcomp
      ((T.hom z'' b).hcomp
        ((gpsCompL T z'' a b f).mapHom2 (gpsCompRComp_mIdInv T z'' z' z a k' k β))
        ((T.hom z'' b).id₂ (T.pentSrc f x k k')))
      (T.pentSrcNat (T.id₂ f) β (T.id₂ k) (T.id₂ k')) := by
  let B := T.hom z'' b
  let w0 := T.comp₂ (T.comp₂ β (T.id₂ k)) (T.id₂ k')
  let w1 := T.comp₂ β (T.comp₂ (T.id₂ k) (T.id₂ k'))
  let w2 := T.comp₂ β (T.id₂ (T.comp₁ k k'))
  let mA : (T.hom z'' a).Hom2 w1 w2 := gpsCompRComp_mIdInv T z'' z' z a k' k β
  let mOut := (gpsCompL T z'' a b f).mapHom2 mA
  let a1L := T.comp₂ (T.assoc₂ f x k) (T.id₂ k')
  let a2L := T.assoc₂ f (T.comp₁ x k) k'
  let a3L := T.comp₂ (T.id₂ f) (T.assoc₂ x k k')
  let a1R := T.comp₂ (T.assoc₂ f y k) (T.id₂ k')
  let a2R := T.assoc₂ f (T.comp₁ y k) k'
  let a3R := T.comp₂ (T.id₂ f) (T.assoc₂ y k k')
  let nhA : (T.hom z'' a).Hom2 ((T.hom z'' a).comp₁ (T.assoc₂ y k k') w0)
      ((T.hom z'' a).comp₁ w1 (T.assoc₂ x k k')) :=
    (T.assoc z'' z' z a).toFun.natHom
      (a := ((x, k), k')) (b := ((y, k), k')) ((β, T.id₂ k), T.id₂ k')
  have hTop :
      (psNatWhiskerL (gpsCompL T z'' a b f) (gpsCompRComp T z'' z' z a k' k)).natHom β =
      B.vcomp (B.hcomp mOut (B.id₂ a3L))
        (T.comp2NatL (T.assoc₂ x k k') (T.assoc₂ y k k') (T.id₂ f) w0 w1 nhA) := by
    rw [gpsCompL_whiskerL_natHom]
    dsimp only [mOut, a3L, gpsCompL, Pseudofunctor.fixLeft, gpsCompRComp,
      GPSTricategoryData.comp2NatL, GPSTricategoryData.comp₃, GPSTricategoryData.vcomp₃]
    have hId : B.id₂ ((T.comp z'' a b).mapHom
          (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k')))
          (T.id₂ f, T.assoc₂ x k k')) =
        (T.comp z'' a b).mapHom2
          (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k')))
          (f := (T.id₂ f, T.assoc₂ x k k')) (g := (T.id₂ f, T.assoc₂ x k k'))
          ((T.hom a b).id₂ (T.id₂ f), (T.hom z'' a).id₂ (T.assoc₂ x k k')) :=
      ((T.comp z'' a b).map_id₂
        (a := (f, T.comp₁ (T.comp₁ x k) k')) (b := (f, T.comp₁ x (T.comp₁ k k')))
        (T.id₂ f, T.assoc₂ x k k')).symm
    rw [hId, ← B.vcomp_assoc _ ((T.comp z'' a b).mapCompInv _ _),
        (T.comp z'' a b).mapCompInv_natural, B.vcomp_assoc]
    refine congrArg (B.vcomp _) ?_
    rw [← B.vcomp_assoc, ← (T.comp z'' a b).map_vcomp]
    refine congrArg (fun m => B.vcomp ((T.comp z'' a b).mapHom2 m) _) ?_
    refine Prod.ext ?_ ?_
    · dsimp only [Bicategory.prod]
      rw [(T.hom a b).hcomp_id, (T.hom a b).id_vcomp]
    · rfl
  have hBot :
      (psNatReassocLR (psNatWhiskerL (gpsCompR T z'' z' b k') (gpsAssocPsNat T z' z a b f k))).natHom β =
      T.comp2NatR (T.assoc₂ f x k) (T.assoc₂ f y k)
        (T.comp₂ (T.comp₂ (T.id₂ f) β) (T.id₂ k))
        (T.comp₂ (T.id₂ f) (T.comp₂ β (T.id₂ k)))
        (T.id₂ k')
        ((T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((f, y), k)) ((T.id₂ f, β), T.id₂ k)) :=
    gpsCompR_whiskerL_natHom T z'' z' b k' (gpsAssocPsNat T z' z a b f k) β
  dsimp only [gpsNatCompTgt, PseudonaturalTrans.vcomp]
  rw [hTop, hBot]
  let u0 := T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) β) (T.id₂ k)) (T.id₂ k')
  let u1 := T.comp₂ (T.comp₂ (T.id₂ f) (T.comp₂ β (T.id₂ k))) (T.id₂ k')
  let u2 := T.comp₂ (T.id₂ f) (T.comp₂ (T.comp₂ β (T.id₂ k)) (T.id₂ k'))
  let u3 := T.comp₂ (T.id₂ f) (T.comp₂ β (T.comp₂ (T.id₂ k) (T.id₂ k')))
  let u4 := T.comp₂ (T.id₂ f) (T.comp₂ β (T.id₂ (T.comp₁ k k')))
  let mOut' : B.Hom2 u3 u4 := mOut
  let cL := T.comp2NatL (T.assoc₂ x k k') (T.assoc₂ y k k') (T.id₂ f)
    (T.comp₂ (T.comp₂ β (T.id₂ k)) (T.id₂ k'))
    (T.comp₂ β (T.comp₂ (T.id₂ k) (T.id₂ k'))) nhA
  let cR := T.comp2NatR (T.assoc₂ f x k) (T.assoc₂ f y k)
    (T.comp₂ (T.comp₂ (T.id₂ f) β) (T.id₂ k))
    (T.comp₂ (T.id₂ f) (T.comp₂ β (T.id₂ k)))
    (T.id₂ k')
    ((T.assoc z' z a b).toFun.natHom (a := ((f, x), k)) (b := ((f, y), k)) ((T.id₂ f, β), T.id₂ k))
  let nhM : B.Hom2 (B.comp₁ a2R u1) (B.comp₁ u2 a2L) :=
    (T.assoc z'' z' a b).toFun.natHom
      (a := ((f, T.comp₁ x k), k')) (b := ((f, T.comp₁ y k), k')) ((T.id₂ f, T.comp₂ β (T.id₂ k)), T.id₂ k')
  change B.vcomp (B.assocHom u4 a3L (B.comp₁ a2L a1L))
      (B.vcomp (B.hcomp (B.vcomp (B.hcomp mOut' (B.id₂ a3L)) cL) (B.id₂ (B.comp₁ a2L a1L)))
        (B.vcomp (B.assocInv a3R u2 (B.comp₁ a2L a1L))
          (B.vcomp (B.hcomp (B.id₂ a3R)
              (B.vcomp (B.assocHom u2 a2L a1L)
                (B.vcomp (B.hcomp nhM (B.id₂ a1L))
                  (B.vcomp (B.assocInv a2R u1 a1L)
                    (B.vcomp (B.hcomp (B.id₂ a2R) cR) (B.assocHom a2R a1R u0))))))
            (B.assocHom a3R (B.comp₁ a2R a1R) u0)))) =
    B.vcomp (B.hcomp mOut' (B.id₂ (B.comp₁ a3L (B.comp₁ a2L a1L))))
      (B.vcomp (B.assocHom u3 a3L (B.comp₁ a2L a1L))
        (B.vcomp (B.hcomp cL (B.id₂ (B.comp₁ a2L a1L)))
          (B.vcomp (B.assocInv a3R u2 (B.comp₁ a2L a1L))
            (B.vcomp (B.hcomp (B.id₂ a3R)
                (B.vcomp (B.assocHom u2 a2L a1L)
                  (B.vcomp (B.hcomp nhM (B.id₂ a1L)) (B.assocInv a2R u1 a1L))))
              (B.vcomp (B.hcomp (B.id₂ a3R)
                  (B.vcomp (B.hcomp (B.id₂ a2R) cR) (B.assocHom a2R a1R u0)))
                (B.assocHom a3R (B.comp₁ a2R a1R) u0))))))
  have hS : B.hcomp (B.vcomp (B.hcomp mOut' (B.id₂ a3L)) cL) (B.id₂ (B.comp₁ a2L a1L)) =
      B.vcomp (B.hcomp (B.hcomp mOut' (B.id₂ a3L)) (B.id₂ (B.comp₁ a2L a1L)))
              (B.hcomp cL (B.id₂ (B.comp₁ a2L a1L))) := by
    rw [B.interchange, B.id_vcomp]
  rw [hS, ← B.vcomp_assoc (B.assocHom u4 a3L (B.comp₁ a2L a1L)),
      ← B.vcomp_assoc (B.assocHom u4 a3L (B.comp₁ a2L a1L)),
      ← B.assoc_natural mOut' (B.id₂ a3L) (B.id₂ (B.comp₁ a2L a1L)),
      B.hcomp_id, B.vcomp_assoc, B.vcomp_assoc]
  refine congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) (congrArg (B.vcomp _) ?_)))
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ a3R) _) (B.hcomp (B.id₂ a3R) _), B.interchange, B.id_vcomp]
  simp only [B.vcomp_assoc]

/-- Inverted pentagonator modification naturality (for `T.pentInv`). -/
private theorem pentInv_nat (T : GPSTricategory) {a b c d e : T.Obj}
    {k₁ k₂ : T.Hom₁ d e} {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (δ : T.Hom₂ k₁ k₂) (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    T.vcomp₃
      (T.hcomp₃ (T.id₃ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α)))) (T.pentInv k₁ h₁ g₁ f₁))
      (T.pentTgtNat δ γ β α) =
    T.vcomp₃
      (T.pentSrcNat δ γ β α)
      (T.hcomp₃ (T.pentInv k₂ h₂ g₂ f₂) (T.id₃ (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))) := by
  let B := T.hom a e
  have h : B.vcomp (B.hcomp (B.id₂ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α)))) (T.pentHom k₁ h₁ g₁ f₁)) (T.pentSrcNat δ γ β α) =
      B.vcomp (T.pentTgtNat δ γ β α) (B.hcomp (T.pentHom k₂ h₂ g₂ f₂) (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))) :=
    T.pent_nat δ γ β α
  have h1 := congrArg (fun m => B.vcomp (B.hcomp (B.id₂ (T.comp₂ δ (T.comp₂ γ (T.comp₂ β α)))) (T.pentInv k₁ h₁ g₁ f₁))
    (B.vcomp m (B.hcomp (T.pentInv k₂ h₂ g₂ f₂) (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ δ γ) β) α))))) h
  have hInv1 : B.vcomp (T.pentInv k₁ h₁ g₁ f₁) (T.pentHom k₁ h₁ g₁ f₁) = B.id₂ (T.pentSrc k₁ h₁ g₁ f₁) :=
    T.pent_inv_hom k₁ h₁ g₁ f₁
  have hInv2 : B.vcomp (T.pentHom k₂ h₂ g₂ f₂) (T.pentInv k₂ h₂ g₂ f₂) = B.id₂ (T.pentTgt k₂ h₂ g₂ f₂) :=
    T.pent_hom_inv k₂ h₂ g₂ f₂
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ _) (T.pentInv k₁ h₁ g₁ f₁)),
      ← B.vcomp_assoc (B.hcomp (B.id₂ _) (T.pentInv k₁ h₁ g₁ f₁)),
      B.interchange, B.id_vcomp, hInv1, B.hcomp_id, B.id_vcomp] at h1
  rw [B.vcomp_assoc (T.pentTgtNat δ γ β α), B.interchange,
      B.id_vcomp, hInv2, B.hcomp_id, B.vcomp_id] at h1
  exact h1.symm

/-- Pentagonator modification `gpsNatCompMod : gpsNatCompSrc ⇛ gpsNatCompTgt`. -/
def gpsNatCompMod (T : GPSTricategory) (z'' z' z a b : T.Obj)
    (f : T.Hom₁ a b) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    Modification (gpsNatCompSrc T z'' z' z a b f k' k) (gpsNatCompTgt T z'' z' z a b f k' k) where
  app x := T.pentInv f x k k'
  naturality {x y} β := by
    let B := T.hom z'' b
    let mOut := (gpsCompL T z'' a b f).mapHom2 (gpsCompRComp_mIdInv T z'' z' z a k' k β)
    rw [gpsNatCompSrc_natHom T z'' z' z a b f k' k β,
        gpsNatCompTgt_natHom T z'' z' z a b f k' k β]
    have hP : B.vcomp (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.comp₂ β (T.comp₂ (T.id₂ k) (T.id₂ k'))))) (T.pentInv f x k k'))
        (T.pentTgtNat (T.id₂ f) β (T.id₂ k) (T.id₂ k')) =
      B.vcomp (T.pentSrcNat (T.id₂ f) β (T.id₂ k) (T.id₂ k'))
        (B.hcomp (T.pentInv f y k k') (B.id₂ (T.comp₂ (T.comp₂ (T.comp₂ (T.id₂ f) β) (T.id₂ k)) (T.id₂ k')))) :=
      pentInv_nat T (T.id₂ f) β (T.id₂ k) (T.id₂ k')
    have hSwap : B.vcomp (B.hcomp (B.id₂ ((gpsCompL T z'' a b f).mapHom ((gpsCompR T z'' z a (T.comp₁ k k')).mapHom β))) (T.pentInv f x k k'))
        (B.hcomp mOut (B.id₂ (T.pentTgt f x k k'))) =
      B.vcomp (B.hcomp mOut (B.id₂ (T.pentSrc f x k k')))
        (B.hcomp (B.id₂ (T.comp₂ (T.id₂ f) (T.comp₂ β (T.comp₂ (T.id₂ k) (T.id₂ k'))))) (T.pentInv f x k k')) := by
      erw [B.interchange, B.id_vcomp, B.vcomp_id, B.interchange, B.vcomp_id, B.id_vcomp]; rfl
    change B.vcomp (B.hcomp (B.id₂ _) (T.pentInv f x k k'))
        (B.vcomp (B.hcomp mOut (B.id₂ (T.pentTgt f x k k'))) (T.pentTgtNat (T.id₂ f) β (T.id₂ k) (T.id₂ k'))) =
      B.vcomp (B.vcomp (B.hcomp mOut (B.id₂ (T.pentSrc f x k k'))) (T.pentSrcNat (T.id₂ f) β (T.id₂ k) (T.id₂ k')))
        (B.hcomp (T.pentInv f y k k') (B.id₂ _))
    erw [← B.vcomp_assoc, hSwap, B.vcomp_assoc, hP, ← B.vcomp_assoc]
    rfl

/-- Helper 1 for `gpsNatCompPhi_y1`: commutes `psNatReassocLR (psNatWhiskerL H α)` past 3-fold `cTo`. -/
private def strictify_reassocLR_whiskerL_step {A B₁ B₂ C D : Bicategory}
    (H : Pseudofunctor C D)
    (G₁ : Pseudofunctor B₁ C) (F₁ : Pseudofunctor A B₁)
    (G₂ : Pseudofunctor B₂ C) (F₂ : Pseudofunctor A B₂)
    (α : PseudonaturalTrans (G₁.comp F₁) (G₂.comp F₂)) :
    Strict2Mod
      ((strictifyPsNat (psNatReassocLR (psNatWhiskerL H α))).vcomp
        ((strictifyMapCompTo (H.comp G₁) F₁).vcomp ((strictifyMapCompTo H G₁).whiskerR (strictifyMap F₁))))
      (((strictifyMapCompTo (H.comp G₂) F₂).vcomp ((strictifyMapCompTo H G₂).whiskerR (strictifyMap F₂))).vcomp
        ((((strictifyMapCompFrom G₂ F₂).vcomp ((strictifyPsNat α).vcomp (strictifyMapCompTo G₁ F₁)))).whiskerL (strictifyMap H))) := by
  let P := PsNat2Cat (strictifyBicat A) (strictifyBicat D)
  let sH := strictifyMap H
  let sα := strictifyPsNat α
  let cTo1' := (strictifyMapCompTo H (G₁.comp F₁)).vcomp ((strictifyMapCompTo G₁ F₁).whiskerL sH)
  let cTo2' := (strictifyMapCompTo H (G₂.comp F₂)).vcomp ((strictifyMapCompTo G₂ F₂).whiskerL sH)
  let core1 : P.Hom2
      ((strictifyPsNat (psNatWhiskerL H α)).vcomp cTo1')
      ((strictifyMapCompTo H (G₂.comp F₂)).vcomp ((sα.vcomp (strictifyMapCompTo G₁ F₁)).whiskerL sH)) :=
    P.vcomp
      (P.hcomp (P.id₂ (strictifyMapCompTo H (G₂.comp F₂)))
        (P.eqToHom₂ (Strict2PsNat.whiskerL_vcomp sH sα (strictifyMapCompTo G₁ F₁)).symm))
      (P.vcomp
        (P.eqToHom₂ (P.assoc₁ (strictifyMapCompTo H (G₂.comp F₂)) (sα.whiskerL sH) ((strictifyMapCompTo G₁ F₁).whiskerL sH)))
        (P.vcomp
          (P.hcomp (strictifyPsNat_whiskerL_compTo_inv H α) (P.id₂ ((strictifyMapCompTo G₁ F₁).whiskerL sH)))
          (P.eqToHom₂ (P.assoc₁ (strictifyPsNat (psNatWhiskerL H α)) (strictifyMapCompTo H (G₁.comp F₁)) ((strictifyMapCompTo G₁ F₁).whiskerL sH)).symm)))
  let PC := PsNat2Cat (strictifyBicat A) (strictifyBicat C)
  let ins2 : P.Hom2
      ((sα.vcomp (strictifyMapCompTo G₁ F₁)).whiskerL sH)
      (((strictifyMapCompTo G₂ F₂).whiskerL sH).vcomp
        (((strictifyMapCompFrom G₂ F₂).vcomp (sα.vcomp (strictifyMapCompTo G₁ F₁))).whiskerL sH)) :=
    P.vcomp
      (P.eqToHom₂ (Strict2PsNat.whiskerL_vcomp sH (strictifyMapCompTo G₂ F₂) ((strictifyMapCompFrom G₂ F₂).vcomp (sα.vcomp (strictifyMapCompTo G₁ F₁)))))
      ((PC.vcomp
        (PC.eqToHom₂ (PC.assoc₁ (strictifyMapCompTo G₂ F₂) (strictifyMapCompFrom G₂ F₂) (sα.vcomp (strictifyMapCompTo G₁ F₁))))
        (PC.vcomp
          (PC.hcomp (strictifyMapComp_to_from_inv G₂ F₂) (PC.id₂ (sα.vcomp (strictifyMapCompTo G₁ F₁))))
          (PC.eqToHom₂ (PC.id_comp₁ (sα.vcomp (strictifyMapCompTo G₁ F₁))).symm))).whiskerL sH)
  let core2 : P.Hom2
      ((strictifyMapCompTo H (G₂.comp F₂)).vcomp ((sα.vcomp (strictifyMapCompTo G₁ F₁)).whiskerL sH))
      (cTo2'.vcomp (((strictifyMapCompFrom G₂ F₂).vcomp (sα.vcomp (strictifyMapCompTo G₁ F₁))).whiskerL sH)) :=
    P.vcomp
      (P.eqToHom₂ (P.assoc₁ (strictifyMapCompTo H (G₂.comp F₂)) ((strictifyMapCompTo G₂ F₂).whiskerL sH) _).symm)
      (P.hcomp (P.id₂ (strictifyMapCompTo H (G₂.comp F₂))) ins2)
  let core : P.Hom2 ((strictifyPsNat (psNatWhiskerL H α)).vcomp cTo1')
      (cTo2'.vcomp (((strictifyMapCompFrom G₂ F₂).vcomp (sα.vcomp (strictifyMapCompTo G₁ F₁))).whiskerL sH)) :=
    P.vcomp core2 core1
  have hCast :
      ∀ {K₁ K₁' K₂ K₂' : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        (hK₁ : K₁ = K₁') (hK₂ : K₂ = K₂')
        {X₁ X₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {u₁ : Strict2PsNat X₁ K₁'} {u₂ : Strict2PsNat X₂ K₂'}
        {v : Strict2PsNat X₁ X₂}
        {w : Strict2PsNat K₁ K₂} {w' : Strict2PsNat K₁' K₂'}
        (hw : HEq w w')
        (m : Strict2Mod (w'.vcomp u₁) (u₂.vcomp v)),
        Strict2Mod (w.vcomp (hK₁.symm ▸ u₁)) ((hK₂.symm ▸ u₂).vcomp v) := by
    intro K₁ K₁' K₂ K₂' hK₁ hK₂ X₁ X₂ u₁ u₂ v w w' hw m
    cases hK₁; cases hK₂; cases eq_of_heq hw; exact m
  let mMid := hCast
    (congrArg strictifyMap (psfun_comp_assoc H G₁ F₁))
    (congrArg strictifyMap (psfun_comp_assoc H G₂ F₂))
    (strictifyPsNat_heq (psfun_comp_assoc H G₁ F₁) (psfun_comp_assoc H G₂ F₂)
      (psNatReassocLR_heq (psNatWhiskerL H α)))
    core
  exact P.vcomp
    (P.hcomp (strictifyMapCompTo_assoc_inv H G₂ F₂) (P.id₂ _))
    (P.vcomp mMid
      (P.hcomp (P.id₂ (strictifyPsNat (psNatReassocLR (psNatWhiskerL H α)))) (strictifyMapCompTo_assoc H G₁ F₁)))

/-- Helper 2 for `gpsNatCompPhi_y1`: commutes `psNatReassocR (η.whiskerR F)` with `cFrom` and `cTo`. -/
private def strictify_reassocR_whiskerR_step {A B C D : Bicategory}
    (H : Pseudofunctor C D) (G : Pseudofunctor B C) (F : Pseudofunctor A B)
    {K : Pseudofunctor B D} (η : PseudonaturalTrans K (H.comp G)) :
    Strict2Mod
      ((strictifyMapCompFrom H (G.comp F)).vcomp
        ((strictifyPsNat (psNatReassocR (η.whiskerR F))).vcomp (strictifyMapCompTo K F)))
      (((strictifyMapCompTo G F).whiskerL (strictifyMap H)).vcomp
        (((strictifyMapCompFrom H G).vcomp (strictifyPsNat η)).whiskerR (strictifyMap F))) := by
  let P := PsNat2Cat (strictifyBicat A) (strictifyBicat D)
  let sH := strictifyMap H
  let sF := strictifyMap F
  let sη := strictifyPsNat η
  let cTo_HG_F := strictifyMapCompTo (H.comp G) F
  let cTo_HG := strictifyMapCompTo H G
  let cFrom_HG := strictifyMapCompFrom H G
  let base1 : P.Hom2
      ((strictifyPsNat (η.whiskerR F)).vcomp (strictifyMapCompTo K F))
      (cTo_HG_F.vcomp (sη.whiskerR sF)) :=
    strictifyPsNat_whiskerR_compTo η F
  let PB := PsNat2Cat (strictifyBicat B) (strictifyBicat D)
  let ins : P.Hom2
      (sη.whiskerR sF)
      ((cTo_HG.whiskerR sF).vcomp ((cFrom_HG.vcomp sη).whiskerR sF)) :=
    P.vcomp
      (P.eqToHom₂ (Strict2PsNat.whiskerR_vcomp cTo_HG (cFrom_HG.vcomp sη) sF))
      ((PB.vcomp
        (PB.eqToHom₂ (PB.assoc₁ cTo_HG cFrom_HG sη))
        (PB.vcomp
          (PB.hcomp (strictifyMapComp_to_from_inv H G) (PB.id₂ sη))
          (PB.eqToHom₂ (PB.id_comp₁ sη).symm))).whiskerR sF)
  let base2 : P.Hom2
      (cTo_HG_F.vcomp (sη.whiskerR sF))
      ((cTo_HG_F.vcomp (cTo_HG.whiskerR sF)).vcomp ((cFrom_HG.vcomp sη).whiskerR sF)) :=
    P.vcomp
      (P.eqToHom₂ (P.assoc₁ cTo_HG_F (cTo_HG.whiskerR sF) ((cFrom_HG.vcomp sη).whiskerR sF)).symm)
      (P.hcomp (P.id₂ cTo_HG_F) ins)
  let base3 : P.Hom2
      ((strictifyPsNat (η.whiskerR F)).vcomp (strictifyMapCompTo K F))
      (((congrArg strictifyMap (psfun_comp_assoc H G F)).symm ▸
        ((strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL sH))).vcomp
        ((cFrom_HG.vcomp sη).whiskerR sF)) :=
    P.vcomp
      (P.hcomp (strictifyMapCompTo_assoc H G F) (P.id₂ ((cFrom_HG.vcomp sη).whiskerR sF)))
      (P.vcomp base2 base1)
  have hCast :
      ∀ {L₁ L₂ : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        (hL : L₁ = L₂)
        {X₁ X₂ Y : Strict2Functor (strictifyBicat A) (strictifyBicat D)}
        {u : Strict2PsNat X₁ Y} {v : Strict2PsNat X₁ X₂}
        {w₁ : Strict2PsNat Y L₁} {w₂ : Strict2PsNat Y L₂}
        {z : Strict2PsNat X₂ L₂}
        (hw : HEq w₂ w₁)
        (m : Strict2Mod (w₁.vcomp u) ((hL.symm ▸ z).vcomp v)),
        Strict2Mod (w₂.vcomp u) (z.vcomp v) := by
    intro L₁ L₂ hL X₁ X₂ Y u v w₁ w₂ z hw m
    cases hL; cases eq_of_heq hw; exact m
  let transported : P.Hom2
      ((strictifyPsNat (psNatReassocR (η.whiskerR F))).vcomp (strictifyMapCompTo K F))
      (((strictifyMapCompTo H (G.comp F)).vcomp ((strictifyMapCompTo G F).whiskerL sH)).vcomp
        ((cFrom_HG.vcomp sη).whiskerR sF)) :=
    hCast (congrArg strictifyMap (psfun_comp_assoc H G F))
      (strictifyPsNat_heq rfl (psfun_comp_assoc H G F).symm (psNatReassocR_heq (η.whiskerR F)))
      base3
  exact P.vcomp
    (P.eqToHom₂ (P.id_comp₁ _))
    (P.vcomp
      (P.hcomp (strictifyMapComp_from_to H (G.comp F)) (P.id₂ _))
      (P.vcomp
        (P.eqToHom₂ (P.assoc₁ (strictifyMapCompFrom H (G.comp F)) (strictifyMapCompTo H (G.comp F)) _).symm)
        (P.vcomp
          (P.hcomp (P.id₂ (strictifyMapCompFrom H (G.comp F)))
            (P.eqToHom₂ (P.assoc₁ (strictifyMapCompTo H (G.comp F)) ((strictifyMapCompTo G F).whiskerL sH) ((cFrom_HG.vcomp sη).whiskerR sF))))
          (P.hcomp (P.id₂ (strictifyMapCompFrom H (G.comp F))) transported))))

/-- `CubeSpec` for composition naturality along `(k', k)`. -/
abbrev gpsNatCompSpec (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z) :
    CubeSpec (gpsDiagData T) z z'' :=
  cubeCompSpec (Δ := gpsDiagData T) k' k (T.comp₁ k k')
    (fun c => gpsCompRCompStrict T z'' z' z c k' k)

/-- Prism modification `CubePhi (gpsNatCompSpec T z'' z' z k' k) (y₁ T f)` for a single 1-cell `f`. -/
private def gpsNatCompPhi_y1_step1 (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {a b : T.Obj} (f : T.Hom₁ a b) :
    Strict2Mod
      (((y₁ T f).nat (T.comp₁ k k')).vcomp
        ((gpsCompRCompStrict T z'' z' z b k' k).whiskerR ((y₁ T f).app z)))
      ((strictifyMapCompFrom (gpsCompL T z'' a b f) (gpsCompR T z'' z a (T.comp₁ k k'))).vcomp
        ((strictifyPsNat (gpsNatCompSrc T z'' z' z a b f k' k)).vcomp
          ((strictifyMapCompTo ((gpsCompR T z'' z' b k').comp (gpsCompR T z' z b k)) (gpsCompL T z a b f)).vcomp
            ((strictifyMapCompTo (gpsCompR T z'' z' b k') (gpsCompR T z' z b k)).whiskerR (strictifyMap (gpsCompL T z a b f)))))) :=
  let P := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z'' b))
  let L := gpsCompL T z a b f
  let L'' := gpsCompL T z'' a b f
  let Ra12 := gpsCompR T z'' z a (T.comp₁ k k')
  let Rb := gpsCompR T z' z b k
  let Rb' := gpsCompR T z'' z' b k'
  let Rb12 := gpsCompR T z'' z b (T.comp₁ k k')
  let Ab := gpsCompRComp T z'' z' z b k' k
  let Ak12 := gpsAssocPsNat T z'' z a b f (T.comp₁ k k')
  let sL := strictifyMap L
  let sAb := strictifyPsNat Ab
  let sAk12 := strictifyPsNat Ak12
  let cFrom12 := strictifyMapCompFrom L'' Ra12
  let cTo12 := strictifyMapCompTo Rb12 L
  P.vcomp
    (P.hcomp (P.id₂ cFrom12)
      (P.vcomp
        (P.eqToHom₂ (P.assoc₁ (strictifyPsNat (gpsNatCompSrc T z'' z' z a b f k' k)) (strictifyMapCompTo (Rb'.comp Rb) L) ((strictifyMapCompTo Rb' Rb).whiskerR sL)))
        (P.hcomp
          (P.vcomp
            (P.hcomp (strictifyPsNat_vcomp_to Ak12 (Ab.whiskerR L)) (P.id₂ (strictifyMapCompTo (Rb'.comp Rb) L)))
            (P.vcomp
              (P.eqToHom₂ (P.assoc₁ sAk12 (strictifyPsNat (Ab.whiskerR L)) (strictifyMapCompTo (Rb'.comp Rb) L)).symm)
              (P.vcomp
                (P.hcomp (P.id₂ sAk12) (strictifyPsNat_whiskerR_compTo_inv Ab L))
                (P.eqToHom₂ (P.assoc₁ sAk12 cTo12 (sAb.whiskerR sL))))))
          (P.id₂ ((strictifyMapCompTo Rb' Rb).whiskerR sL)))))
    (P.vcomp
      (P.hcomp (P.id₂ cFrom12) (P.eqToHom₂ (P.assoc₁ (sAk12.vcomp cTo12) (sAb.whiskerR sL) ((strictifyMapCompTo Rb' Rb).whiskerR sL)).symm))
      (P.vcomp
        (P.eqToHom₂ (P.assoc₁ cFrom12 (sAk12.vcomp cTo12) ((sAb.whiskerR sL).vcomp ((strictifyMapCompTo Rb' Rb).whiskerR sL))))
        (P.hcomp (P.id₂ (cFrom12.vcomp (sAk12.vcomp cTo12)))
          (P.eqToHom₂ (Strict2PsNat.whiskerR_vcomp sAb (strictifyMapCompTo Rb' Rb) sL)))))

private def gpsNatCompPhi_y1_step2 (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {a b : T.Obj} (f : T.Hom₁ a b) :
    Strict2Mod
      ((strictifyMapCompFrom (gpsCompL T z'' a b f) (gpsCompR T z'' z a (T.comp₁ k k'))).vcomp
        ((strictifyPsNat (gpsNatCompSrc T z'' z' z a b f k' k)).vcomp
          ((strictifyMapCompTo ((gpsCompR T z'' z' b k').comp (gpsCompR T z' z b k)) (gpsCompL T z a b f)).vcomp
            ((strictifyMapCompTo (gpsCompR T z'' z' b k') (gpsCompR T z' z b k)).whiskerR (strictifyMap (gpsCompL T z a b f))))))
      (((strictifyMapCompFrom (gpsCompL T z'' a b f) (gpsCompR T z'' z a (T.comp₁ k k'))).vcomp
          (strictifyPsNat (psNatWhiskerL (gpsCompL T z'' a b f) (gpsCompRComp T z'' z' z a k' k)))).vcomp
        ((strictifyPsNat (psNatReassocR ((gpsAssocPsNat T z'' z' a b f k').whiskerR (gpsCompR T z' z a k)))).vcomp
          ((strictifyPsNat (psNatReassocLR (psNatWhiskerL (gpsCompR T z'' z' b k') (gpsAssocPsNat T z' z a b f k)))).vcomp
            ((strictifyMapCompTo ((gpsCompR T z'' z' b k').comp (gpsCompR T z' z b k)) (gpsCompL T z a b f)).vcomp
              ((strictifyMapCompTo (gpsCompR T z'' z' b k') (gpsCompR T z' z b k)).whiskerR (strictifyMap (gpsCompL T z a b f))))))) :=
  let P := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z'' b))
  let L := gpsCompL T z a b f
  let L'' := gpsCompL T z'' a b f
  let Ra := gpsCompR T z' z a k
  let Ra12 := gpsCompR T z'' z a (T.comp₁ k k')
  let Rb := gpsCompR T z' z b k
  let Rb' := gpsCompR T z'' z' b k'
  let Aa := gpsCompRComp T z'' z' z a k' k
  let Ak := gpsAssocPsNat T z' z a b f k
  let Ak' := gpsAssocPsNat T z'' z' a b f k'
  let cFrom12 := strictifyMapCompFrom L'' Ra12
  let cToRb := (strictifyMapCompTo (Rb'.comp Rb) L).vcomp ((strictifyMapCompTo Rb' Rb).whiskerR (strictifyMap L))
  let t1' := psNatReassocLR (psNatWhiskerL Rb' Ak)
  let t2' := psNatReassocR (Ak'.whiskerR Ra)
  let t3 := psNatWhiskerL L'' Aa
  P.vcomp
    (P.eqToHom₂ (P.assoc₁ cFrom12 (strictifyPsNat t3) _).symm)
    (P.hcomp (P.id₂ cFrom12)
      (P.vcomp
        (P.hcomp (P.id₂ (strictifyPsNat t3)) (P.eqToHom₂ (P.assoc₁ (strictifyPsNat t2') (strictifyPsNat t1') cToRb)))
        (P.vcomp
          (P.eqToHom₂ (P.assoc₁ (strictifyPsNat t3) ((strictifyPsNat t2').vcomp (strictifyPsNat t1')) cToRb))
          (P.hcomp
            (P.vcomp
              (P.hcomp (P.id₂ (strictifyPsNat t3)) (strictifyPsNat_vcomp_from t2' t1'))
              (P.vcomp
                (strictifyPsNat_vcomp_from t3 (t2'.vcomp t1'))
                (strictifyMod (gpsNatCompMod T z'' z' z a b f k' k))))
            (P.id₂ cToRb)))))

private def gpsNatCompPhi_y1_step3 (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {a b : T.Obj} (f : T.Hom₁ a b) :
    Strict2Mod
      (((strictifyMapCompFrom (gpsCompL T z'' a b f) (gpsCompR T z'' z a (T.comp₁ k k'))).vcomp
          (strictifyPsNat (psNatWhiskerL (gpsCompL T z'' a b f) (gpsCompRComp T z'' z' z a k' k)))).vcomp
        ((strictifyPsNat (psNatReassocR ((gpsAssocPsNat T z'' z' a b f k').whiskerR (gpsCompR T z' z a k)))).vcomp
          ((strictifyPsNat (psNatReassocLR (psNatWhiskerL (gpsCompR T z'' z' b k') (gpsAssocPsNat T z' z a b f k)))).vcomp
            ((strictifyMapCompTo ((gpsCompR T z'' z' b k').comp (gpsCompR T z' z b k)) (gpsCompL T z a b f)).vcomp
              ((strictifyMapCompTo (gpsCompR T z'' z' b k') (gpsCompR T z' z b k)).whiskerR (strictifyMap (gpsCompL T z a b f)))))))
      (((strictifyPsNat (gpsCompRComp T z'' z' z a k' k)).whiskerL (strictifyMap (gpsCompL T z'' a b f))).vcomp
        (((strictifyMapCompFrom (gpsCompL T z'' a b f) ((gpsCompR T z'' z' a k').comp (gpsCompR T z' z a k))).vcomp
          ((strictifyPsNat (psNatReassocR ((gpsAssocPsNat T z'' z' a b f k').whiskerR (gpsCompR T z' z a k)))).vcomp
            (strictifyMapCompTo ((gpsCompR T z'' z' b k').comp (gpsCompL T z' a b f)) (gpsCompR T z' z a k)))).vcomp
          (((strictifyMapCompTo (gpsCompR T z'' z' b k') (gpsCompL T z' a b f)).whiskerR (strictifyMap (gpsCompR T z' z a k))).vcomp
            (((y₁ T f).nat k).whiskerL (strictifyMap (gpsCompR T z'' z' b k')))))) :=
  let P := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z'' b))
  let L := gpsCompL T z a b f
  let L' := gpsCompL T z' a b f
  let L'' := gpsCompL T z'' a b f
  let Ra := gpsCompR T z' z a k
  let Ra' := gpsCompR T z'' z' a k'
  let Rb := gpsCompR T z' z b k
  let Rb' := gpsCompR T z'' z' b k'
  let Aa := gpsCompRComp T z'' z' z a k' k
  let Ak := gpsAssocPsNat T z' z a b f k
  let Ak' := gpsAssocPsNat T z'' z' a b f k'
  let sL'' := strictifyMap L''
  let sRa := strictifyMap Ra
  let sRb' := strictifyMap Rb'
  let sAa := strictifyPsNat Aa
  let t2' := psNatReassocR (Ak'.whiskerR Ra)
  let yk := (y₁ T f).nat k
  P.vcomp
    (P.hcomp (P.id₂ (sAa.whiskerL sL''))
      (P.vcomp
        (P.eqToHom₂ (P.assoc₁ (strictifyMapCompFrom L'' (Ra'.comp Ra)) ((strictifyPsNat t2').vcomp (strictifyMapCompTo (Rb'.comp L') Ra)) _).symm)
        (P.hcomp (P.id₂ (strictifyMapCompFrom L'' (Ra'.comp Ra)))
          (P.vcomp
            (P.eqToHom₂ (P.assoc₁ (strictifyPsNat t2') (strictifyMapCompTo (Rb'.comp L') Ra) _).symm)
            (P.hcomp (P.id₂ (strictifyPsNat t2'))
              (P.eqToHom₂ (P.assoc₁ (strictifyMapCompTo (Rb'.comp L') Ra) ((strictifyMapCompTo Rb' L').whiskerR sRa) (yk.whiskerL sRb'))))))))
    (P.vcomp
      (P.eqToHom₂ (P.assoc₁ (sAa.whiskerL sL'') (strictifyMapCompFrom L'' (Ra'.comp Ra)) _))
      (P.hcomp (strictifyPsNat_whiskerL_compFrom L'' Aa)
        (P.hcomp (P.id₂ (strictifyPsNat t2'))
          (strictify_reassocLR_whiskerL_step Rb' Rb L L' Ra Ak))))

private def gpsNatCompPhi_y1_step4 (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {a b : T.Obj} (f : T.Hom₁ a b) :
    Strict2Mod
      (((strictifyPsNat (gpsCompRComp T z'' z' z a k' k)).whiskerL (strictifyMap (gpsCompL T z'' a b f))).vcomp
        (((strictifyMapCompFrom (gpsCompL T z'' a b f) ((gpsCompR T z'' z' a k').comp (gpsCompR T z' z a k))).vcomp
          ((strictifyPsNat (psNatReassocR ((gpsAssocPsNat T z'' z' a b f k').whiskerR (gpsCompR T z' z a k)))).vcomp
            (strictifyMapCompTo ((gpsCompR T z'' z' b k').comp (gpsCompL T z' a b f)) (gpsCompR T z' z a k)))).vcomp
          (((strictifyMapCompTo (gpsCompR T z'' z' b k') (gpsCompL T z' a b f)).whiskerR (strictifyMap (gpsCompR T z' z a k))).vcomp
            (((y₁ T f).nat k).whiskerL (strictifyMap (gpsCompR T z'' z' b k'))))))
      (((gpsCompRCompStrict T z'' z' z a k' k).whiskerL ((y₁ T f).app z'')).vcomp
        ((((y₁ T f).nat k').whiskerR ((gpsDiagData T).D a k)).vcomp
          (((y₁ T f).nat k).whiskerL ((gpsDiagData T).D b k')))) :=
  let P := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z'' b))
  let L' := gpsCompL T z' a b f
  let L'' := gpsCompL T z'' a b f
  let Ra := gpsCompR T z' z a k
  let Ra' := gpsCompR T z'' z' a k'
  let Rb' := gpsCompR T z'' z' b k'
  let Aa := gpsCompRComp T z'' z' z a k' k
  let Ak' := gpsAssocPsNat T z'' z' a b f k'
  let sL'' := strictifyMap L''
  let sRa := strictifyMap Ra
  let sRb' := strictifyMap Rb'
  let sAa := strictifyPsNat Aa
  let yk := (y₁ T f).nat k
  P.vcomp
    (P.hcomp (P.eqToHom₂ (Strict2PsNat.whiskerL_vcomp sL'' sAa (strictifyMapCompTo Ra' Ra)).symm)
      (P.hcomp
        (P.vcomp
          (P.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (strictifyMapCompFrom L'' Ra') ((strictifyPsNat Ak').vcomp (strictifyMapCompTo Rb' L')) sRa).symm)
          (P.hcomp (P.id₂ ((strictifyMapCompFrom L'' Ra').whiskerR sRa))
            (P.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (strictifyPsNat Ak') (strictifyMapCompTo Rb' L') sRa).symm))
          |> fun r =>
          P.vcomp r
            (P.vcomp
              (P.eqToHom₂ (P.assoc₁ ((strictifyMapCompFrom L'' Ra').whiskerR sRa) ((strictifyPsNat Ak').whiskerR sRa) ((strictifyMapCompTo Rb' L').whiskerR sRa)))
              (P.hcomp (P.eqToHom₂ (Strict2PsNat.whiskerR_vcomp (strictifyMapCompFrom L'' Ra') (strictifyPsNat Ak') sRa)) (P.id₂ _))))
        (P.id₂ (yk.whiskerL sRb'))))
    (P.vcomp
      (P.eqToHom₂ (P.assoc₁ (sAa.whiskerL sL'') ((strictifyMapCompTo Ra' Ra).whiskerL sL'') _).symm)
      (P.hcomp (P.id₂ (sAa.whiskerL sL''))
        (P.vcomp
          (P.hcomp (P.id₂ ((strictifyMapCompTo Ra' Ra).whiskerL sL''))
            (P.eqToHom₂ (P.assoc₁ (((strictifyMapCompFrom L'' Ra').vcomp (strictifyPsNat Ak')).whiskerR sRa) ((strictifyMapCompTo Rb' L').whiskerR sRa) (yk.whiskerL sRb')).symm))
          (P.vcomp
            (P.eqToHom₂ (P.assoc₁ ((strictifyMapCompTo Ra' Ra).whiskerL sL'') (((strictifyMapCompFrom L'' Ra').vcomp (strictifyPsNat Ak')).whiskerR sRa) _))
            (P.hcomp (strictify_reassocR_whiskerR_step L'' Ra' Ra Ak') (P.id₂ _))))))

/-- Prism modification `CubePhi (gpsNatCompSpec T z'' z' z k' k) (y₁ T f)` for a single 1-cell `f`. -/
def gpsNatCompPhi_y1 (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {a b : T.Obj} (f : T.Hom₁ a b) :
    CubePhi (gpsNatCompSpec T z'' z' z k' k) (y₁ T f) :=
  let P := PsNat2Cat (strictifyBicat (T.hom z a)) (strictifyBicat (T.hom z'' b))
  P.vcomp (gpsNatCompPhi_y1_step4 T z'' z' z k' k f)
    (P.vcomp (gpsNatCompPhi_y1_step3 T z'' z' z k' k f)
      (P.vcomp (gpsNatCompPhi_y1_step2 T z'' z' z k' k f)
        (gpsNatCompPhi_y1_step1 T z'' z' z k' k f)))

/-- Prism modification `CubePhi (gpsNatCompSpec T z'' z' z k' k) (eval1G T p)` for a path `p : Path₁ T a b`. -/
def gpsNatCompPhiPath (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {a b : T.Obj} : (p : Path₁ T a b) → CubePhi (gpsNatCompSpec T z'' z' z k' k) (eval1G T p)
  | .nil => cubeCompPhiId (Δ := gpsDiagData T) k' k (T.comp₁ k k')
      (fun c => gpsCompRCompStrict T z'' z' z c k' k) _
  | .cons f p =>
      cubeCompPhiComp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun c => gpsCompRCompStrict T z'' z' z c k' k)
        (gpsNatCompPhi_y1 T z'' z' z k' k f)
        (gpsNatCompPhiPath T z'' z' z k' k p)

private theorem eval1G_append_comp' (T : GPSTricategory) {a b c : T.Obj}
    (q : Path₁ T b c) (p : Path₁ T a b) :
    eval1G T (q.append p) = Diag1Cell.comp (eval1G T q) (eval1G T p) :=
  eval1G_append T q p

theorem gpsNatCompPhiPath_append (T : GPSTricategory) (z'' z' z : T.Obj)
    (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z)
    {a b c : T.Obj} :
    ∀ (q : Path₁ T b c) (p : Path₁ T a b),
      eval1G_append_comp' T q p ▸ gpsNatCompPhiPath T z'' z' z k' k (q.append p) =
        cubeCompPhiComp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
          (fun d => gpsCompRCompStrict T z'' z' z d k' k)
          (gpsNatCompPhiPath T z'' z' z k' k q)
          (gpsNatCompPhiPath T z'' z' z k' k p)
  | .nil, p =>
      cubeCompPhiComp_idL (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun d => gpsCompRCompStrict T z'' z' z d k' k)
        (eval1G T p) (gpsNatCompPhiPath T z'' z' z k' k p)
  | .cons f q, p => by
      have ih := gpsNatCompPhiPath_append T z'' z' z k' k q p
      have hStep :
          ∀ {F F' : Diag1Cell (gpsDiagData T) a _} (h : F = F')
            (φF : CubePhi (gpsNatCompSpec T z'' z' z k' k) F)
            (φF' : CubePhi (gpsNatCompSpec T z'' z' z k' k) F'),
            h ▸ φF = φF' →
            (congrArg (Diag1Cell.comp (y₁ T f)) h) ▸
              cubeCompPhiComp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
                (fun d => gpsCompRCompStrict T z'' z' z d k' k)
                (gpsNatCompPhi_y1 T z'' z' z k' k f) φF =
            cubeCompPhiComp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
              (fun d => gpsCompRCompStrict T z'' z' z d k' k)
              (gpsNatCompPhi_y1 T z'' z' z k' k f) φF' := by
        intro F F' h φF φF' hφ
        cases h; cases hφ; rfl
      have h1 := hStep (eval1G_append_comp' T q p) (gpsNatCompPhiPath T z'' z' z k' k (q.append p)) _ ih
      have h2 := cubeCompPhiComp_assoc (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun d => gpsCompRCompStrict T z'' z' z d k' k)
        (y₁ T f) (eval1G T q) (eval1G T p)
        (gpsNatCompPhi_y1 T z'' z' z k' k f)
        (gpsNatCompPhiPath T z'' z' z k' k q)
        (gpsNatCompPhiPath T z'' z' z k' k p)
      have hTrans : ∀ {α : Type} {P : α → Type} {x y z : α} (hA : x = y) (hB : y = z) (v : P x),
          (hA.trans hB) ▸ v = hB ▸ (hA ▸ v) := by
        intro α P x y z hA hB v; cases hA; cases hB; rfl
      refine Eq.trans ?_ h2
      refine Eq.trans ?_ (congrArg (fun v => (Diag1Cell.comp_assoc (y₁ T f) (eval1G T q) (eval1G T p)).symm ▸ v) h1)
      exact hTrans (congrArg (Diag1Cell.comp (y₁ T f)) (eval1G_append_comp' T q p))
        (Diag1Cell.comp_assoc (y₁ T f) (eval1G T q) (eval1G T p)).symm _

end GPSNatCompModAndPhi

/-! ### Section 4: Composition Naturality Predicate (`gpsNatCompPred`) & `TriDHTT.st` -/

section GPSNatCompPredAndSt

/-- The composition naturality (`nat_comp`) sub-Gray-category predicate on `gpsRawGray T`. -/
def gpsNatCompPred (T : GPSTricategory) : GraySub2Pred (gpsRawGray T) where
  P {_ _} {p q} θ :=
    ∀ (z'' z' z : T.Obj) (k' : T.Hom₁ z'' z') (k : T.Hom₁ z' z),
      CubeCoh (gpsNatCompSpec T z'' z' z k' k)
        (gpsNatCompPhiPath T z'' z' z k' k p)
        (gpsNatCompPhiPath T z'' z' z k' k q)
        θ
  P_id {_ _} p := fun z'' z' z k' k =>
    cubeCompCoh_id (Δ := gpsDiagData T) k' k (T.comp₁ k k')
      (fun c => gpsCompRCompStrict T z'' z' z c k' k)
      (eval1G T p) (gpsNatCompPhiPath T z'' z' z k' k p)
  P_comp {_ _} {p q r} {θ₂ θ₁} h₂ h₁ := fun z'' z' z k' k =>
    cubeCompCoh_vcomp (Δ := gpsDiagData T) k' k (T.comp₁ k k')
      (fun c => gpsCompRCompStrict T z'' z' z c k' k)
      (gpsNatCompPhiPath T z'' z' z k' k p)
      (gpsNatCompPhiPath T z'' z' z k' k q)
      (gpsNatCompPhiPath T z'' z' z k' k r)
      θ₂ θ₁ (h₂ z'' z' z k' k) (h₁ z'' z' z k' k)
  P_whiskerL {_ _ _} q {p₁ p₂} {θ} hθ := fun z'' z' z k' k =>
    CubeCoh_transport (gpsNatCompSpec T z'' z' z k' k)
      (eval1G_append_comp' T q p₁) (eval1G_append_comp' T q p₂)
      _ _ _ _
      (gpsNatCompPhiPath_append T z'' z' z k' k q p₁)
      (gpsNatCompPhiPath_append T z'' z' z k' k q p₂)
      (Diag2Cell.whiskerL (eval1G T q) θ)
      (cubeCompCoh_whiskerL (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun d => gpsCompRCompStrict T z'' z' z d k' k)
        (eval1G T q)
        (gpsNatCompPhiPath T z'' z' z k' k q)
        (gpsNatCompPhiPath T z'' z' z k' k p₁)
        (gpsNatCompPhiPath T z'' z' z k' k p₂)
        θ (hθ z'' z' z k' k))
  P_whiskerR {_ _ _} {q₁ q₂} {η} p hη := fun z'' z' z k' k =>
    CubeCoh_transport (gpsNatCompSpec T z'' z' z k' k)
      (eval1G_append_comp' T q₁ p) (eval1G_append_comp' T q₂ p)
      _ _ _ _
      (gpsNatCompPhiPath_append T z'' z' z k' k q₁ p)
      (gpsNatCompPhiPath_append T z'' z' z k' k q₂ p)
      (Diag2Cell.whiskerR η (eval1G T p))
      (cubeCompCoh_whiskerR (Δ := gpsDiagData T) k' k (T.comp₁ k k')
        (fun d => gpsCompRCompStrict T z'' z' z d k' k)
        η (eval1G T p)
        (gpsNatCompPhiPath T z'' z' z k' k q₁)
        (gpsNatCompPhiPath T z'' z' z k' k q₂)
        (gpsNatCompPhiPath T z'' z' z k' k p)
        (hη z'' z' z k' k))

/-- Constructive GPS strictification: for any weak GPS tricategory `T`,
`st T : GrayCategory` is the strictified Gray-category with `(st T).Obj = T.Obj : Type 0`. -/
def st (T : GPSTricategory) : GrayCategory :=
  sub2Gray (gpsRawGray T) ((gpsNat2CellPred T).and (gpsNatCompPred T))

end GPSNatCompPredAndSt

end TriDHTT
