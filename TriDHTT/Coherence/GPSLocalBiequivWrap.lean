/-
  TriDHTT — Local Biequivalence Wrap-Up (`stCounitTo`, `stCounit`, `stLocalBiequiv`)
  Completes `stLocalBiequiv T a b : Biequivalence (T.hom a b) (Bicategory.ofStrict2Cat ((st T).hom a b))`
  using the frozen `stCounitApp`, `stCounitAdjEquiv`, `stCounitApp_natHom_single`, and
  `stCounitApp_natInv_app` from `GPSLocalBiequivDone.lean`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Coherence.GPSLocalBiequivDone

set_option autoImplicit false

namespace TriDHTT

/-! ## Section 1: Polymorphic `Strict2Cat` Helpers & 3-Step Counit Naturality Components -/

section CounitNatApp

private theorem s2_eqToHom₂_refl (K : Strict2Cat) {X Y : K.Obj} {f : K.Hom X Y} :
    K.eqToHom₂ (rfl : f = f) = K.id₂ f := rfl

private theorem s2_eqToHom₂_vcomp (K : Strict2Cat) {X Y : K.Obj} {f g h : K.Hom X Y}
    (h1 : f = g) (h2 : g = h) :
    K.vcomp (K.eqToHom₂ h2) (K.eqToHom₂ h1) = K.eqToHom₂ (h1.trans h2) := by
  cases h1; cases h2; exact K.id_vcomp _

private theorem s2_eqToHom₂_hcomp_left (K : Strict2Cat) {X Y Z : K.Obj}
    {f : K.Hom Y Z} {g₁ g₂ : K.Hom X Y} (h : g₁ = g₂) :
    K.hcomp (K.id₂ f) (K.eqToHom₂ h) = K.eqToHom₂ (congrArg (K.comp₁ f) h) := by
  cases h; exact K.hcomp_id f g₁

private theorem s2_eqToHom₂_hcomp_right (K : Strict2Cat) {X Y Z : K.Obj}
    {f₁ f₂ : K.Hom Y Z} {g : K.Hom X Y} (h : f₁ = f₂) :
    K.hcomp (K.eqToHom₂ h) (K.id₂ g) = K.eqToHom₂ (congrArg (fun w => K.comp₁ w g) h) := by
  cases h; exact K.hcomp_id f₁ g

private theorem s2_heq_eqToHom₂_left (K : Strict2Cat) {X Y : K.Obj}
    {f g g' : K.Hom X Y} (h : g = g') (α : K.Hom2 f g) :
    HEq (K.vcomp (K.eqToHom₂ h) α) α := by
  cases h; exact heq_of_eq (K.id_vcomp α)

private theorem s2_heq_eqToHom₂_right (K : Strict2Cat) {X Y : K.Obj}
    {f f' g : K.Hom X Y} (α : K.Hom2 f' g) (h : f = f') :
    HEq (K.vcomp α (K.eqToHom₂ h)) α := by
  cases h; exact heq_of_eq (K.vcomp_id α)

private theorem s2_heq_vcomp (K : Strict2Cat) {X Y : K.Obj}
    {f g h f' g' h' : K.Hom X Y}
    {β : K.Hom2 g h} {β' : K.Hom2 g' h'}
    {α : K.Hom2 f g} {α' : K.Hom2 f' g'}
    (hf : f = f') (hg : g = g') (hh : h = h')
    (hβ : HEq β β') (hα : HEq α α') :
    HEq (K.vcomp β α) (K.vcomp β' α') := by
  cases hf; cases hg; cases hh; cases eq_of_heq hβ; cases eq_of_heq hα; exact HEq.rfl

private theorem s2_heq_hcomp (K : Strict2Cat) {X Y Z : K.Obj}
    {f₁ g₁ f₁' g₁' : K.Hom Y Z} {f₂ g₂ f₂' g₂' : K.Hom X Y}
    {β : K.Hom2 f₁ g₁} {β' : K.Hom2 f₁' g₁'}
    {α : K.Hom2 f₂ g₂} {α' : K.Hom2 f₂' g₂'}
    (hf₁ : f₁ = f₁') (hg₁ : g₁ = g₁') (hf₂ : f₂ = f₂') (hg₂ : g₂ = g₂')
    (hβ : HEq β β') (hα : HEq α α') :
    HEq (K.hcomp β α) (K.hcomp β' α') := by
  cases hf₁; cases hg₁; cases hf₂; cases hg₂; cases eq_of_heq hβ; cases eq_of_heq hα; exact HEq.rfl

private theorem s2_eq_of_heq_eqToHom₂ (K : Strict2Cat) {X Y : K.Obj}
    {f g f' g' : K.Hom X Y} (hf : f = f') (hg : g' = g)
    (α : K.Hom2 f g) (β : K.Hom2 f' g') (h : HEq α β) :
    α = K.vcomp (K.eqToHom₂ hg) (K.vcomp β (K.eqToHom₂ hf)) := by
  cases hf; cases hg; cases eq_of_heq h; simp [K.id_vcomp, K.vcomp_id]

/-- Polymorphic 3-step isomorphism for `stCounitTo.natHom` at `(z, k)`. -/
private def s2_threeStepHom (K : Strict2Cat) {X Y Zp Zq V W : K.Obj}
    {c_q : K.Hom Y W} {y_k : K.Hom X Y} {d_π : K.Hom X Y}
    {l_q : K.Hom Zq W} {u_q : K.Hom Y Zq}
    {t_mid : K.Hom Zp Zq} {u_p : K.Hom X Zp}
    {t_k : K.Hom V W} {l_p : K.Hom Zp V} {c_p : K.Hom X V}
    (hq : c_q = K.comp₁ l_q u_q) (hp : c_p = K.comp₁ l_p u_p)
    (s1 : K.Hom2 y_k d_π)
    (s2 : K.Hom2 (K.comp₁ u_q d_π) (K.comp₁ t_mid u_p))
    (s3 : K.Hom2 (K.comp₁ l_q t_mid) (K.comp₁ t_k l_p)) :
    K.Hom2 (K.comp₁ c_q y_k) (K.comp₁ t_k c_p) :=
  K.vcomp (K.eqToHom₂ ((K.assoc₁ t_k l_p u_p).trans (congrArg (K.comp₁ t_k) hp.symm)))
    (K.vcomp (K.hcomp s3 (K.id₂ u_p))
      (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q t_mid u_p).symm)
        (K.vcomp (K.hcomp (K.id₂ l_q) s2)
          (K.vcomp (K.eqToHom₂ ((congrArg (fun w => K.comp₁ w d_π) hq).trans (K.assoc₁ l_q u_q d_π)))
            (K.hcomp (K.id₂ c_q) s1)))))

/-- Polymorphic inverse of `s2_threeStepHom`. -/
private def s2_threeStepInv (K : Strict2Cat) {X Y Zp Zq V W : K.Obj}
    {c_q : K.Hom Y W} {y_k : K.Hom X Y} {d_π : K.Hom X Y}
    {l_q : K.Hom Zq W} {u_q : K.Hom Y Zq}
    {t_mid : K.Hom Zp Zq} {u_p : K.Hom X Zp}
    {t_k : K.Hom V W} {l_p : K.Hom Zp V} {c_p : K.Hom X V}
    (hq : c_q = K.comp₁ l_q u_q) (hp : c_p = K.comp₁ l_p u_p)
    (s1i : K.Hom2 d_π y_k)
    (s2i : K.Hom2 (K.comp₁ t_mid u_p) (K.comp₁ u_q d_π))
    (s3i : K.Hom2 (K.comp₁ t_k l_p) (K.comp₁ l_q t_mid)) :
    K.Hom2 (K.comp₁ t_k c_p) (K.comp₁ c_q y_k) :=
  K.vcomp (K.hcomp (K.id₂ c_q) s1i)
    (K.vcomp (K.eqToHom₂ ((congrArg (fun w => K.comp₁ w d_π) hq).trans (K.assoc₁ l_q u_q d_π)).symm)
      (K.vcomp (K.hcomp (K.id₂ l_q) s2i)
        (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q t_mid u_p))
          (K.vcomp (K.hcomp s3i (K.id₂ u_p))
            (K.eqToHom₂ ((K.assoc₁ t_k l_p u_p).trans (congrArg (K.comp₁ t_k) hp.symm)).symm)))))

private theorem s2_threeStep_inv_hom (K : Strict2Cat) {X Y Zp Zq V W : K.Obj}
    {c_q : K.Hom Y W} {y_k : K.Hom X Y} {d_π : K.Hom X Y}
    {l_q : K.Hom Zq W} {u_q : K.Hom Y Zq}
    {t_mid : K.Hom Zp Zq} {u_p : K.Hom X Zp}
    {t_k : K.Hom V W} {l_p : K.Hom Zp V} {c_p : K.Hom X V}
    (hq : c_q = K.comp₁ l_q u_q) (hp : c_p = K.comp₁ l_p u_p)
    (s1 : K.Hom2 y_k d_π) (s1i : K.Hom2 d_π y_k) (h1 : K.vcomp s1i s1 = K.id₂ y_k)
    (s2 : K.Hom2 (K.comp₁ u_q d_π) (K.comp₁ t_mid u_p))
    (s2i : K.Hom2 (K.comp₁ t_mid u_p) (K.comp₁ u_q d_π)) (h2 : K.vcomp s2i s2 = K.id₂ _)
    (s3 : K.Hom2 (K.comp₁ l_q t_mid) (K.comp₁ t_k l_p))
    (s3i : K.Hom2 (K.comp₁ t_k l_p) (K.comp₁ l_q t_mid)) (h3 : K.vcomp s3i s3 = K.id₂ _) :
    K.vcomp (s2_threeStepInv K hq hp s1i s2i s3i) (s2_threeStepHom K hq hp s1 s2 s3) =
      K.id₂ (K.comp₁ c_q y_k) := by
  dsimp only [s2_threeStepInv, s2_threeStepHom]
  cases hq; cases hp
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.eqToHom₂ ((K.assoc₁ t_k l_p u_p).trans rfl).symm),
      s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp]
  rw [← K.vcomp_assoc (K.hcomp s3i (K.id₂ u_p)), K.interchange, h3, K.id_vcomp, K.hcomp_id, K.id_vcomp]
  rw [← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ l_q t_mid u_p)), s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp]
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ l_q) s2i), K.interchange, h2, K.id_vcomp, K.hcomp_id, K.id_vcomp]
  rw [← K.vcomp_assoc (K.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp]
  rw [K.interchange, h1, K.id_vcomp, K.hcomp_id]

private theorem s2_threeStep_hom_inv (K : Strict2Cat) {X Y Zp Zq V W : K.Obj}
    {c_q : K.Hom Y W} {y_k : K.Hom X Y} {d_π : K.Hom X Y}
    {l_q : K.Hom Zq W} {u_q : K.Hom Y Zq}
    {t_mid : K.Hom Zp Zq} {u_p : K.Hom X Zp}
    {t_k : K.Hom V W} {l_p : K.Hom Zp V} {c_p : K.Hom X V}
    (hq : c_q = K.comp₁ l_q u_q) (hp : c_p = K.comp₁ l_p u_p)
    (s1 : K.Hom2 y_k d_π) (s1i : K.Hom2 d_π y_k) (h1 : K.vcomp s1 s1i = K.id₂ d_π)
    (s2 : K.Hom2 (K.comp₁ u_q d_π) (K.comp₁ t_mid u_p))
    (s2i : K.Hom2 (K.comp₁ t_mid u_p) (K.comp₁ u_q d_π)) (h2 : K.vcomp s2 s2i = K.id₂ _)
    (s3 : K.Hom2 (K.comp₁ l_q t_mid) (K.comp₁ t_k l_p))
    (s3i : K.Hom2 (K.comp₁ t_k l_p) (K.comp₁ l_q t_mid)) (h3 : K.vcomp s3 s3i = K.id₂ _) :
    K.vcomp (s2_threeStepHom K hq hp s1 s2 s3) (s2_threeStepInv K hq hp s1i s2i s3i) =
      K.id₂ (K.comp₁ t_k c_p) := by
  dsimp only [s2_threeStepInv, s2_threeStepHom]
  cases hq; cases hp
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ (K.comp₁ l_q u_q)) s1), K.interchange, h1, K.id_vcomp, K.hcomp_id, K.id_vcomp]
  rw [← K.vcomp_assoc (K.eqToHom₂ ((congrArg (fun w => K.comp₁ w d_π) rfl).trans (K.assoc₁ l_q u_q d_π))),
      s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp]
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ l_q) s2), K.interchange, h2, K.id_vcomp, K.hcomp_id, K.id_vcomp]
  rw [← K.vcomp_assoc (K.eqToHom₂ (K.assoc₁ l_q t_mid u_p).symm), s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp]
  rw [← K.vcomp_assoc (K.hcomp s3 (K.id₂ u_p)), K.interchange, h3, K.id_vcomp, K.hcomp_id, K.id_vcomp]
  rw [s2_eqToHom₂_vcomp, s2_eqToHom₂_refl]

/-- Pointwise `(z, k)` component of `stCounitTo.natHom θ`. -/
private def stCounitTo_natHom_app (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q)
    (z : T.Obj) (k : T.Hom₁ z a) :
    (strictifyBicat (T.hom z b)).Hom2
      ((((stCounitApp T q).val.vcomp (y₂_st T ((θ.val.app a).app (T.id₁ a)).eval₁).val).app z).app k)
      (((θ.val.vcomp (stCounitApp T p).val).app z).app k) :=
  s2_threeStepHom (strictifyBicat (T.hom z b))
    (stCounitApp_app_eq T q z k)
    (stCounitApp_app_eq T p z k)
    (strictifyMap_to_single_inv (gpsCompR T z a b k) ((θ.val.app a).app (T.id₁ a)))
    ((θ.val.nat k).app (T.id₁ a))
    ((θ.val.app z).natInv (.cons (T.leftUnitor₂ k) .nil))

/-- Pointwise `(z, k)` component of `stCounitTo.natInv θ`. -/
private def stCounitTo_natInv_app (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q)
    (z : T.Obj) (k : T.Hom₁ z a) :
    (strictifyBicat (T.hom z b)).Hom2
      (((θ.val.vcomp (stCounitApp T p).val).app z).app k)
      ((((stCounitApp T q).val.vcomp (y₂_st T ((θ.val.app a).app (T.id₁ a)).eval₁).val).app z).app k) :=
  s2_threeStepInv (strictifyBicat (T.hom z b))
    (stCounitApp_app_eq T q z k)
    (stCounitApp_app_eq T p z k)
    (strictifyMap_to_single_hom (gpsCompR T z a b k) ((θ.val.app a).app (T.id₁ a)))
    ((θ.val.natInv k).app (T.id₁ a))
    ((θ.val.app z).natHom (.cons (T.leftUnitor₂ k) .nil))

private theorem stCounitTo_nat_inv_hom_app (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q)
    (z : T.Obj) (k : T.Hom₁ z a) :
    (strictifyBicat (T.hom z b)).vcomp
      (stCounitTo_natInv_app T θ z k) (stCounitTo_natHom_app T θ z k) =
      (strictifyBicat (T.hom z b)).id₂ _ :=
  s2_threeStep_inv_hom (strictifyBicat (T.hom z b))
    (stCounitApp_app_eq T q z k)
    (stCounitApp_app_eq T p z k)
    _ _ (strictifyMap_to_single_hom_inv (gpsCompR T z a b k) ((θ.val.app a).app (T.id₁ a)))
    _ _ (congrArg (fun m => m.app (T.id₁ a)) (θ.val.nat_inv_hom k))
    _ _ ((θ.val.app z).nat_hom_inv (.cons (T.leftUnitor₂ k) .nil))

private theorem stCounitTo_nat_hom_inv_app (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q)
    (z : T.Obj) (k : T.Hom₁ z a) :
    (strictifyBicat (T.hom z b)).vcomp
      (stCounitTo_natHom_app T θ z k) (stCounitTo_natInv_app T θ z k) =
      (strictifyBicat (T.hom z b)).id₂ _ :=
  s2_threeStep_hom_inv (strictifyBicat (T.hom z b))
    (stCounitApp_app_eq T q z k)
    (stCounitApp_app_eq T p z k)
    _ _ (strictifyMap_to_single_inv_hom (gpsCompR T z a b k) ((θ.val.app a).app (T.id₁ a)))
    _ _ (congrArg (fun m => m.app (T.id₁ a)) (θ.val.nat_hom_inv k))
    _ _ ((θ.val.app z).nat_inv_hom (.cons (T.leftUnitor₂ k) .nil))

end CounitNatApp

/-! ## Section 2: `Strict2Mod` Naturality of `stCounitTo.natHom` (`stCounitTo_natHom_mod`) -/

section CounitNatMod

/-- For a `Strict2PsNat θ : F ⇒ G` and a 2-cell `α : f₁ ∘ g₁ ⇒ f₂ ∘ g₂`,
derives the mixed `natInv`/`natHom` square:
`(G f₂ ◁ θ.natInv g₂) • (G α ▷ θ.app X) • (G f₁ ◁ θ.natHom g₁) =
 (θ.natHom f₂ ▷ F g₂) • (θ.app Z ◁ F α) • (θ.natInv f₁ ▷ F g₁)`. -/
private theorem s2_psnat_natInv_square {A B : Strict2Cat} {F G : Strict2Functor A B}
    (θ : Strict2PsNat F G) {X Y1 Y2 Z : A.Obj}
    (f1 : A.Hom Y1 Z) (g1 : A.Hom X Y1) (f2 : A.Hom Y2 Z) (g2 : A.Hom X Y2)
    (α : A.Hom2 (A.comp₁ f1 g1) (A.comp₁ f2 g2)) :
    let Gα : B.Hom2 (B.comp₁ (G.mapHom f1) (G.mapHom g1)) (B.comp₁ (G.mapHom f2) (G.mapHom g2)) :=
      B.vcomp (B.eqToHom₂ (G.map_comp₁ f2 g2))
        (B.vcomp (G.mapHom2 α) (B.eqToHom₂ (G.map_comp₁ f1 g1).symm))
    let Fα : B.Hom2 (B.comp₁ (F.mapHom f1) (F.mapHom g1)) (B.comp₁ (F.mapHom f2) (F.mapHom g2)) :=
      B.vcomp (B.eqToHom₂ (F.map_comp₁ f2 g2))
        (B.vcomp (F.mapHom2 α) (B.eqToHom₂ (F.map_comp₁ f1 g1).symm))
    B.vcomp (B.hcomp (B.id₂ (G.mapHom f2)) (θ.natInv g2))
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (G.mapHom g2) (θ.app X)))
        (B.vcomp (B.hcomp Gα (B.id₂ (θ.app X)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (G.mapHom g1) (θ.app X)).symm)
            (B.hcomp (B.id₂ (G.mapHom f1)) (θ.natHom g1))))) =
    B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (θ.app Y2) (F.mapHom g2)))
      (B.vcomp (B.hcomp (θ.natHom f2) (B.id₂ (F.mapHom g2)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f2) (F.mapHom g2)).symm)
          (B.vcomp (B.hcomp (B.id₂ (θ.app Z)) Fα)
            (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f1) (F.mapHom g1)))
              (B.vcomp (B.hcomp (θ.natInv f1) (B.id₂ (F.mapHom g1)))
                (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (θ.app Y1) (F.mapHom g1)).symm)))))) := by
  intro Gα Fα
  have hnat := θ.nat_naturality α
  have hc1 := θ.nat_comp f1 g1
  have hc2 := θ.nat_comp f2 g2
  have h0 : B.vcomp (B.hcomp (B.eqToHom₂ (G.map_comp₁ f2 g2)) (B.id₂ (θ.app X)))
      (B.vcomp (θ.natHom (A.comp₁ f2 g2)) (B.hcomp (B.id₂ (θ.app Z)) (B.eqToHom₂ (F.map_comp₁ f2 g2).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (G.mapHom g2) (θ.app X)).symm)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom f2)) (θ.natHom g2))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (θ.app Y2) (F.mapHom g2)))
            (B.vcomp (B.hcomp (θ.natHom f2) (B.id₂ (F.mapHom g2)))
              (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f2) (F.mapHom g2)).symm)))) := by
    have h2 := congrArg (fun w =>
      B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (G.mapHom g2) (θ.app X)).symm)
        (B.vcomp w (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f2) (F.mapHom g2)).symm))) hc2
    rw [s2_eqToHom₂_hcomp_right, s2_eqToHom₂_hcomp_left]
    simp only [B.vcomp_assoc] at h2 ⊢
    rw [← B.vcomp_assoc (B.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp] at h2
    exact h2
  have h1 : B.vcomp (B.hcomp (B.eqToHom₂ (G.map_comp₁ f1 g1)) (B.id₂ (θ.app X)))
      (B.vcomp (θ.natHom (A.comp₁ f1 g1)) (B.hcomp (B.id₂ (θ.app Z)) (B.eqToHom₂ (F.map_comp₁ f1 g1).symm))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (G.mapHom g1) (θ.app X)).symm)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom f1)) (θ.natHom g1))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (θ.app Y1) (F.mapHom g1)))
            (B.vcomp (B.hcomp (θ.natHom f1) (B.id₂ (F.mapHom g1)))
              (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f1) (F.mapHom g1)).symm)))) := by
    have h2 := congrArg (fun w =>
      B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (G.mapHom g1) (θ.app X)).symm)
        (B.vcomp w (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f1) (F.mapHom g1)).symm))) hc1
    rw [s2_eqToHom₂_hcomp_right, s2_eqToHom₂_hcomp_left]
    simp only [B.vcomp_assoc] at h2 ⊢
    rw [← B.vcomp_assoc (B.eqToHom₂ _), s2_eqToHom₂_vcomp, s2_eqToHom₂_vcomp] at h2
    exact h2
  have hcomb : B.vcomp (B.hcomp Gα (B.id₂ (θ.app X)))
      (B.vcomp (B.hcomp (B.eqToHom₂ (G.map_comp₁ f1 g1)) (B.id₂ (θ.app X)))
        (B.vcomp (θ.natHom (A.comp₁ f1 g1)) (B.hcomp (B.id₂ (θ.app Z)) (B.eqToHom₂ (F.map_comp₁ f1 g1).symm)))) =
      B.vcomp
        (B.vcomp (B.hcomp (B.eqToHom₂ (G.map_comp₁ f2 g2)) (B.id₂ (θ.app X)))
          (B.vcomp (θ.natHom (A.comp₁ f2 g2)) (B.hcomp (B.id₂ (θ.app Z)) (B.eqToHom₂ (F.map_comp₁ f2 g2).symm))))
        (B.hcomp (B.id₂ (θ.app Z)) Fα) := by
    dsimp only [Gα, Fα]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp _ (B.id₂ (θ.app X))), B.interchange, B.id_vcomp,
        B.vcomp_assoc (B.eqToHom₂ (G.map_comp₁ f2 g2)),
        B.vcomp_assoc (G.mapHom2 α), s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, B.vcomp_id]
    have hR1 : B.vcomp (B.hcomp (B.id₂ (θ.app Z)) (B.eqToHom₂ (F.map_comp₁ f2 g2).symm))
        (B.hcomp (B.id₂ (θ.app Z)) (B.vcomp (B.eqToHom₂ (F.map_comp₁ f2 g2))
          (B.vcomp (F.mapHom2 α) (B.eqToHom₂ (F.map_comp₁ f1 g1).symm)))) =
        B.vcomp (B.hcomp (B.id₂ (θ.app Z)) (F.mapHom2 α))
          (B.hcomp (B.id₂ (θ.app Z)) (B.eqToHom₂ (F.map_comp₁ f1 g1).symm)) := by
      rw [B.interchange, B.id_vcomp, ← B.vcomp_assoc (B.eqToHom₂ (F.map_comp₁ f2 g2).symm),
          s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, B.id_vcomp, B.interchange, B.id_vcomp]
    rw [hR1]
    have hL1 : B.hcomp (B.vcomp (B.eqToHom₂ (G.map_comp₁ f2 g2)) (G.mapHom2 α)) (B.id₂ (θ.app X)) =
        B.vcomp (B.hcomp (B.eqToHom₂ (G.map_comp₁ f2 g2)) (B.id₂ (θ.app X)))
          (B.hcomp (G.mapHom2 α) (B.id₂ (θ.app X))) := by
      rw [B.interchange, B.id_vcomp]
    rw [hL1]
    simp only [B.vcomp_assoc]
    rw [← B.vcomp_assoc (B.hcomp (G.mapHom2 α) (B.id₂ (θ.app X))), ← hnat, B.vcomp_assoc]
  rw [h1, h0] at hcomb
  have hfin := congrArg (fun w =>
    B.vcomp (B.hcomp (B.id₂ (G.mapHom f2)) (θ.natInv g2))
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (G.mapHom g2) (θ.app X)))
        (B.vcomp w
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f1) (F.mapHom g1)))
            (B.vcomp (B.hcomp (θ.natInv f1) (B.id₂ (F.mapHom g1)))
              (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (θ.app Y1) (F.mapHom g1)).symm)))))) hcomb
  simp only [B.vcomp_assoc] at hfin
  rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f1) (F.mapHom g1)).symm),
      s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp (θ.natHom f1) (B.id₂ (F.mapHom g1))),
      B.interchange, θ.nat_hom_inv, B.id_vcomp, B.hcomp_id, B.id_vcomp,
      s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, B.vcomp_id] at hfin
  have hRcancel : B.vcomp (B.hcomp (B.id₂ (G.mapHom f2)) (θ.natInv g2))
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (G.mapHom g2) (θ.app X)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (G.mapHom g2) (θ.app X)).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom f2)) (θ.natHom g2))
            (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (θ.app Y2) (F.mapHom g2)))
              (B.vcomp (B.hcomp (θ.natHom f2) (B.id₂ (F.mapHom g2)))
                (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f2) (F.mapHom g2)).symm)
                  (B.vcomp (B.hcomp (B.id₂ (θ.app Z)) Fα)
                    (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f1) (F.mapHom g1)))
                      (B.vcomp (B.hcomp (θ.natInv f1) (B.id₂ (F.mapHom g1)))
                        (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (θ.app Y1) (F.mapHom g1)).symm)))))))))) =
      B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (θ.app Y2) (F.mapHom g2)))
        (B.vcomp (B.hcomp (θ.natHom f2) (B.id₂ (F.mapHom g2)))
          (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f2) (F.mapHom g2)).symm)
            (B.vcomp (B.hcomp (B.id₂ (θ.app Z)) Fα)
              (B.vcomp (B.eqToHom₂ (B.assoc₁ (θ.app Z) (F.mapHom f1) (F.mapHom g1)))
                (B.vcomp (B.hcomp (θ.natInv f1) (B.id₂ (F.mapHom g1)))
                  (B.eqToHom₂ (B.assoc₁ (G.mapHom f1) (θ.app Y1) (F.mapHom g1)).symm)))))) := by
    rw [← B.vcomp_assoc (B.eqToHom₂ (B.assoc₁ (G.mapHom f2) (G.mapHom g2) (θ.app X))),
        s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom f2)) (θ.natInv g2)),
        B.interchange, θ.nat_inv_hom, B.id_vcomp, B.hcomp_id, B.id_vcomp]
  exact hfin.trans hRcancel

private theorem psnat2cat_eqToHom₂_app {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ η : Strict2PsNat F G} (h : θ = η) (x : A.Obj) :
    ((PsNat2Cat A B).eqToHom₂ h).app x = B.eqToHom₂ (congrArg (fun τ => τ.app x) h) := by
  cases h; rfl

private theorem s2_eqToHom₂_vcomp_right (K : Strict2Cat) {X Y : K.Obj} {f g h k : K.Hom X Y}
    (h1 : g = h) (h2 : h = k) (α : K.Hom2 f g) :
    K.vcomp (K.eqToHom₂ h2) (K.vcomp (K.eqToHom₂ h1) α) = K.vcomp (K.eqToHom₂ (h1.trans h2)) α := by
  rw [← K.vcomp_assoc, s2_eqToHom₂_vcomp]

private theorem s2_hcomp_vcomp_left (K : Strict2Cat) {X Y Z : K.Obj}
    {f : K.Hom Y Z} {g₁ g₂ g₃ : K.Hom X Y} (β : K.Hom2 g₂ g₃) (α : K.Hom2 g₁ g₂) :
    K.hcomp (K.id₂ f) (K.vcomp β α) = K.vcomp (K.hcomp (K.id₂ f) β) (K.hcomp (K.id₂ f) α) := by
  rw [K.interchange, K.id_vcomp]

private theorem s2_hcomp_vcomp_right (K : Strict2Cat) {X Y Z : K.Obj}
    {f₁ f₂ f₃ : K.Hom Y Z} {g : K.Hom X Y} (β : K.Hom2 f₂ f₃) (α : K.Hom2 f₁ f₂) :
    K.hcomp (K.vcomp β α) (K.id₂ g) = K.vcomp (K.hcomp β (K.id₂ g)) (K.hcomp α (K.id₂ g)) := by
  rw [K.interchange, K.id_vcomp]

private theorem s2_inter_swap (K : Strict2Cat) {X Y Z : K.Obj}
    {u u' : K.Hom Y Z} {v v' : K.Hom X Y} (α : K.Hom2 u u') (β : K.Hom2 v v') :
    K.vcomp (K.hcomp α (K.id₂ v')) (K.hcomp (K.id₂ u) β) =
      K.vcomp (K.hcomp (K.id₂ u') β) (K.hcomp α (K.id₂ v)) := by
  rw [K.interchange, K.interchange, K.id_vcomp, K.vcomp_id, K.id_vcomp, K.vcomp_id]

private theorem s2_hcomp_assoc_Lw (K : Strict2Cat) {W X Y Z : K.Obj}
    {a a' : K.Hom Y Z} (α : K.Hom2 a a') (b : K.Hom X Y) (c : K.Hom W X) :
    K.hcomp (K.hcomp α (K.id₂ b)) (K.id₂ c) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ a' b c).symm)
        (K.vcomp (K.hcomp α (K.id₂ (K.comp₁ b c))) (K.eqToHom₂ (K.assoc₁ a b c))) := by
  have h := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ a' b c).symm))
    (K.hcomp_assoc α (K.id₂ b) (K.id₂ c))
  rw [← K.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp, K.hcomp_id] at h
  exact h

private theorem s2_hcomp_assoc_Mw (K : Strict2Cat) {W X Y Z : K.Obj}
    (a : K.Hom Y Z) {b b' : K.Hom X Y} (β : K.Hom2 b b') (c : K.Hom W X) :
    K.hcomp (K.hcomp (K.id₂ a) β) (K.id₂ c) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ a b' c).symm)
        (K.vcomp (K.hcomp (K.id₂ a) (K.hcomp β (K.id₂ c))) (K.eqToHom₂ (K.assoc₁ a b c))) := by
  have h := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ a b' c).symm))
    (K.hcomp_assoc (K.id₂ a) β (K.id₂ c))
  rw [← K.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp] at h
  exact h

private theorem s2_hcomp_assoc_Rw (K : Strict2Cat) {W X Y Z : K.Obj}
    (a : K.Hom Y Z) (b : K.Hom X Y) {c c' : K.Hom W X} (γ : K.Hom2 c c') :
    K.hcomp (K.id₂ (K.comp₁ a b)) γ =
      K.vcomp (K.eqToHom₂ (K.assoc₁ a b c').symm)
        (K.vcomp (K.hcomp (K.id₂ a) (K.hcomp (K.id₂ b) γ)) (K.eqToHom₂ (K.assoc₁ a b c))) := by
  have h := congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ a b c').symm))
    (K.hcomp_assoc (K.id₂ a) (K.id₂ b) γ)
  rw [← K.vcomp_assoc, s2_eqToHom₂_vcomp, s2_eqToHom₂_refl, K.id_vcomp, K.hcomp_id] at h
  exact h

/-- Polymorphic `Strict2Cat` core for `stCounitTo_natHom_mod` (naturality in `k` along `Φ : k ⇒ k'`). -/
private theorem s2_counitNatMod_core (K : Strict2Cat)
    {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : K.Obj}
    {F_e : K.Hom A0 A2} {M_e : K.Hom A1 A3} {N_e : K.Hom A8 A10} {G_e : K.Hom A9 A11}
    {y_k d_π_k : K.Hom A0 A1} {y_k' d_π_k' : K.Hom A2 A3}
    {u_q_k : K.Hom A1 A5} {u_q_k' : K.Hom A3 A7}
    {u_p_k : K.Hom A0 A4} {u_p_k' : K.Hom A2 A6}
    {l_q_k : K.Hom A5 A9} {l_q_k' : K.Hom A7 A11}
    {l_p_k : K.Hom A4 A8} {l_p_k' : K.Hom A6 A10}
    {c_q_k : K.Hom A1 A9} {c_q_k' : K.Hom A3 A11}
    {c_p_k : K.Hom A0 A8} {c_p_k' : K.Hom A2 A10}
    {t_mid_k : K.Hom A4 A5} {t_mid_k' : K.Hom A6 A7}
    {t_k : K.Hom A8 A9} {t_k' : K.Hom A10 A11}
    {s_p : K.Hom A4 A6} {s_q : K.Hom A5 A7}
    (hq_k : c_q_k = K.comp₁ l_q_k u_q_k) (hq_k' : c_q_k' = K.comp₁ l_q_k' u_q_k')
    (hp_k : c_p_k = K.comp₁ l_p_k u_p_k) (hp_k' : c_p_k' = K.comp₁ l_p_k' u_p_k')
    (s1_k : K.Hom2 y_k d_π_k) (s1_k' : K.Hom2 y_k' d_π_k')
    (n_k : K.Hom2 (K.comp₁ u_q_k d_π_k) (K.comp₁ t_mid_k u_p_k))
    (n_k' : K.Hom2 (K.comp₁ u_q_k' d_π_k') (K.comp₁ t_mid_k' u_p_k'))
    (t_k_inv : K.Hom2 (K.comp₁ l_q_k t_mid_k) (K.comp₁ t_k l_p_k))
    (t_k'_inv : K.Hom2 (K.comp₁ l_q_k' t_mid_k') (K.comp₁ t_k' l_p_k'))
    (y_natHom : K.Hom2 (K.comp₁ y_k' F_e) (K.comp₁ M_e y_k))
    (c_q_natHom : K.Hom2 (K.comp₁ c_q_k' M_e) (K.comp₁ G_e c_q_k))
    (c_p_natHom : K.Hom2 (K.comp₁ c_p_k' F_e) (K.comp₁ N_e c_p_k))
    (t_natHom : K.Hom2 (K.comp₁ t_k' N_e) (K.comp₁ G_e t_k))
    (lq_nat : K.Hom2 (K.comp₁ l_q_k' s_q) (K.comp₁ G_e l_q_k))
    (lp_nat : K.Hom2 (K.comp₁ l_p_k' s_p) (K.comp₁ N_e l_p_k))
    (φ_q : K.Hom2 (K.comp₁ u_q_k' M_e) (K.comp₁ s_q u_q_k))
    (φ_p : K.Hom2 (K.comp₁ u_p_k' F_e) (K.comp₁ s_p u_p_k))
    (t_nat_sa : K.Hom2 (K.comp₁ t_mid_k' s_p) (K.comp₁ s_q t_mid_k))
    (σ_b_nat : K.Hom2 (K.comp₁ M_e d_π_k) (K.comp₁ d_π_k' F_e))
    (hcq_nat : HEq c_q_natHom
      (K.vcomp (K.hcomp lq_nat (K.id₂ u_q_k))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' s_q u_q_k).symm)
          (K.hcomp (K.id₂ l_q_k') φ_q))))
    (hcp_nat : HEq c_p_natHom
      (K.vcomp (K.hcomp lp_nat (K.id₂ u_p_k))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ l_p_k' s_p u_p_k).symm)
          (K.hcomp (K.id₂ l_p_k') φ_p))))
    (hy_nat : K.vcomp σ_b_nat (K.vcomp (K.hcomp (K.id₂ M_e) s1_k) y_natHom) =
      K.hcomp s1_k' (K.id₂ F_e))
    (hcube :
      K.vcomp (K.hcomp (K.id₂ s_q) n_k)
        (K.vcomp (K.eqToHom₂ (K.assoc₁ s_q u_q_k d_π_k))
          (K.vcomp (K.hcomp φ_q (K.id₂ d_π_k))
            (K.eqToHom₂ (K.assoc₁ u_q_k' M_e d_π_k).symm))) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ s_q t_mid_k u_p_k))
        (K.vcomp (K.hcomp t_nat_sa (K.id₂ u_p_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_mid_k' s_p u_p_k).symm)
            (K.vcomp (K.hcomp (K.id₂ t_mid_k') φ_p)
              (K.vcomp (K.eqToHom₂ (K.assoc₁ t_mid_k' u_p_k' F_e))
                (K.vcomp (K.hcomp n_k' (K.id₂ F_e))
                  (K.vcomp (K.eqToHom₂ (K.assoc₁ u_q_k' d_π_k' F_e).symm)
                    (K.hcomp (K.id₂ u_q_k') σ_b_nat))))))))
    (ht_sq :
      K.vcomp (K.hcomp (K.id₂ G_e) t_k_inv)
        (K.vcomp (K.eqToHom₂ (K.assoc₁ G_e l_q_k t_mid_k))
          (K.vcomp (K.hcomp lq_nat (K.id₂ t_mid_k))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' s_q t_mid_k).symm)
              (K.hcomp (K.id₂ l_q_k') t_nat_sa)))) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ G_e t_k l_p_k))
        (K.vcomp (K.hcomp t_natHom (K.id₂ l_p_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_k' N_e l_p_k).symm)
            (K.vcomp (K.hcomp (K.id₂ t_k') lp_nat)
              (K.vcomp (K.eqToHom₂ (K.assoc₁ t_k' l_p_k' s_p))
                (K.vcomp (K.hcomp t_k'_inv (K.id₂ s_p))
                  (K.eqToHom₂ (K.assoc₁ l_q_k' t_mid_k' s_p).symm))))))) :
    let m_k := s2_threeStepHom K hq_k hp_k s1_k n_k t_k_inv
    let m_k' := s2_threeStepHom K hq_k' hp_k' s1_k' n_k' t_k'_inv
    K.vcomp (K.hcomp (K.id₂ G_e) m_k)
      (K.vcomp (K.eqToHom₂ (K.assoc₁ G_e c_q_k y_k))
        (K.vcomp (K.hcomp c_q_natHom (K.id₂ y_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ c_q_k' M_e y_k).symm)
            (K.vcomp (K.hcomp (K.id₂ c_q_k') y_natHom)
              (K.eqToHom₂ (K.assoc₁ c_q_k' y_k' F_e)))))) =
    K.vcomp
      (K.vcomp (K.eqToHom₂ (K.assoc₁ G_e t_k c_p_k))
        (K.vcomp (K.hcomp t_natHom (K.id₂ c_p_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_k' N_e c_p_k).symm)
            (K.vcomp (K.hcomp (K.id₂ t_k') c_p_natHom)
              (K.eqToHom₂ (K.assoc₁ t_k' c_p_k' F_e))))))
      (K.hcomp m_k' (K.id₂ F_e)) := by
  cases hq_k; cases hq_k'; cases hp_k; cases hp_k'
  have hcq := s2_eq_of_heq_eqToHom₂ K
    (K.assoc₁ l_q_k' u_q_k' M_e) (K.assoc₁ G_e l_q_k u_q_k) c_q_natHom _ hcq_nat
  have hcp := s2_eq_of_heq_eqToHom₂ K
    (K.assoc₁ l_p_k' u_p_k' F_e) (K.assoc₁ N_e l_p_k u_p_k) c_p_natHom _ hcp_nat
  rw [hcq, hcp]
  dsimp only [s2_threeStepHom]
  -- Normalize all `hcomp`s to right-associated form on both sides
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_left, s2_eqToHom₂_hcomp_right,
    s2_hcomp_assoc_Lw, s2_hcomp_assoc_Mw, s2_hcomp_assoc_Rw,
    K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_vcomp,
    s2_eqToHom₂_refl, K.id_vcomp]
  -- Step 1: On LHS, swap `s1_k` past `lq_nat` and `φ_q`
  have hsw1 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ (K.comp₁ l_q_k' s_q) (K.comp₁ u_q_k y_k))),
      K.vcomp (K.hcomp (K.id₂ G_e) (K.hcomp (K.id₂ l_q_k) (K.hcomp (K.id₂ u_q_k) s1_k)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ G_e l_q_k (K.comp₁ u_q_k y_k)))
          (K.vcomp (K.hcomp lq_nat (K.id₂ (K.comp₁ u_q_k y_k))) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ G_e l_q_k (K.comp₁ u_q_k d_π_k)))
        (K.vcomp (K.hcomp lq_nat (K.id₂ (K.comp₁ u_q_k d_π_k)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' s_q (K.comp₁ u_q_k d_π_k)).symm)
            (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ s_q) (K.hcomp (K.id₂ u_q_k) s1_k)))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' s_q (K.comp₁ u_q_k y_k))) rest)))) := by
    intro f0 rest
    have hs := s2_inter_swap K lq_nat (K.hcomp (K.id₂ u_q_k) s1_k)
    have hL := congrArg (fun w => K.vcomp (K.eqToHom₂ (K.assoc₁ G_e l_q_k (K.comp₁ u_q_k d_π_k))) (K.vcomp w rest)) hs.symm
    simp only [s2_hcomp_assoc_Rw, K.vcomp_assoc, s2_eqToHom₂_vcomp_right,
      s2_eqToHom₂_refl, K.id_vcomp] at hL
    exact hL
  have hsw2 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_q_k' (K.comp₁ (K.comp₁ u_q_k' M_e) y_k))),
      K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ s_q) (K.hcomp (K.id₂ u_q_k) s1_k)))
        (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ s_q u_q_k y_k)))
          (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp φ_q (K.id₂ y_k))) rest)) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ s_q u_q_k d_π_k)))
        (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp φ_q (K.id₂ d_π_k)))
          (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ u_q_k' M_e d_π_k).symm))
            (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') (K.hcomp (K.id₂ M_e) s1_k)))
              (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ u_q_k' M_e y_k))) rest)))) := by
    intro f0 rest
    have hs := congrArg (K.hcomp (K.id₂ l_q_k')) (s2_inter_swap K φ_q s1_k).symm
    simp only [s2_hcomp_vcomp_left, s2_hcomp_assoc_Rw, s2_eqToHom₂_hcomp_left,
      K.vcomp_assoc] at hs
    have hL := congrArg (fun w => K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ s_q u_q_k d_π_k))) (K.vcomp w rest)) hs
    simp only [K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp] at hL
    exact hL
  have hsw3 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ (K.comp₁ l_q_k' s_q) (K.comp₁ u_q_k d_π_k))),
      K.vcomp (K.hcomp (K.id₂ G_e) (K.hcomp (K.id₂ l_q_k) n_k))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ G_e l_q_k (K.comp₁ u_q_k d_π_k)))
          (K.vcomp (K.hcomp lq_nat (K.id₂ (K.comp₁ u_q_k d_π_k))) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ G_e l_q_k (K.comp₁ t_mid_k u_p_k)))
        (K.vcomp (K.hcomp lq_nat (K.id₂ (K.comp₁ t_mid_k u_p_k)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' s_q (K.comp₁ t_mid_k u_p_k)).symm)
            (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ s_q) n_k))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' s_q (K.comp₁ u_q_k d_π_k))) rest)))) := by
    intro f0 rest
    have hs := s2_inter_swap K lq_nat n_k
    have hL := congrArg (fun w => K.vcomp (K.eqToHom₂ (K.assoc₁ G_e l_q_k (K.comp₁ t_mid_k u_p_k))) (K.vcomp w rest)) hs.symm
    simp only [s2_hcomp_assoc_Rw, K.vcomp_assoc, s2_eqToHom₂_vcomp_right,
      s2_eqToHom₂_refl, K.id_vcomp] at hL
    exact hL
  rw [hsw1]
  simp only [s2_eqToHom₂_vcomp_right]
  rw [hsw2]
  simp only [s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp]
  rw [hsw3]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 4: Apply `hcube` inside `K.hcomp (K.id₂ l_q_k') _`!
  have hcubeL : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_q_k' (K.comp₁ u_q_k' (K.comp₁ M_e d_π_k)))),
      K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ s_q) n_k))
        (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ s_q u_q_k d_π_k)))
          (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp φ_q (K.id₂ d_π_k)))
            (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ u_q_k' M_e d_π_k).symm)) rest))) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ s_q t_mid_k u_p_k)))
        (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp t_nat_sa (K.id₂ u_p_k)))
          (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ t_mid_k' s_p u_p_k).symm))
            (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ t_mid_k') φ_p))
              (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ t_mid_k' u_p_k' F_e)))
                (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp n_k' (K.id₂ F_e)))
                  (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ u_q_k' d_π_k' F_e).symm))
                    (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') σ_b_nat)) rest))))))) := by
    intro f0 rest
    have h1 := congrArg (fun w => K.vcomp (K.hcomp (K.id₂ l_q_k') w) rest) hcube
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_left, K.vcomp_assoc] at h1
    exact h1
  rw [hcubeL]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 5: Apply `hy_nat` inside `K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') _)`!
  have hyL : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_q_k' (K.comp₁ u_q_k' (K.comp₁ y_k' F_e)))),
      K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') σ_b_nat))
        (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') (K.hcomp (K.id₂ M_e) s1_k)))
          (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') y_natHom)) rest)) =
      K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') (K.hcomp s1_k' (K.id₂ F_e)))) rest := by
    intro f0 rest
    have h1 := congrArg (fun w => K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ u_q_k') w)) rest) hy_nat
    simp only [s2_hcomp_vcomp_left, K.vcomp_assoc] at h1
    exact h1
  rw [hyL]
  -- Step 6: Apply `ht_sq` right-whiskered by `u_p_k`!
  have htsqR : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_q_k' (K.comp₁ t_mid_k' (K.comp₁ s_p u_p_k)))),
      K.vcomp (K.hcomp (K.id₂ G_e) (K.hcomp t_k_inv (K.id₂ u_p_k)))
        (K.vcomp (K.eqToHom₂ ((K.assoc₁ G_e l_q_k (K.comp₁ t_mid_k u_p_k)).trans
          (congrArg (K.comp₁ G_e) (K.assoc₁ l_q_k t_mid_k u_p_k).symm)))
          (K.vcomp (K.hcomp lq_nat (K.id₂ (K.comp₁ t_mid_k u_p_k)))
            (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ l_q_k') (K.assoc₁ s_q t_mid_k u_p_k)).trans
              (K.assoc₁ l_q_k' s_q (K.comp₁ t_mid_k u_p_k)).symm))
              (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp t_nat_sa (K.id₂ u_p_k)))
                (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_q_k') (K.assoc₁ t_mid_k' s_p u_p_k).symm)) rest))))) =
      K.vcomp (K.eqToHom₂ ((K.assoc₁ G_e t_k (K.comp₁ l_p_k u_p_k)).trans
        (congrArg (K.comp₁ G_e) (K.assoc₁ t_k l_p_k u_p_k).symm)))
        (K.vcomp (K.hcomp t_natHom (K.id₂ (K.comp₁ l_p_k u_p_k)))
          (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ t_k') (K.assoc₁ N_e l_p_k u_p_k)).trans
            (K.assoc₁ t_k' N_e (K.comp₁ l_p_k u_p_k)).symm))
            (K.vcomp (K.hcomp (K.id₂ t_k') (K.hcomp lp_nat (K.id₂ u_p_k)))
              (K.vcomp (K.eqToHom₂ ((K.assoc₁ t_k' l_p_k' (K.comp₁ s_p u_p_k)).trans
                (congrArg (K.comp₁ t_k') (K.assoc₁ l_p_k' s_p u_p_k).symm)))
                (K.vcomp (K.hcomp t_k'_inv (K.id₂ (K.comp₁ s_p u_p_k)))
                  (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' t_mid_k' (K.comp₁ s_p u_p_k)).symm) rest)))))) := by
    intro f0 rest
    have h1 := congrArg (fun w => K.vcomp (K.eqToHom₂ (K.assoc₁ G_e (K.comp₁ t_k l_p_k) u_p_k))
      (K.vcomp (K.hcomp w (K.id₂ u_p_k))
        (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ l_q_k') (K.assoc₁ t_mid_k' s_p u_p_k).symm).trans
          (K.assoc₁ l_q_k' (K.comp₁ t_mid_k' s_p) u_p_k).symm)) rest))) ht_sq
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_right,
      s2_hcomp_assoc_Lw, s2_hcomp_assoc_Mw,
      K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_vcomp,
      s2_eqToHom₂_refl, K.id_vcomp] at h1
    exact h1
  rw [htsqR]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 7: Swap `t_k'_inv ▷ (s_p ∘ u_p_k)` with `l_q_k' ◁ (t_mid_k' ◁ φ_p)`!
  have hsw4 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_q_k' (K.comp₁ t_mid_k' (K.comp₁ u_p_k' F_e)))),
      K.vcomp (K.hcomp t_k'_inv (K.id₂ (K.comp₁ s_p u_p_k)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' t_mid_k' (K.comp₁ s_p u_p_k)).symm)
          (K.vcomp (K.hcomp (K.id₂ l_q_k') (K.hcomp (K.id₂ t_mid_k') φ_p)) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ t_k' l_p_k' (K.comp₁ s_p u_p_k)).symm)
        (K.vcomp (K.hcomp (K.id₂ t_k') (K.hcomp (K.id₂ l_p_k') φ_p))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_k' l_p_k' (K.comp₁ u_p_k' F_e)))
            (K.vcomp (K.hcomp t_k'_inv (K.id₂ (K.comp₁ u_p_k' F_e)))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' t_mid_k' (K.comp₁ u_p_k' F_e)).symm) rest)))) := by
    intro f0 rest
    have hs := congrArg (fun w => K.vcomp w
      (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q_k' t_mid_k' (K.comp₁ u_p_k' F_e)).symm) rest))
      (s2_inter_swap K t_k'_inv φ_p)
    simp only [s2_hcomp_assoc_Rw, K.vcomp_assoc, s2_eqToHom₂_vcomp_right,
      s2_eqToHom₂_refl, K.id_vcomp] at hs
    exact hs
  rw [hsw4]
  simp only [s2_eqToHom₂_vcomp_right]

private theorem lift2_vcomp_wrap (C : Bicategory) {X Y1 Y2 Y3 Z : C.Obj}
    {f2 : C.Hom Y1 Z} {f1 : C.Hom X Y1}
    {g2 : C.Hom Y2 Z} {g1 : C.Hom X Y2}
    {h2 : C.Hom Y3 Z} {h1 : C.Hom X Y3}
    (β : C.Hom2 (C.comp₁ g2 g1) (C.comp₁ h2 h1))
    (α : C.Hom2 (C.comp₁ f2 f1) (C.comp₁ g2 g1)) :
    (strictifyBicat C).vcomp (lift2 C β) (lift2 C α) = lift2 C (C.vcomp β α) := by
  change C.vcomp (lift2 C β) (lift2 C α) = lift2 C (C.vcomp β α)
  simp only [lift2_eq_rightUnitor, C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ g2) (C.rightUnitorHom g1)),
      C.interchange, C.rightUnitor_hom_inv, C.id_vcomp, C.hcomp_id, C.id_vcomp]

private theorem lift2_id₂_wrap (C : Bicategory) {X Y Z : C.Obj}
    (f2 : C.Hom Y Z) (f1 : C.Hom X Y) :
    lift2 C (C.id₂ (C.comp₁ f2 f1)) = (strictifyBicat C).id₂ (.cons f2 (.cons f1 .nil)) := by
  change lift2 C (C.id₂ (C.comp₁ f2 f1)) = C.id₂ (C.comp₁ f2 (C.comp₁ f1 (C.id₁ X)))
  rw [lift2_eq_rightUnitor, C.id_vcomp, C.interchange, C.rightUnitor_inv_hom, C.id_vcomp, C.hcomp_id]

private theorem s2_hy_nat_core (K : Strict2Cat) {W X Y Z : K.Obj}
    {u v : K.Hom W X} {u' v' : K.Hom Y Z} {f : K.Hom W Y} {g : K.Hom X Z}
    (s : K.Hom2 u v) (si : K.Hom2 v u) (hsi : K.vcomp s si = K.id₂ v)
    (s' : K.Hom2 u' v') (si' : K.Hom2 v' u') (his' : K.vcomp si' s' = K.id₂ u')
    (σ : K.Hom2 (K.comp₁ g u) (K.comp₁ u' f))
    (y : K.Hom2 (K.comp₁ v' f) (K.comp₁ g v))
    (yi : K.Hom2 (K.comp₁ g v) (K.comp₁ v' f))
    (hts : K.vcomp (K.hcomp s' (K.id₂ f)) σ = K.vcomp yi (K.hcomp (K.id₂ g) s))
    (hy : K.vcomp yi y = K.id₂ (K.comp₁ v' f)) :
    K.vcomp σ (K.vcomp (K.hcomp (K.id₂ g) si) y) = K.hcomp si' (K.id₂ f) := by
  have h1 := congrArg (fun w =>
    K.vcomp (K.hcomp si' (K.id₂ f)) (K.vcomp w (K.vcomp (K.hcomp (K.id₂ g) si) y))) hts
  simp only [K.vcomp_assoc] at h1
  rw [← K.vcomp_assoc (K.hcomp si' (K.id₂ f)), K.interchange, his', K.id_vcomp, K.hcomp_id, K.id_vcomp] at h1
  refine h1.trans ?_
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ g) s), K.interchange, hsi, K.id_vcomp, K.hcomp_id, K.id_vcomp,
      hy, K.vcomp_id]

/-- `Strict2Mod` component of `stCounitTo.natHom θ` at object `z`. -/
private def stCounitTo_natHom_mod (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q) (z : T.Obj) :
    Strict2Mod
      (((stCounitApp T q).val.vcomp (y₂_st T ((θ.val.app a).app (T.id₁ a)).eval₁).val).app z)
      ((θ.val.vcomp (stCounitApp T p).val).app z) :=
  Strict2Mod.mkBicatPath
    (stCounitTo_natHom_app T θ z)
    (fun {k k'} Φ => by
      let S := strictifyBicat (T.hom z b)
      let Fp := eval1G T p
      let Fq := eval1G T q
      let π := (θ.val.app a).app (T.id₁ a)
      let e : (strictifyBicat (T.hom z a)).Hom k k' := .cons Φ .nil
      let L_k : (strictifyBicat (T.hom z a)).Hom (T.comp₁ (T.id₁ a) k) k := .cons (T.leftUnitor₂ k) .nil
      let L_k' : (strictifyBicat (T.hom z a)).Hom (T.comp₁ (T.id₁ a) k') k' := .cons (T.leftUnitor₂ k') .nil
      let σ_a : (strictifyBicat (T.hom z a)).Hom (T.comp₁ (T.id₁ a) k) (T.comp₁ (T.id₁ a) k') :=
        .cons (T.comp₂ (T.id₂ (T.id₁ a)) Φ) .nil
      let σ_b := strictifyPsNat (gpsCompR₂ T z a b Φ)
      -- Rewrite LHS and RHS `natHom e` using `s2_psnat_vcomp_natHom`
      dsimp only [Diag2Cell.vcomp, stCounitTo_natHom_app]
      rw [s2_psnat_vcomp_natHom ((stCounitApp T q).val.app z) ((y₂_st T π.eval₁).val.app z) e,
          s2_psnat_vcomp_natHom (θ.val.app z) ((stCounitApp T p).val.app z) e]
      -- Prepare `lq_nat`, `lp_nat`, `hcq_nat`, `hcp_nat`
      let αLU : (strictifyBicat (T.hom z a)).Hom2
          ((strictifyBicat (T.hom z a)).comp₁ L_k' σ_a)
          ((strictifyBicat (T.hom z a)).comp₁ e L_k) :=
        lift2 (T.hom z a) (T.leftUnitorNat Φ)
      let lq_nat := S.vcomp (S.eqToHom₂ ((Fq.app z).map_comp₁ e L_k))
        (S.vcomp ((Fq.app z).mapHom2 αLU) (S.eqToHom₂ ((Fq.app z).map_comp₁ L_k' σ_a).symm))
      let lp_nat := S.vcomp (S.eqToHom₂ ((Fp.app z).map_comp₁ e L_k))
        (S.vcomp ((Fp.app z).mapHom2 αLU) (S.eqToHom₂ ((Fp.app z).map_comp₁ L_k' σ_a).symm))
      have hcq_nat : HEq (((stCounitApp T q).val.app z).natHom e)
          (S.vcomp (S.hcomp lq_nat (S.id₂ ((Fq.nat k).app (T.id₁ a))))
            (S.vcomp (S.eqToHom₂ (S.assoc₁ ((Fq.app z).mapHom L_k') ((Fq.app z).mapHom σ_a) ((Fq.nat k).app (T.id₁ a))).symm)
              (S.hcomp (S.id₂ ((Fq.app z).mapHom L_k')) ((gpsNat2CellPhiPath T z a Φ q).app (T.id₁ a))))) := by
        refine (stCounitApp_natHom_single T q z Φ).trans ?_
        have h1 : HEq ((Fq.app z).mapHom2 αLU) lq_nat :=
          ((s2_heq_eqToHom₂_left S _ _).trans (s2_heq_eqToHom₂_right S _ _)).symm
        have h2 : HEq (S.hcomp ((Fq.app z).mapHom2 αLU) (S.id₂ ((Fq.nat k).app (T.id₁ a))))
            (S.hcomp lq_nat (S.id₂ ((Fq.nat k).app (T.id₁ a)))) :=
          s2_heq_hcomp S ((Fq.app z).map_comp₁ L_k' σ_a) ((Fq.app z).map_comp₁ e L_k) rfl rfl h1 HEq.rfl
        have h3 : HEq
            (S.vcomp (S.eqToHom₂ ((S.assoc₁ ((Fq.app z).mapHom L_k') ((Fq.app z).mapHom σ_a) ((Fq.nat k).app (T.id₁ a))).symm.trans
              (congrArg (fun w => S.comp₁ w ((Fq.nat k).app (T.id₁ a))) ((Fq.app z).map_comp₁ L_k' σ_a).symm)))
              (S.hcomp (S.id₂ ((Fq.app z).mapHom L_k')) ((gpsNat2CellPhiPath T z a Φ q).app (T.id₁ a))))
            (S.vcomp (S.eqToHom₂ (S.assoc₁ ((Fq.app z).mapHom L_k') ((Fq.app z).mapHom σ_a) ((Fq.nat k).app (T.id₁ a))).symm)
              (S.hcomp (S.id₂ ((Fq.app z).mapHom L_k')) ((gpsNat2CellPhiPath T z a Φ q).app (T.id₁ a)))) :=
          (s2_heq_eqToHom₂_left S _ _).trans (s2_heq_eqToHom₂_left S _ _).symm
        exact s2_heq_vcomp S rfl (congrArg (fun w => S.comp₁ w _) ((Fq.app z).map_comp₁ L_k' σ_a))
          (congrArg (fun w => S.comp₁ w _) ((Fq.app z).map_comp₁ e L_k)) h2 h3
      have hcp_nat : HEq (((stCounitApp T p).val.app z).natHom e)
          (S.vcomp (S.hcomp lp_nat (S.id₂ ((Fp.nat k).app (T.id₁ a))))
            (S.vcomp (S.eqToHom₂ (S.assoc₁ ((Fp.app z).mapHom L_k') ((Fp.app z).mapHom σ_a) ((Fp.nat k).app (T.id₁ a))).symm)
              (S.hcomp (S.id₂ ((Fp.app z).mapHom L_k')) ((gpsNat2CellPhiPath T z a Φ p).app (T.id₁ a))))) := by
        refine (stCounitApp_natHom_single T p z Φ).trans ?_
        have h1 : HEq ((Fp.app z).mapHom2 αLU) lp_nat :=
          ((s2_heq_eqToHom₂_left S _ _).trans (s2_heq_eqToHom₂_right S _ _)).symm
        have h2 : HEq (S.hcomp ((Fp.app z).mapHom2 αLU) (S.id₂ ((Fp.nat k).app (T.id₁ a))))
            (S.hcomp lp_nat (S.id₂ ((Fp.nat k).app (T.id₁ a)))) :=
          s2_heq_hcomp S ((Fp.app z).map_comp₁ L_k' σ_a) ((Fp.app z).map_comp₁ e L_k) rfl rfl h1 HEq.rfl
        have h3 : HEq
            (S.vcomp (S.eqToHom₂ ((S.assoc₁ ((Fp.app z).mapHom L_k') ((Fp.app z).mapHom σ_a) ((Fp.nat k).app (T.id₁ a))).symm.trans
              (congrArg (fun w => S.comp₁ w ((Fp.nat k).app (T.id₁ a))) ((Fp.app z).map_comp₁ L_k' σ_a).symm)))
              (S.hcomp (S.id₂ ((Fp.app z).mapHom L_k')) ((gpsNat2CellPhiPath T z a Φ p).app (T.id₁ a))))
            (S.vcomp (S.eqToHom₂ (S.assoc₁ ((Fp.app z).mapHom L_k') ((Fp.app z).mapHom σ_a) ((Fp.nat k).app (T.id₁ a))).symm)
              (S.hcomp (S.id₂ ((Fp.app z).mapHom L_k')) ((gpsNat2CellPhiPath T z a Φ p).app (T.id₁ a)))) :=
          (s2_heq_eqToHom₂_left S _ _).trans (s2_heq_eqToHom₂_left S _ _).symm
        exact s2_heq_vcomp S rfl (congrArg (fun w => S.comp₁ w _) ((Fp.app z).map_comp₁ L_k' σ_a))
          (congrArg (fun w => S.comp₁ w _) ((Fp.app z).map_comp₁ e L_k)) h2 h3
      -- Prepare `hy_nat` from `strictifyPsNat_natHom_to_single` + `gpsCompR2_natHom_eq_gpsCompL2_natInv`
      have hy_nat : S.vcomp (σ_b.natHom π)
          (S.vcomp (S.hcomp (S.id₂ _) (strictifyMap_to_single_inv (gpsCompR T z a b k) π))
            (((y₂_st T π.eval₁).val.app z).natHom e)) =
          S.hcomp (strictifyMap_to_single_inv (gpsCompR T z a b k') π) (S.id₂ _) := by
        have hy_inv : S.vcomp (lift2 (T.hom z b) ((gpsCompR₂ T z a b Φ).natHom π.eval₁))
            (((y₂_st T π.eval₁).val.app z).natHom e) = S.id₂ _ := by
          have hy_eq : ((y₂_st T π.eval₁).val.app z).natHom e =
              lift2 (T.hom z b) ((gpsCompL₂ T z a b π.eval₁).natHom Φ) :=
            strictifyPsNat_natHom_single (gpsCompL₂ T z a b π.eval₁) Φ
          have hrl := gpsCompR2_natHom_eq_gpsCompL2_natInv T z a b π.eval₁ Φ
          exact (congrArg (S.vcomp _) hy_eq).trans
            ((congrArg (fun x => S.vcomp (lift2 (T.hom z b) x) _) hrl).trans
              ((lift2_vcomp_wrap (T.hom z b) _ _).trans
                ((congrArg (lift2 (T.hom z b)) ((gpsCompL₂ T z a b π.eval₁).nat_inv_hom Φ)).trans
                  (lift2_id₂_wrap (T.hom z b) _ _))))
        exact s2_hy_nat_core S
          (strictifyMap_to_single_hom (gpsCompR T z a b k) π)
          (strictifyMap_to_single_inv (gpsCompR T z a b k) π)
          (strictifyMap_to_single_hom_inv (gpsCompR T z a b k) π)
          (strictifyMap_to_single_hom (gpsCompR T z a b k') π)
          (strictifyMap_to_single_inv (gpsCompR T z a b k') π)
          (strictifyMap_to_single_inv_hom (gpsCompR T z a b k') π)
          (σ_b.natHom π)
          (((y₂_st T π.eval₁).val.app z).natHom e)
          (lift2 (T.hom z b) ((gpsCompR₂ T z a b Φ).natHom π.eval₁))
          (strictifyPsNat_natHom_to_single (gpsCompR₂ T z a b Φ) π)
          hy_inv
      -- Prepare `hcube` by evaluating `θ.property.1 z a Φ` at `T.id₁ a`
      have hcube := congrArg (fun m => m.app (T.id₁ a)) (θ.property.1 z a Φ)
      simp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.inter,
        psnat2cat_eqToHom₂_app] at hcube
      -- Prepare `ht_sq` from `s2_psnat_natInv_square`
      have ht_sq := s2_psnat_natInv_square (θ.val.app z) L_k' σ_a e L_k αLU
      exact (s2_counitNatMod_core S
        (stCounitApp_app_eq T q z k) (stCounitApp_app_eq T q z k')
        (stCounitApp_app_eq T p z k) (stCounitApp_app_eq T p z k')
        (strictifyMap_to_single_inv (gpsCompR T z a b k) π)
        (strictifyMap_to_single_inv (gpsCompR T z a b k') π)
        ((θ.val.nat k).app (T.id₁ a)) ((θ.val.nat k').app (T.id₁ a))
        ((θ.val.app z).natInv L_k) ((θ.val.app z).natInv L_k')
        (((y₂_st T π.eval₁).val.app z).natHom e)
        (((stCounitApp T q).val.app z).natHom e)
        (((stCounitApp T p).val.app z).natHom e)
        ((θ.val.app z).natHom e)
        lq_nat lp_nat
        ((gpsNat2CellPhiPath T z a Φ q).app (T.id₁ a))
        ((gpsNat2CellPhiPath T z a Φ p).app (T.id₁ a))
        ((θ.val.app z).natHom σ_a)
        (σ_b.natHom π)
        hcq_nat hcp_nat hy_nat hcube ht_sq).symm)

end CounitNatMod

/-! ### Section 3: `stCounitTo_natHom` and `stCounitTo_natInv` (`Diag3Cell`) -/

section CounitNatDiag3

/-- Reduce `Diag3Cell.pert` to its `natInv` form pointwise at `(k, x)`. -/
private theorem diag3Cell_pert_of_natInv {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {α β : Diag2Cell F G}
    (app : ∀ z : Δ.I, Strict2Mod (α.app z) (β.app z))
    (hInv : ∀ {z' z : Δ.I} (k : Δ.E z' z) (x : (Δ.K a z).Obj),
      let S := Δ.K b z'
      S.vcomp ((β.natInv k).app x)
        (S.hcomp ((app z').app ((Δ.D a k).mapObj x)) (S.id₂ ((F.nat k).app x))) =
      S.vcomp
        (S.hcomp (S.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((app z).app x)))
        ((α.natInv k).app x))
    {z' z : Δ.I} (k : Δ.E z' z) :
    let P := PsNat2Cat (Δ.K a z) (Δ.K b z')
    P.vcomp (P.hcomp ((app z').whiskerR (Δ.D a k)) (Strict2Mod.id (F.nat k))) (α.nat k) =
    P.vcomp (β.nat k) (P.hcomp (Strict2Mod.id (G.nat k)) ((app z).whiskerL (Δ.D b k))) := by
  refine Strict2Mod.ext fun x => ?_
  have h0 := hInv k x
  dsimp only at h0
  have hβ : (Δ.K b z').vcomp ((β.nat k).app x) ((β.natInv k).app x) =
      (Δ.K b z').id₂ ((Δ.K b z').comp₁ ((β.app z').app ((Δ.D a k).mapObj x)) ((F.nat k).app x)) :=
    congrArg (fun m => m.app x) (β.nat_hom_inv k)
  have hα : (Δ.K b z').vcomp ((α.natInv k).app x) ((α.nat k).app x) =
      (Δ.K b z').id₂ ((Δ.K b z').comp₁ ((G.nat k).app x) ((Δ.D b k).mapHom ((α.app z).app x))) :=
    congrArg (fun m => m.app x) (α.nat_inv_hom k)
  let K := Δ.K b z'
  have hL : K.vcomp ((β.nat k).app x) (K.vcomp (K.vcomp ((β.natInv k).app x) (K.hcomp ((app z').app ((Δ.D a k).mapObj x)) (K.id₂ ((F.nat k).app x)))) ((α.nat k).app x)) =
      K.vcomp (K.hcomp ((app z').app ((Δ.D a k).mapObj x)) (K.id₂ ((F.nat k).app x))) ((α.nat k).app x) :=
    (congrArg (K.vcomp ((β.nat k).app x)) (K.vcomp_assoc _ _ _)).trans
      ((K.vcomp_assoc _ _ _).symm.trans
        ((congrArg (fun w => K.vcomp w _) hβ).trans (K.id_vcomp _)))
  have hR : K.vcomp ((β.nat k).app x) (K.vcomp (K.vcomp (K.hcomp (K.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((app z).app x))) ((α.natInv k).app x)) ((α.nat k).app x)) =
      K.vcomp ((β.nat k).app x) (K.hcomp (K.id₂ ((G.nat k).app x)) ((Δ.D b k).mapHom2 ((app z).app x))) :=
    congrArg (K.vcomp ((β.nat k).app x))
      ((K.vcomp_assoc _ _ _).trans ((congrArg (K.vcomp _) hα).trans (K.vcomp_id _)))
  exact hL.symm.trans ((congrArg (fun w => K.vcomp ((β.nat k).app x) (K.vcomp w ((α.nat k).app x))) h0).trans hR)

/-- `Strict2PsNat.natInv` at `A.id₁ x` is an `eqToHom₂`. -/
private theorem s2_psnat_natInv_id {A B : Strict2Cat} {F G : Strict2Functor A B}
    (α : Strict2PsNat F G) (x : A.Obj) :
    α.natInv (A.id₁ x) =
      B.eqToHom₂ (((congrArg (fun w => B.comp₁ w (α.app x)) (G.map_id₁ x)).trans (B.id_comp₁ (α.app x))).trans
        ((congrArg (B.comp₁ (α.app x)) (F.map_id₁ x)).trans (B.comp₁_id (α.app x))).symm) := by
  let eG := (congrArg (fun w => B.comp₁ w (α.app x)) (G.map_id₁ x)).trans (B.id_comp₁ (α.app x))
  let eF := (congrArg (B.comp₁ (α.app x)) (F.map_id₁ x)).trans (B.comp₁_id (α.app x))
  have h1 := α.nat_id x
  have h0 := congrArg (fun m => B.vcomp (B.eqToHom₂ eG.symm) (B.vcomp m (B.eqToHom₂ eF))) h1
  simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_right B, s2_eqToHom₂_vcomp B,
    s2_eqToHom₂_refl, B.id_vcomp, B.vcomp_id] at h0
  have h2 : B.vcomp (α.natInv (A.id₁ x)) (α.natHom (A.id₁ x)) = B.id₂ _ := α.nat_inv_hom (A.id₁ x)
  rw [h0] at h2
  have h3 := congrArg (fun m => B.vcomp m (B.eqToHom₂ (eG.trans eF.symm))) h2
  rw [B.vcomp_assoc, s2_eqToHom₂_vcomp B, s2_eqToHom₂_refl, B.vcomp_id, B.id_vcomp] at h3
  exact h3

/-- `Strict2PsNat.natInv` naturality square for a 2-cell `φ : a ∘ b ⇒ c`. -/
private theorem s2_psnat_natInv_comp_sq {A B : Strict2Cat}
    {F G : Strict2Functor A B} (α : Strict2PsNat F G)
    {x y z : A.Obj} (a : A.Hom y z) (b : A.Hom x y) (c : A.Hom x z)
    (φ : A.Hom2 (A.comp₁ a b) c) :
    let fp : B.Hom2 (B.comp₁ (F.mapHom a) (F.mapHom b)) (F.mapHom c) :=
      B.vcomp (F.mapHom2 φ) (B.eqToHom₂ (F.map_comp₁ a b).symm)
    let gp : B.Hom2 (B.comp₁ (G.mapHom a) (G.mapHom b)) (G.mapHom c) :=
      B.vcomp (G.mapHom2 φ) (B.eqToHom₂ (G.map_comp₁ a b).symm)
    B.vcomp (B.hcomp (B.id₂ (α.app z)) fp)
      (B.vcomp (B.eqToHom₂ (B.assoc₁ (α.app z) (F.mapHom a) (F.mapHom b)))
        (B.hcomp (α.natInv a) (B.id₂ (F.mapHom b)))) =
    B.vcomp (α.natInv c)
      (B.vcomp (B.hcomp gp (B.id₂ (α.app x)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom a) (G.mapHom b) (α.app x)).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom a)) (α.natHom b))
            (B.eqToHom₂ (B.assoc₁ (G.mapHom a) (α.app y) (F.mapHom b)))))) := by
  intro fp gp
  have hnat : B.vcomp (α.natInv c) (B.hcomp (G.mapHom2 φ) (B.id₂ (α.app x))) =
      B.vcomp (B.hcomp (B.id₂ (α.app z)) (F.mapHom2 φ)) (α.natInv (A.comp₁ a b)) := by
    have h1 := congrArg (fun m => B.vcomp (α.natInv c) (B.vcomp m (α.natInv (A.comp₁ a b))))
      (α.nat_naturality φ)
    simp only [B.vcomp_assoc] at h1
    rw [α.nat_hom_inv, B.vcomp_id, ← B.vcomp_assoc (α.natInv c) (α.natHom c),
        α.nat_inv_hom, B.id_vcomp] at h1
    exact h1.symm
  have hcomp : B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (α.app z)) (F.map_comp₁ a b)).trans
        (B.assoc₁ (α.app z) (F.mapHom a) (F.mapHom b)).symm))
      (α.natInv (A.comp₁ a b)) =
      B.vcomp (B.hcomp (α.natInv a) (B.id₂ (F.mapHom b)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom a) (α.app y) (F.mapHom b)).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom a)) (α.natInv b))
            (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x)) (G.map_comp₁ a b)).trans
              (B.assoc₁ (G.mapHom a) (G.mapHom b) (α.app x)))))) := by
    have hc := α.nat_comp a b
    have h1 := congrArg (fun m =>
      B.vcomp (B.hcomp (α.natInv a) (B.id₂ (F.mapHom b)))
        (B.vcomp (B.eqToHom₂ (B.assoc₁ (G.mapHom a) (α.app y) (F.mapHom b)).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom a)) (α.natInv b))
            (B.vcomp m
              (B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (α.app z)) (F.map_comp₁ a b)).trans
                  (B.assoc₁ (α.app z) (F.mapHom a) (F.mapHom b)).symm))
                (α.natInv (A.comp₁ a b))))))) hc
    simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_right B, s2_eqToHom₂_refl, B.id_vcomp] at h1
    rw [α.nat_hom_inv, B.vcomp_id] at h1
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom a)) (α.natInv b)),
        ← s2_hcomp_vcomp_left B, α.nat_inv_hom, B.hcomp_id, B.id_vcomp] at h1
    rw [s2_eqToHom₂_vcomp_right B, s2_eqToHom₂_refl, B.id_vcomp] at h1
    rw [← B.vcomp_assoc (B.hcomp (α.natInv a) (B.id₂ (F.mapHom b))) (B.hcomp (α.natHom a) (B.id₂ (F.mapHom b))),
        ← s2_hcomp_vcomp_right B, α.nat_inv_hom, B.hcomp_id, B.id_vcomp] at h1
    exact h1.symm
  have h2 := congrArg (fun m =>
    B.vcomp m
      (B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x)) (G.map_comp₁ a b)).trans
          (B.assoc₁ (G.mapHom a) (G.mapHom b) (α.app x))).symm)
        (B.vcomp (B.hcomp (B.id₂ (G.mapHom a)) (α.natHom b))
          (B.eqToHom₂ (B.assoc₁ (G.mapHom a) (α.app y) (F.mapHom b)))))) hnat
  simp only [B.vcomp_assoc] at h2
  dsimp only [fp, gp]
  rw [s2_hcomp_vcomp_right B, s2_hcomp_vcomp_left B,
      s2_eqToHom₂_hcomp_right B, s2_eqToHom₂_hcomp_left B]
  simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_right B]
  rw [h2]
  have hL : B.vcomp (B.hcomp (B.id₂ (α.app z)) (F.mapHom2 φ))
      (B.vcomp (α.natInv (A.comp₁ a b))
        (B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x)) (G.map_comp₁ a b)).trans
            (B.assoc₁ (G.mapHom a) (G.mapHom b) (α.app x))).symm)
          (B.vcomp (B.hcomp (B.id₂ (G.mapHom a)) (α.natHom b))
            (B.eqToHom₂ (B.assoc₁ (G.mapHom a) (α.app y) (F.mapHom b)))))) =
    B.vcomp (B.hcomp (B.id₂ (α.app z)) (F.mapHom2 φ))
      (B.vcomp (B.eqToHom₂ ((B.assoc₁ (α.app z) (F.mapHom a) (F.mapHom b)).trans
          (congrArg (B.comp₁ (α.app z)) (F.map_comp₁ a b).symm)))
        (B.hcomp (α.natInv a) (B.id₂ (F.mapHom b)))) := by
    refine congrArg (B.vcomp (B.hcomp (B.id₂ (α.app z)) (F.mapHom2 φ))) ?_
    have hcomp' := congrArg (fun m =>
      B.vcomp (B.eqToHom₂ ((congrArg (B.comp₁ (α.app z)) (F.map_comp₁ a b)).trans
          (B.assoc₁ (α.app z) (F.mapHom a) (F.mapHom b)).symm).symm)
        (B.vcomp m
          (B.vcomp (B.eqToHom₂ ((congrArg (fun u => B.comp₁ u (α.app x)) (G.map_comp₁ a b)).trans
              (B.assoc₁ (G.mapHom a) (G.mapHom b) (α.app x))).symm)
            (B.vcomp (B.hcomp (B.id₂ (G.mapHom a)) (α.natHom b))
              (B.eqToHom₂ (B.assoc₁ (G.mapHom a) (α.app y) (F.mapHom b))))))) hcomp
    simp only [B.vcomp_assoc, s2_eqToHom₂_vcomp_right B, s2_eqToHom₂_refl, B.id_vcomp] at hcomp'
    rw [← B.vcomp_assoc (B.hcomp (B.id₂ (G.mapHom a)) (α.natInv b)),
        ← s2_hcomp_vcomp_left B, α.nat_inv_hom, B.hcomp_id, B.id_vcomp] at hcomp'
    rw [s2_eqToHom₂_vcomp B, s2_eqToHom₂_refl, B.vcomp_id] at hcomp'
    exact hcomp'
  exact hL.symm

/-- Naturality of `θ.nat m` / `θ.natInv m` along `e : A.Hom x y` in `natInv` form. -/
private theorem s2_diag2_nat_natInv_sq {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} (θ : Diag2Cell F G)
    {z' z : Δ.I} (m : Δ.E z' z)
    {x y : (Δ.K a z).Obj} (e : (Δ.K a z).Hom x y) :
    (Δ.K b z').vcomp
      ((Δ.K b z').hcomp ((θ.natInv m).app y) ((Δ.K b z').id₂ ((Δ.D b m).mapHom ((F.app z).mapHom e))))
      ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ ((Δ.K b z').assoc₁ ((θ.app z').app ((Δ.D a m).mapObj y)) ((F.nat m).app y) ((Δ.D b m).mapHom ((F.app z).mapHom e))).symm)
        ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((θ.app z').app ((Δ.D a m).mapObj y))) ((F.nat m).natInv e))
          ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ ((Δ.K b z').assoc₁ ((θ.app z').app ((Δ.D a m).mapObj y)) ((F.app z').mapHom ((Δ.D a m).mapHom e)) ((F.nat m).app x)))
            ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((θ.app z').natInv ((Δ.D a m).mapHom e)) ((Δ.K b z').id₂ ((F.nat m).app x)))
              ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ ((Δ.K b z').assoc₁ ((G.app z').mapHom ((Δ.D a m).mapHom e)) ((θ.app z').app ((Δ.D a m).mapObj x)) ((F.nat m).app x)).symm)
                ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((G.app z').mapHom ((Δ.D a m).mapHom e))) ((θ.nat m).app x))))))) =
    (Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ ((Δ.K b z').assoc₁ ((G.nat m).app y) ((Δ.D b m).mapHom ((θ.app z).app y)) ((Δ.D b m).mapHom ((F.app z).mapHom e))).symm)
      ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((Δ.K b z').id₂ ((G.nat m).app y))
        ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ ((Δ.D b m).map_comp₁ _ _))
          ((Δ.K b z').vcomp ((Δ.D b m).mapHom2 ((θ.app z).natInv e)) ((Δ.K b z').eqToHom₂ ((Δ.D b m).map_comp₁ _ _).symm))))
        ((Δ.K b z').vcomp ((Δ.K b z').eqToHom₂ ((Δ.K b z').assoc₁ ((G.nat m).app y) ((Δ.D b m).mapHom ((G.app z).mapHom e)) ((Δ.D b m).mapHom ((θ.app z).app x))))
          ((Δ.K b z').vcomp ((Δ.K b z').hcomp ((G.nat m).natInv e) ((Δ.K b z').id₂ ((Δ.D b m).mapHom ((θ.app z).app x))))
            ((Δ.K b z').eqToHom₂ ((Δ.K b z').assoc₁ ((G.app z').mapHom ((Δ.D a m).mapHom e)) ((G.nat m).app x) ((Δ.D b m).mapHom ((θ.app z).app x))).symm)))) := by
  let U := ((θ.app z').whiskerR (Δ.D a m)).vcomp (F.nat m)
  let V := (G.nat m).vcomp ((θ.app z).whiskerL (Δ.D b m))
  have hnat := (θ.natInv m).naturality e
  have h1 := congrArg (fun w => (Δ.K b z').vcomp (V.natInv e) ((Δ.K b z').vcomp w (U.natInv e))) hnat
  rw [(Δ.K b z').vcomp_assoc _ (U.natHom e), U.nat_hom_inv, (Δ.K b z').vcomp_id,
      (Δ.K b z').vcomp_assoc (V.natHom e), ← (Δ.K b z').vcomp_assoc (V.natInv e) (V.natHom e),
      V.nat_inv_hom, (Δ.K b z').id_vcomp] at h1
  have h2 := congrArg (fun w => (Δ.K b z').vcomp w ((Δ.K b z').hcomp ((Δ.K b z').id₂ (((G.app z').comp (Δ.D a m)).mapHom e)) ((θ.nat m).app x))) h1
  rw [(Δ.K b z').vcomp_assoc (V.natInv e), ← s2_hcomp_vcomp_left (Δ.K b z')] at h2
  have hcan : (Δ.K b z').vcomp ((θ.natInv m).app x) ((θ.nat m).app x) = (Δ.K b z').id₂ (V.app x) :=
    congrArg (fun w => w.app x) (θ.nat_inv_hom m)
  rw [hcan, (Δ.K b z').hcomp_id, (Δ.K b z').vcomp_id] at h2
  dsimp only [U, V, Strict2PsNat.vcomp, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR] at h2
  simp only [(Δ.K b z').vcomp_assoc] at h2
  exact h2

/-- Relating `((y₂_st T π.eval₁).val.natInv m).app k` with `strictifyMap_to_single_inv` and `gpsCompRCompStrict.natHom π`. -/
private theorem y2_st_natInv_to_single (T : GPSTricategory) {a b : T.Obj}
    {f g : T.Hom₁ a b} (π : (strictifyBicat (T.hom a b)).Hom f g)
    {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    let S := (gpsDiagData T).K b z'
    let dB_m := (gpsDiagData T).D b m
    let σ_b := gpsCompRCompStrict T z' z a b m k
    let gp : S.Hom (T.comp₁ (T.comp₁ f k) m) (T.comp₁ f (T.comp₁ k m)) :=
      ((eval1G T (.cons f .nil)).nat m).app k
    let gq : S.Hom (T.comp₁ (T.comp₁ g k) m) (T.comp₁ g (T.comp₁ k m)) :=
      ((eval1G T (.cons g .nil)).nat m).app k
    S.vcomp (σ_b.natHom π)
      (S.vcomp
        (S.hcomp (S.id₂ gq) (dB_m.mapHom2 (strictifyMap_to_single_inv (gpsCompR T z a b k) π)))
        (((y₂_st T π.eval₁).val.natInv m).app k)) =
    S.hcomp (strictifyMap_to_single_inv (gpsCompR T z' a b (T.comp₁ k m)) π) (S.id₂ gp) := by
  intro S dB_m σ_b gp gq
  have hps := strictifyPsNat_natHom_to_single (gpsCompRComp T z' z a b m k) π
  have hmc := strictifyMapCompTo_natHom_to_single (gpsCompR T z' z b m) (gpsCompR T z a b k) π
  let ts_hom_km := strictifyMap_to_single_hom (gpsCompR T z' a b (T.comp₁ k m)) π
  let ts_inv_km := strictifyMap_to_single_inv (gpsCompR T z' a b (T.comp₁ k m)) π
  let ts_hom_k := strictifyMap_to_single_hom (gpsCompR T z a b k) π
  let ts_inv_k := strictifyMap_to_single_inv (gpsCompR T z a b k) π
  have hFwd :
      S.vcomp (S.hcomp ts_hom_km (S.id₂ gp)) (σ_b.natHom π) =
      S.vcomp (((y₂_st T π.eval₁).val.nat m).app k)
        (S.hcomp (S.id₂ gq) (dB_m.mapHom2 ts_hom_k)) := by
    let af : BicatPath1 (T.hom z' b) _ _ := .cons ((gpsCompRComp T z' z a b m k).app f) .nil
    let ag : BicatPath1 (T.hom z' b) _ _ := .cons ((gpsCompRComp T z' z a b m k).app g) .nil
    have hgp_nil : gp = af := BicatPath1.append_nil af
    have hgq_nil : gq = ag := BicatPath1.append_nil ag
    have hWhiskId : ∀ {Δ : DiagData} {u v : Δ.Obj} {F G : Diag1Cell Δ u v} (θ : Diag2Cell F G)
        {w' w : Δ.I} (e : Δ.E w' w) (x : (Δ.K u w).Obj),
        HEq (((θ.whiskerR (Diag1Cell.id Δ u)).nat e).app x) ((θ.nat e).app x) := by
      intro Δ u v F G θ w' w e x
      let K := Δ.K v w'
      have hnid := s2_psnat_natInv_id (θ.app w') ((Δ.D u e).mapObj x)
      have hpeq : ∀ {A B : Strict2Cat} {F1 G1 : Strict2Functor A B} {τ1 τ2 : Strict2PsNat F1 G1}
          (h : τ1 = τ2) (y : A.Obj) {f : B.Hom (F1.mapObj y) (G1.mapObj y)}
          (α : B.Hom2 f (τ1.app y)),
          HEq (B.vcomp (((PsNat2Cat A B).eqToHom₂ h).app y) α) α := by
        intro A B F1 G1 τ1 τ2 h y f α
        rw [psnat2cat_eqToHom₂_app]; exact s2_heq_eqToHom₂_left B _ _
      dsimp only [Diag2Cell.whiskerR, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
        Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2Mod.interInv]
      refine (hpeq _ x _).trans ?_
      have hnatEq : HEq (K.hcomp ((θ.app w').natInv ((Δ.K u w').id₁ ((Δ.D u e).mapObj x))) (K.id₂ ((F.nat e).app x)))
          (K.eqToHom₂ (congrArg (fun w => K.comp₁ w ((F.nat e).app x)) (((congrArg (fun w => K.comp₁ w ((θ.app w').app ((Δ.D u e).mapObj x))) ((G.app w').map_id₁ _)).trans (K.id_comp₁ _)).trans ((congrArg (K.comp₁ ((θ.app w').app ((Δ.D u e).mapObj x))) ((F.app w').map_id₁ _)).trans (K.comp₁_id _)).symm))) :=
        (heq_of_eq (congrArg (fun w => K.hcomp w (K.id₂ ((F.nat e).app x))) hnid)).trans
          (heq_of_eq (s2_eqToHom₂_hcomp_right K _))
      have hMid : ∀ {f0 : K.Hom _ _} (μ : K.Hom2 f0 (K.comp₁ (K.comp₁ ((G.app w').mapHom ((Δ.K u w').id₁ ((Δ.D u e).mapObj x))) ((θ.app w').app ((Δ.D u e).mapObj x))) ((F.nat e).app x))),
          HEq (K.vcomp (K.hcomp ((θ.app w').natInv ((Δ.K u w').id₁ ((Δ.D u e).mapObj x))) (K.id₂ ((F.nat e).app x))) μ) μ := by
        intro f0 μ
        exact (s2_heq_vcomp K rfl rfl rfl hnatEq HEq.rfl).trans (s2_heq_eqToHom₂_left K _ μ)
      refine (hMid _).trans ((hpeq _ x _).trans ?_)
      have hR_eq := psnat2cat_eqToHom₂_app (Diag2Cell.whiskerR._proof_1 θ (Diag1Cell.id Δ u) e) x
      refine ((s2_heq_vcomp K rfl rfl rfl HEq.rfl (heq_of_eq hR_eq)).trans (s2_heq_eqToHom₂_right K _ _)).trans ?_
      have hid := K.id_hcomp ((θ.nat e).app x)
      have hmapId : ((G.app w').mapHom ((Δ.K u w').id₁ ((Δ.D u e).mapObj x))) = K.id₁ ((G.app w').mapObj ((Δ.D u e).mapObj x)) :=
        (G.app w').map_id₁ _
      have hId2 : HEq (K.id₂ ((G.app w').mapHom ((Δ.K u w').id₁ ((Δ.D u e).mapObj x))))
          (K.id₂ (K.id₁ ((G.app w').mapObj ((Δ.D u e).mapObj x)))) := by rw [hmapId]
      refine (s2_heq_hcomp K hmapId hmapId rfl rfl hId2 HEq.rfl).trans ?_
      exact (s2_heq_eqToHom₂_left K _ _).symm.trans ((heq_of_eq hid).trans (s2_heq_eqToHom₂_right K _ _))
    have hy2_nat : HEq (((y₂_st T π.eval₁).val.nat m).app k)
        (lift2 (T.hom z' b) ((gpsCompRComp T z' z a b m k).natHom π.eval₁)) :=
      (hWhiskId (y₂ T π.eval₁) m k).trans (heq_of_eq (y2_nat_app T z' z a b π.eval₁ m k))
    have hL_heq : HEq (S.vcomp (S.hcomp ts_hom_km (S.id₂ gp)) (σ_b.natHom π))
        (S.vcomp (S.hcomp ts_hom_km (S.id₂ af))
          (S.vcomp ((strictifyPsNat (gpsCompRComp T z' z a b m k)).natHom π)
            (S.hcomp (S.id₂ ag) (S.vcomp (S.eqToHom₂ (BicatPath1.append_nil _))
              ((strictifyMapCompTo (gpsCompR T z' z b m) (gpsCompR T z a b k)).natHom π))))) := by
      have h1 : HEq (S.hcomp ts_hom_km (S.id₂ gp)) (S.hcomp ts_hom_km (S.id₂ af)) :=
        s2_heq_hcomp S rfl rfl hgp_nil hgp_nil HEq.rfl (by cases hgp_nil; exact HEq.rfl)
      have h2 : HEq (σ_b.natHom π)
          (S.vcomp ((strictifyPsNat (gpsCompRComp T z' z a b m k)).natHom π)
            (S.hcomp (S.id₂ ag) (S.vcomp (S.eqToHom₂ (BicatPath1.append_nil _))
              ((strictifyMapCompTo (gpsCompR T z' z b m) (gpsCompR T z a b k)).natHom π)))) := by
        dsimp only [σ_b, gpsCompRCompStrict, Strict2PsNat.vcomp]
        refine (s2_heq_eqToHom₂_left S _ _).trans ?_
        have hRnil : HEq
            (S.hcomp ((strictifyPsNat (gpsCompRComp T z' z a b m k)).natHom π) (S.id₂ (.nil : BicatPath1 (T.hom z' b) _ _)))
            ((strictifyPsNat (gpsCompRComp T z' z a b m k)).natHom π) := by
          have h := S.hcomp_id_right ((strictifyPsNat (gpsCompRComp T z' z a b m k)).natHom π)
          exact (s2_heq_eqToHom₂_left S _ _).symm.trans ((heq_of_eq h).trans (s2_heq_eqToHom₂_right S _ _))
        refine s2_heq_vcomp S (S.assoc₁ ag .nil _)
          (BicatPath1.append_nil _) (BicatPath1.append_nil _) hRnil ?_
        refine (s2_heq_eqToHom₂_left S _ _).trans ?_
        refine (s2_heq_eqToHom₂_right S _ _).trans ?_
        exact s2_heq_hcomp S rfl rfl rfl (BicatPath1.append_nil _) HEq.rfl
          (s2_heq_eqToHom₂_left S _ _).symm
      exact s2_heq_vcomp S
        ((congrArg (fun w => S.comp₁ w _) hgq_nil).trans (S.assoc₁ ag .nil _))
        (congrArg (S.comp₁ _) hgp_nil)
        (congrArg (S.comp₁ _) hgp_nil)
        h1 h2
    have hM : S.vcomp (S.hcomp ts_hom_km (S.id₂ af))
        (S.vcomp ((strictifyPsNat (gpsCompRComp T z' z a b m k)).natHom π)
          (S.hcomp (S.id₂ ag) (S.vcomp (S.eqToHom₂ (BicatPath1.append_nil _))
            ((strictifyMapCompTo (gpsCompR T z' z b m) (gpsCompR T z a b k)).natHom π)))) =
        S.vcomp (lift2 (T.hom z' b) ((gpsCompRComp T z' z a b m k).natHom π.eval₁))
          (S.hcomp (S.id₂ ag) (dB_m.mapHom2 ts_hom_k)) :=
      (S.vcomp_assoc _ _ _).symm.trans
        ((congrArg (fun w => S.vcomp w _) hps).trans
          ((S.vcomp_assoc _ _ _).trans
            (congrArg (S.vcomp _) ((s2_hcomp_vcomp_left S _ _).symm.trans
              (congrArg (S.hcomp (S.id₂ ag)) hmc)))))
    have hR_heq : HEq (S.vcomp (((y₂_st T π.eval₁).val.nat m).app k)
          (S.hcomp (S.id₂ gq) (dB_m.mapHom2 ts_hom_k)))
        (S.vcomp (lift2 (T.hom z' b) ((gpsCompRComp T z' z a b m k).natHom π.eval₁))
          (S.hcomp (S.id₂ ag) (dB_m.mapHom2 ts_hom_k))) :=
      s2_heq_vcomp S (congrArg (fun w => S.comp₁ w _) hgq_nil) (congrArg (fun w => S.comp₁ w _) hgq_nil)
        (congrArg (S.comp₁ _) hgp_nil) hy2_nat
        (s2_heq_hcomp S hgq_nil hgq_nil rfl rfl (by cases hgq_nil; exact HEq.rfl) HEq.rfl)
    exact eq_of_heq (hL_heq.trans (hM ▸ hR_heq.symm))
  have hnat_hi : S.vcomp (((y₂_st T π.eval₁).val.nat m).app k) (((y₂_st T π.eval₁).val.natInv m).app k) = S.id₂ _ :=
    congrArg (fun w => w.app k) ((y₂_st T π.eval₁).val.nat_hom_inv m)
  have h1 := congrArg (fun w =>
    S.vcomp (S.hcomp ts_inv_km (S.id₂ gp))
      (S.vcomp w (S.vcomp (S.hcomp (S.id₂ gq) (dB_m.mapHom2 ts_inv_k)) (((y₂_st T π.eval₁).val.natInv m).app k)))) hFwd
  have h2 : S.vcomp (S.hcomp ts_inv_km (S.id₂ gp))
      (S.vcomp (S.vcomp (S.hcomp ts_hom_km (S.id₂ gp)) (σ_b.natHom π))
        (S.vcomp (S.hcomp (S.id₂ gq) (dB_m.mapHom2 ts_inv_k)) (((y₂_st T π.eval₁).val.natInv m).app k))) =
      S.vcomp (σ_b.natHom π)
        (S.vcomp (S.hcomp (S.id₂ gq) (dB_m.mapHom2 ts_inv_k)) (((y₂_st T π.eval₁).val.natInv m).app k)) :=
    (congrArg (S.vcomp (S.hcomp ts_inv_km (S.id₂ gp))) (S.vcomp_assoc _ _ _)).trans
      ((S.vcomp_assoc _ _ _).symm.trans
        ((congrArg (fun w => S.vcomp w _) ((s2_hcomp_vcomp_right S ts_inv_km ts_hom_km).symm.trans
          ((congrArg (fun w => S.hcomp w (S.id₂ gp)) (strictifyMap_to_single_inv_hom (gpsCompR T z' a b (T.comp₁ k m)) π)).trans (S.hcomp_id _ _)))).trans
          (S.id_vcomp _)))
  have h3 : S.vcomp (S.hcomp ts_inv_km (S.id₂ gp))
      (S.vcomp (S.vcomp (((y₂_st T π.eval₁).val.nat m).app k) (S.hcomp (S.id₂ gq) (dB_m.mapHom2 ts_hom_k)))
        (S.vcomp (S.hcomp (S.id₂ gq) (dB_m.mapHom2 ts_inv_k)) (((y₂_st T π.eval₁).val.natInv m).app k))) =
      S.hcomp ts_inv_km (S.id₂ gp) :=
    (congrArg (S.vcomp (S.hcomp ts_inv_km (S.id₂ gp)))
      ((S.vcomp_assoc _ _ _).trans
        ((congrArg (S.vcomp (((y₂_st T π.eval₁).val.nat m).app k))
          ((S.vcomp_assoc _ _ _).symm.trans
            ((congrArg (fun w => S.vcomp w _) ((s2_hcomp_vcomp_left S (dB_m.mapHom2 ts_hom_k) (dB_m.mapHom2 ts_inv_k)).symm.trans
              ((congrArg (S.hcomp (S.id₂ gq)) ((dB_m.map_vcomp ts_hom_k ts_inv_k).symm.trans
                ((congrArg dB_m.mapHom2 (strictifyMap_to_single_hom_inv (gpsCompR T z a b k) π)).trans (dB_m.map_id₂ _)))).trans
                (S.hcomp_id _ _)))).trans (S.id_vcomp _)))).trans hnat_hi))).trans (S.vcomp_id _)
  exact h2.symm.trans (h1.trans h3)

/-- Abstract `Strict2Cat` core for the perturbation law of `stCounitTo_natHom`. -/
private theorem s2_counitNatPert_core (K : Strict2Cat)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : K.Obj}
    -- 1-cells for y₂ / dB / g
    {gp : K.Hom x0 x2} {gq : K.Hom x1 x3}
    {y_k d_k : K.Hom x0 x1} {y_km d_km : K.Hom x2 x3}
    -- 1-cells for Fp / Fq
    {fp_nat_km : K.Hom x2 x4} {fq_nat_km : K.Hom x3 x5}
    {fp_nat_k : K.Hom x0 x6} {fq_nat_k : K.Hom x1 x7}
    {fp_nat_m_ik : K.Hom x6 x8} {fq_nat_m_ik : K.Hom x7 x9}
    {fp_sa : K.Hom x8 x4} {fq_sa : K.Hom x9 x5}
    {fp_Lkm : K.Hom x4 x10} {fq_Lkm : K.Hom x5 x11}
    {fp_dLk : K.Hom x8 x10} {fq_dLk : K.Hom x9 x11}
    {fp_Lk : K.Hom x6 x12} {fq_Lk : K.Hom x7 x13}
    {fp_nat_m_k : K.Hom x12 x10} {fq_nat_m_k : K.Hom x13 x11}
    -- 1-cells for θ
    {th_ikm : K.Hom x4 x5} {th_ik_m : K.Hom x8 x9} {th_km : K.Hom x10 x11}
    {th_ik : K.Hom x6 x7} {th_k : K.Hom x12 x13}
    -- Composite counit 1-cells
    {cp_km : K.Hom x2 x10} {cq_km : K.Hom x3 x11}
    {cp_k : K.Hom x0 x12} {cq_k : K.Hom x1 x13}
    (hcp_km : cp_km = K.comp₁ fp_Lkm fp_nat_km)
    (hcq_km : cq_km = K.comp₁ fq_Lkm fq_nat_km)
    (hcp_k : cp_k = K.comp₁ fp_Lk fp_nat_k)
    (hcq_k : cq_k = K.comp₁ fq_Lk fq_nat_k)
    -- 2-cells
    (ts_km : K.Hom2 y_km d_km)
    (ts_k : K.Hom2 y_k d_k)
    (ynat_inv : K.Hom2 (K.comp₁ y_km gp) (K.comp₁ gq y_k))
    (sb_nat : K.Hom2 (K.comp₁ gq d_k) (K.comp₁ d_km gp))
    (φp : K.Hom2 (K.comp₁ fp_nat_km gp) (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)))
    (φq : K.Hom2 (K.comp₁ fq_nat_km gq) (K.comp₁ fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k)))
    (th_nat_km : K.Hom2 (K.comp₁ fq_nat_km d_km) (K.comp₁ th_ikm fp_nat_km))
    (th_nat_k : K.Hom2 (K.comp₁ fq_nat_k d_k) (K.comp₁ th_ik fp_nat_k))
    (th_nat_m_ik : K.Hom2 (K.comp₁ fq_nat_m_ik th_ik) (K.comp₁ th_ik_m fp_nat_m_ik))
    (th_natInv_m_k : K.Hom2 (K.comp₁ th_km fp_nat_m_k) (K.comp₁ fq_nat_m_k th_k))
    (th_sa : K.Hom2 (K.comp₁ th_ikm fp_sa) (K.comp₁ fq_sa th_ik_m))
    (fp_lam : K.Hom2 (K.comp₁ fp_Lkm fp_sa) fp_dLk)
    (fq_lam : K.Hom2 (K.comp₁ fq_Lkm fq_sa) fq_dLk)
    (th_Lkm_inv : K.Hom2 (K.comp₁ fq_Lkm th_ikm) (K.comp₁ th_km fp_Lkm))
    (th_dLk_inv : K.Hom2 (K.comp₁ fq_dLk th_ik_m) (K.comp₁ th_km fp_dLk))
    (fp_m_Lk_inv : K.Hom2 (K.comp₁ fp_dLk fp_nat_m_ik) (K.comp₁ fp_nat_m_k fp_Lk))
    (fq_m_Lk_inv : K.Hom2 (K.comp₁ fq_dLk fq_nat_m_ik) (K.comp₁ fq_nat_m_k fq_Lk))
    (th_Lk_inv : K.Hom2 (K.comp₁ fq_Lk th_ik) (K.comp₁ th_k fp_Lk))
    -- Composite counit natInv 2-cells
    (cp_natInv : K.Hom2 (K.comp₁ cp_km gp) (K.comp₁ fp_nat_m_k cp_k))
    (cq_natInv : K.Hom2 (K.comp₁ cq_km gq) (K.comp₁ fq_nat_m_k cq_k))
    -- 6 hypotheses: 2 expansions + 4 squares
    (hcp_nat : HEq cp_natInv
      (K.vcomp
        (K.hcomp fp_m_Lk_inv (K.id₂ fp_nat_k))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ fp_dLk fp_nat_m_ik fp_nat_k).symm)
          (K.vcomp (K.hcomp fp_lam (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k)))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ fp_Lkm fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)).symm)
              (K.hcomp (K.id₂ fp_Lkm) φp))))))
    (hcq_nat : HEq cq_natInv
      (K.vcomp
        (K.hcomp fq_m_Lk_inv (K.id₂ fq_nat_k))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk fq_nat_m_ik fq_nat_k).symm)
          (K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ fq_nat_m_ik fq_nat_k)))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k)).symm)
              (K.hcomp (K.id₂ fq_Lkm) φq))))))
    (hY2 : K.vcomp sb_nat (K.vcomp (K.hcomp (K.id₂ gq) ts_k) ynat_inv) = K.hcomp ts_km (K.id₂ gp))
    (hCube :
      K.vcomp
        (K.hcomp (K.id₂ fq_sa)
          (K.vcomp (K.eqToHom₂ (K.assoc₁ th_ik_m fp_nat_m_ik fp_nat_k))
            (K.vcomp (K.hcomp th_nat_m_ik (K.id₂ fp_nat_k))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_ik th_ik fp_nat_k).symm)
                (K.vcomp (K.hcomp (K.id₂ fq_nat_m_ik) th_nat_k)
                  (K.eqToHom₂ (K.assoc₁ fq_nat_m_ik fq_nat_k d_k)))))))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k) d_k))
          (K.vcomp (K.hcomp φq (K.id₂ d_k))
            (K.eqToHom₂ (K.assoc₁ fq_nat_km gq d_k).symm))) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ fq_sa th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k)))
        (K.vcomp (K.hcomp th_sa (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ th_ikm fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)).symm)
            (K.vcomp (K.hcomp (K.id₂ th_ikm) φp)
              (K.vcomp (K.eqToHom₂ (K.assoc₁ th_ikm fp_nat_km gp))
                (K.vcomp (K.hcomp th_nat_km (K.id₂ gp))
                  (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_km d_km gp).symm)
                    (K.hcomp (K.id₂ fq_nat_km) sb_nat))))))))
    (hLam :
      K.vcomp (K.hcomp (K.id₂ th_km) fp_lam)
        (K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_Lkm fp_sa))
          (K.hcomp th_Lkm_inv (K.id₂ fp_sa))) =
      K.vcomp th_dLk_inv
        (K.vcomp (K.hcomp fq_lam (K.id₂ th_ik_m))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa th_ik_m).symm)
            (K.vcomp (K.hcomp (K.id₂ fq_Lkm) th_sa)
              (K.eqToHom₂ (K.assoc₁ fq_Lkm th_ikm fp_sa))))))
    (hMod :
      K.vcomp (K.hcomp th_natInv_m_k (K.id₂ fp_Lk))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_nat_m_k fp_Lk).symm)
          (K.vcomp (K.hcomp (K.id₂ th_km) fp_m_Lk_inv)
            (K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_dLk fp_nat_m_ik))
              (K.vcomp (K.hcomp th_dLk_inv (K.id₂ fp_nat_m_ik))
                (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk th_ik_m fp_nat_m_ik).symm)
                  (K.hcomp (K.id₂ fq_dLk) th_nat_m_ik)))))) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k th_k fp_Lk).symm)
        (K.vcomp (K.hcomp (K.id₂ fq_nat_m_k) th_Lk_inv)
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k fq_Lk th_ik))
            (K.vcomp (K.hcomp fq_m_Lk_inv (K.id₂ th_ik))
              (K.eqToHom₂ (K.assoc₁ fq_dLk fq_nat_m_ik th_ik).symm))))) :
    -- Goal: `natInv` perturbation equation for `s2_threeStepHom`
    K.vcomp
      (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k th_k cp_k))
        (K.vcomp (K.hcomp th_natInv_m_k (K.id₂ cp_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_nat_m_k cp_k).symm)
            (K.vcomp (K.hcomp (K.id₂ th_km) cp_natInv)
              (K.eqToHom₂ (K.assoc₁ th_km cp_km gp))))))
      (K.hcomp (s2_threeStepHom K hcq_km hcp_km ts_km th_nat_km th_Lkm_inv) (K.id₂ gp)) =
    K.vcomp
      (K.hcomp (K.id₂ fq_nat_m_k) (s2_threeStepHom K hcq_k hcp_k ts_k th_nat_k th_Lk_inv))
      (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k cq_k y_k))
        (K.vcomp (K.hcomp cq_natInv (K.id₂ y_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ cq_km gq y_k).symm)
            (K.vcomp (K.hcomp (K.id₂ cq_km) ynat_inv)
              (K.eqToHom₂ (K.assoc₁ cq_km y_km gp)))))) := by
  cases hcp_km; cases hcq_km; cases hcp_k; cases hcq_k
  have hcp_eq := s2_eq_of_heq_eqToHom₂ K
    (K.assoc₁ fp_Lkm fp_nat_km gp) (K.assoc₁ fp_nat_m_k fp_Lk fp_nat_k) cp_natInv _ hcp_nat
  have hcq_eq := s2_eq_of_heq_eqToHom₂ K
    (K.assoc₁ fq_Lkm fq_nat_km gq) (K.assoc₁ fq_nat_m_k fq_Lk fq_nat_k) cq_natInv _ hcq_nat
  rw [hcp_eq, hcq_eq]
  dsimp only [s2_threeStepHom]
  -- Normalize all `hcomp`s to right-associated form on both sides
  simp only [s2_hcomp_vcomp_left, s2_hcomp_vcomp_right,
    s2_eqToHom₂_hcomp_left, s2_eqToHom₂_hcomp_right,
    s2_hcomp_assoc_Lw, s2_hcomp_assoc_Mw, s2_hcomp_assoc_Rw,
    K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_vcomp,
    s2_eqToHom₂_refl, K.id_vcomp]
  -- Step 1 (LHS): Swap `th_km ◁ (fp_Lkm ◁ φp)` past `th_Lkm_inv ▷ (fp_nat_km ∘ gp)`
  have hSwap1 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ (K.comp₁ fq_Lkm th_ikm) (K.comp₁ fp_nat_km gp))),
      K.vcomp (K.hcomp (K.id₂ th_km) (K.hcomp (K.id₂ fp_Lkm) φp))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_Lkm (K.comp₁ fp_nat_km gp)))
          (K.vcomp (K.hcomp th_Lkm_inv (K.id₂ (K.comp₁ fp_nat_km gp))) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_Lkm (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))))
        (K.vcomp (K.hcomp th_Lkm_inv (K.id₂ (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm th_ikm (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))).symm)
            (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ th_ikm) φp))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm th_ikm (K.comp₁ fp_nat_km gp))) rest)))) := by
    intro f0 rest
    have hs := congrArg (fun w =>
      K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_Lkm (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))))
        (K.vcomp w rest)) (s2_inter_swap K th_Lkm_inv φp)
    simp only [s2_hcomp_assoc_Rw, K.vcomp_assoc, s2_eqToHom₂_vcomp_right,
      s2_eqToHom₂_refl, K.id_vcomp] at hs
    exact hs.symm
  rw [hSwap1]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 2 (LHS): Apply `hLam` right-whiskered by `fp_nat_m_ik ∘ fp_nat_k`
  have hLamW : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ fq_Lkm (K.comp₁ th_ikm (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))))),
      K.vcomp (K.hcomp (K.id₂ th_km) (K.hcomp fp_lam (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k))))
        (K.vcomp (K.eqToHom₂ ((K.assoc₁ th_km fp_Lkm (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))).trans
            (congrArg (K.comp₁ th_km) (K.assoc₁ fp_Lkm fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)).symm)))
          (K.vcomp (K.hcomp th_Lkm_inv (K.id₂ (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm th_ikm (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k))).symm) rest))) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_dLk (K.comp₁ fp_nat_m_ik fp_nat_k)))
        (K.vcomp (K.hcomp th_dLk_inv (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k)).symm)
            (K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k))))
              (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_sa th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k))).trans
                  (K.assoc₁ fq_Lkm fq_sa (K.comp₁ th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k))).symm))
                (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp th_sa (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k))))
                  (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ th_ikm fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)).symm)) rest)))))) := by
    intro f0 rest
    have h := congrArg (fun w =>
      K.vcomp (K.eqToHom₂ (K.assoc₁ th_km fp_dLk (K.comp₁ fp_nat_m_ik fp_nat_k)))
        (K.vcomp (K.hcomp w (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k)))
          (K.vcomp (K.eqToHom₂ ((K.assoc₁ (K.comp₁ fq_Lkm th_ikm) fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)).trans
            (K.assoc₁ fq_Lkm th_ikm (K.comp₁ fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)))).symm) rest))) hLam
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_right,
      s2_hcomp_assoc_Lw, s2_hcomp_assoc_Mw,
      K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_vcomp,
      s2_eqToHom₂_refl, K.id_vcomp] at h ⊢
    exact h
  rw [hLamW]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 3 (LHS): Substitute `hY2.symm` into `fq_Lkm ◁ (fq_nat_km ◁ (ts_km ▷ gp))`
  rw [← hY2]
  simp only [s2_hcomp_vcomp_left, K.vcomp_assoc]
  -- Step 4 (LHS): Apply `hCube.symm` left-whiskered by `fq_Lkm`
  have hCubeW : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ fq_Lkm (K.comp₁ fq_nat_km (K.comp₁ gq d_k)))),
      K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp th_sa (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k))))
        (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ th_ikm fp_sa (K.comp₁ fp_nat_m_ik fp_nat_k)).symm))
          (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ th_ikm) φp))
            (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ th_ikm fp_nat_km gp)))
              (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp th_nat_km (K.id₂ gp)))
                (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_nat_km d_km gp).symm))
                  (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_nat_km) sb_nat)) rest)))))) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) ((congrArg (K.comp₁ fq_sa) (K.assoc₁ th_ik_m fp_nat_m_ik fp_nat_k)).trans
          (K.assoc₁ fq_sa th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k)).symm)))
        (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_sa) (K.hcomp th_nat_m_ik (K.id₂ fp_nat_k))))
          (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (congrArg (K.comp₁ fq_sa) (K.assoc₁ fq_nat_m_ik th_ik fp_nat_k).symm)))
            (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_sa) (K.hcomp (K.id₂ fq_nat_m_ik) th_nat_k)))
              (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) ((K.assoc₁ fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k) d_k).trans
                  (congrArg (K.comp₁ fq_sa) (K.assoc₁ fq_nat_m_ik fq_nat_k d_k)))))
                (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp φq (K.id₂ d_k)))
                  (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_nat_km gq d_k).symm)) rest)))))) := by
    intro f0 rest
    have h := congrArg (fun w =>
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_sa th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k)).symm))
        (K.vcomp (K.hcomp (K.id₂ fq_Lkm) w) rest)) hCube.symm
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_left,
      K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp] at h
    exact h
  rw [hCubeW]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 5 (LHS): Slide `fq_lam` past `th_nat_m_ik ▷ fp_nat_k` and `fq_nat_m_ik ◁ th_nat_k`
  have hSwap2a : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ fq_Lkm (K.comp₁ fq_sa (K.comp₁ (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k)))),
      K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k))))
        (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ fq_Lkm) (congrArg (K.comp₁ fq_sa) (K.assoc₁ th_ik_m fp_nat_m_ik fp_nat_k))).trans
            (K.assoc₁ fq_Lkm fq_sa (K.comp₁ th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k))).symm))
          (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_sa) (K.hcomp th_nat_m_ik (K.id₂ fp_nat_k)))) rest)) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_dLk) (K.assoc₁ th_ik_m fp_nat_m_ik fp_nat_k)))
        (K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp th_nat_m_ik (K.id₂ fp_nat_k)))
          (K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k)))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k)).symm) rest))) := by
    intro f0 rest
    have hs0 := congrArg (fun w =>
      K.vcomp w (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k)).symm) rest))
      (s2_inter_swap K fq_lam (K.vcomp (K.eqToHom₂ (K.assoc₁ th_ik_m fp_nat_m_ik fp_nat_k)) (K.hcomp th_nat_m_ik (K.id₂ fp_nat_k))))
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_left, s2_hcomp_assoc_Rw,
      K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp] at hs0
    exact hs0
  have hSwap2b : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ fq_Lkm (K.comp₁ fq_sa (K.comp₁ fq_nat_m_ik (K.comp₁ fq_nat_k d_k))))),
      K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k)))
        (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ fq_Lkm) (congrArg (K.comp₁ fq_sa) (K.assoc₁ fq_nat_m_ik th_ik fp_nat_k).symm)).trans
            (K.assoc₁ fq_Lkm fq_sa (K.comp₁ (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k)).symm))
          (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_sa) (K.hcomp (K.id₂ fq_nat_m_ik) th_nat_k))) rest)) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_dLk) (K.assoc₁ fq_nat_m_ik th_ik fp_nat_k).symm))
        (K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp (K.id₂ fq_nat_m_ik) th_nat_k))
          (K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ fq_nat_m_ik (K.comp₁ fq_nat_k d_k))))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ fq_nat_m_ik (K.comp₁ fq_nat_k d_k))).symm) rest))) := by
    intro f0 rest
    have hs0 := congrArg (fun w =>
      K.vcomp w (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ fq_nat_m_ik (K.comp₁ fq_nat_k d_k))).symm) rest))
      (s2_inter_swap K fq_lam (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_ik th_ik fp_nat_k).symm) (K.hcomp (K.id₂ fq_nat_m_ik) th_nat_k)))
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_left, s2_hcomp_assoc_Rw,
      K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp] at hs0
    exact hs0
  rw [hSwap2a]
  simp only [s2_eqToHom₂_vcomp_right]
  rw [hSwap2b]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 6 (LHS): Apply `hMod` right-whiskered by `fp_nat_k`
  have hModW : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ fq_dLk (K.comp₁ (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k))),
      K.vcomp (K.hcomp th_natInv_m_k (K.id₂ (K.comp₁ fp_Lk fp_nat_k)))
        (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ th_km) (K.assoc₁ fp_nat_m_k fp_Lk fp_nat_k)).trans
            (K.assoc₁ th_km fp_nat_m_k (K.comp₁ fp_Lk fp_nat_k)).symm))
          (K.vcomp (K.hcomp (K.id₂ th_km) (K.hcomp fp_m_Lk_inv (K.id₂ fp_nat_k)))
            (K.vcomp (K.eqToHom₂ ((K.assoc₁ th_km fp_dLk (K.comp₁ fp_nat_m_ik fp_nat_k)).trans
                (congrArg (K.comp₁ th_km) (K.assoc₁ fp_dLk fp_nat_m_ik fp_nat_k).symm)))
              (K.vcomp (K.hcomp th_dLk_inv (K.id₂ (K.comp₁ fp_nat_m_ik fp_nat_k)))
                (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ fq_dLk) (K.assoc₁ th_ik_m fp_nat_m_ik fp_nat_k)).trans
                    (K.assoc₁ fq_dLk th_ik_m (K.comp₁ fp_nat_m_ik fp_nat_k)).symm))
                  (K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp th_nat_m_ik (K.id₂ fp_nat_k))) rest)))))) =
      K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ fq_nat_m_k) (K.assoc₁ th_k fp_Lk fp_nat_k)).trans
          (K.assoc₁ fq_nat_m_k th_k (K.comp₁ fp_Lk fp_nat_k)).symm))
        (K.vcomp (K.hcomp (K.id₂ fq_nat_m_k) (K.hcomp th_Lk_inv (K.id₂ fp_nat_k)))
          (K.vcomp (K.eqToHom₂ ((K.assoc₁ fq_nat_m_k fq_Lk (K.comp₁ th_ik fp_nat_k)).trans
              (congrArg (K.comp₁ fq_nat_m_k) (K.assoc₁ fq_Lk th_ik fp_nat_k).symm)))
            (K.vcomp (K.hcomp fq_m_Lk_inv (K.id₂ (K.comp₁ th_ik fp_nat_k)))
              (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ fq_dLk) (K.assoc₁ fq_nat_m_ik th_ik fp_nat_k)).trans
                  (K.assoc₁ fq_dLk fq_nat_m_ik (K.comp₁ th_ik fp_nat_k)).symm)) rest)))) := by
    intro f0 rest
    have h := congrArg (fun w =>
      K.vcomp (K.eqToHom₂ (K.assoc₁ (K.comp₁ fq_nat_m_k th_k) fp_Lk fp_nat_k))
        (K.vcomp (K.hcomp w (K.id₂ fp_nat_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk (K.comp₁ fq_nat_m_ik th_ik) fp_nat_k).symm) rest))) hMod
    simp only [s2_hcomp_vcomp_right, s2_eqToHom₂_hcomp_right,
      s2_hcomp_assoc_Lw, s2_hcomp_assoc_Mw,
      K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_vcomp,
      s2_eqToHom₂_refl, K.id_vcomp] at h
    exact h
  rw [hModW]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 7 (LHS): Swap `fq_m_Lk_inv` past `th_nat_k`
  have hSwap3 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ fq_dLk (K.comp₁ fq_nat_m_ik (K.comp₁ fq_nat_k d_k)))),
      K.vcomp (K.hcomp fq_m_Lk_inv (K.id₂ (K.comp₁ th_ik fp_nat_k)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk fq_nat_m_ik (K.comp₁ th_ik fp_nat_k)).symm)
          (K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp (K.id₂ fq_nat_m_ik) th_nat_k)) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k fq_Lk (K.comp₁ th_ik fp_nat_k)).symm)
        (K.vcomp (K.hcomp (K.id₂ fq_nat_m_k) (K.hcomp (K.id₂ fq_Lk) th_nat_k))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k fq_Lk (K.comp₁ fq_nat_k d_k)))
            (K.vcomp (K.hcomp fq_m_Lk_inv (K.id₂ (K.comp₁ fq_nat_k d_k)))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk fq_nat_m_ik (K.comp₁ fq_nat_k d_k)).symm) rest)))) := by
    intro f0 rest
    have hs := congrArg (fun w =>
      K.vcomp w (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk fq_nat_m_ik (K.comp₁ fq_nat_k d_k)).symm) rest))
      (s2_inter_swap K fq_m_Lk_inv th_nat_k)
    simp only [s2_hcomp_assoc_Rw, K.vcomp_assoc, s2_eqToHom₂_vcomp_right,
      s2_eqToHom₂_refl, K.id_vcomp] at hs
    exact hs
  rw [hSwap3]
  simp only [s2_eqToHom₂_vcomp_right]
  -- Step 8 (RHS): Swap `ts_k` past `fq_m_Lk_inv`, `fq_lam`, and `φq`
  symm
  have hPush1 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ (K.comp₁ fq_dLk fq_nat_m_ik) (K.comp₁ fq_nat_k y_k))),
      K.vcomp (K.hcomp (K.id₂ fq_nat_m_k) (K.hcomp (K.id₂ fq_Lk) (K.hcomp (K.id₂ fq_nat_k) ts_k)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k fq_Lk (K.comp₁ fq_nat_k y_k)))
          (K.vcomp (K.hcomp fq_m_Lk_inv (K.id₂ (K.comp₁ fq_nat_k y_k))) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k fq_Lk (K.comp₁ fq_nat_k d_k)))
        (K.vcomp (K.hcomp fq_m_Lk_inv (K.id₂ (K.comp₁ fq_nat_k d_k)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk fq_nat_m_ik (K.comp₁ fq_nat_k d_k)).symm)
            (K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp (K.id₂ fq_nat_m_ik) (K.hcomp (K.id₂ fq_nat_k) ts_k)))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_dLk fq_nat_m_ik (K.comp₁ fq_nat_k y_k))) rest)))) := by
    intro f0 rest
    have hs := congrArg (fun w =>
      K.vcomp (K.eqToHom₂ (K.assoc₁ fq_nat_m_k fq_Lk (K.comp₁ fq_nat_k d_k))) (K.vcomp w rest))
      (s2_inter_swap K fq_m_Lk_inv (K.hcomp (K.id₂ fq_nat_k) ts_k)).symm
    simp only [s2_hcomp_assoc_Rw, K.vcomp_assoc, s2_eqToHom₂_vcomp_right,
      s2_eqToHom₂_refl, K.id_vcomp] at hs
    exact hs
  have hPush2 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ (K.comp₁ fq_Lkm fq_sa) (K.comp₁ (K.comp₁ fq_nat_m_ik fq_nat_k) y_k))),
      K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp (K.id₂ fq_nat_m_ik) (K.hcomp (K.id₂ fq_nat_k) ts_k)))
        (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_dLk) (K.assoc₁ fq_nat_m_ik fq_nat_k y_k)))
          (K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ (K.comp₁ fq_nat_m_ik fq_nat_k) y_k))) rest)) =
      K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ fq_nat_m_ik (K.comp₁ fq_nat_k d_k))))
        (K.vcomp (K.eqToHom₂ ((congrArg (K.comp₁ fq_Lkm) (congrArg (K.comp₁ fq_sa) (K.assoc₁ fq_nat_m_ik fq_nat_k d_k))).trans
            (K.assoc₁ fq_Lkm fq_sa (K.comp₁ fq_nat_m_ik (K.comp₁ fq_nat_k d_k))).symm))
          (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_sa) (K.hcomp (K.id₂ (K.comp₁ fq_nat_m_ik fq_nat_k)) ts_k)))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ (K.comp₁ fq_nat_m_ik fq_nat_k) y_k))) rest))) := by
    intro f0 rest
    have hs := congrArg (fun w => K.vcomp w rest)
      (s2_inter_swap K fq_lam (K.hcomp (K.id₂ (K.comp₁ fq_nat_m_ik fq_nat_k)) ts_k)).symm
    rw [s2_hcomp_assoc_Rw K fq_Lkm fq_sa] at hs
    have hs2 := congrArg (fun w =>
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_dLk) (K.assoc₁ fq_nat_m_ik fq_nat_k d_k))) w) hs
    have hL : K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_dLk) (K.assoc₁ fq_nat_m_ik fq_nat_k d_k)))
        (K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp (K.id₂ (K.comp₁ fq_nat_m_ik fq_nat_k)) ts_k))
          (K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ (K.comp₁ fq_nat_m_ik fq_nat_k) y_k))) rest)) =
        K.vcomp (K.hcomp (K.id₂ fq_dLk) (K.hcomp (K.id₂ fq_nat_m_ik) (K.hcomp (K.id₂ fq_nat_k) ts_k)))
          (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_dLk) (K.assoc₁ fq_nat_m_ik fq_nat_k y_k)))
            (K.vcomp (K.hcomp fq_lam (K.id₂ (K.comp₁ (K.comp₁ fq_nat_m_ik fq_nat_k) y_k))) rest)) := by
      rw [s2_hcomp_assoc_Rw K fq_nat_m_ik fq_nat_k ts_k]
      simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_left,
        K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp]
    simp only [K.vcomp_assoc] at hs2
    have hsw := s2_inter_swap K fq_lam (K.eqToHom₂ (K.assoc₁ fq_nat_m_ik fq_nat_k d_k))
    simp only [s2_eqToHom₂_hcomp_left] at hsw
    have hs3 := congrArg (fun w => K.vcomp w
      (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ (K.comp₁ fq_nat_m_ik fq_nat_k) d_k)).symm)
        (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_sa) (K.hcomp (K.id₂ (K.comp₁ fq_nat_m_ik fq_nat_k)) ts_k)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ fq_Lkm fq_sa (K.comp₁ (K.comp₁ fq_nat_m_ik fq_nat_k) y_k))) rest)))) hsw.symm
    simp only [K.vcomp_assoc, s2_eqToHom₂_vcomp_right] at hs3
    exact hL.symm.trans (hs2.trans hs3)
  have hPush3 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ fq_Lkm (K.comp₁ (K.comp₁ fq_nat_km gq) y_k))),
      K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_sa) (K.hcomp (K.id₂ (K.comp₁ fq_nat_m_ik fq_nat_k)) ts_k)))
        (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k) y_k)))
          (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp φq (K.id₂ y_k))) rest)) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k) d_k)))
        (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp φq (K.id₂ d_k)))
          (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_nat_km gq d_k).symm))
            (K.vcomp (K.hcomp (K.id₂ fq_Lkm) (K.hcomp (K.id₂ fq_nat_km) (K.hcomp (K.id₂ gq) ts_k)))
              (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_nat_km gq y_k))) rest)))) := by
    intro f0 rest
    have hs := congrArg (K.hcomp (K.id₂ fq_Lkm)) (s2_inter_swap K φq ts_k).symm
    rw [s2_hcomp_assoc_Rw K fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k) ts_k, s2_hcomp_assoc_Rw K fq_nat_km gq ts_k] at hs
    simp only [s2_hcomp_vcomp_left, s2_eqToHom₂_hcomp_left, K.vcomp_assoc] at hs
    have hL := congrArg (fun w =>
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ fq_Lkm) (K.assoc₁ fq_sa (K.comp₁ fq_nat_m_ik fq_nat_k) d_k)))
        (K.vcomp w rest)) hs
    simp only [K.vcomp_assoc, s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp] at hL
    exact hL
  rw [hPush1]
  simp only [s2_eqToHom₂_vcomp_right]
  rw [hPush2]
  simp only [s2_eqToHom₂_vcomp_right]
  rw [hPush3]
  simp only [s2_eqToHom₂_vcomp_right, s2_eqToHom₂_refl, K.id_vcomp]

/-- Polymorphic normal form for `((cubeCompSpec e' e e₁₂ σ).m₁ θ).app x`, stripping private `s2ModEq` wrappers. -/
private theorem s2_cubeComp_m1_app_eq {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b} (θ : Diag2Cell F₁ F₂)
    (x : (Δ.K a z).Obj) :
    let K := Δ.K b z''
    let dB := Δ.D b e'
    ((cubeCompSpec e' e e₁₂ σ).m₁ θ).app x =
      K.vcomp (K.eqToHom₂ (K.assoc₁ ((θ.app z'').app ((Δ.D a e').mapObj ((Δ.D a e).mapObj x)))
          ((F₁.nat e').app ((Δ.D a e).mapObj x)) (dB.mapHom ((F₁.nat e).app x))))
        (K.vcomp (K.hcomp ((θ.nat e').app ((Δ.D a e).mapObj x)) (K.id₂ (dB.mapHom ((F₁.nat e).app x))))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ ((F₂.nat e').app ((Δ.D a e).mapObj x))
              (dB.mapHom ((θ.app z').app ((Δ.D a e).mapObj x))) (dB.mapHom ((F₁.nat e).app x))).symm)
            (K.vcomp (K.hcomp (K.id₂ ((F₂.nat e').app ((Δ.D a e).mapObj x)))
                (K.vcomp (K.eqToHom₂ (dB.map_comp₁ _ _))
                  (K.vcomp (dB.mapHom2 ((θ.nat e).app x)) (K.eqToHom₂ (dB.map_comp₁ _ _).symm))))
              (K.eqToHom₂ (K.assoc₁ ((F₂.nat e').app ((Δ.D a e).mapObj x))
                (dB.mapHom ((F₂.nat e).app x)) (dB.mapHom ((Δ.D b e).mapHom ((θ.app z).app x)))))))) := by
  let K := Δ.K b z''
  have hStrip : ∀ {X Y1 Y2 Z : K.Obj}
      {p0 p2' : K.Hom X Z}
      {a0 a0' a1 a1' : K.Hom Y1 Z} {f : K.Hom X Y1}
      {g : K.Hom Y2 Z} {c0 c0' c1 c1' : K.Hom X Y2}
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
      (e3 : p2' = K.comp₁ g c1),
      m1 = K.eqToHom₂ e1 → m4 = K.eqToHom₂ e4 → m5 = K.eqToHom₂ e5 →
      m2 = K.eqToHom₂ e2 → m6 = K.eqToHom₂ e6 → m7 = K.eqToHom₂ e7 → m3 = K.eqToHom₂ e3 →
      K.vcomp m1
        (K.vcomp (K.hcomp (K.vcomp m4 (K.vcomp u1 m5)) (K.id₂ f))
          (K.vcomp m2
            (K.vcomp (K.hcomp (K.id₂ g) (K.vcomp m6 (K.vcomp u2 m7))) m3))) =
      K.vcomp (K.eqToHom₂ ((congrArg (fun w => K.comp₁ w f) e4).trans e1))
        (K.vcomp (K.hcomp u1 (K.id₂ f))
          (K.vcomp (K.eqToHom₂ (e2.trans (congrArg (fun w => K.comp₁ w f) e5)))
            (K.vcomp (K.hcomp (K.id₂ g) (K.vcomp (K.eqToHom₂ e6) (K.vcomp u2 (K.eqToHom₂ e7))))
              (K.eqToHom₂ e3)))) := by
    intro X Y1 Y2 Z p0 p2' a0 a0' a1 a1' f g c0 c0' c1 c1'
      u1 u2 m1 m4 m5 m2 m6 m7 m3 e1 e4 e5 e2 e6 e7 e3
      hm1 hm4 hm5 hm2 hm6 hm7 hm3
    subst hm1 hm4 hm5 hm2 hm6 hm7 hm3
    subst e4; subst e5; subst e1; subst e3
    simp only [s2_eqToHom₂_refl, K.id_vcomp, K.vcomp_id]
  dsimp only [cubeCompSpec, PsNat2Cat, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id,
    Strict2Mod.whiskerL, Strict2Mod.whiskerR, Strict2PsNat.whiskerL, Strict2PsNat.whiskerR]
  exact hStrip ((θ.nat e').app ((Δ.D a e).mapObj x)) ((Δ.D b e').mapHom2 ((θ.nat e).app x))
    _ _ _ _ _ _ _ _ rfl rfl _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

/-- Pointwise evaluation of `CubeCoh S φ₁ φ₂ θ` without reducing `S.m₁`. -/
private theorem s2_cubeCoh_app {Δ : DiagData} {z z'' : Δ.I} (S : CubeSpec Δ z z'')
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    {φ₁ : CubePhi S F₁} {φ₂ : CubePhi S F₂} {θ : Diag2Cell F₁ F₂}
    (h : CubeCoh S φ₁ φ₂ θ) (x : (Δ.K a z).Obj) :
    let K := Δ.K b z''
    K.vcomp (K.hcomp (K.id₂ ((F₂.app z'').mapHom ((S.σ a).app x))) ((S.m₁ θ).app x))
      (K.vcomp (K.eqToHom₂ (K.assoc₁ ((F₂.app z'').mapHom ((S.σ a).app x)) ((S.nat₁ F₂).app x) ((S.D₁ b).mapHom ((θ.app z).app x))))
        (K.vcomp (K.hcomp (φ₂.app x) (K.id₂ ((S.D₁ b).mapHom ((θ.app z).app x))))
          (K.eqToHom₂ (K.assoc₁ ((S.nat₂ F₂).app x) ((S.σ b).app ((F₂.app z).mapObj x)) ((S.D₁ b).mapHom ((θ.app z).app x))).symm))) =
    K.vcomp (K.eqToHom₂ (K.assoc₁ ((F₂.app z'').mapHom ((S.σ a).app x)) ((θ.app z'').app ((S.D₁ a).mapObj x)) ((S.nat₁ F₁).app x)))
      (K.vcomp (K.hcomp ((θ.app z'').natHom ((S.σ a).app x)) (K.id₂ ((S.nat₁ F₁).app x)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ ((θ.app z'').app ((S.D₂ a).mapObj x)) ((F₁.app z'').mapHom ((S.σ a).app x)) ((S.nat₁ F₁).app x)).symm)
          (K.vcomp (K.hcomp (K.id₂ ((θ.app z'').app ((S.D₂ a).mapObj x))) (φ₁.app x))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ ((θ.app z'').app ((S.D₂ a).mapObj x)) ((S.nat₂ F₁).app x) ((S.σ b).app ((F₁.app z).mapObj x))))
              (K.vcomp (K.hcomp ((S.m₂ θ).app x) (K.id₂ ((S.σ b).app ((F₁.app z).mapObj x))))
                (K.vcomp (K.eqToHom₂ (K.assoc₁ ((S.nat₂ F₂).app x) ((S.D₂ b).mapHom ((θ.app z).app x)) ((S.σ b).app ((F₁.app z).mapObj x))).symm)
                  (K.hcomp (K.id₂ ((S.nat₂ F₂).app x)) ((S.σ b).natHom ((θ.app z).app x))))))))) := by
  have h0 := congrArg (fun w => w.app x) h
  dsimp only [CubeCoh] at h0
  simp only [Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id, Strict2Mod.inter,
    psnat2cat_eqToHom₂_app] at h0
  exact h0

/-- Combined pointwise evaluation of `CubeCoh (cubeCompSpec e' e e₁₂ σ) φ₁ φ₂ θ`. -/
private theorem s2_cubeCoh_comp_app {Δ : DiagData} {z'' z' z : Δ.I}
    (e' : Δ.E z'' z') (e : Δ.E z' z) (e₁₂ : Δ.E z'' z)
    (σ : ∀ c : Δ.Obj, Strict2PsNat ((Δ.D c e').comp (Δ.D c e)) (Δ.D c e₁₂))
    {a b : Δ.Obj} {F₁ F₂ : Diag1Cell Δ a b}
    {φ₁ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₁}
    {φ₂ : CubePhi (cubeCompSpec e' e e₁₂ σ) F₂}
    {θ : Diag2Cell F₁ F₂}
    (h : CubeCoh (cubeCompSpec e' e e₁₂ σ) φ₁ φ₂ θ) (x : (Δ.K a z).Obj) :
    let K := Δ.K b z''
    let dB := Δ.D b e'
    K.vcomp
      (K.hcomp (K.id₂ ((F₂.app z'').mapHom ((σ a).app x)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ ((θ.app z'').app ((Δ.D a e').mapObj ((Δ.D a e).mapObj x)))
            ((F₁.nat e').app ((Δ.D a e).mapObj x)) (dB.mapHom ((F₁.nat e).app x))))
          (K.vcomp (K.hcomp ((θ.nat e').app ((Δ.D a e).mapObj x)) (K.id₂ (dB.mapHom ((F₁.nat e).app x))))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ ((F₂.nat e').app ((Δ.D a e).mapObj x))
                (dB.mapHom ((θ.app z').app ((Δ.D a e).mapObj x))) (dB.mapHom ((F₁.nat e).app x))).symm)
              (K.vcomp (K.hcomp (K.id₂ ((F₂.nat e').app ((Δ.D a e).mapObj x)))
                  (K.vcomp (K.eqToHom₂ (dB.map_comp₁ _ _))
                    (K.vcomp (dB.mapHom2 ((θ.nat e).app x)) (K.eqToHom₂ (dB.map_comp₁ _ _).symm))))
                (K.eqToHom₂ (K.assoc₁ ((F₂.nat e').app ((Δ.D a e).mapObj x))
                  (dB.mapHom ((F₂.nat e).app x)) (dB.mapHom ((Δ.D b e).mapHom ((θ.app z).app x))))))))))
      (K.vcomp (K.eqToHom₂ (K.assoc₁ ((F₂.app z'').mapHom ((σ a).app x))
          (K.comp₁ ((F₂.nat e').app ((Δ.D a e).mapObj x)) (dB.mapHom ((F₂.nat e).app x)))
          (dB.mapHom ((Δ.D b e).mapHom ((θ.app z).app x)))))
        (K.vcomp (K.hcomp (φ₂.app x) (K.id₂ (dB.mapHom ((Δ.D b e).mapHom ((θ.app z).app x)))))
          (K.eqToHom₂ (K.assoc₁ ((F₂.nat e₁₂).app x) ((σ b).app ((F₂.app z).mapObj x))
            (dB.mapHom ((Δ.D b e).mapHom ((θ.app z).app x)))).symm))) =
    K.vcomp (K.eqToHom₂ (K.assoc₁ ((F₂.app z'').mapHom ((σ a).app x))
        ((θ.app z'').app ((Δ.D a e').mapObj ((Δ.D a e).mapObj x)))
        (K.comp₁ ((F₁.nat e').app ((Δ.D a e).mapObj x)) (dB.mapHom ((F₁.nat e).app x)))))
      (K.vcomp (K.hcomp ((θ.app z'').natHom ((σ a).app x))
          (K.id₂ (K.comp₁ ((F₁.nat e').app ((Δ.D a e).mapObj x)) (dB.mapHom ((F₁.nat e).app x)))))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ ((θ.app z'').app ((Δ.D a e₁₂).mapObj x))
            ((F₁.app z'').mapHom ((σ a).app x))
            (K.comp₁ ((F₁.nat e').app ((Δ.D a e).mapObj x)) (dB.mapHom ((F₁.nat e).app x)))).symm)
          (K.vcomp (K.hcomp (K.id₂ ((θ.app z'').app ((Δ.D a e₁₂).mapObj x))) (φ₁.app x))
            (K.vcomp (K.eqToHom₂ (K.assoc₁ ((θ.app z'').app ((Δ.D a e₁₂).mapObj x))
                ((F₁.nat e₁₂).app x) ((σ b).app ((F₁.app z).mapObj x))))
              (K.vcomp (K.hcomp ((θ.nat e₁₂).app x) (K.id₂ ((σ b).app ((F₁.app z).mapObj x))))
                (K.vcomp (K.eqToHom₂ (K.assoc₁ ((F₂.nat e₁₂).app x)
                    ((Δ.D b e₁₂).mapHom ((θ.app z).app x)) ((σ b).app ((F₁.app z).mapObj x))).symm)
                  (K.hcomp (K.id₂ ((F₂.nat e₁₂).app x)) ((σ b).natHom ((θ.app z).app x))))))))) := by
  have h0 := s2_cubeCoh_app (cubeCompSpec e' e e₁₂ σ) h x
  rw [s2_cubeComp_m1_app_eq] at h0
  exact h0

/-- Functoriality of `s2_threeStepHom` under a `Strict2Functor`. -/
private theorem s2_map_threeStepHom {K1 K2 : Strict2Cat} (F : Strict2Functor K1 K2)
    {X Y Zp Zq V W : K1.Obj}
    {c_q : K1.Hom Y W} {y_k : K1.Hom X Y} {d_π : K1.Hom X Y}
    {l_q : K1.Hom Zq W} {u_q : K1.Hom Y Zq}
    {t_mid : K1.Hom Zp Zq} {u_p : K1.Hom X Zp}
    {t_k : K1.Hom V W} {l_p : K1.Hom Zp V} {c_p : K1.Hom X V}
    (hq : c_q = K1.comp₁ l_q u_q) (hp : c_p = K1.comp₁ l_p u_p)
    (s1 : K1.Hom2 y_k d_π)
    (s2 : K1.Hom2 (K1.comp₁ u_q d_π) (K1.comp₁ t_mid u_p))
    (s3 : K1.Hom2 (K1.comp₁ l_q t_mid) (K1.comp₁ t_k l_p)) :
    K2.vcomp (K2.eqToHom₂ (F.map_comp₁ t_k c_p))
      (K2.vcomp (F.mapHom2 (s2_threeStepHom K1 hq hp s1 s2 s3)) (K2.eqToHom₂ (F.map_comp₁ c_q y_k).symm)) =
    s2_threeStepHom K2
      ((congrArg F.mapHom hq).trans (F.map_comp₁ l_q u_q))
      ((congrArg F.mapHom hp).trans (F.map_comp₁ l_p u_p))
      (F.mapHom2 s1)
      (K2.vcomp (K2.eqToHom₂ (F.map_comp₁ t_mid u_p))
        (K2.vcomp (F.mapHom2 s2) (K2.eqToHom₂ (F.map_comp₁ u_q d_π).symm)))
      (K2.vcomp (K2.eqToHom₂ (F.map_comp₁ t_k l_p))
        (K2.vcomp (F.mapHom2 s3) (K2.eqToHom₂ (F.map_comp₁ l_q t_mid).symm))) := by
  cases hq; cases hp
  dsimp only [s2_threeStepHom]
  simp only [F.map_vcomp, F.map_hcomp, F.map_id₂, F.map_eqToHom₂,
    s2_hcomp_vcomp_left K2, s2_hcomp_vcomp_right K2,
    s2_eqToHom₂_hcomp_left K2, s2_eqToHom₂_hcomp_right K2,
    K2.vcomp_assoc, s2_eqToHom₂_vcomp_right K2, s2_eqToHom₂_vcomp K2,
    s2_eqToHom₂_refl, K2.vcomp_id]

/-- Factored `stCounitApp_natInv_app` expressing `fp_lam` via `Ka.comp₁ L_km σ_a`. -/
private theorem stCounitApp_natInv_app_factored (T : GPSTricategory) {a b : T.Obj}
    (p : Path₁ T a b) {z' z : T.Obj} (m : T.Hom₁ z' z) (k : T.Hom₁ z a) :
    let S := (gpsDiagData T).K b z'
    let Ka := (gpsDiagData T).K a z'
    let Fp := eval1G T p
    let dB_m := (gpsDiagData T).D b m
    let dA_m := (gpsDiagData T).D a m
    let σ_a := (gpsCompRCompStrict T z' z a a m k).app (T.id₁ a)
    let L_k : BicatPath1 (T.hom z a) _ _ := .cons (T.leftUnitor₂ k) .nil
    let L_km : BicatPath1 (T.hom z' a) _ _ := .cons (T.leftUnitor₂ (T.comp₁ k m)) .nil
    have hL_eq : L_km.append σ_a =
        BicatPath1.cons (T.leftUnitor₂ (T.comp₁ k m)) (BicatPath1.cons (T.assoc₂ (T.id₁ a) k m) .nil) :=
      congrArg (L_km.append) (BicatPath1.append_nil _)
    let lam : Ka.Hom2 (Ka.comp₁ L_km σ_a) (dA_m.mapHom L_k) :=
      Ka.vcomp (lift21 (T.hom z' a) (T.lamHom k m)) (Ka.eqToHom₂ hL_eq)
    let fp_lam : S.Hom2 (S.comp₁ ((Fp.app z').mapHom L_km) ((Fp.app z').mapHom σ_a)) ((Fp.app z').mapHom (dA_m.mapHom L_k)) :=
      S.vcomp ((Fp.app z').mapHom2 lam) (S.eqToHom₂ ((Fp.app z').map_comp₁ L_km σ_a).symm)
    HEq (((stCounitApp T p).val.natInv m).app k)
      (S.vcomp
        (S.hcomp ((Fp.nat m).natInv L_k) (S.id₂ (dB_m.mapHom ((Fp.nat k).app (T.id₁ a)))))
        (S.vcomp (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
          (S.vcomp (S.hcomp fp_lam (S.id₂ (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k)) (dB_m.mapHom ((Fp.nat k).app (T.id₁ a))))))
            (S.vcomp (S.eqToHom₂ (S.assoc₁ _ _ _).symm)
              (S.hcomp (S.id₂ ((Fp.app z').mapHom L_km)) ((gpsNatCompPhiPath T z' z a m k p).app (T.id₁ a))))))) := by
  intro S Ka Fp dB_m dA_m σ_a L_k L_km hL_eq lam fp_lam
  have hdom : (Fp.app z').mapHom (BicatPath1.cons (T.leftUnitor₂ (T.comp₁ k m))
      (BicatPath1.cons (T.assoc₂ (T.id₁ a) k m) .nil)) =
      S.comp₁ ((Fp.app z').mapHom L_km) ((Fp.app z').mapHom σ_a) :=
    (congrArg (Fp.app z').mapHom hL_eq.symm).trans ((Fp.app z').map_comp₁ L_km σ_a)
  refine (stCounitApp_natInv_app T p m k).trans ?_
  have h1 : HEq ((Fp.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m))) fp_lam := by
    have hfp : fp_lam = S.vcomp ((Fp.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
        (S.eqToHom₂ (((Fp.app z').map_comp₁ L_km σ_a).symm.trans (congrArg (Fp.app z').mapHom hL_eq))) :=
      (congrArg (fun w => S.vcomp w _) ((Fp.app z').map_vcomp (lift21 (T.hom z' a) (T.lamHom k m)) (Ka.eqToHom₂ hL_eq))).trans
        ((S.vcomp_assoc _ _ _).trans
          (congrArg (S.vcomp _) ((congrArg (fun w => S.vcomp w _) ((Fp.app z').map_eqToHom₂ hL_eq)).trans
            (s2_eqToHom₂_vcomp S _ _))))
    exact hfp ▸ (s2_heq_eqToHom₂_right S _ _).symm
  have h2 : HEq (S.hcomp ((Fp.app z').mapHom2 (lift21 (T.hom z' a) (T.lamHom k m)))
        (S.id₂ (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k)) (dB_m.mapHom ((Fp.nat k).app (T.id₁ a))))))
      (S.hcomp fp_lam
        (S.id₂ (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k)) (dB_m.mapHom ((Fp.nat k).app (T.id₁ a)))))) :=
    s2_heq_hcomp S hdom rfl rfl rfl h1 HEq.rfl
  have h3 : HEq
      (S.vcomp (S.eqToHom₂ ((S.assoc₁ ((Fp.app z').mapHom L_km) ((Fp.app z').mapHom σ_a)
          (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k)) (dB_m.mapHom ((Fp.nat k).app (T.id₁ a))))).symm.trans
        (congrArg (fun w => S.comp₁ w _) hdom.symm)))
        (S.hcomp (S.id₂ ((Fp.app z').mapHom L_km)) ((gpsNatCompPhiPath T z' z a m k p).app (T.id₁ a))))
      (S.vcomp (S.eqToHom₂ (S.assoc₁ ((Fp.app z').mapHom L_km) ((Fp.app z').mapHom σ_a)
          (S.comp₁ ((Fp.nat m).app (T.comp₁ (T.id₁ a) k)) (dB_m.mapHom ((Fp.nat k).app (T.id₁ a))))).symm)
        (S.hcomp (S.id₂ ((Fp.app z').mapHom L_km)) ((gpsNatCompPhiPath T z' z a m k p).app (T.id₁ a)))) :=
    (s2_heq_eqToHom₂_left S _ _).trans (s2_heq_eqToHom₂_left S _ _).symm
  exact s2_heq_vcomp S rfl rfl rfl HEq.rfl
    (s2_heq_vcomp S rfl rfl rfl HEq.rfl
      (s2_heq_vcomp S rfl (congrArg (fun w => S.comp₁ w _) hdom) rfl h2 h3))

/-- Polymorphic pointwise formula for `((θ₂.vcomp θ₁).natInv m).app k`. -/
private theorem diag2_vcomp_natInv_app {Δ : DiagData} {a b : Δ.Obj}
    {F G H : Diag1Cell Δ a b} (θ₂ : Diag2Cell G H) (θ₁ : Diag2Cell F G)
    {z' z : Δ.I} (m : Δ.E z' z) (k : (Δ.K a z).Obj) :
    let S := Δ.K b z'
    let dB := Δ.D b m
    let dA := Δ.D a m
    ((θ₂.vcomp θ₁).natInv m).app k =
      S.vcomp (S.eqToHom₂ ((S.assoc₁ ((H.nat m).app k) (dB.mapHom ((θ₂.app z).app k)) (dB.mapHom ((θ₁.app z).app k))).trans
          (congrArg (S.comp₁ ((H.nat m).app k)) (dB.map_comp₁ ((θ₂.app z).app k) ((θ₁.app z).app k)).symm)))
        (S.vcomp (S.hcomp ((θ₂.natInv m).app k) (S.id₂ (dB.mapHom ((θ₁.app z).app k))))
          (S.vcomp (S.eqToHom₂ (S.assoc₁ ((θ₂.app z').app (dA.mapObj k)) ((G.nat m).app k) (dB.mapHom ((θ₁.app z).app k))).symm)
            (S.vcomp (S.hcomp (S.id₂ ((θ₂.app z').app (dA.mapObj k))) ((θ₁.natInv m).app k))
              (S.eqToHom₂ (S.assoc₁ ((θ₂.app z').app (dA.mapObj k)) ((θ₁.app z').app (dA.mapObj k)) ((F.nat m).app k)))))) := by
  dsimp only [Diag2Cell.vcomp, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id]
  rw [psnat2cat_eqToHom₂_app, psnat2cat_eqToHom₂_app, psnat2cat_eqToHom₂_app]
  rfl

/-- Polymorphic bridge substituting `hMap3` into `s2_counitNatPert_core` without running `simp` on `gpsDiagData`. -/
private theorem s2_counitNatPert_finish (K : Strict2Cat)
    {W Y Z : K.Obj} {p0 q0 midL midR : K.Hom W Z} {g : K.Hom Y Z}
    {a1 a2 a1' a2' : K.Hom W Y}
    (e1 : a1 = a1') (e2 : a2 = a2')
    (α : K.Hom2 a1 a2) (α' : K.Hom2 a1' a2')
    (hα : K.vcomp (K.eqToHom₂ e2) (K.vcomp α (K.eqToHom₂ e1.symm)) = α')
    (L_tail : K.Hom2 q0 midL) (L_arg : K.Hom2 p0 q0) (R_tail : K.Hom2 p0 midR)
    (eL0 : midL = K.comp₁ g a2) (eL1 : midL = K.comp₁ g a2')
    (eR0 : midR = K.comp₁ g a1) (eR1 : midR = K.comp₁ g a1')
    (hCore : K.vcomp (K.vcomp (K.eqToHom₂ eL1) L_tail) L_arg =
      K.vcomp (K.hcomp (K.id₂ g) α') (K.vcomp (K.eqToHom₂ eR1) R_tail)) :
    K.vcomp (K.vcomp (K.eqToHom₂ eL0) L_tail) L_arg =
      K.vcomp (K.hcomp (K.id₂ g) α) (K.vcomp (K.eqToHom₂ eR0) R_tail) := by
  cases e1; cases e2
  simp only [s2_eqToHom₂_refl, K.id_vcomp, K.vcomp_id] at hα
  subst hα
  exact hCore

/-- The naturality 3-cell `stCounitTo_natHom T θ` in `(st T).hom a b`. -/
def stCounitTo_natHom (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q) :
    ((st T).hom a b).Hom2
      (((st T).hom a b).comp₁ (stCounitApp T q) (y₂_st T ((θ.val.app a).app (T.id₁ a)).eval₁))
      (((st T).hom a b).comp₁ θ (stCounitApp T p)) where
  app z := stCounitTo_natHom_mod T θ z
  pert {z' z} m := diag3Cell_pert_of_natInv (fun w => stCounitTo_natHom_mod T θ w) (fun {z' z} m k => by
    let S := (gpsDiagData T).K b z'
    let Ka := (gpsDiagData T).K a z'
    let Fp := eval1G T p
    let Fq := eval1G T q
    let π := (θ.val.app a).app (T.id₁ a)
    let dB_m := (gpsDiagData T).D b m
    let dA_m := (gpsDiagData T).D a m
    let σ_b := gpsCompRCompStrict T z' z a b m k
    let σ_a := (gpsCompRCompStrict T z' z a a m k).app (T.id₁ a)
    let L_k : BicatPath1 (T.hom z a) _ _ := .cons (T.leftUnitor₂ k) .nil
    let L_km : BicatPath1 (T.hom z' a) _ _ := .cons (T.leftUnitor₂ (T.comp₁ k m)) .nil
    have hL_eq : L_km.append σ_a =
        BicatPath1.cons (T.leftUnitor₂ (T.comp₁ k m)) (BicatPath1.cons (T.assoc₂ (T.id₁ a) k m) .nil) :=
      congrArg (L_km.append) (BicatPath1.append_nil _)
    let lam : Ka.Hom2 (Ka.comp₁ L_km σ_a) (dA_m.mapHom L_k) :=
      Ka.vcomp (lift21 (T.hom z' a) (T.lamHom k m)) (Ka.eqToHom₂ hL_eq)
    let fp_lam : S.Hom2 (S.comp₁ ((Fp.app z').mapHom L_km) ((Fp.app z').mapHom σ_a)) ((Fp.app z').mapHom (dA_m.mapHom L_k)) :=
      S.vcomp ((Fp.app z').mapHom2 lam) (S.eqToHom₂ ((Fp.app z').map_comp₁ L_km σ_a).symm)
    let fq_lam : S.Hom2 (S.comp₁ ((Fq.app z').mapHom L_km) ((Fq.app z').mapHom σ_a)) ((Fq.app z').mapHom (dA_m.mapHom L_k)) :=
      S.vcomp ((Fq.app z').mapHom2 lam) (S.eqToHom₂ ((Fq.app z').map_comp₁ L_km σ_a).symm)
    have hY2_raw := y2_st_natInv_to_single T π m k
    have hLam := s2_psnat_natInv_comp_sq (θ.val.app z') L_km σ_a (dA_m.mapHom L_k) lam
    have hMod_raw := s2_diag2_nat_natInv_sq θ.val m L_k
    have hCube_raw := s2_cubeCoh_comp_app m k (T.comp₁ k m)
      (fun c => gpsCompRCompStrict T z' z a c m k) (θ.property.2 z' z a m k) (T.id₁ a)
    have hcp_nat := stCounitApp_natInv_app_factored T p m k
    have hcq_nat := stCounitApp_natInv_app_factored T q m k
    have hMap3 := s2_map_threeStepHom dB_m (stCounitApp_app_eq T q z k) (stCounitApp_app_eq T p z k)
      (strictifyMap_to_single_inv (gpsCompR T z a b k) π)
      ((θ.val.nat k).app (T.id₁ a))
      ((θ.val.app z).natInv L_k)
    dsimp only [stCounitTo_natHom_mod, Strict2Mod.mkBicatPath]
    rw [diag2_vcomp_natInv_app θ.val (stCounitApp T p).val m k,
        diag2_vcomp_natInv_app (stCounitApp T q).val (y₂_st T π.eval₁).val m k]
    have hCore := s2_counitNatPert_core S
      (stCounitApp_app_eq T p z' (T.comp₁ k m))
      (stCounitApp_app_eq T q z' (T.comp₁ k m))
      ((congrArg dB_m.mapHom (stCounitApp_app_eq T p z k)).trans (dB_m.map_comp₁ _ _))
      ((congrArg dB_m.mapHom (stCounitApp_app_eq T q z k)).trans (dB_m.map_comp₁ _ _))
      (strictifyMap_to_single_inv (gpsCompR T z' a b (T.comp₁ k m)) π)
      (dB_m.mapHom2 (strictifyMap_to_single_inv (gpsCompR T z a b k) π))
      (((y₂_st T π.eval₁).val.natInv m).app k)
      (σ_b.natHom π)
      ((gpsNatCompPhiPath T z' z a m k p).app (T.id₁ a))
      ((gpsNatCompPhiPath T z' z a m k q).app (T.id₁ a))
      ((θ.val.nat (T.comp₁ k m)).app (T.id₁ a))
      (S.vcomp (S.eqToHom₂ (dB_m.map_comp₁ _ _))
        (S.vcomp (dB_m.mapHom2 ((θ.val.nat k).app (T.id₁ a))) (S.eqToHom₂ (dB_m.map_comp₁ _ _).symm)))
      ((θ.val.nat m).app (T.comp₁ (T.id₁ a) k))
      ((θ.val.natInv m).app k)
      ((θ.val.app z').natHom σ_a)
      fp_lam fq_lam
      ((θ.val.app z').natInv L_km)
      ((θ.val.app z').natInv (dA_m.mapHom L_k))
      ((Fp.nat m).natInv L_k)
      ((Fq.nat m).natInv L_k)
      (S.vcomp (S.eqToHom₂ (dB_m.map_comp₁ _ _))
        (S.vcomp (dB_m.mapHom2 ((θ.val.app z).natInv L_k)) (S.eqToHom₂ (dB_m.map_comp₁ _ _).symm)))
      (((stCounitApp T p).val.natInv m).app k)
      (((stCounitApp T q).val.natInv m).app k)
      hcp_nat hcq_nat hY2_raw hCube_raw hLam hMod_raw
    exact s2_counitNatPert_finish S (dB_m.map_comp₁ _ _) (dB_m.map_comp₁ _ _) _ _ hMap3 _ _ _ _ _ _ _ hCore) m

/-- The inverse naturality 3-cell `stCounitTo_natInv T θ` in `(st T).hom a b`. -/
def stCounitTo_natInv (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q) :
    ((st T).hom a b).Hom2
      (((st T).hom a b).comp₁ θ (stCounitApp T p))
      (((st T).hom a b).comp₁ (stCounitApp T q) (y₂_st T ((θ.val.app a).app (T.id₁ a)).eval₁)) :=
  diag3CellInv (stCounitTo_natHom T θ)
    (fun z => Strict2Mod.inv (stCounitTo_natHom_mod T θ z)
      (fun k => stCounitTo_natInv_app T θ z k)
      (fun k => stCounitTo_nat_inv_hom_app T θ z k)
      (fun k => stCounitTo_nat_hom_inv_app T θ z k))
    (fun z => Strict2Mod.ext fun k => stCounitTo_nat_inv_hom_app T θ z k)
    (fun z => Strict2Mod.ext fun k => stCounitTo_nat_hom_inv_app T θ z k)

theorem stCounitTo_nat_inv_hom (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q) :
    ((st T).hom a b).vcomp (stCounitTo_natInv T θ) (stCounitTo_natHom T θ) =
      ((st T).hom a b).id₂ _ :=
  Diag3Cell.ext fun z => Strict2Mod.ext fun k => stCounitTo_nat_inv_hom_app T θ z k

theorem stCounitTo_nat_hom_inv (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} (θ : ((st T).hom a b).Hom p q) :
    ((st T).hom a b).vcomp (stCounitTo_natHom T θ) (stCounitTo_natInv T θ) =
      ((st T).hom a b).id₂ _ :=
  Diag3Cell.ext fun z => Strict2Mod.ext fun k => stCounitTo_nat_hom_inv_app T θ z k

end CounitNatDiag3

/-! ## Section 4: `stCounitTo`, `stCounit`, and `stLocalBiequiv` -/

section CounitWrap

private def lift1 (C : Bicategory) {x y : C.Obj} {f g : C.Hom x y} (α : C.Hom2 f g) :
    (strictifyBicat C).Hom2 (.cons f .nil) (.cons g .nil) :=
  C.hcomp α (C.id₂ (C.id₁ x))

private theorem diag_eqToHom₂_app_app_wrap {Δ : DiagData} {a b : Δ.Obj}
    {F G : Diag1Cell Δ a b} {θ η : Diag2Cell F G} (h : θ = η)
    (z : Δ.I) (x : (Δ.K a z).Obj) :
    (((diagramHom2Cat Δ a b).eqToHom₂ h).app z).app x =
      (Δ.K b z).eqToHom₂ (congrArg (fun t => (t.app z).app x) h) := by
  subst h; rfl

private theorem diag_vcomp_whiskerR_id_symm_app_wrap {Δ : DiagData} {a b c : Δ.Obj}
    {F : Diag1Cell Δ b c} {E : Diag1Cell Δ a b} {κ : Diag2Cell (F.comp E) (F.comp E)}
    (Φ : Diag3Cell (Diag2Cell.whiskerR (Diag2Cell.id F) E) κ) (z : Δ.I) (x : (Δ.K a z).Obj) :
    ((Diag3Cell.vcomp Φ ((diagramHom2Cat Δ a c).eqToHom₂ (Diag2Cell.whiskerR_id F E).symm)).app z).app x =
      (Φ.app z).app x := by
  have h := diag_eqToHom₂_app_app_wrap (Diag2Cell.whiskerR_id F E).symm z x
  change (Δ.K c z).vcomp ((Φ.app z).app x) _ = _
  rw [h]; exact (Δ.K c z).vcomp_id _

private theorem st_eqToHom₂_app_app_wrap (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} {θ₁ θ₂ : ((st T).hom a b).Hom p q} (h : θ₁ = θ₂)
    (z : T.Obj) (k : T.Hom₁ z a) :
    ((((st T).hom a b).eqToHom₂ h).app z).app k =
      (strictifyBicat (T.hom z b)).eqToHom₂ (congrArg (fun τ => (τ.val.app z).app k) h) := by
  subst h; rfl

private theorem stToFun_mapIdHom_app_wrap (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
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
  erw [diag_vcomp_whiskerR_id_symm_app_wrap (Δ := gpsDiagData T) (Diag3Cell.whiskerR (y₂_id_hom T f) (eval1G T .nil)) z x]
  exact congrArg (fun u => (T.hom z b).vcomp ((T.hom z b).hcomp u _) _) hMod

private theorem stToFun_mapCompHom_app_wrap (T : GPSTricategory) {a b : T.Obj} {f g h : T.Hom₁ a b}
    (β : T.Hom₂ g h) (α : T.Hom₂ f g) (z : T.Obj) (x : T.Hom₁ z a) :
    (((stToFun T a b).mapCompHom β α).app z).app x =
      lift21 (T.hom z b) ((gpsCompL₂_vcomp_hom T z a b β α).app x) := by
  dsimp only [stToFun]
  change (T.hom z b).vcomp _ _ = _
  erw [diag_eqToHom₂_app_app_wrap (Δ := gpsDiagData T)]
  exact (T.hom z b).vcomp_id _

private theorem st_vcomp_app_app (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} {θ₁ θ₂ θ₃ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 θ₂ θ₃) (Φ : ((st T).hom a b).Hom2 θ₁ θ₂)
    (z : T.Obj) (k : T.Hom₁ z a) :
    ((((st T).hom a b).vcomp Ψ Φ).app z).app k =
      (strictifyBicat (T.hom z b)).vcomp ((Ψ.app z).app k) ((Φ.app z).app k) := rfl

private theorem stToFun_mapHom2_app_wrap (T : GPSTricategory) {a b : T.Obj}
    {f g : T.Hom₁ a b} {α β : T.Hom₂ f g} (Γ : T.Hom₃ α β)
    (z : T.Obj) (k : T.Hom₁ z a) :
    (((stToFun T a b).mapHom2 Γ).app z).app k =
      lift1 (T.hom z b) ((gpsCompR T z a b k).mapHom2 Γ) := rfl

private theorem s2_inv_nat_sq (K : Strict2Cat) {X Y : K.Obj} {f1 f2 g1 g2 : K.Hom X Y}
    (e1 : K.Hom2 f1 g1) (e1i : K.Hom2 g1 f1) (h1i : K.vcomp e1 e1i = K.id₂ g1)
    (e2 : K.Hom2 f2 g2) (e2i : K.Hom2 g2 f2) (h2i : K.vcomp e2i e2 = K.id₂ f2)
    (α : K.Hom2 f1 f2) (β : K.Hom2 g1 g2)
    (h : K.vcomp e2 α = K.vcomp β e1) :
    K.vcomp α e1i = K.vcomp e2i β := by
  have h0 := congrArg (fun w => K.vcomp e2i (K.vcomp w e1i)) h
  simp only [K.vcomp_assoc] at h0
  rw [← K.vcomp_assoc e2i e2, h2i, K.id_vcomp, h1i, K.vcomp_id] at h0
  exact h0

private theorem s2_inv_append_sq (K : Strict2Cat) {X Y Z : K.Obj}
    {f1 g1 : K.Hom Y Z} {f2 g2 : K.Hom X Y} {f12 g12 : K.Hom X Z}
    (e1 : K.Hom2 f1 g1) (e1i : K.Hom2 g1 f1) (h1 : K.vcomp e1 e1i = K.id₂ g1)
    (e2 : K.Hom2 f2 g2) (e2i : K.Hom2 g2 f2) (h2 : K.vcomp e2 e2i = K.id₂ g2)
    (e12 : K.Hom2 f12 g12) (e12i : K.Hom2 g12 f12) (h12 : K.vcomp e12i e12 = K.id₂ f12)
    (heq : K.comp₁ f1 f2 = f12) (α : K.Hom2 (K.comp₁ g1 g2) g12)
    (h : K.vcomp e12 (K.eqToHom₂ heq) = K.vcomp α (K.hcomp e1 e2)) :
    K.vcomp e12i α = K.vcomp (K.eqToHom₂ heq) (K.hcomp e1i e2i) := by
  have h0 := congrArg (fun w => K.vcomp e12i (K.vcomp w (K.hcomp e1i e2i))) h
  simp only [K.vcomp_assoc] at h0
  rw [← K.vcomp_assoc e12i e12, h12, K.id_vcomp, K.interchange, h1, h2, K.hcomp_id, K.vcomp_id] at h0
  exact h0.symm

private theorem strictifyMap_to_single_inv_naturality {B C : Bicategory} (P : Pseudofunctor B C)
    {x y : B.Obj} {p q : BicatPath1 B x y} (α : (strictifyBicat B).Hom2 p q) :
    (strictifyBicat C).vcomp ((strictifyMap P).mapHom2 α) (strictifyMap_to_single_inv P p) =
      (strictifyBicat C).vcomp (strictifyMap_to_single_inv P q) (lift1 C (P.mapHom2 α)) :=
  s2_inv_nat_sq (strictifyBicat C)
    (strictifyMap_to_single_hom P p) (strictifyMap_to_single_inv P p) (strictifyMap_to_single_hom_inv P p)
    (strictifyMap_to_single_hom P q) (strictifyMap_to_single_inv P q) (strictifyMap_to_single_inv_hom P q)
    ((strictifyMap P).mapHom2 α) (lift1 C (P.mapHom2 α))
    (strictifyMap_to_single_naturality P α)

private theorem strictifyMap_to_single_inv_append {B C : Bicategory} (P : Pseudofunctor B C)
    {x y z : B.Obj} (q : BicatPath1 B y z) (p : BicatPath1 B x y) :
    (strictifyBicat C).vcomp (strictifyMap_to_single_inv P (q.append p))
      ((strictifyBicat C).vcomp (lift1 C (P.mapHom2 (BicatPath1.evalCompHom B q p)))
        (lift21 C (P.mapCompHom q.eval₁ p.eval₁))) =
    (strictifyBicat C).vcomp ((strictifyBicat C).eqToHom₂ ((strictifyMap P).map_comp₁ q p).symm)
      ((strictifyBicat C).hcomp (strictifyMap_to_single_inv P q) (strictifyMap_to_single_inv P p)) :=
  s2_inv_append_sq (strictifyBicat C)
    (strictifyMap_to_single_hom P q) (strictifyMap_to_single_inv P q) (strictifyMap_to_single_hom_inv P q)
    (strictifyMap_to_single_hom P p) (strictifyMap_to_single_inv P p) (strictifyMap_to_single_hom_inv P p)
    (strictifyMap_to_single_hom P (q.append p)) (strictifyMap_to_single_inv P (q.append p))
    (strictifyMap_to_single_inv_hom P (q.append p))
    ((strictifyMap P).map_comp₁ q p).symm
    ((strictifyBicat C).vcomp (lift1 C (P.mapHom2 (BicatPath1.evalCompHom B q p)))
      (lift21 C (P.mapCompHom q.eval₁ p.eval₁)))
    ((strictifyMap_to_single_append P q p).trans ((strictifyBicat C).vcomp_assoc _ _ _).symm)

private theorem stCompInv_mapIdHom_app (T : GPSTricategory) {a b : T.Obj}
    (p : Path₁ T a b) (z : T.Obj) (k : T.Hom₁ z a) :
    ((((((stToFun T a b).comp (stInvFun T a b)).mapIdHom p).app z).app k)) =
      strictifyMap_to_single_hom (gpsCompR T z a b k)
        (.nil : BicatPath1 (T.hom a b) ((stInvFun T a b).mapObj p) ((stInvFun T a b).mapObj p)) := by
  let P := gpsCompR T z a b k
  let f := (stInvFun T a b).mapObj p
  have hInv : (stInvFun T a b).mapIdHom p = (T.hom a b).id₂ ((T.hom a b).id₁ f) := by
    dsimp only [stInvFun, fromStrict, ofStrict2Functor, evalAtId, Pseudofunctor.comp]
    exact (T.hom a b).id_vcomp _
  have hF : ((((stToFun T a b).comp (stInvFun T a b)).mapIdHom p).app z).app k =
      (((stToFun T a b).mapIdHom f).app z).app k := by
    have h1 : ((stToFun T a b).comp (stInvFun T a b)).mapIdHom p = (stToFun T a b).mapIdHom f :=
      (congrArg (fun u => ((st T).hom a b).vcomp ((stToFun T a b).mapHom2 u) ((stToFun T a b).mapIdHom f)) hInv).trans
        ((congrArg (fun u => ((st T).hom a b).vcomp u ((stToFun T a b).mapIdHom f))
          ((stToFun T a b).map_id₂ ((T.hom a b).id₁ f))).trans
          (((st T).hom a b).id_vcomp _))
    exact congrArg (fun Φ => (Φ.app z).app k) h1
  rw [hF, stToFun_mapIdHom_app_wrap T f z k, strictifyMap_to_single_nil P f]
  have hP : P.mapIdHom f = (T.comp z a b).mapIdHom (f, k) := by
    dsimp only [P, gpsCompR, Pseudofunctor.fixRight]
    exact Eq.trans
      (congrArg (fun u => (T.hom z b).vcomp u ((T.comp z a b).mapIdHom (f, k)))
        ((T.comp z a b).map_id₂ (a := (f, k)) (b := (f, k))
          ((T.hom a b).id₁ f, (T.hom z a).id₁ k)))
      ((T.hom z b).id_vcomp _)
  rw [hP, (T.hom z b).leftUnitorInv_id_eq_rightUnitorInv_id, (T.hom z b).rightUnitorInv_natural]
  rfl

private theorem s2_congrArg₂ {α β γ : Type _} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

private theorem gpsCompL2_vcomp_eq_gpsCompR_mapComp (T : GPSTricategory) (z a b : T.Obj)
    {f g h : T.Hom₁ a b} (β : T.Hom₂ g h) (α : T.Hom₂ f g) (k : T.Hom₁ z a) :
    (gpsCompL₂_vcomp_hom T z a b β α).app k = (gpsCompR T z a b k).mapCompHom β α := rfl

private theorem stCompInv_mapCompHom_app (T : GPSTricategory) {a b : T.Obj}
    {p q r : Path₁ T a b}
    (η : ((st T).hom a b).Hom q r) (θ : ((st T).hom a b).Hom p q)
    (z : T.Obj) (k : T.Hom₁ z a) :
    ((((((stToFun T a b).comp (stInvFun T a b)).mapCompHom η θ).app z).app k)) =
      (strictifyBicat (T.hom z b)).vcomp
        (lift1 (T.hom z b) ((gpsCompR T z a b k).mapHom2
          (BicatPath1.evalCompHom (T.hom a b) ((η.val.app a).app (T.id₁ a)) ((θ.val.app a).app (T.id₁ a)))))
        (lift21 (T.hom z b) ((gpsCompR T z a b k).mapCompHom
          ((η.val.app a).app (T.id₁ a)).eval₁ ((θ.val.app a).app (T.id₁ a)).eval₁)) := by
  let πη := (η.val.app a).app (T.id₁ a)
  let πθ := (θ.val.app a).app (T.id₁ a)
  have hInv : (stInvFun T a b).mapCompHom η θ = BicatPath1.evalCompHom (T.hom a b) πη πθ := by
    dsimp only [stInvFun, fromStrict, ofStrict2Functor, evalAtId, Pseudofunctor.comp]
    exact (T.hom a b).id_vcomp _
  have h1 := st_vcomp_app_app T
    ((stToFun T a b).mapHom2 ((stInvFun T a b).mapCompHom η θ))
    ((stToFun T a b).mapCompHom ((stInvFun T a b).mapHom η) ((stInvFun T a b).mapHom θ)) z k
  have h2 : (((stToFun T a b).mapHom2 ((stInvFun T a b).mapCompHom η θ)).app z).app k =
      lift1 (T.hom z b) ((gpsCompR T z a b k).mapHom2 (BicatPath1.evalCompHom (T.hom a b) πη πθ)) :=
    (congrArg (fun u => (((stToFun T a b).mapHom2 u).app z).app k) hInv).trans
      (stToFun_mapHom2_app_wrap T _ z k)
  have h3 : (((stToFun T a b).mapCompHom ((stInvFun T a b).mapHom η) ((stInvFun T a b).mapHom θ)).app z).app k =
      lift21 (T.hom z b) ((gpsCompR T z a b k).mapCompHom πη.eval₁ πθ.eval₁) :=
    (stToFun_mapCompHom_app_wrap T ((stInvFun T a b).mapHom η) ((stInvFun T a b).mapHom θ) z k).trans
      (congrArg (lift21 (T.hom z b)) (gpsCompL2_vcomp_eq_gpsCompR_mapComp T z a b πη.eval₁ πθ.eval₁ k))
  exact h1.trans (s2_congrArg₂ (strictifyBicat (T.hom z b)).vcomp h2 h3)

/-- Polymorphic `Strict2Cat` naturality for `s2_threeStepHom`. -/
private theorem s2_threeStep_naturality (K : Strict2Cat) {X Y Zp Zq V W : K.Obj}
    {c_q : K.Hom Y W} {y_1 y_2 d_1 d_2 : K.Hom X Y}
    {l_q : K.Hom Zq W} {u_q : K.Hom Y Zq}
    {t_mid1 t_mid2 : K.Hom Zp Zq} {u_p : K.Hom X Zp}
    {t_1 t_2 : K.Hom V W} {l_p : K.Hom Zp V} {c_p : K.Hom X V}
    (hq : c_q = K.comp₁ l_q u_q) (hp : c_p = K.comp₁ l_p u_p)
    (s1_1 : K.Hom2 y_1 d_1) (s1_2 : K.Hom2 y_2 d_2)
    (s2_1 : K.Hom2 (K.comp₁ u_q d_1) (K.comp₁ t_mid1 u_p))
    (s2_2 : K.Hom2 (K.comp₁ u_q d_2) (K.comp₁ t_mid2 u_p))
    (s3_1 : K.Hom2 (K.comp₁ l_q t_mid1) (K.comp₁ t_1 l_p))
    (s3_2 : K.Hom2 (K.comp₁ l_q t_mid2) (K.comp₁ t_2 l_p))
    (yΦ : K.Hom2 y_1 y_2) (dΦ : K.Hom2 d_1 d_2)
    (t_midΦ : K.Hom2 t_mid1 t_mid2) (tΦ : K.Hom2 t_1 t_2)
    (h1 : K.vcomp dΦ s1_1 = K.vcomp s1_2 yΦ)
    (h2 : K.vcomp (K.hcomp t_midΦ (K.id₂ u_p)) s2_1 = K.vcomp s2_2 (K.hcomp (K.id₂ u_q) dΦ))
    (h3 : K.vcomp (K.hcomp tΦ (K.id₂ l_p)) s3_1 = K.vcomp s3_2 (K.hcomp (K.id₂ l_q) t_midΦ)) :
    K.vcomp (K.hcomp tΦ (K.id₂ c_p)) (s2_threeStepHom K hq hp s1_1 s2_1 s3_1) =
      K.vcomp (s2_threeStepHom K hq hp s1_2 s2_2 s3_2) (K.hcomp (K.id₂ c_q) yΦ) := by
  cases hq; cases hp
  dsimp only [s2_threeStepHom]
  have ha1 : K.vcomp (K.hcomp tΦ (K.id₂ (K.comp₁ l_p u_p))) (K.eqToHom₂ (K.assoc₁ t_1 l_p u_p)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ t_2 l_p u_p)) (K.hcomp (K.hcomp tΦ (K.id₂ l_p)) (K.id₂ u_p)) := by
    have h := K.hcomp_assoc tΦ (K.id₂ l_p) (K.id₂ u_p)
    rw [K.hcomp_id l_p u_p] at h
    exact h.symm
  have ha3 : K.vcomp (K.hcomp (K.id₂ l_q) (K.hcomp (K.id₂ u_q) dΦ)) (K.eqToHom₂ (K.assoc₁ l_q u_q d_1)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ l_q u_q d_2)) (K.hcomp (K.id₂ (K.comp₁ l_q u_q)) dΦ) := by
    have h := K.hcomp_assoc (K.id₂ l_q) (K.id₂ u_q) dΦ
    rw [K.hcomp_id l_q u_q] at h
    exact h.symm
  simp only [K.vcomp_assoc]
  rw [← K.vcomp_assoc (K.hcomp tΦ (K.id₂ (K.comp₁ l_p u_p))), ha1, K.vcomp_assoc]
  refine congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ t_2 l_p u_p))) ?_
  rw [← K.vcomp_assoc (K.hcomp (K.hcomp tΦ (K.id₂ l_p)) (K.id₂ u_p)),
      ← s2_hcomp_vcomp_right K, h3, s2_hcomp_vcomp_right K, K.vcomp_assoc]
  refine congrArg (K.vcomp (K.hcomp s3_2 (K.id₂ u_p))) ?_
  rw [s2_hcomp_assoc_Mw K l_q t_midΦ u_p]
  simp only [K.vcomp_assoc, s2_eqToHom₂_vcomp_right K, s2_eqToHom₂_refl, K.id_vcomp]
  refine congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q t_mid2 u_p).symm)) ?_
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ l_q) (K.hcomp t_midΦ (K.id₂ u_p))),
      ← s2_hcomp_vcomp_left K, h2, s2_hcomp_vcomp_left K, K.vcomp_assoc]
  refine congrArg (K.vcomp (K.hcomp (K.id₂ l_q) s2_2)) ?_
  rw [← K.vcomp_assoc (K.hcomp (K.id₂ l_q) (K.hcomp (K.id₂ u_q) dΦ)), ha3, K.vcomp_assoc]
  refine congrArg (K.vcomp (K.eqToHom₂ (K.assoc₁ l_q u_q d_2))) ?_
  rw [← s2_hcomp_vcomp_left K, h1, s2_hcomp_vcomp_left K]

/-- Polymorphic `Strict2Cat` identity law for `s2_threeStepHom`. -/
private theorem s2_threeStep_id (K : Strict2Cat) {X Zp V : K.Obj}
    {c_p : K.Hom X V} {l_p : K.Hom Zp V} {u_p : K.Hom X Zp}
    {y_id d_id : K.Hom X X} {t_mid : K.Hom Zp Zp} {t_id : K.Hom V V}
    (hp : c_p = K.comp₁ l_p u_p)
    (hd : K.id₁ X = d_id)
    (s1 : K.Hom2 y_id d_id) (s1_hom : K.Hom2 (K.id₁ X) y_id)
    (h1 : K.vcomp s1 s1_hom = K.eqToHom₂ hd)
    (hs2 : K.comp₁ u_p d_id = K.comp₁ t_mid u_p)
    (hs3 : K.comp₁ l_p t_mid = K.comp₁ t_id l_p)
    (h_tid : t_id = K.id₁ V) :
    K.vcomp (s2_threeStepHom K hp hp s1 (K.eqToHom₂ hs2) (K.eqToHom₂ hs3))
      (K.hcomp (K.id₂ c_p) s1_hom) =
    K.eqToHom₂ ((K.comp₁_id c_p).trans ((K.id_comp₁ c_p).symm.trans (congrArg (fun w => K.comp₁ w c_p) h_tid.symm))) := by
  cases hp; cases hd; cases h_tid
  dsimp only [s2_threeStepHom]
  simp only [K.vcomp_assoc]
  rw [← s2_hcomp_vcomp_left K, h1]
  simp only [s2_eqToHom₂_hcomp_left K, s2_eqToHom₂_hcomp_right K, s2_eqToHom₂_vcomp K]

/-- Polymorphic `Strict2Cat` composition law for `s2_threeStepHom`. -/
private theorem s2_threeStep_comp (K : Strict2Cat) {X Y Z Wp Wq Wr Vp Vq Vr : K.Obj}
    {c_p : K.Hom X Vp} {c_q : K.Hom Y Vq} {c_r : K.Hom Z Vr}
    {l_p : K.Hom Wp Vp} {u_p : K.Hom X Wp}
    {l_q : K.Hom Wq Vq} {u_q : K.Hom Y Wq}
    {l_r : K.Hom Wr Vr} {u_r : K.Hom Z Wr}
    {y_θ d_θ : K.Hom X Y} {y_η d_η : K.Hom Y Z} {y_ηθ d_ηθ : K.Hom X Z}
    {t_mid_θ : K.Hom Wp Wq} {t_mid_η : K.Hom Wq Wr}
    {t_θ : K.Hom Vp Vq} {t_η : K.Hom Vq Vr}
    (hr : c_r = K.comp₁ l_r u_r) (hq : c_q = K.comp₁ l_q u_q) (hp : c_p = K.comp₁ l_p u_p)
    (h_dcomp : d_ηθ = K.comp₁ d_η d_θ)
    (s1_η : K.Hom2 y_η d_η) (s1_θ : K.Hom2 y_θ d_θ) (s1_ηθ : K.Hom2 y_ηθ d_ηθ)
    (f_comp : K.Hom2 (K.comp₁ y_η y_θ) y_ηθ)
    (h_s1 : K.vcomp s1_ηθ f_comp = K.vcomp (K.eqToHom₂ h_dcomp.symm) (K.hcomp s1_η s1_θ))
    (s2_η : K.Hom2 (K.comp₁ u_r d_η) (K.comp₁ t_mid_η u_q))
    (s2_θ : K.Hom2 (K.comp₁ u_q d_θ) (K.comp₁ t_mid_θ u_p))
    (s3_η : K.Hom2 (K.comp₁ l_r t_mid_η) (K.comp₁ t_η l_q))
    (s3_θ : K.Hom2 (K.comp₁ l_q t_mid_θ) (K.comp₁ t_θ l_p)) :
    let s2_ηθ : K.Hom2 (K.comp₁ u_r d_ηθ) (K.comp₁ (K.comp₁ t_mid_η t_mid_θ) u_p) :=
      K.vcomp (K.eqToHom₂ (K.assoc₁ t_mid_η t_mid_θ u_p).symm)
        (K.vcomp (K.hcomp (K.id₂ t_mid_η) s2_θ)
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_mid_η u_q d_θ))
            (K.vcomp (K.hcomp s2_η (K.id₂ d_θ))
              (K.eqToHom₂ ((congrArg (K.comp₁ u_r) h_dcomp).trans (K.assoc₁ u_r d_η d_θ).symm)))))
    let s3_ηθ : K.Hom2 (K.comp₁ l_r (K.comp₁ t_mid_η t_mid_θ)) (K.comp₁ (K.comp₁ t_η t_θ) l_p) :=
      K.vcomp (K.eqToHom₂ (K.assoc₁ t_η t_θ l_p).symm)
        (K.vcomp (K.hcomp (K.id₂ t_η) s3_θ)
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_η l_q t_mid_θ))
            (K.vcomp (K.hcomp s3_η (K.id₂ t_mid_θ))
              (K.eqToHom₂ (K.assoc₁ l_r t_mid_η t_mid_θ).symm))))
    K.vcomp (s2_threeStepHom K hr hp s1_ηθ s2_ηθ s3_ηθ) (K.hcomp (K.id₂ c_r) f_comp) =
    K.vcomp (K.eqToHom₂ (K.assoc₁ t_η t_θ c_p).symm)
      (K.vcomp (K.hcomp (K.id₂ t_η) (s2_threeStepHom K hq hp s1_θ s2_θ s3_θ))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ t_η c_q y_θ))
          (K.vcomp (K.hcomp (s2_threeStepHom K hr hq s1_η s2_η s3_η) (K.id₂ y_θ))
            (K.eqToHom₂ (K.assoc₁ c_r y_η y_θ).symm)))) := by
  cases hr; cases hq; cases hp; cases h_dcomp
  dsimp only [s2_threeStepHom]
  have hs1_split : K.vcomp s1_ηθ f_comp =
      K.vcomp (K.hcomp (K.id₂ d_η) s1_θ) (K.hcomp s1_η (K.id₂ y_θ)) := by
    rw [h_s1, s2_eqToHom₂_refl, K.id_vcomp, K.interchange, K.id_vcomp, K.vcomp_id]
  simp only [K.vcomp_assoc]
  rw [← s2_hcomp_vcomp_left K, hs1_split]
  simp only [s2_hcomp_vcomp_left K, s2_hcomp_vcomp_right K,
    s2_eqToHom₂_hcomp_left K, s2_eqToHom₂_hcomp_right K,
    s2_hcomp_assoc_Lw K, s2_hcomp_assoc_Mw K, s2_hcomp_assoc_Rw K,
    K.vcomp_assoc, s2_eqToHom₂_vcomp_right K, s2_eqToHom₂_vcomp K,
    s2_eqToHom₂_refl, K.id_vcomp]
  -- Swap `s2_η ▷ d_θ` past `u_r ◁ (d_η ◁ s1_θ)`
  have hSw1 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_r (K.comp₁ u_r (K.comp₁ d_η y_θ)))),
      K.vcomp (K.hcomp (K.id₂ l_r) (K.hcomp s2_η (K.id₂ d_θ)))
        (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_r) (K.assoc₁ u_r d_η d_θ).symm))
          (K.vcomp (K.hcomp (K.id₂ l_r) (K.hcomp (K.id₂ u_r) (K.hcomp (K.id₂ d_η) s1_θ))) rest)) =
      K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_r) (K.assoc₁ t_mid_η u_q d_θ).symm))
        (K.vcomp (K.hcomp (K.id₂ l_r) (K.hcomp (K.id₂ t_mid_η) (K.hcomp (K.id₂ u_q) s1_θ)))
          (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_r) (K.assoc₁ t_mid_η u_q y_θ)))
            (K.vcomp (K.hcomp (K.id₂ l_r) (K.hcomp s2_η (K.id₂ y_θ)))
              (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_r) (K.assoc₁ u_r d_η y_θ).symm)) rest)))) := by
    intro f0 rest
    have hs := congrArg (K.hcomp (K.id₂ l_r)) (s2_inter_swap K s2_η s1_θ)
    rw [s2_hcomp_assoc_Rw K t_mid_η u_q s1_θ, s2_hcomp_assoc_Rw K u_r d_η s1_θ] at hs
    simp only [s2_hcomp_vcomp_left K, s2_eqToHom₂_hcomp_left K, K.vcomp_assoc] at hs
    have hL := congrArg (fun w =>
      K.vcomp w (K.vcomp (K.eqToHom₂ (congrArg (K.comp₁ l_r) (K.assoc₁ u_r d_η y_θ).symm)) rest)) hs
    simp only [K.vcomp_assoc, s2_eqToHom₂_vcomp_right K, s2_eqToHom₂_refl, K.id_vcomp] at hL
    exact hL
  rw [hSw1]
  simp only [s2_eqToHom₂_vcomp_right K, s2_eqToHom₂_refl, K.id_vcomp]
  -- Swap `s3_η` past `s2_θ`
  have hSw2 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_r (K.comp₁ t_mid_η (K.comp₁ u_q d_θ)))),
      K.vcomp (K.hcomp s3_η (K.id₂ (K.comp₁ t_mid_θ u_p)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ l_r t_mid_η (K.comp₁ t_mid_θ u_p)).symm)
          (K.vcomp (K.hcomp (K.id₂ l_r) (K.hcomp (K.id₂ t_mid_η) s2_θ)) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ t_η l_q (K.comp₁ t_mid_θ u_p)).symm)
        (K.vcomp (K.hcomp (K.id₂ t_η) (K.hcomp (K.id₂ l_q) s2_θ))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_η l_q (K.comp₁ u_q d_θ)))
            (K.vcomp (K.hcomp s3_η (K.id₂ (K.comp₁ u_q d_θ)))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ l_r t_mid_η (K.comp₁ u_q d_θ)).symm) rest)))) := by
    intro f0 rest
    have hs := congrArg (fun w =>
      K.vcomp w (K.vcomp (K.eqToHom₂ (K.assoc₁ l_r t_mid_η (K.comp₁ u_q d_θ)).symm) rest))
      (s2_inter_swap K s3_η s2_θ)
    simp only [s2_hcomp_assoc_Rw K, K.vcomp_assoc, s2_eqToHom₂_vcomp_right K,
      s2_eqToHom₂_refl, K.id_vcomp] at hs
    exact hs
  rw [hSw2]
  simp only [s2_eqToHom₂_vcomp_right K]
  -- Swap `s3_η` past `u_q ◁ s1_θ`
  have hSw3 : ∀ {f0} (rest : K.Hom2 f0 (K.comp₁ l_r (K.comp₁ t_mid_η (K.comp₁ u_q y_θ)))),
      K.vcomp (K.hcomp s3_η (K.id₂ (K.comp₁ u_q d_θ)))
        (K.vcomp (K.eqToHom₂ (K.assoc₁ l_r t_mid_η (K.comp₁ u_q d_θ)).symm)
          (K.vcomp (K.hcomp (K.id₂ l_r) (K.hcomp (K.id₂ t_mid_η) (K.hcomp (K.id₂ u_q) s1_θ))) rest)) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ t_η l_q (K.comp₁ u_q d_θ)).symm)
        (K.vcomp (K.hcomp (K.id₂ t_η) (K.hcomp (K.id₂ l_q) (K.hcomp (K.id₂ u_q) s1_θ)))
          (K.vcomp (K.eqToHom₂ (K.assoc₁ t_η l_q (K.comp₁ u_q y_θ)))
            (K.vcomp (K.hcomp s3_η (K.id₂ (K.comp₁ u_q y_θ)))
              (K.vcomp (K.eqToHom₂ (K.assoc₁ l_r t_mid_η (K.comp₁ u_q y_θ)).symm) rest)))) := by
    intro f0 rest
    have hs := congrArg (fun w =>
      K.vcomp w (K.vcomp (K.eqToHom₂ (K.assoc₁ l_r t_mid_η (K.comp₁ u_q y_θ)).symm) rest))
      (s2_inter_swap K s3_η (K.hcomp (K.id₂ u_q) s1_θ))
    simp only [s2_hcomp_assoc_Rw K, K.vcomp_assoc, s2_eqToHom₂_vcomp_right K,
      s2_eqToHom₂_refl, K.id_vcomp] at hs
    exact hs
  rw [hSw3]
  simp only [s2_eqToHom₂_vcomp_right K, s2_eqToHom₂_refl, K.id_vcomp]

private theorem diag2_vcomp_nat_app {Δ : DiagData} {a b : Δ.Obj}
    {F G H : Diag1Cell Δ a b} (η : Diag2Cell G H) (θ : Diag2Cell F G)
    {z' z : Δ.I} (m : Δ.E z' z) (x : (Δ.K a z).Obj) :
    let S := Δ.K b z'
    let dB := Δ.D b m
    let dA := Δ.D a m
    ((η.vcomp θ).nat m).app x =
      S.vcomp (S.eqToHom₂ (S.assoc₁ ((η.app z').app (dA.mapObj x)) ((θ.app z').app (dA.mapObj x)) ((F.nat m).app x)).symm)
        (S.vcomp (S.hcomp (S.id₂ ((η.app z').app (dA.mapObj x))) ((θ.nat m).app x))
          (S.vcomp (S.eqToHom₂ (S.assoc₁ ((η.app z').app (dA.mapObj x)) ((G.nat m).app x) (dB.mapHom ((θ.app z).app x))))
            (S.vcomp (S.hcomp ((η.nat m).app x) (S.id₂ (dB.mapHom ((θ.app z).app x))))
              (S.eqToHom₂ ((congrArg (S.comp₁ ((H.nat m).app x)) (dB.map_comp₁ ((η.app z).app x) ((θ.app z).app x))).trans
                (S.assoc₁ ((H.nat m).app x) (dB.mapHom ((η.app z).app x)) (dB.mapHom ((θ.app z).app x))).symm))))) := by
  dsimp only [Diag2Cell.vcomp, Strict2Mod.vcomp, Strict2Mod.hcomp, Strict2Mod.id]
  erw [psnat2cat_eqToHom₂_app, psnat2cat_eqToHom₂_app, psnat2cat_eqToHom₂_app]
  rfl

private theorem s2_mod_natInv_naturality {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ : Strict2PsNat F G} (m : Strict2Mod θ₁ θ₂) {x y : A.Obj} (u : A.Hom x y) :
    B.vcomp (B.hcomp (m.app y) (B.id₂ (F.mapHom u))) (θ₁.natInv u) =
      B.vcomp (θ₂.natInv u) (B.hcomp (B.id₂ (G.mapHom u)) (m.app x)) := by
  have h0 := congrArg (fun w => B.vcomp (θ₂.natInv u) (B.vcomp w (θ₁.natInv u))) (m.naturality u)
  simp only [B.vcomp_assoc] at h0
  rw [θ₁.nat_hom_inv u, B.vcomp_id, ← B.vcomp_assoc (θ₂.natInv u), θ₂.nat_inv_hom u, B.id_vcomp] at h0
  exact h0

private theorem stCounitTo_nat_naturality (T : GPSTricategory) {a b : T.Obj}
    {p q : Path₁ T a b} {θ₁ θ₂ : ((st T).hom a b).Hom p q}
    (Φ : ((st T).hom a b).Hom2 θ₁ θ₂) :
    ((st T).hom a b).vcomp
      (((st T).hom a b).hcomp Φ (((st T).hom a b).id₂ (stCounitApp T p)))
      (stCounitTo_natHom T θ₁) =
    ((st T).hom a b).vcomp
      (stCounitTo_natHom T θ₂)
      (((st T).hom a b).hcomp (((st T).hom a b).id₂ (stCounitApp T q))
        (((stToFun T a b).comp (stInvFun T a b)).mapHom2 Φ)) := by
  refine Diag3Cell.ext fun z => Strict2Mod.ext fun k => ?_
  let S := strictifyBicat (T.hom z b)
  let P := gpsCompR T z a b k
  let L_k : (strictifyBicat (T.hom z a)).Hom (T.comp₁ (T.id₁ a) k) k := .cons (T.leftUnitor₂ k) .nil
  have h1 : S.vcomp ((strictifyMap P).mapHom2 ((Φ.app a).app (T.id₁ a)))
      (strictifyMap_to_single_inv P ((θ₁.val.app a).app (T.id₁ a))) =
      S.vcomp (strictifyMap_to_single_inv P ((θ₂.val.app a).app (T.id₁ a)))
        ((((((stToFun T a b).comp (stInvFun T a b)).mapHom2 Φ).app z).app k)) :=
    strictifyMap_to_single_inv_naturality P ((Φ.app a).app (T.id₁ a))
  have h2 : S.vcomp (S.hcomp ((Φ.app z).app (T.comp₁ (T.id₁ a) k)) (S.id₂ (((eval1G T p).nat k).app (T.id₁ a))))
      ((θ₁.val.nat k).app (T.id₁ a)) =
      S.vcomp ((θ₂.val.nat k).app (T.id₁ a))
        (S.hcomp (S.id₂ (((eval1G T q).nat k).app (T.id₁ a))) ((strictifyMap P).mapHom2 ((Φ.app a).app (T.id₁ a)))) :=
    congrArg (fun m => m.app (T.id₁ a)) (Φ.pert k)
  have h3 := s2_mod_natInv_naturality (Φ.app z) L_k
  exact s2_threeStep_naturality S (stCounitApp_app_eq T q z k) (stCounitApp_app_eq T p z k)
    _ _ _ _ _ _ _ _ _ _ h1 h2 h3

private theorem ofStrict2Cat_nat_id_eq {K : Strict2Cat} {X Y : K.Obj}
    {c : K.Hom X Y} {f_id : K.Hom X X}
    (F_id : K.Hom2 (K.id₁ X) f_id)
    (nat_id : K.Hom2 (K.comp₁ c f_id) (K.comp₁ (K.id₁ Y) c))
    (h : K.vcomp nat_id (K.hcomp (K.id₂ c) F_id) =
      K.eqToHom₂ ((K.comp₁_id c).trans (K.id_comp₁ c).symm)) :
    let C := Bicategory.ofStrict2Cat K
    let G := Pseudofunctor.id C
    C.vcomp (C.hcomp (G.mapIdHom Y) (C.id₂ c)) (C.vcomp (C.leftUnitorInv c) (C.rightUnitorHom c)) =
      C.vcomp nat_id (C.hcomp (C.id₂ c) F_id) := by
  dsimp only [Bicategory.ofStrict2Cat, Pseudofunctor.id]
  rw [K.hcomp_id, K.id_vcomp, s2_eqToHom₂_vcomp K]
  exact h.symm

private theorem ofStrict2Cat_nat_comp_eq {K : Strict2Cat} {Xp Xq Xr Yp Yq Yr : K.Obj}
    {c_p : K.Hom Xp Yp} {c_q : K.Hom Xq Yq} {c_r : K.Hom Xr Yr}
    {η : K.Hom Yq Yr} {θ : K.Hom Yp Yq}
    {fη : K.Hom Xq Xr} {fθ : K.Hom Xp Xq} {fηθ : K.Hom Xp Xr}
    (F_comp : K.Hom2 (K.comp₁ fη fθ) fηθ)
    (n_η : K.Hom2 (K.comp₁ c_r fη) (K.comp₁ η c_q))
    (n_θ : K.Hom2 (K.comp₁ c_q fθ) (K.comp₁ θ c_p))
    (n_ηθ : K.Hom2 (K.comp₁ c_r fηθ) (K.comp₁ (K.comp₁ η θ) c_p))
    (h : K.vcomp n_ηθ (K.hcomp (K.id₂ c_r) F_comp) =
      K.vcomp (K.eqToHom₂ (K.assoc₁ η θ c_p).symm)
        (K.vcomp (K.hcomp (K.id₂ η) n_θ)
          (K.vcomp (K.eqToHom₂ (K.assoc₁ η c_q fθ))
            (K.vcomp (K.hcomp n_η (K.id₂ fθ))
              (K.eqToHom₂ (K.assoc₁ c_r fη fθ).symm))))) :
    let C := Bicategory.ofStrict2Cat K
    let G := Pseudofunctor.id C
    C.vcomp n_ηθ (C.hcomp (C.id₂ c_r) F_comp) =
      C.vcomp (C.hcomp (G.mapCompHom η θ) (C.id₂ c_p))
        (C.vcomp (C.assocInv (G.mapHom η) (G.mapHom θ) c_p)
          (C.vcomp (C.hcomp (C.id₂ (G.mapHom η)) n_θ)
            (C.vcomp (C.assocHom (G.mapHom η) c_q fθ)
              (C.vcomp (C.hcomp n_η (C.id₂ fθ))
                (C.assocInv c_r fη fθ))))) := by
  dsimp only [Bicategory.ofStrict2Cat, Pseudofunctor.id]
  rw [K.hcomp_id, K.id_vcomp]
  exact h

private theorem stCounitTo_nat_id (T : GPSTricategory) {a b : T.Obj} (p : Path₁ T a b) :
    let C := Bicategory.ofStrict2Cat ((st T).hom a b)
    let F := (stToFun T a b).comp (stInvFun T a b)
    let G := Pseudofunctor.id C
    C.vcomp (C.hcomp (G.mapIdHom p) (C.id₂ (stCounitApp T p)))
      (C.vcomp (C.leftUnitorInv (stCounitApp T p)) (C.rightUnitorHom (stCounitApp T p))) =
    C.vcomp (stCounitTo_natHom T (C.id₁ p))
      (C.hcomp (C.id₂ (stCounitApp T p)) (F.mapIdHom p)) := by
  refine ofStrict2Cat_nat_id_eq (K := (st T).hom a b)
    (((stToFun T a b).comp (stInvFun T a b)).mapIdHom p)
    (stCounitTo_natHom T (((st T).hom a b).id₁ p)) ?_
  refine Diag3Cell.ext fun z => Strict2Mod.ext fun k => ?_
  let S := strictifyBicat (T.hom z b)
  let P := gpsCompR T z a b k
  let c_p := ((stCounitApp T p).val.app z).app k
  let L_k : (strictifyBicat (T.hom z a)).Hom (T.comp₁ (T.id₁ a) k) k := .cons (T.leftUnitor₂ k) .nil
  refine Eq.trans ?_ (st_eqToHom₂_app_app_wrap T _ z k).symm
  change S.vcomp (stCounitTo_natHom_app T (((st T).hom a b).id₁ p) z k)
      (S.hcomp (S.id₂ c_p) (((((stToFun T a b).comp (stInvFun T a b)).mapIdHom p).app z).app k)) =
    S.eqToHom₂ _
  rw [stCompInv_mapIdHom_app T p z k]
  let nilP : BicatPath1 (T.hom a b) ((stInvFun T a b).mapObj p) ((stInvFun T a b).mapObj p) := .nil
  have hs2 : ((Diag2Cell.id (eval1G T p)).nat k).app (T.id₁ a) = S.eqToHom₂ (by
      change S.comp₁ (((eval1G T p).nat k).app (T.id₁ a)) ((strictifyMap P).mapHom nilP) =
        S.comp₁ (S.id₁ _) (((eval1G T p).nat k).app (T.id₁ a))
      exact (S.comp₁_id _).trans (S.id_comp₁ _).symm) := by
    dsimp only [Diag2Cell.id]
    exact psnat2cat_eqToHom₂_app (A := (gpsDiagData T).K a a) (B := (gpsDiagData T).K b z) _ (T.id₁ a)
  have hs3 : (Strict2PsNat.id ((eval1G T p).app z)).natInv L_k = S.eqToHom₂ (by
      exact (S.comp₁_id _).trans (S.id_comp₁ _).symm) := rfl
  dsimp only [stCounitTo_natHom_app]
  change S.vcomp
    (s2_threeStepHom S (stCounitApp_app_eq T p z k) (stCounitApp_app_eq T p z k)
      (strictifyMap_to_single_inv P nilP)
      (((Diag2Cell.id (eval1G T p)).nat k).app (T.id₁ a))
      ((Strict2PsNat.id ((eval1G T p).app z)).natInv L_k))
    (S.hcomp (S.id₂ c_p) (strictifyMap_to_single_hom P nilP)) = S.eqToHom₂ _
  rw [hs2, hs3]
  exact s2_threeStep_id S (stCounitApp_app_eq T p z k) rfl
    (strictifyMap_to_single_inv P nilP) (strictifyMap_to_single_hom P nilP)
    (strictifyMap_to_single_inv_hom P nilP) _ _ rfl

private theorem stCounitTo_nat_comp (T : GPSTricategory) {a b : T.Obj}
    {p q r : Path₁ T a b}
    (η : ((st T).hom a b).Hom q r) (θ : ((st T).hom a b).Hom p q) :
    let C := Bicategory.ofStrict2Cat ((st T).hom a b)
    let F := (stToFun T a b).comp (stInvFun T a b)
    let G := Pseudofunctor.id C
    C.vcomp (stCounitTo_natHom T (C.comp₁ η θ))
      (C.hcomp (C.id₂ (stCounitApp T r)) (F.mapCompHom η θ)) =
    C.vcomp (C.hcomp (G.mapCompHom η θ) (C.id₂ (stCounitApp T p)))
      (C.vcomp (C.assocInv (G.mapHom η) (G.mapHom θ) (stCounitApp T p))
        (C.vcomp (C.hcomp (C.id₂ (G.mapHom η)) (stCounitTo_natHom T θ))
          (C.vcomp (C.assocHom (G.mapHom η) (stCounitApp T q) (F.mapHom θ))
            (C.vcomp (C.hcomp (stCounitTo_natHom T η) (C.id₂ (F.mapHom θ)))
              (C.assocInv (stCounitApp T r) (F.mapHom η) (F.mapHom θ)))))) := by
  refine ofStrict2Cat_nat_comp_eq (K := (st T).hom a b)
    (((stToFun T a b).comp (stInvFun T a b)).mapCompHom η θ)
    (stCounitTo_natHom T η) (stCounitTo_natHom T θ)
    (stCounitTo_natHom T (((st T).hom a b).comp₁ η θ)) ?_
  refine Diag3Cell.ext fun z => Strict2Mod.ext fun k => ?_
  let S := strictifyBicat (T.hom z b)
  let P := gpsCompR T z a b k
  let πη := (η.val.app a).app (T.id₁ a)
  let πθ := (θ.val.app a).app (T.id₁ a)
  have h_s1 := strictifyMap_to_single_inv_append P πη πθ
  have h_s2 := diag2_vcomp_nat_app η.val θ.val k (T.id₁ a)
  have hCore := s2_threeStep_comp S
    (stCounitApp_app_eq T r z k) (stCounitApp_app_eq T q z k) (stCounitApp_app_eq T p z k)
    ((strictifyMap P).map_comp₁ πη πθ)
    (strictifyMap_to_single_inv P πη) (strictifyMap_to_single_inv P πθ)
    (strictifyMap_to_single_inv P (πη.append πθ))
    _ h_s1
    ((η.val.nat k).app (T.id₁ a)) ((θ.val.nat k).app (T.id₁ a))
    ((η.val.app z).natInv (.cons (T.leftUnitor₂ k) .nil))
    ((θ.val.app z).natInv (.cons (T.leftUnitor₂ k) .nil))
  have hL : S.vcomp (stCounitTo_natHom_app T (((st T).hom a b).comp₁ η θ) z k)
      (S.hcomp (S.id₂ ((stCounitApp T r).val.app z |>.app k))
        (((((stToFun T a b).comp (stInvFun T a b)).mapCompHom η θ).app z).app k)) =
      S.vcomp (s2_threeStepHom S (stCounitApp_app_eq T r z k) (stCounitApp_app_eq T p z k)
        (strictifyMap_to_single_inv P (πη.append πθ)) _
        (((η.val.vcomp θ.val).app z).natInv (.cons (T.leftUnitor₂ k) .nil)))
        (S.hcomp (S.id₂ ((stCounitApp T r).val.app z |>.app k))
          (S.vcomp (lift1 (T.hom z b) (P.mapHom2 (BicatPath1.evalCompHom (T.hom a b) πη πθ)))
            (lift21 (T.hom z b) (P.mapCompHom πη.eval₁ πθ.eval₁)))) :=
    s2_congrArg₂ S.vcomp
      (congrArg (fun u => s2_threeStepHom S (stCounitApp_app_eq T r z k) (stCounitApp_app_eq T p z k)
        (strictifyMap_to_single_inv P (πη.append πθ)) u
        (((η.val.vcomp θ.val).app z).natInv (.cons (T.leftUnitor₂ k) .nil))) h_s2)
      (congrArg (S.hcomp (S.id₂ _)) (stCompInv_mapCompHom_app T η θ z k))
  have hR : S.vcomp
      ((((st T).hom a b).eqToHom₂ (((st T).hom a b).assoc₁ η θ (stCounitApp T p)).symm).app z |>.app k)
      (S.vcomp (S.hcomp (S.id₂ ((η.val.app z).app k)) (stCounitTo_natHom_app T θ z k))
        (S.vcomp
          ((((st T).hom a b).eqToHom₂ (((st T).hom a b).assoc₁ η (stCounitApp T q) (((stToFun T a b).comp (stInvFun T a b)).mapHom θ))).app z |>.app k)
          (S.vcomp (S.hcomp (stCounitTo_natHom_app T η z k) (S.id₂ (((((stToFun T a b).comp (stInvFun T a b)).mapHom θ).val.app z).app k)))
            ((((st T).hom a b).eqToHom₂ (((st T).hom a b).assoc₁ (stCounitApp T r) (((stToFun T a b).comp (stInvFun T a b)).mapHom η) (((stToFun T a b).comp (stInvFun T a b)).mapHom θ)).symm).app z |>.app k)))) =
      S.vcomp (S.eqToHom₂ (S.assoc₁ ((η.val.app z).app k) ((θ.val.app z).app k) (((stCounitApp T p).val.app z).app k)).symm)
        (S.vcomp (S.hcomp (S.id₂ ((η.val.app z).app k)) (stCounitTo_natHom_app T θ z k))
          (S.vcomp (S.eqToHom₂ (S.assoc₁ ((η.val.app z).app k) (((stCounitApp T q).val.app z).app k) (((((stToFun T a b).comp (stInvFun T a b)).mapHom θ).val.app z).app k)))
            (S.vcomp (S.hcomp (stCounitTo_natHom_app T η z k) (S.id₂ (((((stToFun T a b).comp (stInvFun T a b)).mapHom θ).val.app z).app k)))
              (S.eqToHom₂ (S.assoc₁ (((stCounitApp T r).val.app z).app k) (((((stToFun T a b).comp (stInvFun T a b)).mapHom η).val.app z).app k) (((((stToFun T a b).comp (stInvFun T a b)).mapHom θ).val.app z).app k)).symm)))) :=
    s2_congrArg₂ S.vcomp (st_eqToHom₂_app_app_wrap T _ z k)
      (congrArg (S.vcomp _) (s2_congrArg₂ S.vcomp (st_eqToHom₂_app_app_wrap T _ z k)
        (congrArg (S.vcomp _) (st_eqToHom₂_app_app_wrap T _ z k))))
  exact hL.trans (hCore.trans hR.symm)

/-- Forward counit pseudonatural transformation `stToFun ∘ stInvFun ⇒ Id_{(st T).hom a b}`. -/
def stCounitTo (T : GPSTricategory) (a b : T.Obj) :
    PseudonaturalTrans
      ((stToFun T a b).comp (stInvFun T a b))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat ((st T).hom a b))) where
  app := stCounitApp T
  natHom := stCounitTo_natHom T
  natInv := stCounitTo_natInv T
  nat_inv_hom := stCounitTo_nat_inv_hom T
  nat_hom_inv := stCounitTo_nat_hom_inv T
  nat_naturality := stCounitTo_nat_naturality T
  nat_id := stCounitTo_nat_id T
  nat_comp := stCounitTo_nat_comp T

/-- Counit pseudonatural adjoint equivalence `stToFun ∘ stInvFun ≃ Id_{(st T).hom a b}`. -/
def stCounit (T : GPSTricategory) (a b : T.Obj) :
    PseudonaturalAdjointEquiv
      ((stToFun T a b).comp (stInvFun T a b))
      (Pseudofunctor.id (Bicategory.ofStrict2Cat ((st T).hom a b))) :=
  psNatAdjointEquivOfPointwise (stCounitTo T a b) (stCounitAdjEquiv T)

/-- Constructive local biequivalence between each hom-bicategory `T.hom a b` of a GPS tricategory
and the strict 2-category `(st T).hom a b` of its strictification `st T`. -/
def stLocalBiequiv (T : GPSTricategory) (a b : T.Obj) :
    Biequivalence (T.hom a b) (Bicategory.ofStrict2Cat ((st T).hom a b)) where
  toFun := stToFun T a b
  invFun := stInvFun T a b
  unit := stUnit T a b
  counit := stCounit T a b

end CounitWrap

end TriDHTT
