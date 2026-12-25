/-
  TriDHTT — Forward Associativity Modification Naturality (`ωFwd_nat`)
  Proves modification naturality of `ωFwd` along arbitrary triples of 2-cells
  `(γ, β, α)` in `GPSTricategory T`, grounded in `T.pent_nat γ β α (T.id₂ x)`.
  100% constructive (zero `Classical.choice`, zero `sorry`, Mathlib-free).
-/
import TriDHTT.Coherence.GPSCoherenceFwdW2

set_option autoImplicit false

namespace TriDHTT

/-! ### Section 4A: `ωFwdSrcNat`, `ωFwdTgtNat`, and component `HEq` evaluations -/

/-- Associativity of `interSrc` in `st T` on singleton 1-cells. -/
theorem st_interSrc_assoc (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : (st T).Hom₂ (.cons h₁ .nil) (.cons h₂ .nil))
    (β : (st T).Hom₂ (.cons g₁ .nil) (.cons g₂ .nil))
    (α : (st T).Hom₂ (.cons f₁ .nil) (.cons f₂ .nil)) :
    (st T).interSrc ((st T).interSrc γ β) α =
      (st T).interSrc γ ((st T).interSrc β α) := by
  let G := st T; let K := G.hom a d
  have h := G.assoc_homEq γ β α
  exact ((K.id_comp₁ _).symm.trans h).trans (K.comp₁_id _)

theorem st_vcomp_eqL_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β γ : ((st T).hom a b).Hom p q}
    (h : β = γ) (Φ : ((st T).hom a b).Hom2 α β) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).vcomp (((st T).hom a b).eqToHom₂ h) Φ).app z).app x)
      ((Φ.app z).app x) := by
  cases h
  exact heq_of_eq (congrArg (fun m => (m.app z).app x)
    ((congrArg (fun k => ((st T).hom a b).vcomp k Φ) (((st T).hom a b).eqToHom₂_refl β)).trans
      (((st T).hom a b).id_vcomp Φ)))

theorem st_vcomp_eqR_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q : (st T).Hom₁ a b} {α β γ : ((st T).hom a b).Hom p q}
    (Ψ : ((st T).hom a b).Hom2 β γ) (h : α = β) (z : T.Obj) (x : T.Hom₁ z a) :
    HEq (((((st T).hom a b).vcomp Ψ (((st T).hom a b).eqToHom₂ h)).app z).app x)
      ((Ψ.app z).app x) := by
  cases h
  exact heq_of_eq (congrArg (fun m => (m.app z).app x)
    ((congrArg (fun k => ((st T).hom a b).vcomp Ψ k) (((st T).hom a b).eqToHom₂_refl α)).trans
      (((st T).hom a b).vcomp_id Ψ)))

private theorem st_hcomp_idR_idR_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q r s : (st T).Hom₁ a b}
    {γ₁ γ₂ : ((st T).hom a b).Hom r s}
    (Ψ : ((st T).hom a b).Hom2 γ₁ γ₂)
    (β : ((st T).hom a b).Hom q r) (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u0 u1 u2 u3 : (strictifyBicat (T.hom z b)).Obj}
    (h0 : ((((gpsPullbackData T).eval p).app z).mapObj x) = u0)
    (h1 : ((((gpsPullbackData T).eval q).app z).mapObj x) = u1)
    (h2 : ((((gpsPullbackData T).eval r).app z).mapObj x) = u2)
    (h3 : ((((gpsPullbackData T).eval s).app z).mapObj x) = u3)
    {g₁ g₂ : (strictifyBicat (T.hom z b)).Hom u2 u3}
    {f : (strictifyBicat (T.hom z b)).Hom u1 u2}
    {e : (strictifyBicat (T.hom z b)).Hom u0 u1}
    {Ψ' : (strictifyBicat (T.hom z b)).Hom2 g₁ g₂}
    (hg₁ : HEq ((γ₁.1.app z).app x) g₁) (hg₂ : HEq ((γ₂.1.app z).app x) g₂)
    (hf : HEq ((β.1.app z).app x) f) (he : HEq ((α.1.app z).app x) e)
    (hΨ : HEq ((Ψ.app z).app x) Ψ') :
    HEq (((((st T).hom a b).hcomp (((st T).hom a b).hcomp Ψ (((st T).hom a b).id₂ β))
        (((st T).hom a b).id₂ α)).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp
        ((strictifyBicat (T.hom z b)).hcomp Ψ' ((strictifyBicat (T.hom z b)).id₂ f))
        ((strictifyBicat (T.hom z b)).id₂ e)) := by
  subst h0; subst h1; subst h2; subst h3
  have h1' := st_hcomp_idR_app_app_heq T Ψ β z x rfl rfl rfl hg₁ hg₂ hf hΨ
  cases eq_of_heq hg₁; cases eq_of_heq hg₂; cases eq_of_heq hf; cases eq_of_heq he
  exact st_hcomp_idR_app_app_heq T (((st T).hom a b).hcomp Ψ (((st T).hom a b).id₂ β)) α z x
    rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl h1'

private theorem st_hcomp_idL_idR_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q r s : (st T).Hom₁ a b}
    (γ : ((st T).hom a b).Hom r s)
    {β₁ β₂ : ((st T).hom a b).Hom q r}
    (Ψ : ((st T).hom a b).Hom2 β₁ β₂)
    (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u0 u1 u2 u3 : (strictifyBicat (T.hom z b)).Obj}
    (h0 : ((((gpsPullbackData T).eval p).app z).mapObj x) = u0)
    (h1 : ((((gpsPullbackData T).eval q).app z).mapObj x) = u1)
    (h2 : ((((gpsPullbackData T).eval r).app z).mapObj x) = u2)
    (h3 : ((((gpsPullbackData T).eval s).app z).mapObj x) = u3)
    {g : (strictifyBicat (T.hom z b)).Hom u2 u3}
    {f₁ f₂ : (strictifyBicat (T.hom z b)).Hom u1 u2}
    {e : (strictifyBicat (T.hom z b)).Hom u0 u1}
    {Ψ' : (strictifyBicat (T.hom z b)).Hom2 f₁ f₂}
    (hg : HEq ((γ.1.app z).app x) g)
    (hf₁ : HEq ((β₁.1.app z).app x) f₁) (hf₂ : HEq ((β₂.1.app z).app x) f₂)
    (he : HEq ((α.1.app z).app x) e)
    (hΨ : HEq ((Ψ.app z).app x) Ψ') :
    HEq (((((st T).hom a b).hcomp (((st T).hom a b).id₂ γ)
        (((st T).hom a b).hcomp Ψ (((st T).hom a b).id₂ α))).app z).app x)
      ((strictifyBicat (T.hom z b)).hcomp ((strictifyBicat (T.hom z b)).id₂ g)
        ((strictifyBicat (T.hom z b)).hcomp Ψ' ((strictifyBicat (T.hom z b)).id₂ e))) := by
  subst h0; subst h1; subst h2; subst h3
  have h1' := st_hcomp_idR_app_app_heq T Ψ α z x rfl rfl rfl hf₁ hf₂ he hΨ
  cases eq_of_heq hg; cases eq_of_heq hf₁; cases eq_of_heq hf₂; cases eq_of_heq he
  exact st_hcomp_idL_app_app_heq T γ (((st T).hom a b).hcomp Ψ (((st T).hom a b).id₂ α)) z x
    rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl h1'

theorem stBinCompTo'_app_eq (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (z : T.Obj) :
    ((stBinCompTo' T f g).1.app z) = binCompApp T f g z := by
  have hVal : @Eq (((diagramGray (gpsDiagData T)).hom a c).Hom
        (eval1G T (.cons (T.comp₁ f g) .nil))
        (eval1G T (.cons f (.cons g .nil))))
      ((stBinCompTo' T f g).1)
      (s2TransportHom ((diagramGray (gpsDiagData T)).hom a c) rfl
        (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
        (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a))) := by
    dsimp only [stBinCompTo', stBinCompTo]
  exact (congrArg (fun d => d.app z) hVal).trans
    (diag2_transportR_app_eq
      (Diag1Cell.comp_assoc (y₁ T f) (y₁ T g) (Diag1Cell.id (gpsDiagData T) a)).symm
      (Diag2Cell.whiskerR (binCompRaw T f g) (Diag1Cell.id (gpsDiagData T) a)) z rfl)

private theorem s2_psnat_natHom_heq_of_eq {A B : Strict2Cat} {F G : Strict2Functor A B}
    {θ₁ θ₂ : Strict2PsNat F G} (h : θ₁ = θ₂) {x y : A.Obj} (f : A.Hom x y) :
    HEq (θ₁.natHom f) (θ₂.natHom f) := by
  cases h; exact HEq.rfl

private theorem s2_psnat_natInv_heq_of_hom_eq {A B : Strict2Cat} {F G : Strict2Functor A B}
    (θ : Strict2PsNat F G) {x y : A.Obj} {f₁ f₂ : A.Hom x y} (h : f₁ = f₂) :
    HEq (θ.natInv f₁) (θ.natInv f₂) := by
  cases h; exact HEq.rfl

theorem stBinCompTo'_natHom_single_heq (T : GPSTricategory) {a b c : T.Obj}
    (f : T.Hom₁ b c) (g : T.Hom₁ a b) (z : T.Obj)
    {x y : T.Hom₁ z a} (α : T.Hom₂ x y) :
    HEq (((stBinCompTo' T f g).1.app z).natHom (.cons α .nil))
      (lift2 (T.hom z c) ((gpsBinAssocPsNat T z f g).natHom α)) :=
  (s2_psnat_natHom_heq_of_eq (stBinCompTo'_app_eq T f g z) (.cons α .nil)).trans
    (heq_of_eq (binCompApp_natHom_single T f g z α))

private theorem y₂_st_app_app_eq (T : GPSTricategory) {a b : T.Obj}
    {f g : T.Hom₁ a b} (α : T.Hom₂ f g) (z : T.Obj) (x : T.Hom₁ z a) :
    (((y₂_st T α).1.app z).app x) = .cons (T.comp₂ α (T.id₂ x)) .nil := rfl

private theorem eval1G_1_mapObj (T : GPSTricategory) {a b : T.Obj} (f : T.Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) :
    ((((gpsPullbackData T).eval (.cons f .nil)).app z).mapObj x) = T.comp₁ f x := rfl

private theorem eval1G_2_mapObj (T : GPSTricategory) {a b c : T.Obj}
    (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    ((((gpsPullbackData T).eval (.cons g (.cons f .nil))).app z).mapObj x) =
      T.comp₁ g (T.comp₁ f x) := rfl

private theorem eval1G_3_mapObj (T : GPSTricategory) {a b c d : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) (f : T.Hom₁ a b) (z : T.Obj) (x : T.Hom₁ z a) :
    ((((gpsPullbackData T).eval (.cons h (.cons g (.cons f .nil)))).app z).mapObj x) =
      T.comp₁ h (T.comp₁ g (T.comp₁ f x)) := rfl

private theorem eval1G_1_mapHom_single (T : GPSTricategory) {b c z : T.Obj} (h : T.Hom₁ b c)
    {u v : T.Hom₁ z b} (α : T.Hom₂ u v) :
    ((((gpsPullbackData T).eval (.cons h .nil)).app z).mapHom (.cons α .nil)) =
      .cons (T.comp₂ (T.id₂ h) α) .nil := rfl

private theorem eval1G_1_mapHom_pair (T : GPSTricategory) {b c z : T.Obj} (h : T.Hom₁ b c)
    {u v w : T.Hom₁ z b} (β : T.Hom₂ v w) (α : T.Hom₂ u v) :
    ((((gpsPullbackData T).eval (.cons h .nil)).app z).mapHom (.cons β (.cons α .nil))) =
      .cons (T.comp₂ (T.id₂ h) β) (.cons (T.comp₂ (T.id₂ h) α) .nil) := rfl

private theorem eval1G_1_mapHom_triple (T : GPSTricategory) {b c z : T.Obj} (h : T.Hom₁ b c)
    {u v w t : T.Hom₁ z b} (γ : T.Hom₂ w t) (β : T.Hom₂ v w) (α : T.Hom₂ u v) :
    ((((gpsPullbackData T).eval (.cons h .nil)).app z).mapHom (.cons γ (.cons β (.cons α .nil)))) =
      .cons (T.comp₂ (T.id₂ h) γ) (.cons (T.comp₂ (T.id₂ h) β) (.cons (T.comp₂ (T.id₂ h) α) .nil)) := rfl

private theorem eval1G_2_mapHom_single (T : GPSTricategory) {b c d z : T.Obj}
    (h : T.Hom₁ c d) (g : T.Hom₁ b c) {u v : T.Hom₁ z b} (α : T.Hom₂ u v) :
    ((((gpsPullbackData T).eval (.cons h (.cons g .nil))).app z).mapHom (.cons α .nil)) =
      .cons (T.comp₂ (T.id₂ h) (T.comp₂ (T.id₂ g) α)) .nil := rfl

private theorem st_comp₁_app_app_heq (T : GPSTricategory) {a b : T.Obj}
    {p q r : (st T).Hom₁ a b}
    (β : ((st T).hom a b).Hom q r) (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    (hw : ((((gpsPullbackData T).eval r).app z).mapObj x) = w)
    {g : (strictifyBicat (T.hom z b)).Hom v w}
    {f : (strictifyBicat (T.hom z b)).Hom u v}
    (hg : HEq ((β.1.app z).app x) g) (hf : HEq ((α.1.app z).app x) f) :
    HEq (((((st T).hom a b).comp₁ β α).1.app z).app x)
      ((strictifyBicat (T.hom z b)).comp₁ g f) := by
  subst hu; subst hv; subst hw; cases eq_of_heq hg; cases eq_of_heq hf; exact HEq.rfl

private theorem st_interSrc_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : (st T).Hom₁ b c} {f₁ f₂ : (st T).Hom₁ a b}
    (β : ((st T).hom b c).Hom g₁ g₂) (α : ((st T).hom a b).Hom f₁ f₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z c)).Obj}
    (hu : ((((gpsPullbackData T).eval ((st T).comp₁ g₁ f₁)).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval ((st T).comp₁ g₁ f₂)).app z).mapObj x) = v)
    (hw : ((((gpsPullbackData T).eval ((st T).comp₁ g₂ f₂)).app z).mapObj x) = w)
    {k₂ : (strictifyBicat (T.hom z c)).Hom v w}
    {k₁ : (strictifyBicat (T.hom z c)).Hom u v}
    (hβ : HEq (((((st T).whiskerR₂ β f₂).1.app z).app x)) k₂)
    (hα : HEq (((((st T).whiskerL₂ g₁ α).1.app z).app x)) k₁) :
    HEq (((((st T).interSrc β α).1.app z).app x))
      ((strictifyBicat (T.hom z c)).comp₁ k₂ k₁) :=
  st_comp₁_app_app_heq T ((st T).whiskerR₂ β f₂) ((st T).whiskerL₂ g₁ α) z x hu hv hw hβ hα

private theorem st_interTgt_app_app_heq (T : GPSTricategory) {a b c : T.Obj}
    {g₁ g₂ : (st T).Hom₁ b c} {f₁ f₂ : (st T).Hom₁ a b}
    (β : ((st T).hom b c).Hom g₁ g₂) (α : ((st T).hom a b).Hom f₁ f₂)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v w : (strictifyBicat (T.hom z c)).Obj}
    (hu : ((((gpsPullbackData T).eval ((st T).comp₁ g₁ f₁)).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval ((st T).comp₁ g₂ f₁)).app z).mapObj x) = v)
    (hw : ((((gpsPullbackData T).eval ((st T).comp₁ g₂ f₂)).app z).mapObj x) = w)
    {k₂ : (strictifyBicat (T.hom z c)).Hom v w}
    {k₁ : (strictifyBicat (T.hom z c)).Hom u v}
    (hα : HEq (((((st T).whiskerL₂ g₂ α).1.app z).app x)) k₂)
    (hβ : HEq (((((st T).whiskerR₂ β f₁).1.app z).app x)) k₁) :
    HEq (((((st T).interTgt β α).1.app z).app x))
      ((strictifyBicat (T.hom z c)).comp₁ k₂ k₁) :=
  st_comp₁_app_app_heq T ((st T).whiskerL₂ g₂ α) ((st T).whiskerR₂ β f₁) z x hu hv hw hα hβ

private theorem st_whiskerR₂_app_app_heq_gen (T : GPSTricategory) {a b c : T.Obj}
    {p q : (st T).Hom₁ b c} (α : ((st T).hom b c).Hom p q) (r : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) {y : T.Hom₁ z b}
    (hy : ((((gpsPullbackData T).eval r).app z).mapObj x) = y) :
    HEq (((((st T).whiskerR₂ α r).1.app z).app x)) ((α.1.app z).app y) := by
  subst hy; exact st_whiskerR₂_app_app_heq T α r z x

private theorem st_whiskerR₃_app_app_heq_gen (T : GPSTricategory) {a b c : T.Obj}
    {p q : (st T).Hom₁ b c} {α β : ((st T).hom b c).Hom p q}
    (Φ : ((st T).hom b c).Hom2 α β) (r : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) {y : T.Hom₁ z b}
    (hy : ((((gpsPullbackData T).eval r).app z).mapObj x) = y) :
    HEq (((((st T).whiskerR₃ Φ r).app z).app x)) ((Φ.app z).app y) := by
  subst hy; exact st_whiskerR₃_app_app_heq T Φ r z x

private theorem st_whiskerL₂_app_app_heq_gen (T : GPSTricategory) {a b c : T.Obj}
    (r : (st T).Hom₁ b c) {p q : (st T).Hom₁ a b} (α : ((st T).hom a b).Hom p q)
    (z : T.Obj) (x : T.Hom₁ z a)
    {u v : (strictifyBicat (T.hom z b)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj x) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj x) = v)
    {f : (strictifyBicat (T.hom z b)).Hom u v}
    (hα : HEq ((α.1.app z).app x) f) :
    HEq (((((st T).whiskerL₂ r α).1.app z).app x))
      ((((gpsPullbackData T).eval r).app z).mapHom f) := by
  have h0 := st_whiskerL₂_app_app_heq T r α z x
  subst hu; subst hv; cases eq_of_heq hα; exact h0

private theorem st_whiskerR₂_app_app_heq_of_heq (T : GPSTricategory) {a b c : T.Obj}
    {p q : (st T).Hom₁ b c} (α : ((st T).hom b c).Hom p q) (r : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) {y : T.Hom₁ z b}
    (hy : ((((gpsPullbackData T).eval r).app z).mapObj x) = y)
    {u v : (strictifyBicat (T.hom z c)).Obj}
    (hu : ((((gpsPullbackData T).eval p).app z).mapObj y) = u)
    (hv : ((((gpsPullbackData T).eval q).app z).mapObj y) = v)
    {f : (strictifyBicat (T.hom z c)).Hom u v}
    (hα : HEq ((α.1.app z).app y) f) :
    HEq (((((st T).whiskerR₂ α r).1.app z).app x)) f := by
  subst hy; subst hu; subst hv; cases eq_of_heq hα
  exact st_whiskerR₂_app_app_heq T α r z x

private theorem st_whiskerR₃_app_app_heq_of_heq (T : GPSTricategory) {a b c : T.Obj}
    {p q : (st T).Hom₁ b c} {α β : ((st T).hom b c).Hom p q}
    (Φ : ((st T).hom b c).Hom2 α β) (r : (st T).Hom₁ a b)
    (z : T.Obj) (x : T.Hom₁ z a) {y : T.Hom₁ z b}
    (hy : ((((gpsPullbackData T).eval r).app z).mapObj x) = y)
    {u v : (strictifyBicat (T.hom z c)).Obj}
    {f g : (strictifyBicat (T.hom z c)).Hom u v}
    {Φ' : (strictifyBicat (T.hom z c)).Hom2 f g}
    (hΦ : HEq ((Φ.app z).app y) Φ') :
    HEq (((((st T).whiskerR₃ Φ r).app z).app x)) Φ' := by
  subst hy; exact (st_whiskerR₃_app_app_heq T Φ r z x).trans hΦ

/-- 3-fold `interSrc` of `y₂_st` in `(st T).hom a d`. -/
abbrev ωFwdU3 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :=
  (st T).interSrc (y₂_st T γ) ((st T).interSrc (y₂_st T β) (y₂_st T α))

theorem ωFwdU3_app_app_heq (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    HEq (((ωFwdU3 T γ β α).1.app z).app x)
      ((BicatPath1.cons (T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x))))
        (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))))
          (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))) .nil)) :
        (strictifyBicat (T.hom z d)).Hom (T.comp₁ h₁ (T.comp₁ g₁ (T.comp₁ f₁ x)))
          (T.comp₁ h₂ (T.comp₁ g₂ (T.comp₁ f₂ x))))) := by
  have hB : HEq (((((st T).whiskerR₂ (y₂_st T β) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))) .nil) :
        (strictifyBicat (T.hom z c)).Hom (T.comp₁ g₁ (T.comp₁ f₂ x)) (T.comp₁ g₂ (T.comp₁ f₂ x))) :=
    st_whiskerR₂_app_app_heq_gen T (y₂_st T β) (.cons f₂ .nil) z x (eval1G_1_mapObj T f₂ z x)
  have hA : HEq (((((st T).whiskerL₂ (.cons g₁ .nil) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil) :
        (strictifyBicat (T.hom z c)).Hom (T.comp₁ g₁ (T.comp₁ f₁ x)) (T.comp₁ g₁ (T.comp₁ f₂ x))) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons g₁ .nil) (y₂_st T α) z x
      (eval1G_1_mapObj T f₁ z x) (eval1G_1_mapObj T f₂ z x) HEq.rfl).trans
      (heq_of_eq (eval1G_1_mapHom_single T g₁ _))
  have hBA : HEq ((((st T).interSrc (y₂_st T β) (y₂_st T α)).1.app z).app x)
      ((BicatPath1.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
        (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil)) :
        (strictifyBicat (T.hom z c)).Hom (T.comp₁ g₁ (T.comp₁ f₁ x)) (T.comp₁ g₂ (T.comp₁ f₂ x))) :=
    st_interSrc_app_app_heq T (y₂_st T β) (y₂_st T α) z x
      (eval1G_2_mapObj T g₁ f₁ z x) (eval1G_2_mapObj T g₁ f₂ z x) (eval1G_2_mapObj T g₂ f₂ z x)
      hB hA
  have hG : HEq (((((st T).whiskerR₂ (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil))).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))) .nil) :
        (strictifyBicat (T.hom z d)).Hom (T.comp₁ h₁ (T.comp₁ g₂ (T.comp₁ f₂ x)))
          (T.comp₁ h₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))) :=
    st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil)) z x
      (eval1G_2_mapObj T g₂ f₂ z x)
  have hLBA : HEq ((((st T).whiskerL₂ (.cons h₁ .nil) ((st T).interSrc (y₂_st T β) (y₂_st T α))).1.app z).app x)
      ((BicatPath1.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))))
        (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))) .nil)) :
        (strictifyBicat (T.hom z d)).Hom (T.comp₁ h₁ (T.comp₁ g₁ (T.comp₁ f₁ x)))
          (T.comp₁ h₁ (T.comp₁ g₂ (T.comp₁ f₂ x)))) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) ((st T).interSrc (y₂_st T β) (y₂_st T α)) z x
      (eval1G_2_mapObj T g₁ f₁ z x) (eval1G_2_mapObj T g₂ f₂ z x) hBA).trans
      (heq_of_eq (eval1G_1_mapHom_pair T h₁ _ _))
  exact st_interSrc_app_app_heq T (y₂_st T γ) ((st T).interSrc (y₂_st T β) (y₂_st T α)) z x
    (eval1G_3_mapObj T h₁ g₁ f₁ z x) (eval1G_3_mapObj T h₁ g₂ f₂ z x) (eval1G_3_mapObj T h₂ g₂ f₂ z x)
    hG hLBA

private theorem gpsCompL₂_vcomp_hom_eq_comp2R_merge (T : GPSTricategory) (z a b : T.Obj)
    {f g h : T.Hom₁ a b} (β : T.Hom₂ g h) (α : T.Hom₂ f g) (x : T.Hom₁ z a) :
    ((gpsCompL₂_vcomp_hom T z a b β α).app x) = T.comp2R_merge β α x := rfl

private theorem lift21_lift12_id (B : Bicategory) {x y z : B.Obj}
    {g : B.Hom y z} {f : B.Hom x y} {h : B.Hom x z}
    (m : B.Hom2 (B.comp₁ g f) h) (s : B.Hom2 h (B.comp₁ g f))
    (hms : B.vcomp m s = B.id₂ h) :
    (strictifyBicat B).vcomp (lift21 B m) (lift12 B s) = (strictifyBicat B).id₂ (.cons h .nil) := by
  change B.vcomp (B.vcomp (B.hcomp m (B.id₂ (B.id₁ x))) (B.assocInv g f (B.id₁ x)))
    (B.vcomp (B.assocHom g f (B.id₁ x)) (B.hcomp s (B.id₂ (B.id₁ x)))) = B.id₂ _
  rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv g f (B.id₁ x)), B.assoc_inv_hom,
      B.id_vcomp, B.interchange, B.id_vcomp, hms, B.hcomp_id]

private theorem lift12_lift1_lift21 (B : Bicategory) {x y₁ y₂ z : B.Obj}
    {g₁ : B.Hom y₁ z} {f₁ : B.Hom x y₁} {g₂ : B.Hom y₂ z} {f₂ : B.Hom x y₂}
    {h₁ h₂ : B.Hom x z}
    (s : B.Hom2 h₂ (B.comp₁ g₂ f₂)) (q : B.Hom2 h₁ h₂) (m : B.Hom2 (B.comp₁ g₁ f₁) h₁) :
    (strictifyBicat B).vcomp (lift12 B s)
      ((strictifyBicat B).vcomp (lift1 B q) (lift21 B m)) =
      lift2 B (B.vcomp s (B.vcomp q m)) := by
  change B.vcomp (B.vcomp (B.assocHom g₂ f₂ (B.id₁ x)) (B.hcomp s (B.id₂ (B.id₁ x))))
    (B.vcomp (B.hcomp q (B.id₂ (B.id₁ x)))
      (B.vcomp (B.hcomp m (B.id₂ (B.id₁ x))) (B.assocInv g₁ f₁ (B.id₁ x)))) =
    B.vcomp (B.assocHom g₂ f₂ (B.id₁ x))
      (B.vcomp (B.hcomp (B.vcomp s (B.vcomp q m)) (B.id₂ (B.id₁ x))) (B.assocInv g₁ f₁ (B.id₁ x)))
  rw [B.vcomp_assoc]
  refine congrArg (B.vcomp (B.assocHom g₂ f₂ (B.id₁ x))) ?_
  rw [← B.vcomp_assoc (B.hcomp q _), B.interchange, B.id_vcomp,
      ← B.vcomp_assoc (B.hcomp s _), B.interchange, B.id_vcomp]

theorem stToFun_compInv_app_fwd (T : GPSTricategory) {a b : T.Obj}
    {f g h : T.Hom₁ a b} (β : T.Hom₂ g h) (α : T.Hom₂ f g) (z : T.Obj) (x : T.Hom₁ z a) :
    ((((stToFun T a b).mapCompInv β α).app z).app x) =
      lift12 (T.hom z b) (T.comp2R_split β α x) := by
  let B := T.hom z b
  let S := strictifyBicat B
  have hHom := (stToFun_compHom_app_fwd T β α z x).trans
    (congrArg (lift21 B) (gpsCompL₂_vcomp_hom_eq_comp2R_merge T z a b β α x))
  have hInvHom : S.vcomp ((((stToFun T a b).mapCompInv β α).app z).app x)
      (lift21 B (T.comp2R_merge β α x)) =
      S.id₂ (.cons (T.comp₂ β (T.id₂ x)) (.cons (T.comp₂ α (T.id₂ x)) .nil)) := by
    have h0 : S.vcomp ((((stToFun T a b).mapCompInv β α).app z).app x)
        ((((stToFun T a b).mapCompHom β α).app z).app x) =
        S.id₂ (.cons (T.comp₂ β (T.id₂ x)) (.cons (T.comp₂ α (T.id₂ x)) .nil)) :=
      congrArg (fun m => (m.app z).app x) ((stToFun T a b).mapComp_inv_hom β α)
    exact (congrArg (S.vcomp _) hHom.symm).trans h0
  have hMS : B.vcomp (T.comp2R_merge β α x) (T.comp2R_split β α x) =
      B.id₂ (T.comp₂ (T.vcomp₂ β α) (T.id₂ x)) := by
    dsimp only [GPSTricategoryPre.comp2R_merge, GPSTricategoryPre.comp2R_split,
      GPSTricategoryData.vcomp₃, GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
    rw [B.vcomp_assoc, ← B.vcomp_assoc ((T.comp z a b).mapCompHom _ _),
        (T.comp z a b).mapComp_hom_inv, B.id_vcomp, ← (T.comp z a b).map_vcomp]
    refine (congrArg (T.comp z a b).mapHom2 ?_).trans
      ((T.comp z a b).map_id₂ (a := (f, x)) (b := (h, x)) (T.vcomp₂ β α, T.id₂ x))
    exact Prod.ext ((T.hom a b).id_vcomp _) ((T.hom z a).leftUnitor_hom_inv (T.id₂ x))
  have hMergeSplit := lift21_lift12_id B (T.comp2R_merge β α x) (T.comp2R_split β α x) hMS
  have hStep1 : ((((stToFun T a b).mapCompInv β α).app z).app x) =
      S.vcomp ((((stToFun T a b).mapCompInv β α).app z).app x)
        (S.vcomp (lift21 B (T.comp2R_merge β α x)) (lift12 B (T.comp2R_split β α x))) :=
    (S.vcomp_id _).symm.trans (congrArg (S.vcomp _) hMergeSplit.symm)
  exact hStep1.trans ((S.vcomp_assoc _ _ _).symm.trans
    ((congrArg (fun m => S.vcomp m _) hInvHom).trans (S.id_vcomp _)))

theorem stToFun_comp2NatR_app_fwd (T : GPSTricategory) {a b : T.Obj}
    {f₁ f₂ g₁ g₂ : T.Hom₁ a b} (θ₁ : T.Hom₂ f₁ g₁) (θ₂ : T.Hom₂ f₂ g₂)
    (β : T.Hom₂ f₁ f₂) (β' : T.Hom₂ g₁ g₂)
    (nat : T.Hom₃ (T.vcomp₂ θ₂ β) (T.vcomp₂ β' θ₁)) (z : T.Obj) (x : T.Hom₁ z a) :
    (((((st T).hom a b).vcomp ((stToFun T a b).mapCompInv β' θ₁)
      (((st T).hom a b).vcomp (y₃_path T nat)
        ((stToFun T a b).mapCompHom θ₂ β))).app z).app x) =
      lift2 (T.hom z b) (T.comp2NatR θ₁ θ₂ β β' (T.id₂ x) nat) := by
  let B := T.hom z b
  let S := strictifyBicat B
  change S.vcomp ((((stToFun T a b).mapCompInv β' θ₁).app z).app x)
    (S.vcomp (((y₃_path T nat).app z).app x)
      ((((stToFun T a b).mapCompHom θ₂ β).app z).app x)) = _
  rw [stToFun_compInv_app_fwd T β' θ₁ z x, stToFun_compHom_app_fwd T θ₂ β z x,
      gpsCompL₂_vcomp_hom_eq_comp2R_merge T z a b θ₂ β x]
  refine (lift12_lift1_lift21 B (T.comp2R_split β' θ₁ x)
    (T.comp₃ nat (T.id₃ (T.id₂ x))) (T.comp2R_merge θ₂ β x)).trans ?_
  refine congrArg (lift2 B) ?_
  dsimp only [GPSTricategoryData.comp2NatR, GPSTricategoryPre.comp2R_split,
    GPSTricategoryPre.comp2R_merge, GPSTricategoryData.vcomp₃,
    GPSTricategoryData.comp₃, GPSTricategoryData.id₃]
  erw [B.vcomp_assoc]
  refine congrArg (B.vcomp _) ?_
  erw [← B.vcomp_assoc, ← B.vcomp_assoc, ← (T.comp z a b).map_vcomp, ← (T.comp z a b).map_vcomp]
  refine congrArg (fun m => B.vcomp ((T.comp z a b).mapHom2 m) _) ?_
  refine Prod.ext ?_ ?_
  · change (T.hom a b).vcomp ((T.hom a b).vcomp ((T.hom a b).id₂ (T.vcomp₂ β' θ₁)) nat)
        ((T.hom a b).id₂ (T.vcomp₂ θ₂ β)) = nat
    rw [(T.hom a b).id_vcomp, (T.hom a b).vcomp_id]
  · change (T.hom z a).vcomp ((T.hom z a).vcomp ((T.hom z a).leftUnitorInv (T.id₂ x))
        ((T.hom z a).id₂ (T.id₂ x))) ((T.hom z a).leftUnitorHom (T.id₂ x)) =
      (T.hom z a).vcomp ((T.hom z a).rightUnitorInv (T.id₂ x)) ((T.hom z a).leftUnitorHom (T.id₂ x))
    rw [(T.hom z a).vcomp_id, (T.hom z a).leftUnitorInv_id_eq_rightUnitorInv_id x]

private theorem evalMapHom_r2_wnat {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 : B.Obj} (a1 : B.Hom w1 w2) (a2 : B.Hom w0 w1) :
    C.vcomp (P.mapHom2 (r2Hom B a1 a2)) (evalMapHom P (.cons a1 (.cons a2 .nil))) =
      C.vcomp (P.mapCompHom a1 a2) (r2Hom C (P.mapHom a1) (P.mapHom a2)) := by
  dsimp only [r2Hom, evalMapHom, BicatPath1.eval₁]
  have hNat := P.mapComp_natural (B.id₂ a1) (B.rightUnitorHom a2)
  rw [P.map_id₂] at hNat
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, P.map_rightUnitor]

private theorem evalMapHom_r3_wnat {B C : Bicategory} (P : Pseudofunctor B C)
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
  rw [← C.vcomp_assoc, hNat, C.vcomp_assoc, C.interchange, C.id_vcomp, evalMapHom_r2_wnat P b2 b3]
  change _ = C.vcomp (P.mapCompHom b1 (B.comp₁ b2 b3))
      (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompHom b2 b3))
        (C.hcomp (C.id₂ (P.mapHom b1)) (r2Hom C (P.mapHom b2) (P.mapHom b3))))
  rw [C.interchange, C.id_vcomp]

private theorem evalMapInv_r3_wnat {B C : Bicategory} (P : Pseudofunctor B C)
    {w0 w1 w2 w3 : B.Obj} (b1 : B.Hom w2 w3) (b2 : B.Hom w1 w2) (b3 : B.Hom w0 w1) :
    C.vcomp (evalMapInv P (.cons b1 (.cons b2 (.cons b3 .nil)))) (P.mapHom2 (r3Inv B b1 b2 b3)) =
      C.vcomp (r3Inv C (P.mapHom b1) (P.mapHom b2) (P.mapHom b3))
        (C.vcomp (C.hcomp (C.id₂ (P.mapHom b1)) (P.mapCompInv b2 b3))
          (P.mapCompInv b1 (B.comp₁ b2 b3))) := by
  have h1 := evalMapHom_r3_wnat P b1 b2 b3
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

private theorem strictifyMap_lift23_wnat {B C : Bicategory} (P : Pseudofunctor B C)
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
  rw [← C.vcomp_assoc (evalMapInv P _), evalMapInv_r3_wnat P b1 b2 b3]
  simp only [C.vcomp_assoc]
  rw [evalMapHom_r2_wnat P a1 a2]

/-! ### Section 4A.1: Factored `ωFwdSrcNat` and its component `HEq` -/

private abbrev ωFwdSrcNat_m1 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :=
  ((st T).hom a d).comp₁
    (((st T).hom a d).comp₁
      ((st T).whiskerR₂ (((st T).hom b d).comp₁ (stBinCompTo' T h₂ g₂) (y₂_st T (T.comp₂ γ β))) (.cons f₂ .nil))
      ((st T).whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)))
    (stBinCompTo' T (T.comp₁ h₁ g₁) f₁)

private abbrev ωFwdSrcNat_m2 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :=
  ((st T).hom a d).comp₁
    ((st T).whiskerR₂ ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (.cons f₂ .nil))
    (((st T).hom a d).comp₁
      ((st T).interSrc (stBinCompTo' T h₁ g₁) (y₂_st T α))
      (stBinCompTo' T (T.comp₁ h₁ g₁) f₁))

private def ωFwdSrcNat_s1 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2
      (((st T).hom a d).comp₁ (ωFwdSrc T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))
      (ωFwdSrcNat_m1 T γ β α) :=
  let G := st T; let C := G.hom a d
  let w2 := G.whiskerR₂ (stBinCompTo' T h₂ g₂) (.cons f₂ .nil)
  let b2 := stBinCompTo' T (T.comp₁ h₂ g₂) f₂
  let b1 := stBinCompTo' T (T.comp₁ h₁ g₁) f₁
  let u0 := y₂_st T (T.comp₂ (T.comp₂ γ β) α)
  let rA := G.whiskerR₂ (y₂_st T (T.comp₂ γ β)) (.cons f₂ .nil)
  let lA := G.whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)
  let h1 : C.comp₁ (ωFwdSrc T h₂ g₂ f₂) u0 = C.comp₁ w2 (C.comp₁ b2 u0) :=
    C.assoc₁ w2 b2 u0
  let s1 := C.hcomp (C.id₂ w2) (yonedaCompNatHom' T (T.comp₂ γ β) α)
  let h2 : C.comp₁ w2 (C.comp₁ (G.interSrc (y₂_st T (T.comp₂ γ β)) (y₂_st T α)) b1) =
      ωFwdSrcNat_m1 T γ β α :=
    (C.assoc₁ w2 (C.comp₁ rA lA) b1).symm.trans
      (congrArg (fun m => C.comp₁ m b1)
        ((C.assoc₁ w2 rA lA).symm.trans
          (congrArg (fun m => C.comp₁ m lA)
            (G.whiskerR₂_comp (stBinCompTo' T h₂ g₂) (y₂_st T (T.comp₂ γ β)) (.cons f₂ .nil)).symm)))
  C.vcomp (C.eqToHom₂ h2) (C.vcomp s1 (C.eqToHom₂ h1))

private def ωFwdSrcNat_s2 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2 (ωFwdSrcNat_m1 T γ β α) (ωFwdSrcNat_m2 T γ β α) :=
  let G := st T; let C := G.hom a d
  let b1 := stBinCompTo' T (T.comp₁ h₁ g₁) f₁
  let lA := G.whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)
  let iGB := G.interSrc (y₂_st T γ) (y₂_st T β)
  let wI := G.whiskerR₂ iGB (.cons f₂ .nil)
  let w1 := G.whiskerR₂ (stBinCompTo' T h₁ g₁) (.cons f₂ .nil)
  let s2 := C.hcomp
    (C.hcomp (G.whiskerR₃ (yonedaCompNatHom' T γ β) (.cons f₂ .nil)) (C.id₂ lA))
    (C.id₂ b1)
  let h3 : C.comp₁ (C.comp₁ (G.whiskerR₂ (((st T).hom b d).comp₁ iGB (stBinCompTo' T h₁ g₁)) (.cons f₂ .nil)) lA) b1 =
      ωFwdSrcNat_m2 T γ β α :=
    (congrArg (fun m => C.comp₁ m b1)
      ((congrArg (fun m => C.comp₁ m lA)
          (G.whiskerR₂_comp iGB (stBinCompTo' T h₁ g₁) (.cons f₂ .nil))).trans
        (C.assoc₁ wI w1 lA))).trans
      (C.assoc₁ wI (C.comp₁ w1 lA) b1)
  C.vcomp (C.eqToHom₂ h3) s2

private def ωFwdSrcNat_s3 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2
      (ωFwdSrcNat_m2 T γ β α)
      (((st T).hom a d).comp₁ (ωFwdU3 T γ β α) (ωFwdSrc T h₁ g₁ f₁)) :=
  let G := st T; let C := G.hom a d
  let b1 := stBinCompTo' T (T.comp₁ h₁ g₁) f₁
  let iGB := G.interSrc (y₂_st T γ) (y₂_st T β)
  let wI := G.whiskerR₂ iGB (.cons f₂ .nil)
  let w1' := G.whiskerR₂ (stBinCompTo' T h₁ g₁) (.cons f₁ .nil)
  let lB := G.whiskerL₂ (.cons h₁ (.cons g₁ .nil)) (y₂_st T α)
  let s3 := C.hcomp (C.id₂ wI)
    (C.hcomp (G.inter (stBinCompTo' T h₁ g₁) (y₂_st T α)) (C.id₂ b1))
  let h4 : C.comp₁ wI (C.comp₁ (G.interTgt (stBinCompTo' T h₁ g₁) (y₂_st T α)) b1) =
      C.comp₁ (ωFwdU3 T γ β α) (ωFwdSrc T h₁ g₁ f₁) :=
    (congrArg (C.comp₁ wI) (C.assoc₁ lB w1' b1)).trans
      ((C.assoc₁ wI lB (C.comp₁ w1' b1)).symm.trans
        (congrArg (fun m => C.comp₁ m (ωFwdSrc T h₁ g₁ f₁))
          (st_interSrc_assoc T (y₂_st T γ) (y₂_st T β) (y₂_st T α))))
  C.vcomp (C.eqToHom₂ h4) s3

/-- Source-side naturality 3-cell for `ωFwd` along `(γ, β, α)`. -/
def ωFwdSrcNat (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2
      (((st T).hom a d).comp₁ (ωFwdSrc T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))
      (((st T).hom a d).comp₁ (ωFwdU3 T γ β α) (ωFwdSrc T h₁ g₁ f₁)) :=
  ((st T).hom a d).vcomp (ωFwdSrcNat_s3 T γ β α)
    (((st T).hom a d).vcomp (ωFwdSrcNat_s2 T γ β α) (ωFwdSrcNat_s1 T γ β α))

private theorem ωFwdSrcNat_s1_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let a2 := T.assoc₂ h₂ g₂ (T.comp₁ f₂ x)
    let b2 := T.assoc₂ (T.comp₁ h₂ g₂) f₂ x
    let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
    let rA := T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x))
    let lA := T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))
    let b1 := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
    HEq (((ωFwdSrcNat_s1 T γ β α).app z).app x)
      ((S.hcomp (S.id₂ (.cons a2 .nil))
        (lift23 B (yonedaCompNatBicat T z (T.comp₂ γ β) α x))) :
        S.Hom2 (.cons a2 (.cons b2 (.cons u0 .nil))) (.cons a2 (.cons rA (.cons lA (.cons b1 .nil))))) := by
  intro B S a2 b2 u0 rA lA b1
  dsimp only [ωFwdSrcNat_s1]
  have hw2 : HEq (((((st T).whiskerR₂ (stBinCompTo' T h₂ g₂) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons a2 .nil) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T (stBinCompTo' T h₂ g₂) (.cons f₂ .nil) z x rfl).trans
      (heq_of_eq (stBinCompTo'_app_app_eq T h₂ g₂ z (T.comp₁ f₂ x)))
  have hb2 : HEq (((stBinCompTo' T (T.comp₁ h₂ g₂) f₂).1.app z).app x)
      ((BicatPath1.cons b2 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ h₂ g₂) f₂ z x)
  have hb1 : HEq (((stBinCompTo' T (T.comp₁ h₁ g₁) f₁).1.app z).app x)
      ((BicatPath1.cons b1 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ h₁ g₁) f₁ z x)
  have hrA : HEq (((((st T).whiskerR₂ (y₂_st T (T.comp₂ γ β)) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons rA .nil) : S.Hom _ _) :=
    st_whiskerR₂_app_app_heq_gen T (y₂_st T (T.comp₂ γ β)) (.cons f₂ .nil) z x rfl
  have hlA : HEq (((((st T).whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons lA .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α) z x rfl rfl HEq.rfl).trans
      (heq_of_eq (eval1G_1_mapHom_single T (T.comp₁ h₁ g₁) _))
  have h_b2u0 : HEq (((((st T).hom a d).comp₁ (stBinCompTo' T (T.comp₁ h₂ g₂) f₂)
      (y₂_st T (T.comp₂ (T.comp₂ γ β) α))).1.app z).app x)
      ((BicatPath1.cons b2 (.cons u0 .nil)) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hb2 HEq.rfl
  have h_rAlA : HEq (((((st T).interSrc (y₂_st T (T.comp₂ γ β)) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons rA (.cons lA .nil)) : S.Hom _ _) :=
    st_interSrc_app_app_heq T (y₂_st T (T.comp₂ γ β)) (y₂_st T α) z x rfl rfl rfl hrA hlA
  have h_rAlAb1 : HEq (((((st T).hom a d).comp₁
      ((st T).interSrc (y₂_st T (T.comp₂ γ β)) (y₂_st T α))
      (stBinCompTo' T (T.comp₁ h₁ g₁) f₁)).1.app z).app x)
      ((BicatPath1.cons rA (.cons lA (.cons b1 .nil))) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl h_rAlA hb1
  refine (st_vcomp_eqL_app_app_heq T _ _ z x).trans ?_
  refine (st_vcomp_eqR_app_app_heq T _ _ z x).trans ?_
  exact st_hcomp_idL_app_app_heq T
    ((st T).whiskerR₂ (stBinCompTo' T h₂ g₂) (.cons f₂ .nil))
    (yonedaCompNatHom' T (T.comp₂ γ β) α) z x rfl rfl rfl
    hw2 h_b2u0 h_rAlAb1 (yonedaCompNatHom'_app_app_heq T (T.comp₂ γ β) α z x)

private theorem ωFwdSrcNat_s2_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let a2 := T.assoc₂ h₂ g₂ (T.comp₁ f₂ x)
    let rA := T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x))
    let lA := T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))
    let b1 := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let a1_2 := T.assoc₂ h₁ g₁ (T.comp₁ f₂ x)
    HEq (((ωFwdSrcNat_s2 T γ β α).app z).app x)
      ((S.hcomp
        (S.hcomp (lift23 B (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x))) (S.id₂ (.cons lA .nil)))
        (S.id₂ (.cons b1 .nil))) :
        S.Hom2 (.cons a2 (.cons rA (.cons lA (.cons b1 .nil))))
          (.cons c3 (.cons c2 (.cons a1_2 (.cons lA (.cons b1 .nil)))))) := by
  intro B S a2 rA lA b1 c3 c2 a1_2
  dsimp only [ωFwdSrcNat_s2]
  have hb1 : HEq (((stBinCompTo' T (T.comp₁ h₁ g₁) f₁).1.app z).app x)
      ((BicatPath1.cons b1 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ h₁ g₁) f₁ z x)
  have hlA : HEq (((((st T).whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons lA .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α) z x
      (eval1G_1_mapObj T f₁ z x) (eval1G_1_mapObj T f₂ z x) (heq_of_eq (y₂_st_app_app_eq T α z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T (T.comp₁ h₁ g₁) _))
  have hGB : HEq (((((st T).interSrc (y₂_st T γ) (y₂_st T β)).1.app z).app (T.comp₁ f₂ x)))
      ((BicatPath1.cons c3 (.cons c2 .nil)) : S.Hom _ _) :=
    st_interSrc_app_app_heq T (y₂_st T γ) (y₂_st T β) z (T.comp₁ f₂ x)
      (eval1G_2_mapObj T h₁ g₁ z (T.comp₁ f₂ x)) (eval1G_2_mapObj T h₁ g₂ z (T.comp₁ f₂ x))
      (eval1G_2_mapObj T h₂ g₂ z (T.comp₁ f₂ x))
      ((st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) (.cons g₂ .nil) z (T.comp₁ f₂ x)
        (eval1G_1_mapObj T g₂ z (T.comp₁ f₂ x))).trans (heq_of_eq (y₂_st_app_app_eq T γ z _)))
      ((st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) (y₂_st T β) z (T.comp₁ f₂ x)
        (eval1G_1_mapObj T g₁ z (T.comp₁ f₂ x)) (eval1G_1_mapObj T g₂ z (T.comp₁ f₂ x))
        (heq_of_eq (y₂_st_app_app_eq T β z (T.comp₁ f₂ x)))).trans
        (heq_of_eq (eval1G_1_mapHom_single T h₁ _)))
  have h_w2rA : HEq (((((st T).whiskerR₂ (((st T).hom b d).comp₁ (stBinCompTo' T h₂ g₂)
      (y₂_st T (T.comp₂ γ β))) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons a2 (.cons rA .nil)) : S.Hom _ _) :=
    st_whiskerR₂_app_app_heq_of_heq T (((st T).hom b d).comp₁ (stBinCompTo' T h₂ g₂)
      (y₂_st T (T.comp₂ γ β))) (.cons f₂ .nil) z x
      (eval1G_1_mapObj T f₂ z x) (eval1G_1_mapObj T (T.comp₁ h₁ g₁) z (T.comp₁ f₂ x))
      (eval1G_2_mapObj T h₂ g₂ z (T.comp₁ f₂ x))
      (st_comp₁_app_app_heq T (stBinCompTo' T h₂ g₂) (y₂_st T (T.comp₂ γ β)) z (T.comp₁ f₂ x)
        (eval1G_1_mapObj T (T.comp₁ h₁ g₁) z (T.comp₁ f₂ x))
        (eval1G_1_mapObj T (T.comp₁ h₂ g₂) z (T.comp₁ f₂ x))
        (eval1G_2_mapObj T h₂ g₂ z (T.comp₁ f₂ x))
        (heq_of_eq (stBinCompTo'_app_app_eq T h₂ g₂ z (T.comp₁ f₂ x)))
        (heq_of_eq (y₂_st_app_app_eq T (T.comp₂ γ β) z (T.comp₁ f₂ x))))
  have h_iGBw1 : HEq (((((st T).whiskerR₂ (((st T).hom b d).comp₁
      ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (stBinCompTo' T h₁ g₁)) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons c3 (.cons c2 (.cons a1_2 .nil))) : S.Hom _ _) :=
    st_whiskerR₂_app_app_heq_of_heq T (((st T).hom b d).comp₁
      ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (stBinCompTo' T h₁ g₁)) (.cons f₂ .nil) z x
      (eval1G_1_mapObj T f₂ z x) (eval1G_1_mapObj T (T.comp₁ h₁ g₁) z (T.comp₁ f₂ x))
      (eval1G_2_mapObj T h₂ g₂ z (T.comp₁ f₂ x))
      (st_comp₁_app_app_heq T ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (stBinCompTo' T h₁ g₁)
        z (T.comp₁ f₂ x)
        (eval1G_1_mapObj T (T.comp₁ h₁ g₁) z (T.comp₁ f₂ x))
        (eval1G_2_mapObj T h₁ g₁ z (T.comp₁ f₂ x))
        (eval1G_2_mapObj T h₂ g₂ z (T.comp₁ f₂ x))
        hGB (heq_of_eq (stBinCompTo'_app_app_eq T h₁ g₁ z (T.comp₁ f₂ x))))
  have hWR : HEq (((((st T).whiskerR₃ (yonedaCompNatHom' T γ β) (.cons f₂ .nil)).app z).app x))
      ((lift23 B (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x))) :
        S.Hom2 (.cons a2 (.cons rA .nil)) (.cons c3 (.cons c2 (.cons a1_2 .nil)))) :=
    st_whiskerR₃_app_app_heq_of_heq T (yonedaCompNatHom' T γ β) (.cons f₂ .nil) z x
      (eval1G_1_mapObj T f₂ z x)
      (yonedaCompNatHom'_app_app_heq T γ β z (T.comp₁ f₂ x))
  refine (st_vcomp_eqL_app_app_heq T _ _ z x).trans ?_
  exact st_hcomp_idR_idR_app_heq T ((st T).whiskerR₃ (yonedaCompNatHom' T γ β) (.cons f₂ .nil))
    ((st T).whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α))
    (stBinCompTo' T (T.comp₁ h₁ g₁) f₁) z x
    (eval1G_1_mapObj T (T.comp₁ (T.comp₁ h₁ g₁) f₁) z x)
    (eval1G_2_mapObj T (T.comp₁ h₁ g₁) f₁ z x)
    (eval1G_2_mapObj T (T.comp₁ h₁ g₁) f₂ z x)
    (eval1G_3_mapObj T h₂ g₂ f₂ z x)
    h_w2rA h_iGBw1 hlA hb1 hWR

private theorem ωFwdSrcNat_s3_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let lA := T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))
    let b1 := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let a1_2 := T.assoc₂ h₁ g₁ (T.comp₁ f₂ x)
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let a1 := T.assoc₂ h₁ g₁ (T.comp₁ f₁ x)
    HEq (((ωFwdSrcNat_s3 T γ β α).app z).app x)
      ((S.hcomp (S.id₂ (.cons c3 (.cons c2 .nil)))
        (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x))))
          (S.id₂ (.cons b1 .nil)))) :
        S.Hom2 (.cons c3 (.cons c2 (.cons a1_2 (.cons lA (.cons b1 .nil)))))
          (.cons c3 (.cons c2 (.cons c1 (.cons a1 (.cons b1 .nil)))))) := by
  intro B S lA b1 c3 c2 a1_2 c1 a1
  dsimp only [ωFwdSrcNat_s3]
  have hb1 : HEq (((stBinCompTo' T (T.comp₁ h₁ g₁) f₁).1.app z).app x)
      ((BicatPath1.cons b1 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ h₁ g₁) f₁ z x)
  have hlA : HEq (((((st T).whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons lA .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α) z x
      (eval1G_1_mapObj T f₁ z x) (eval1G_1_mapObj T f₂ z x) (heq_of_eq (y₂_st_app_app_eq T α z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T (T.comp₁ h₁ g₁) _))
  have hw1 : HEq (((((st T).whiskerR₂ (stBinCompTo' T h₁ g₁) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons a1_2 .nil) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T (stBinCompTo' T h₁ g₁) (.cons f₂ .nil) z x
      (eval1G_1_mapObj T f₂ z x)).trans
      (heq_of_eq (stBinCompTo'_app_app_eq T h₁ g₁ z (T.comp₁ f₂ x)))
  have hw1' : HEq (((((st T).whiskerR₂ (stBinCompTo' T h₁ g₁) (.cons f₁ .nil)).1.app z).app x))
      ((BicatPath1.cons a1 .nil) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T (stBinCompTo' T h₁ g₁) (.cons f₁ .nil) z x
      (eval1G_1_mapObj T f₁ z x)).trans
      (heq_of_eq (stBinCompTo'_app_app_eq T h₁ g₁ z (T.comp₁ f₁ x)))
  have hlB : HEq (((((st T).whiskerL₂ ((st T).comp₁ (.cons h₁ .nil) (.cons g₁ .nil)) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons c1 .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T ((st T).comp₁ (.cons h₁ .nil) (.cons g₁ .nil)) (y₂_st T α) z x
      (eval1G_1_mapObj T f₁ z x) (eval1G_1_mapObj T f₂ z x) (heq_of_eq (y₂_st_app_app_eq T α z x))).trans
      (heq_of_eq (eval1G_2_mapHom_single T h₁ g₁ _))
  have hGB : HEq (((((st T).interSrc (y₂_st T γ) (y₂_st T β)).1.app z).app (T.comp₁ f₂ x)))
      ((BicatPath1.cons c3 (.cons c2 .nil)) : S.Hom _ _) :=
    st_interSrc_app_app_heq T (y₂_st T γ) (y₂_st T β) z (T.comp₁ f₂ x)
      (eval1G_2_mapObj T h₁ g₁ z (T.comp₁ f₂ x)) (eval1G_2_mapObj T h₁ g₂ z (T.comp₁ f₂ x))
      (eval1G_2_mapObj T h₂ g₂ z (T.comp₁ f₂ x))
      ((st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) (.cons g₂ .nil) z (T.comp₁ f₂ x)
        (eval1G_1_mapObj T g₂ z (T.comp₁ f₂ x))).trans (heq_of_eq (y₂_st_app_app_eq T γ z _)))
      ((st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) (y₂_st T β) z (T.comp₁ f₂ x)
        (eval1G_1_mapObj T g₁ z (T.comp₁ f₂ x)) (eval1G_1_mapObj T g₂ z (T.comp₁ f₂ x))
        (heq_of_eq (y₂_st_app_app_eq T β z (T.comp₁ f₂ x)))).trans
        (heq_of_eq (eval1G_1_mapHom_single T h₁ _)))
  have hwI : HEq (((((st T).whiskerR₂ ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons c3 (.cons c2 .nil)) : S.Hom _ _) :=
    st_whiskerR₂_app_app_heq_of_heq T ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (.cons f₂ .nil) z x
      (eval1G_1_mapObj T f₂ z x) (eval1G_2_mapObj T h₁ g₁ z (T.comp₁ f₂ x))
      (eval1G_2_mapObj T h₂ g₂ z (T.comp₁ f₂ x)) hGB
  have h_w1lA : HEq (((((st T).interSrc (stBinCompTo' T h₁ g₁) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons a1_2 (.cons lA .nil)) : S.Hom _ _) :=
    st_interSrc_app_app_heq T (stBinCompTo' T h₁ g₁) (y₂_st T α) z x
      (eval1G_2_mapObj T (T.comp₁ h₁ g₁) f₁ z x) (eval1G_2_mapObj T (T.comp₁ h₁ g₁) f₂ z x)
      (eval1G_3_mapObj T h₁ g₁ f₂ z x) hw1 hlA
  have h_lBw1' : HEq (((((st T).interTgt (stBinCompTo' T h₁ g₁) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons c1 (.cons a1 .nil)) : S.Hom _ _) :=
    st_interTgt_app_app_heq T (stBinCompTo' T h₁ g₁) (y₂_st T α) z x
      (eval1G_2_mapObj T (T.comp₁ h₁ g₁) f₁ z x) (eval1G_3_mapObj T h₁ g₁ f₁ z x)
      (eval1G_3_mapObj T h₁ g₁ f₂ z x) hlB hw1'
  have hInt : HEq (((((st T).inter (stBinCompTo' T h₁ g₁) (y₂_st T α)).app z).app x))
      (lift2 B ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x)))) :=
    (st_inter_app_app_heq T (stBinCompTo' T h₁ g₁) (y₂_st T α) z x).trans
      (stBinCompTo'_natHom_single_heq T h₁ g₁ z (T.comp₂ α (T.id₂ x)))
  refine (st_vcomp_eqL_app_app_heq T _ _ z x).trans ?_
  exact st_hcomp_idL_idR_app_heq T
    ((st T).whiskerR₂ ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (.cons f₂ .nil))
    ((st T).inter (stBinCompTo' T h₁ g₁) (y₂_st T α))
    (stBinCompTo' T (T.comp₁ h₁ g₁) f₁) z x
    (eval1G_1_mapObj T (T.comp₁ (T.comp₁ h₁ g₁) f₁) z x)
    (eval1G_2_mapObj T (T.comp₁ h₁ g₁) f₁ z x)
    (eval1G_3_mapObj T h₁ g₁ f₂ z x)
    (eval1G_3_mapObj T h₂ g₂ f₂ z x)
    hwI h_w1lA h_lBw1' hb1 hInt

private theorem ωFwdSrcNat_m1_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    (((ωFwdSrcNat_m1 T γ β α).1.app z).app x) =
      .cons (T.assoc₂ h₂ g₂ (T.comp₁ f₂ x))
        (.cons (T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x)))
          (.cons (T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x)))
            (.cons (T.assoc₂ (T.comp₁ h₁ g₁) f₁ x) .nil))) := by
  let S := strictifyBicat (T.hom z d)
  have h1 : HEq (((((st T).whiskerR₂ (((st T).hom b d).comp₁ (stBinCompTo' T h₂ g₂)
      (y₂_st T (T.comp₂ γ β))) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons (T.assoc₂ h₂ g₂ (T.comp₁ f₂ x))
        (.cons (T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x))) .nil)) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T _ (.cons f₂ .nil) z x rfl).trans
      (st_comp₁_app_app_heq T (stBinCompTo' T h₂ g₂) (y₂_st T (T.comp₂ γ β)) z (T.comp₁ f₂ x)
        rfl rfl rfl (heq_of_eq (stBinCompTo'_app_app_eq T h₂ g₂ z (T.comp₁ f₂ x))) HEq.rfl)
  have h2 : HEq (((((st T).whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))) .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α) z x rfl rfl HEq.rfl).trans
      (heq_of_eq (eval1G_1_mapHom_single T (T.comp₁ h₁ g₁) _))
  exact eq_of_heq (st_comp₁_app_app_heq T _ (stBinCompTo' T (T.comp₁ h₁ g₁) f₁) z x rfl rfl rfl
    (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl h1 h2)
    (heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ h₁ g₁) f₁ z x)))

set_option maxHeartbeats 600000 in
private theorem ωFwdSrcNat_m2_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    (((ωFwdSrcNat_m2 T γ β α).1.app z).app x) =
      .cons (T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x))))
        (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))))
          (.cons (T.assoc₂ h₁ g₁ (T.comp₁ f₂ x))
            (.cons (T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x)))
              (.cons (T.assoc₂ (T.comp₁ h₁ g₁) f₁ x) .nil)))) := by
  let S := strictifyBicat (T.hom z d)
  have hGB : HEq (((((st T).interSrc (y₂_st T γ) (y₂_st T β)).1.app z).app (T.comp₁ f₂ x)))
      ((BicatPath1.cons (T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x))))
        (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) .nil)) : S.Hom _ _) :=
    st_interSrc_app_app_heq T (y₂_st T γ) (y₂_st T β) z (T.comp₁ f₂ x) rfl rfl rfl
      (st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) (.cons g₂ .nil) z (T.comp₁ f₂ x) rfl)
      ((st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) (y₂_st T β) z (T.comp₁ f₂ x) rfl rfl HEq.rfl).trans
        (heq_of_eq (eval1G_1_mapHom_single T h₁ _)))
  have hwI : HEq (((((st T).whiskerR₂ ((st T).interSrc (y₂_st T γ) (y₂_st T β)) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x))))
        (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) .nil)) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T _ (.cons f₂ .nil) z x rfl).trans hGB
  have hw1 : HEq (((((st T).whiskerR₂ (stBinCompTo' T h₁ g₁) (.cons f₂ .nil)).1.app z).app x))
      ((BicatPath1.cons (T.assoc₂ h₁ g₁ (T.comp₁ f₂ x)) .nil) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T (stBinCompTo' T h₁ g₁) (.cons f₂ .nil) z x rfl).trans
      (heq_of_eq (stBinCompTo'_app_app_eq T h₁ g₁ z (T.comp₁ f₂ x)))
  have hlA : HEq (((((st T).whiskerL₂ (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))) .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons (T.comp₁ h₁ g₁) .nil) (y₂_st T α) z x rfl rfl HEq.rfl).trans
      (heq_of_eq (eval1G_1_mapHom_single T (T.comp₁ h₁ g₁) _))
  exact eq_of_heq (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hwI
    (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
      (st_interSrc_app_app_heq T (stBinCompTo' T h₁ g₁) (y₂_st T α) z x rfl rfl rfl hw1 hlA)
      (heq_of_eq (stBinCompTo'_app_app_eq T (T.comp₁ h₁ g₁) f₁ z x))))

theorem ωFwdSrcNat_app_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let a2 := T.assoc₂ h₂ g₂ (T.comp₁ f₂ x)
    let b2 := T.assoc₂ (T.comp₁ h₂ g₂) f₂ x
    let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
    let rA := T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x))
    let lA := T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))
    let b1 := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let a1_2 := T.assoc₂ h₁ g₁ (T.comp₁ f₂ x)
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let a1 := T.assoc₂ h₁ g₁ (T.comp₁ f₁ x)
    let m1 : S.Hom2 (.cons a2 (.cons b2 (.cons u0 .nil)))
        (.cons a2 (.cons rA (.cons lA (.cons b1 .nil)))) :=
      S.hcomp (S.id₂ (.cons a2 .nil))
        (lift23 B (yonedaCompNatBicat T z (T.comp₂ γ β) α x))
    let m2 : S.Hom2 (.cons a2 (.cons rA (.cons lA (.cons b1 .nil))))
        (.cons c3 (.cons c2 (.cons a1_2 (.cons lA (.cons b1 .nil))))) :=
      S.hcomp
        (S.hcomp (lift23 B (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x))) (S.id₂ (.cons lA .nil)))
        (S.id₂ (.cons b1 .nil))
    let m3 : S.Hom2 (.cons c3 (.cons c2 (.cons a1_2 (.cons lA (.cons b1 .nil)))))
        (.cons c3 (.cons c2 (.cons c1 (.cons a1 (.cons b1 .nil))))) :=
      S.hcomp (S.id₂ (.cons c3 (.cons c2 .nil)))
        (S.hcomp (lift2 B ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x))))
          (S.id₂ (.cons b1 .nil)))
    HEq (((ωFwdSrcNat T γ β α).app z).app x) (S.vcomp m3 (S.vcomp m2 m1)) := by
  intro B S a2 b2 u0 rA lA b1 c3 c2 a1_2 c1 a1 m1 m2 m3
  have hk0 : (((((st T).hom a d).comp₁ (ωFwdSrc T h₂ g₂ f₂)
      (y₂_st T (T.comp₂ (T.comp₂ γ β) α))).1.app z).app x) =
      .cons a2 (.cons b2 (.cons u0 .nil)) :=
    eq_of_heq (st_comp₁_app_app_heq T (ωFwdSrc T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)) z x
      rfl rfl rfl (heq_of_eq (ωFwdSrc_app_app_eq T h₂ g₂ f₂ x)) HEq.rfl)
  have hk3 : (((((st T).hom a d).comp₁ (ωFwdU3 T γ β α)
      (ωFwdSrc T h₁ g₁ f₁)).1.app z).app x) =
      .cons c3 (.cons c2 (.cons c1 (.cons a1 (.cons b1 .nil)))) :=
    eq_of_heq (st_comp₁_app_app_heq T (ωFwdU3 T γ β α) (ωFwdSrc T h₁ g₁ f₁) z x
      rfl rfl rfl (ωFwdU3_app_app_heq T γ β α x) (heq_of_eq (ωFwdSrc_app_app_eq T h₁ g₁ f₁ x)))
  dsimp only [ωFwdSrcNat]
  refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
  refine s2_vcomp_heq S hk0 (ωFwdSrcNat_m2_app_eq T γ β α z x) hk3
    (ωFwdSrcNat_s3_app_heq T γ β α z x) ?_
  refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
  exact s2_vcomp_heq S hk0 (ωFwdSrcNat_m1_app_eq T γ β α z x)
    (ωFwdSrcNat_m2_app_eq T γ β α z x)
    (ωFwdSrcNat_s2_app_heq T γ β α z x) (ωFwdSrcNat_s1_app_heq T γ β α z x)

/-! ### Section 4A.2: Factored `ωFwdTgtNat` and its component `HEq` -/

private abbrev ωFwdTgtNat_m1 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :=
  ((st T).hom a d).comp₁
    ((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂))
    (((st T).hom a d).comp₁
      (((st T).hom a d).comp₁ (stBinCompTo' T h₂ (T.comp₁ g₂ f₂)) (y₂_st T (T.comp₂ γ (T.comp₂ β α))))
      (y₂_st T (T.assoc₂ h₁ g₁ f₁)))

private abbrev ωFwdTgtNat_m2 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :=
  ((st T).hom a d).comp₁
    (((st T).hom a d).comp₁
      ((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂))
      ((st T).whiskerR₂ (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil)))
    (((st T).hom a d).comp₁
      ((st T).whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α)))
      (((st T).hom a d).comp₁ (stBinCompTo' T h₁ (T.comp₁ g₁ f₁)) (y₂_st T (T.assoc₂ h₁ g₁ f₁))))

private abbrev ωFwdTgtNat_m3 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :=
  ((st T).hom a d).comp₁
    ((st T).whiskerR₂ (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil)))
    (((st T).hom a d).comp₁
      ((st T).whiskerL₂ (.cons h₁ .nil)
        (((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α))))
      (((st T).hom a d).comp₁ (stBinCompTo' T h₁ (T.comp₁ g₁ f₁)) (y₂_st T (T.assoc₂ h₁ g₁ f₁))))

private def ωFwdTgtNat_s1 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2
      (((st T).hom a d).comp₁ (ωFwdTgt T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))
      (ωFwdTgtNat_m1 T γ β α) :=
  let G := st T; let C := G.hom a d
  let assocNat := (T.assoc a b c d).toFun.natHom
    (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α)
  let l2 := G.whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)
  let b2 := stBinCompTo' T h₂ (T.comp₁ g₂ f₂)
  let a2 := y₂_st T (T.assoc₂ h₂ g₂ f₂)
  let a1 := y₂_st T (T.assoc₂ h₁ g₁ f₁)
  let u0 := y₂_st T (T.comp₂ (T.comp₂ γ β) α)
  let u1 := y₂_st T (T.comp₂ γ (T.comp₂ β α))
  let h1 : C.comp₁ (ωFwdTgt T h₂ g₂ f₂) u0 = C.comp₁ l2 (C.comp₁ b2 (C.comp₁ a2 u0)) :=
    (C.assoc₁ l2 (C.comp₁ b2 a2) u0).trans (congrArg (C.comp₁ l2) (C.assoc₁ b2 a2 u0))
  let s1 := C.hcomp (C.id₂ l2)
    (C.hcomp (C.id₂ b2)
      (C.vcomp ((stToFun T a d).mapCompInv (T.comp₂ γ (T.comp₂ β α)) (T.assoc₂ h₁ g₁ f₁))
        (C.vcomp (y₃_path T assocNat)
          ((stToFun T a d).mapCompHom (T.assoc₂ h₂ g₂ f₂) (T.comp₂ (T.comp₂ γ β) α)))))
  let h2 : C.comp₁ l2 (C.comp₁ b2 (C.comp₁ u1 a1)) = ωFwdTgtNat_m1 T γ β α :=
    congrArg (C.comp₁ l2) (C.assoc₁ b2 u1 a1).symm
  C.vcomp (C.eqToHom₂ h2) (C.vcomp s1 (C.eqToHom₂ h1))

private def ωFwdTgtNat_s2 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2 (ωFwdTgtNat_m1 T γ β α) (ωFwdTgtNat_m2 T γ β α) :=
  let G := st T; let C := G.hom a d
  let l2 := G.whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)
  let a1 := y₂_st T (T.assoc₂ h₁ g₁ f₁)
  let b1 := stBinCompTo' T h₁ (T.comp₁ g₁ f₁)
  let rG := G.whiskerR₂ (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil)
  let lBA := G.whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α))
  let s2 := C.hcomp (C.id₂ l2)
    (C.hcomp (yonedaCompNatHom' T γ (T.comp₂ β α)) (C.id₂ a1))
  let h3 : C.comp₁ l2 (C.comp₁ (C.comp₁ (C.comp₁ rG lBA) b1) a1) = ωFwdTgtNat_m2 T γ β α :=
    (congrArg (C.comp₁ l2) ((C.assoc₁ (C.comp₁ rG lBA) b1 a1).trans (C.assoc₁ rG lBA (C.comp₁ b1 a1)))).trans
      (C.assoc₁ l2 rG (C.comp₁ lBA (C.comp₁ b1 a1))).symm
  C.vcomp (C.eqToHom₂ h3) s2

private def ωFwdTgtNat_s3 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2 (ωFwdTgtNat_m2 T γ β α) (ωFwdTgtNat_m3 T γ β α) :=
  let G := st T; let C := G.hom a d
  let a1 := y₂_st T (T.assoc₂ h₁ g₁ f₁)
  let b1 := stBinCompTo' T h₁ (T.comp₁ g₁ f₁)
  let lBA := G.whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α))
  let rG2 := G.whiskerR₂ (y₂_st T γ) (G.comp₁ (.cons g₂ .nil) (.cons f₂ .nil))
  let l1_2 := G.whiskerL₂ (.cons h₁ .nil) (stBinCompTo' T g₂ f₂)
  let s3 := C.hcomp (G.interInv (y₂_st T γ) (stBinCompTo' T g₂ f₂))
    (C.id₂ (C.comp₁ lBA (C.comp₁ b1 a1)))
  let h4 : C.comp₁ (C.comp₁ rG2 l1_2) (C.comp₁ lBA (C.comp₁ b1 a1)) = ωFwdTgtNat_m3 T γ β α :=
    (C.assoc₁ rG2 l1_2 (C.comp₁ lBA (C.comp₁ b1 a1))).trans
      (congrArg (C.comp₁ rG2)
        ((C.assoc₁ l1_2 lBA (C.comp₁ b1 a1)).symm.trans
          (congrArg (fun m => C.comp₁ m (C.comp₁ b1 a1))
            (G.whiskerL₂_comp (.cons h₁ .nil) (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α))).symm)))
  C.vcomp (C.eqToHom₂ h4) s3

private def ωFwdTgtNat_s4 (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2
      (ωFwdTgtNat_m3 T γ β α)
      (((st T).hom a d).comp₁ (ωFwdU3 T γ β α) (ωFwdTgt T h₁ g₁ f₁)) :=
  let G := st T; let C := G.hom a d
  let a1 := y₂_st T (T.assoc₂ h₁ g₁ f₁)
  let b1 := stBinCompTo' T h₁ (T.comp₁ g₁ f₁)
  let rG2 := G.whiskerR₂ (y₂_st T γ) (G.comp₁ (.cons g₂ .nil) (.cons f₂ .nil))
  let iBA := G.interSrc (y₂_st T β) (y₂_st T α)
  let l1_1 := G.whiskerL₂ (.cons h₁ .nil) (stBinCompTo' T g₁ f₁)
  let s4 := C.hcomp (C.id₂ rG2)
    (C.hcomp (G.whiskerL₃ (.cons h₁ .nil) (yonedaCompNatHom' T β α)) (C.id₂ (C.comp₁ b1 a1)))
  let h5 : C.comp₁ rG2 (C.comp₁ (G.whiskerL₂ (.cons h₁ .nil) (((st T).hom a c).comp₁ iBA (stBinCompTo' T g₁ f₁))) (C.comp₁ b1 a1)) =
      C.comp₁ (ωFwdU3 T γ β α) (ωFwdTgt T h₁ g₁ f₁) :=
    (congrArg (C.comp₁ rG2)
      ((congrArg (fun m => C.comp₁ m (C.comp₁ b1 a1))
          (G.whiskerL₂_comp (.cons h₁ .nil) iBA (stBinCompTo' T g₁ f₁))).trans
        (C.assoc₁ (G.whiskerL₂ (.cons h₁ .nil) iBA) l1_1 (C.comp₁ b1 a1)))).trans
      (C.assoc₁ rG2 (G.whiskerL₂ (.cons h₁ .nil) iBA) (C.comp₁ l1_1 (C.comp₁ b1 a1))).symm
  C.vcomp (C.eqToHom₂ h5) s4

/-- Target-side naturality 3-cell for `ωFwd` along `(γ, β, α)`. -/
def ωFwdTgtNat (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) :
    ((st T).hom a d).Hom2
      (((st T).hom a d).comp₁ (ωFwdTgt T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))
      (((st T).hom a d).comp₁ (ωFwdU3 T γ β α) (ωFwdTgt T h₁ g₁ f₁)) :=
  ((st T).hom a d).vcomp (ωFwdTgtNat_s4 T γ β α)
    (((st T).hom a d).vcomp (ωFwdTgtNat_s3 T γ β α)
      (((st T).hom a d).vcomp (ωFwdTgtNat_s2 T γ β α) (ωFwdTgtNat_s1 T γ β α)))

private theorem ωFwdTgtNat_m1_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    (((ωFwdTgtNat_m1 T γ β α).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x))
        (.cons (T.assoc₂ h₂ (T.comp₁ g₂ f₂) x)
          (.cons (T.comp₂ (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x))
            (.cons (T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)) .nil))) := by
  let S := strictifyBicat (T.hom z d)
  have hl2 : HEq (((((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)) .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₂ .nil) (stBinCompTo' T g₂ f₂) z x rfl rfl
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₂ _))
  have hb2 : HEq (((stBinCompTo' T h₂ (T.comp₁ g₂ f₂)).1.app z).app x)
      ((BicatPath1.cons (T.assoc₂ h₂ (T.comp₁ g₂ f₂) x) .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₂ (T.comp₁ g₂ f₂) z x)
  exact eq_of_heq (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hl2
    (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
      (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hb2 HEq.rfl) HEq.rfl))

private theorem ωFwdTgtNat_m2_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    (((ωFwdTgtNat_m2 T γ β α).1.app z).app x) =
      .cons (T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x))
        (.cons (T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x)))
          (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))
            (.cons (T.assoc₂ h₁ (T.comp₁ g₁ f₁) x)
              (.cons (T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)) .nil)))) := by
  let S := strictifyBicat (T.hom z d)
  have hl2 : HEq (((((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)) .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₂ .nil) (stBinCompTo' T g₂ f₂) z x rfl rfl
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₂ _))
  have hrG : HEq (((((st T).whiskerR₂ (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))) .nil) : S.Hom _ _) :=
    st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil) z x rfl
  have hlBA : HEq (((((st T).whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α))).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))) .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) (y₂_st T (T.comp₂ β α)) z x rfl rfl HEq.rfl).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₁ _))
  have hb1 : HEq (((stBinCompTo' T h₁ (T.comp₁ g₁ f₁)).1.app z).app x)
      ((BicatPath1.cons (T.assoc₂ h₁ (T.comp₁ g₁ f₁) x) .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₁ (T.comp₁ g₁ f₁) z x)
  exact eq_of_heq (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
    (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hl2 hrG)
    (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hlBA
      (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hb1 HEq.rfl)))

set_option maxHeartbeats 600000 in
private theorem ωFwdTgtNat_m3_app_eq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    (((ωFwdTgtNat_m3 T γ β α).1.app z).app x) =
      .cons (T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x))))
        (.cons (T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x))
          (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))
            (.cons (T.assoc₂ h₁ (T.comp₁ g₁ f₁) x)
              (.cons (T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)) .nil)))) := by
  let S := strictifyBicat (T.hom z d)
  have hrG2 : HEq (((((st T).whiskerR₂ (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil))).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))) .nil) : S.Hom _ _) :=
    st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil)) z x rfl
  have hMid : HEq (((((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α))).1.app z).app x)
      ((BicatPath1.cons (T.assoc₂ g₂ f₂ x) (.cons (T.comp₂ (T.comp₂ β α) (T.id₂ x)) .nil)) :
        (strictifyBicat (T.hom z c)).Hom _ _) :=
    st_comp₁_app_app_heq T (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α)) z x rfl rfl rfl
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x)) HEq.rfl
  have hlMid : HEq (((((st T).whiskerL₂ (.cons h₁ .nil)
      (((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α)))).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x))
        (.cons (T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))) .nil)) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) _ z x rfl rfl hMid).trans
      (heq_of_eq (eval1G_1_mapHom_pair T h₁ _ _))
  have hb1 : HEq (((stBinCompTo' T h₁ (T.comp₁ g₁ f₁)).1.app z).app x)
      ((BicatPath1.cons (T.assoc₂ h₁ (T.comp₁ g₁ f₁) x) .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₁ (T.comp₁ g₁ f₁) z x)
  exact eq_of_heq (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hrG2
    (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hlMid
      (st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hb1 HEq.rfl)))

private theorem ωFwdTgtNat_s1_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let assocNat := (T.assoc a b c d).toFun.natHom
      (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α)
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let b2 := T.assoc₂ h₂ (T.comp₁ g₂ f₂) x
    let a2 := T.comp₂ (T.assoc₂ h₂ g₂ f₂) (T.id₂ x)
    let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
    let u1 := T.comp₂ (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x)
    let a1 := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
    HEq (((ωFwdTgtNat_s1 T γ β α).app z).app x)
      ((S.hcomp (S.id₂ (.cons l2 .nil))
        (S.hcomp (S.id₂ (.cons b2 .nil))
          (lift2 B (T.comp2NatR (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
            (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x) assocNat)))) :
        S.Hom2 (.cons l2 (.cons b2 (.cons a2 (.cons u0 .nil))))
          (.cons l2 (.cons b2 (.cons u1 (.cons a1 .nil))))) := by
  intro B S assocNat l2 b2 a2 u0 u1 a1
  dsimp only [ωFwdTgtNat_s1]
  have hl2 : HEq (((((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons l2 .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₂ .nil) (stBinCompTo' T g₂ f₂) z x rfl rfl
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₂ _))
  have hb2 : HEq (((stBinCompTo' T h₂ (T.comp₁ g₂ f₂)).1.app z).app x)
      ((BicatPath1.cons b2 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₂ (T.comp₁ g₂ f₂) z x)
  have h_a2u0 : HEq (((((st T).hom a d).comp₁ (y₂_st T (T.assoc₂ h₂ g₂ f₂))
      (y₂_st T (T.comp₂ (T.comp₂ γ β) α))).1.app z).app x)
      ((BicatPath1.cons a2 (.cons u0 .nil)) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl HEq.rfl HEq.rfl
  have h_u1a1 : HEq (((((st T).hom a d).comp₁ (y₂_st T (T.comp₂ γ (T.comp₂ β α)))
      (y₂_st T (T.assoc₂ h₁ g₁ f₁))).1.app z).app x)
      ((BicatPath1.cons u1 (.cons a1 .nil)) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl HEq.rfl HEq.rfl
  have h_b2a2u0 : HEq (((((st T).hom a d).comp₁ (stBinCompTo' T h₂ (T.comp₁ g₂ f₂))
      (((st T).hom a d).comp₁ (y₂_st T (T.assoc₂ h₂ g₂ f₂))
        (y₂_st T (T.comp₂ (T.comp₂ γ β) α)))).1.app z).app x)
      ((BicatPath1.cons b2 (.cons a2 (.cons u0 .nil))) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hb2 h_a2u0
  have h_b2u1a1 : HEq (((((st T).hom a d).comp₁ (stBinCompTo' T h₂ (T.comp₁ g₂ f₂))
      (((st T).hom a d).comp₁ (y₂_st T (T.comp₂ γ (T.comp₂ β α)))
        (y₂_st T (T.assoc₂ h₁ g₁ f₁)))).1.app z).app x)
      ((BicatPath1.cons b2 (.cons u1 (.cons a1 .nil))) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hb2 h_u1a1
  have hCore := heq_of_eq (stToFun_comp2NatR_app_fwd T (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
    (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) assocNat z x)
  have hs1In := st_hcomp_idL_app_app_heq T (stBinCompTo' T h₂ (T.comp₁ g₂ f₂)) _ z x
    rfl rfl rfl hb2 h_a2u0 h_u1a1 hCore
  refine (st_vcomp_eqL_app_app_heq T _ _ z x).trans ?_
  refine (st_vcomp_eqR_app_app_heq T _ _ z x).trans ?_
  exact st_hcomp_idL_app_app_heq T ((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)) _ z x
    rfl rfl rfl hl2 h_b2a2u0 h_b2u1a1 hs1In

private theorem ωFwdTgtNat_s2_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let b2 := T.assoc₂ h₂ (T.comp₁ g₂ f₂) x
    let u1 := T.comp₂ (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x)
    let a1 := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
    let rG := T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let b1 := T.assoc₂ h₁ (T.comp₁ g₁ f₁) x
    HEq (((ωFwdTgtNat_s2 T γ β α).app z).app x)
      ((S.hcomp (S.id₂ (.cons l2 .nil))
        (S.hcomp (lift23 B (yonedaCompNatBicat T z γ (T.comp₂ β α) x)) (S.id₂ (.cons a1 .nil)))) :
        S.Hom2 (.cons l2 (.cons b2 (.cons u1 (.cons a1 .nil))))
          (.cons l2 (.cons rG (.cons lBA (.cons b1 (.cons a1 .nil)))))) := by
  intro B S l2 b2 u1 a1 rG lBA b1
  dsimp only [ωFwdTgtNat_s2]
  have hl2 : HEq (((((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons l2 .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₂ .nil) (stBinCompTo' T g₂ f₂) z x rfl rfl
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₂ _))
  have hb2 : HEq (((stBinCompTo' T h₂ (T.comp₁ g₂ f₂)).1.app z).app x)
      ((BicatPath1.cons b2 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₂ (T.comp₁ g₂ f₂) z x)
  have hb1 : HEq (((stBinCompTo' T h₁ (T.comp₁ g₁ f₁)).1.app z).app x)
      ((BicatPath1.cons b1 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₁ (T.comp₁ g₁ f₁) z x)
  have hrG : HEq (((((st T).whiskerR₂ (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil)).1.app z).app x))
      ((BicatPath1.cons rG .nil) : S.Hom _ _) :=
    st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil) z x rfl
  have hlBA : HEq (((((st T).whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α))).1.app z).app x))
      ((BicatPath1.cons lBA .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) (y₂_st T (T.comp₂ β α)) z x rfl rfl HEq.rfl).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₁ _))
  have h_b2u1 : HEq (((((st T).hom a d).comp₁ (stBinCompTo' T h₂ (T.comp₁ g₂ f₂))
      (y₂_st T (T.comp₂ γ (T.comp₂ β α)))).1.app z).app x)
      ((BicatPath1.cons b2 (.cons u1 .nil)) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl hb2 HEq.rfl
  have h_rGlBAb1 : HEq (((((st T).hom a d).comp₁
      ((st T).interSrc (y₂_st T γ) (y₂_st T (T.comp₂ β α)))
      (stBinCompTo' T h₁ (T.comp₁ g₁ f₁))).1.app z).app x)
      ((BicatPath1.cons rG (.cons lBA (.cons b1 .nil))) : S.Hom _ _) :=
    st_comp₁_app_app_heq T _ _ z x rfl rfl rfl
      (st_interSrc_app_app_heq T (y₂_st T γ) (y₂_st T (T.comp₂ β α)) z x rfl rfl rfl hrG hlBA) hb1
  have h_src := st_comp₁_app_app_heq T _ (y₂_st T (T.assoc₂ h₁ g₁ f₁)) z x rfl rfl rfl h_b2u1 HEq.rfl
  have h_tgt := st_comp₁_app_app_heq T _ (y₂_st T (T.assoc₂ h₁ g₁ f₁)) z x rfl rfl rfl h_rGlBAb1 HEq.rfl
  have hs2In := st_hcomp_idR_app_app_heq T (yonedaCompNatHom' T γ (T.comp₂ β α))
    (y₂_st T (T.assoc₂ h₁ g₁ f₁)) z x rfl rfl rfl h_b2u1 h_rGlBAb1 HEq.rfl
    (yonedaCompNatHom'_app_app_heq T γ (T.comp₂ β α) z x)
  refine (st_vcomp_eqL_app_app_heq T _ _ z x).trans ?_
  exact st_hcomp_idL_app_app_heq T ((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)) _ z x
    rfl rfl rfl hl2 h_src h_tgt hs2In

private theorem ωFwdTgtNat_s3_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let rG := T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let b1 := T.assoc₂ h₁ (T.comp₁ g₁ f₁) x
    let a1 := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let l1_2 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x)
    HEq (((ωFwdTgtNat_s3 T γ β α).app z).app x)
      ((S.hcomp (lift2 B ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)))
        (S.id₂ (.cons lBA (.cons b1 (.cons a1 .nil))))) :
        S.Hom2 (.cons l2 (.cons rG (.cons lBA (.cons b1 (.cons a1 .nil)))))
          (.cons c3 (.cons l1_2 (.cons lBA (.cons b1 (.cons a1 .nil)))))) := by
  intro B S l2 rG lBA b1 a1 c3 l1_2
  dsimp only [ωFwdTgtNat_s3]
  have hl2 : HEq (((((st T).whiskerL₂ (.cons h₂ .nil) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons l2 .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₂ .nil) (stBinCompTo' T g₂ f₂) z x
      (eval1G_1_mapObj T (T.comp₁ g₂ f₂) z x) (eval1G_2_mapObj T g₂ f₂ z x)
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₂ _))
  have hrG : HEq (((((st T).whiskerR₂ (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil)).1.app z).app x))
      ((BicatPath1.cons rG .nil) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) (.cons (T.comp₁ g₂ f₂) .nil) z x
      (eval1G_1_mapObj T (T.comp₁ g₂ f₂) z x)).trans (heq_of_eq (y₂_st_app_app_eq T γ z _))
  have hrG2 : HEq (((((st T).whiskerR₂ (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil))).1.app z).app x))
      ((BicatPath1.cons c3 .nil) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil)) z x
      (eval1G_2_mapObj T g₂ f₂ z x)).trans (heq_of_eq (y₂_st_app_app_eq T γ z _))
  have hl1_2 : HEq (((((st T).whiskerL₂ (.cons h₁ .nil) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons l1_2 .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) (stBinCompTo' T g₂ f₂) z x
      (eval1G_1_mapObj T (T.comp₁ g₂ f₂) z x) (eval1G_2_mapObj T g₂ f₂ z x)
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₁ _))
  have hlBA : HEq (((((st T).whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α))).1.app z).app x))
      ((BicatPath1.cons lBA .nil) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil) (y₂_st T (T.comp₂ β α)) z x
      (eval1G_1_mapObj T (T.comp₁ g₁ f₁) z x) (eval1G_1_mapObj T (T.comp₁ g₂ f₂) z x)
      (heq_of_eq (y₂_st_app_app_eq T (T.comp₂ β α) z x))).trans
      (heq_of_eq (eval1G_1_mapHom_single T h₁ _))
  have hb1 : HEq (((stBinCompTo' T h₁ (T.comp₁ g₁ f₁)).1.app z).app x)
      ((BicatPath1.cons b1 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₁ (T.comp₁ g₁ f₁) z x)
  have hTail : HEq (((((st T).hom a d).comp₁
      ((st T).whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α)))
      (((st T).hom a d).comp₁ (stBinCompTo' T h₁ (T.comp₁ g₁ f₁))
        (y₂_st T (T.assoc₂ h₁ g₁ f₁)))).1.app z).app x)
      ((BicatPath1.cons lBA (.cons b1 (.cons a1 .nil))) : S.Hom _ _) :=
    st_comp₁_app_app_heq T ((st T).whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α)))
      (((st T).hom a d).comp₁ (stBinCompTo' T h₁ (T.comp₁ g₁ f₁)) (y₂_st T (T.assoc₂ h₁ g₁ f₁))) z x
      (eval1G_1_mapObj T (T.comp₁ (T.comp₁ h₁ g₁) f₁) z x)
      (eval1G_2_mapObj T h₁ (T.comp₁ g₁ f₁) z x)
      (eval1G_2_mapObj T h₁ (T.comp₁ g₂ f₂) z x) hlBA
      (st_comp₁_app_app_heq T (stBinCompTo' T h₁ (T.comp₁ g₁ f₁)) (y₂_st T (T.assoc₂ h₁ g₁ f₁)) z x
        (eval1G_1_mapObj T (T.comp₁ (T.comp₁ h₁ g₁) f₁) z x)
        (eval1G_1_mapObj T (T.comp₁ h₁ (T.comp₁ g₁ f₁)) z x)
        (eval1G_2_mapObj T h₁ (T.comp₁ g₁ f₁) z x)
        hb1 (heq_of_eq (y₂_st_app_app_eq T (T.assoc₂ h₁ g₁ f₁) z x)))
  have hSrc : HEq (((((st T).interTgt (y₂_st T γ) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons l2 (.cons rG .nil)) : S.Hom _ _) :=
    st_interTgt_app_app_heq T (y₂_st T γ) (stBinCompTo' T g₂ f₂) z x
      (eval1G_2_mapObj T h₁ (T.comp₁ g₂ f₂) z x) (eval1G_2_mapObj T h₂ (T.comp₁ g₂ f₂) z x)
      (eval1G_3_mapObj T h₂ g₂ f₂ z x) hl2 hrG
  have hTgt : HEq (((((st T).interSrc (y₂_st T γ) (stBinCompTo' T g₂ f₂)).1.app z).app x))
      ((BicatPath1.cons c3 (.cons l1_2 .nil)) : S.Hom _ _) :=
    st_interSrc_app_app_heq T (y₂_st T γ) (stBinCompTo' T g₂ f₂) z x
      (eval1G_2_mapObj T h₁ (T.comp₁ g₂ f₂) z x) (eval1G_3_mapObj T h₁ g₂ f₂ z x)
      (eval1G_3_mapObj T h₂ g₂ f₂ z x) hrG2 hl1_2
  have hNatInv : HEq (((((st T).interInv (y₂_st T γ) (stBinCompTo' T g₂ f₂)).app z).app x))
      (lift2 B ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x))) :=
    (st_interInv_app_app_heq T (y₂_st T γ) (stBinCompTo' T g₂ f₂) z x).trans
      ((s2_psnat_natInv_heq_of_hom_eq ((y₂_st T γ).1.app z) (stBinCompTo'_app_app_eq T g₂ f₂ z x)).trans
        (heq_of_eq (strictifyPsNat_natInv_single' (gpsCompL₂ T z c d γ) (T.assoc₂ g₂ f₂ x))))
  have hFin := st_hcomp_idR_app_app_heq T ((st T).interInv (y₂_st T γ) (stBinCompTo' T g₂ f₂))
    (((st T).hom a d).comp₁ ((st T).whiskerL₂ (.cons h₁ .nil) (y₂_st T (T.comp₂ β α)))
      (((st T).hom a d).comp₁ (stBinCompTo' T h₁ (T.comp₁ g₁ f₁)) (y₂_st T (T.assoc₂ h₁ g₁ f₁)))) z x
    (eval1G_1_mapObj T (T.comp₁ (T.comp₁ h₁ g₁) f₁) z x)
    (eval1G_2_mapObj T h₁ (T.comp₁ g₂ f₂) z x)
    (eval1G_3_mapObj T h₂ g₂ f₂ z x)
    hSrc hTgt hTail hNatInv
  exact (st_vcomp_eqL_app_app_heq T _ _ z x).trans hFin

private theorem ωFwdTgtNat_s4_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let P := gpsCompL T z c d h₁
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let l1_2 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x)
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let b1 := T.assoc₂ h₁ (T.comp₁ g₁ f₁) x
    let a1 := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let l1_1 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₁ f₁ x)
    let yNat := yonedaCompNatBicat T z β α x
    let pNat : B.Hom2 (B.comp₁ l1_2 lBA) (B.comp₁ c2 (B.comp₁ c1 l1_1)) :=
      B.vcomp (B.hcomp (B.id₂ c2) (P.mapCompInv (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
        (B.vcomp (P.mapCompInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
            ((T.hom z c).comp₁ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
          (B.vcomp (P.mapHom2 yNat)
            (P.mapCompHom (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))))
    HEq (((ωFwdTgtNat_s4 T γ β α).app z).app x)
      ((S.hcomp (S.id₂ (.cons c3 .nil))
        (S.hcomp (lift23 B pNat) (S.id₂ (.cons b1 (.cons a1 .nil))))) :
        S.Hom2 (.cons c3 (.cons l1_2 (.cons lBA (.cons b1 (.cons a1 .nil)))))
          (.cons c3 (.cons c2 (.cons c1 (.cons l1_1 (.cons b1 (.cons a1 .nil))))))) := by
  intro B S P c3 l1_2 lBA b1 a1 c2 c1 l1_1 yNat pNat
  dsimp only [ωFwdTgtNat_s4]
  have hrG2 : HEq (((((st T).whiskerR₂ (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil))).1.app z).app x))
      ((BicatPath1.cons c3 .nil) : S.Hom _ _) :=
    (st_whiskerR₂_app_app_heq_gen T (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil)) z x
      (eval1G_2_mapObj T g₂ f₂ z x)).trans (heq_of_eq (y₂_st_app_app_eq T γ z _))
  have hb1 : HEq (((stBinCompTo' T h₁ (T.comp₁ g₁ f₁)).1.app z).app x)
      ((BicatPath1.cons b1 .nil) : S.Hom _ _) :=
    heq_of_eq (stBinCompTo'_app_app_eq T h₁ (T.comp₁ g₁ f₁) z x)
  have hb1a1 : HEq (((((st T).hom a d).comp₁ (stBinCompTo' T h₁ (T.comp₁ g₁ f₁))
      (y₂_st T (T.assoc₂ h₁ g₁ f₁))).1.app z).app x)
      ((BicatPath1.cons b1 (.cons a1 .nil)) : S.Hom _ _) :=
    st_comp₁_app_app_heq T (stBinCompTo' T h₁ (T.comp₁ g₁ f₁)) (y₂_st T (T.assoc₂ h₁ g₁ f₁)) z x
      (eval1G_1_mapObj T (T.comp₁ (T.comp₁ h₁ g₁) f₁) z x)
      (eval1G_1_mapObj T (T.comp₁ h₁ (T.comp₁ g₁ f₁)) z x)
      (eval1G_2_mapObj T h₁ (T.comp₁ g₁ f₁) z x)
      hb1 (heq_of_eq (y₂_st_app_app_eq T (T.assoc₂ h₁ g₁ f₁) z x))
  have hMidSrc : HEq (((((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α))).1.app z).app x)
      ((BicatPath1.cons (T.assoc₂ g₂ f₂ x) (.cons (T.comp₂ (T.comp₂ β α) (T.id₂ x)) .nil)) :
        (strictifyBicat (T.hom z c)).Hom _ _) :=
    st_comp₁_app_app_heq T (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α)) z x
      (eval1G_1_mapObj T (T.comp₁ g₁ f₁) z x) (eval1G_1_mapObj T (T.comp₁ g₂ f₂) z x)
      (eval1G_2_mapObj T g₂ f₂ z x)
      (heq_of_eq (stBinCompTo'_app_app_eq T g₂ f₂ z x))
      (heq_of_eq (y₂_st_app_app_eq T (T.comp₂ β α) z x))
  have hBA : HEq (((((st T).interSrc (y₂_st T β) (y₂_st T α)).1.app z).app x))
      ((BicatPath1.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
        (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) .nil)) :
        (strictifyBicat (T.hom z c)).Hom _ _) :=
    st_interSrc_app_app_heq T (y₂_st T β) (y₂_st T α) z x
      (eval1G_2_mapObj T g₁ f₁ z x) (eval1G_2_mapObj T g₁ f₂ z x) (eval1G_2_mapObj T g₂ f₂ z x)
      ((st_whiskerR₂_app_app_heq_gen T (y₂_st T β) (.cons f₂ .nil) z x
        (eval1G_1_mapObj T f₂ z x)).trans (heq_of_eq (y₂_st_app_app_eq T β z _)))
      ((st_whiskerL₂_app_app_heq_gen T (.cons g₁ .nil) (y₂_st T α) z x
        (eval1G_1_mapObj T f₁ z x) (eval1G_1_mapObj T f₂ z x)
        (heq_of_eq (y₂_st_app_app_eq T α z x))).trans
        (heq_of_eq (eval1G_1_mapHom_single T g₁ _)))
  have hMidTgt : HEq (((((st T).hom a c).comp₁
      ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo' T g₁ f₁)).1.app z).app x)
      ((BicatPath1.cons (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
        (.cons (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (.cons (T.assoc₂ g₁ f₁ x) .nil))) :
        (strictifyBicat (T.hom z c)).Hom _ _) :=
    st_comp₁_app_app_heq T ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo' T g₁ f₁) z x
      (eval1G_1_mapObj T (T.comp₁ g₁ f₁) z x) (eval1G_2_mapObj T g₁ f₁ z x)
      (eval1G_2_mapObj T g₂ f₂ z x)
      hBA (heq_of_eq (stBinCompTo'_app_app_eq T g₁ f₁ z x))
  have hlSrc : HEq (((((st T).whiskerL₂ (.cons h₁ .nil)
      (((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α)))).1.app z).app x))
      ((BicatPath1.cons l1_2 (.cons lBA .nil)) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil)
      (((st T).hom a c).comp₁ (stBinCompTo' T g₂ f₂) (y₂_st T (T.comp₂ β α))) z x
      (eval1G_1_mapObj T (T.comp₁ g₁ f₁) z x) (eval1G_2_mapObj T g₂ f₂ z x) hMidSrc).trans
      (heq_of_eq (eval1G_1_mapHom_pair T h₁ _ _))
  have hlTgt : HEq (((((st T).whiskerL₂ (.cons h₁ .nil)
      (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo' T g₁ f₁))).1.app z).app x))
      ((BicatPath1.cons c2 (.cons c1 (.cons l1_1 .nil))) : S.Hom _ _) :=
    (st_whiskerL₂_app_app_heq_gen T (.cons h₁ .nil)
      (((st T).hom a c).comp₁ ((st T).interSrc (y₂_st T β) (y₂_st T α)) (stBinCompTo' T g₁ f₁)) z x
      (eval1G_1_mapObj T (T.comp₁ g₁ f₁) z x) (eval1G_2_mapObj T g₂ f₂ z x) hMidTgt).trans
      (heq_of_eq (eval1G_1_mapHom_triple T h₁ _ _ _))
  have hWL3 : HEq (((((st T).whiskerL₃ (.cons h₁ .nil) (yonedaCompNatHom' T β α)).app z).app x))
      ((lift23 B pNat) : S.Hom2 (.cons l1_2 (.cons lBA .nil)) (.cons c2 (.cons c1 (.cons l1_1 .nil)))) := by
    have h0 := st_whiskerL₃_app_app_heq T (.cons h₁ .nil) (yonedaCompNatHom' T β α) z x
    have h1 := yonedaCompNatHom'_app_app_heq T β α z x
    have hCongr : ∀ (F : Strict2Functor (strictifyBicat (T.hom z c)) S)
        {u u' v v' : (strictifyBicat (T.hom z c)).Obj}
        (hu : u = u') (hv : v = v')
        {p q : (strictifyBicat (T.hom z c)).Hom u v}
        {p' q' : (strictifyBicat (T.hom z c)).Hom u' v'}
        {m : (strictifyBicat (T.hom z c)).Hom2 p q}
        {m' : (strictifyBicat (T.hom z c)).Hom2 p' q'},
        HEq p p' → HEq q q' → HEq m m' →
        HEq (F.mapHom2 m) (F.mapHom2 m') := by
      intro F u u' v v' hu hv p q p' q' m m' hp hq hm
      subst hu; subst hv; cases eq_of_heq hp; cases eq_of_heq hq; cases hm; exact HEq.rfl
    exact h0.trans ((hCongr (((gpsPullbackData T).eval (.cons h₁ .nil)).app z)
      (eval1G_1_mapObj T (T.comp₁ g₁ f₁) z x) (eval1G_2_mapObj T g₂ f₂ z x)
      hMidSrc hMidTgt h1).trans
      (heq_of_eq (strictifyMap_lift23_wnat P yNat)))
  have hFin := st_hcomp_idL_idR_app_heq T
    ((st T).whiskerR₂ (y₂_st T γ) ((st T).comp₁ (.cons g₂ .nil) (.cons f₂ .nil)))
    ((st T).whiskerL₃ (.cons h₁ .nil) (yonedaCompNatHom' T β α))
    (((st T).hom a d).comp₁ (stBinCompTo' T h₁ (T.comp₁ g₁ f₁)) (y₂_st T (T.assoc₂ h₁ g₁ f₁))) z x
    (eval1G_1_mapObj T (T.comp₁ (T.comp₁ h₁ g₁) f₁) z x)
    (eval1G_2_mapObj T h₁ (T.comp₁ g₁ f₁) z x)
    (eval1G_3_mapObj T h₁ g₂ f₂ z x)
    (eval1G_3_mapObj T h₂ g₂ f₂ z x)
    hrG2 hlSrc hlTgt hb1a1 hWL3
  exact (st_vcomp_eqL_app_app_heq T _ _ z x).trans hFin

theorem ωFwdTgtNat_app_app_heq (T : GPSTricategory) {a b c d : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (z : T.Obj) (x : T.Hom₁ z a) :
    let B := T.hom z d; let S := strictifyBicat B
    let P := gpsCompL T z c d h₁
    let assocNat := (T.assoc a b c d).toFun.natHom
      (a := ((h₁, g₁), f₁)) (b := ((h₂, g₂), f₂)) ((γ, β), α)
    let l2 := T.comp₂ (T.id₂ h₂) (T.assoc₂ g₂ f₂ x)
    let b2 := T.assoc₂ h₂ (T.comp₁ g₂ f₂) x
    let a2 := T.comp₂ (T.assoc₂ h₂ g₂ f₂) (T.id₂ x)
    let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
    let u1 := T.comp₂ (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x)
    let a1 := T.comp₂ (T.assoc₂ h₁ g₁ f₁) (T.id₂ x)
    let rG := T.comp₂ γ (T.id₂ (T.comp₁ (T.comp₁ g₂ f₂) x))
    let lBA := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.comp₂ β α) (T.id₂ x))
    let b1 := T.assoc₂ h₁ (T.comp₁ g₁ f₁) x
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let l1_2 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₂ f₂ x)
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let l1_1 := T.comp₂ (T.id₂ h₁) (T.assoc₂ g₁ f₁ x)
    let yNat := yonedaCompNatBicat T z β α x
    let pNat : B.Hom2 (B.comp₁ l1_2 lBA) (B.comp₁ c2 (B.comp₁ c1 l1_1)) :=
      B.vcomp (B.hcomp (B.id₂ c2) (P.mapCompInv (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
        (B.vcomp (P.mapCompInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
            ((T.hom z c).comp₁ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))) (T.assoc₂ g₁ f₁ x)))
          (B.vcomp (P.mapHom2 yNat)
            (P.mapCompHom (T.assoc₂ g₂ f₂ x) (T.comp₂ (T.comp₂ β α) (T.id₂ x)))))
    let m1 : S.Hom2 (.cons l2 (.cons b2 (.cons a2 (.cons u0 .nil))))
        (.cons l2 (.cons b2 (.cons u1 (.cons a1 .nil)))) :=
      S.hcomp (S.id₂ (.cons l2 .nil))
        (S.hcomp (S.id₂ (.cons b2 .nil))
          (lift2 B (T.comp2NatR (T.assoc₂ h₁ g₁ f₁) (T.assoc₂ h₂ g₂ f₂)
            (T.comp₂ (T.comp₂ γ β) α) (T.comp₂ γ (T.comp₂ β α)) (T.id₂ x) assocNat)))
    let m2 : S.Hom2 (.cons l2 (.cons b2 (.cons u1 (.cons a1 .nil))))
        (.cons l2 (.cons rG (.cons lBA (.cons b1 (.cons a1 .nil))))) :=
      S.hcomp (S.id₂ (.cons l2 .nil))
        (S.hcomp (lift23 B (yonedaCompNatBicat T z γ (T.comp₂ β α) x)) (S.id₂ (.cons a1 .nil)))
    let m3 : S.Hom2 (.cons l2 (.cons rG (.cons lBA (.cons b1 (.cons a1 .nil)))))
        (.cons c3 (.cons l1_2 (.cons lBA (.cons b1 (.cons a1 .nil))))) :=
      S.hcomp (lift2 B ((gpsCompL₂ T z c d γ).natInv (T.assoc₂ g₂ f₂ x)))
        (S.id₂ (.cons lBA (.cons b1 (.cons a1 .nil))))
    let m4 : S.Hom2 (.cons c3 (.cons l1_2 (.cons lBA (.cons b1 (.cons a1 .nil)))))
        (.cons c3 (.cons c2 (.cons c1 (.cons l1_1 (.cons b1 (.cons a1 .nil)))))) :=
      S.hcomp (S.id₂ (.cons c3 .nil))
        (S.hcomp (lift23 B pNat) (S.id₂ (.cons b1 (.cons a1 .nil))))
    HEq (((ωFwdTgtNat T γ β α).app z).app x) (S.vcomp m4 (S.vcomp m3 (S.vcomp m2 m1))) := by
  intro B S P assocNat l2 b2 a2 u0 u1 a1 rG lBA b1 c3 l1_2 c2 c1 l1_1 yNat pNat m1 m2 m3 m4
  have hk0 : (((((st T).hom a d).comp₁ (ωFwdTgt T h₂ g₂ f₂)
      (y₂_st T (T.comp₂ (T.comp₂ γ β) α))).1.app z).app x) =
      .cons l2 (.cons b2 (.cons a2 (.cons u0 .nil))) :=
    eq_of_heq (st_comp₁_app_app_heq T (ωFwdTgt T h₂ g₂ f₂) (y₂_st T (T.comp₂ (T.comp₂ γ β) α)) z x
      rfl rfl rfl (heq_of_eq (ωFwdTgt_app_app_eq T h₂ g₂ f₂ x)) HEq.rfl)
  have hk4 : (((((st T).hom a d).comp₁ (ωFwdU3 T γ β α)
      (ωFwdTgt T h₁ g₁ f₁)).1.app z).app x) =
      .cons c3 (.cons c2 (.cons c1 (.cons l1_1 (.cons b1 (.cons a1 .nil))))) :=
    eq_of_heq (st_comp₁_app_app_heq T (ωFwdU3 T γ β α) (ωFwdTgt T h₁ g₁ f₁) z x
      rfl rfl rfl (ωFwdU3_app_app_heq T γ β α x) (heq_of_eq (ωFwdTgt_app_app_eq T h₁ g₁ f₁ x)))
  dsimp only [ωFwdTgtNat]
  refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
  refine s2_vcomp_heq S hk0 (ωFwdTgtNat_m3_app_eq T γ β α z x) hk4
    (ωFwdTgtNat_s4_app_heq T γ β α z x) ?_
  refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
  refine s2_vcomp_heq S hk0 (ωFwdTgtNat_m2_app_eq T γ β α z x)
    (ωFwdTgtNat_m3_app_eq T γ β α z x) (ωFwdTgtNat_s3_app_heq T γ β α z x) ?_
  refine (st_vcomp_app_app_heq T _ _ z x).trans ?_
  exact s2_vcomp_heq S hk0 (ωFwdTgtNat_m1_app_eq T γ β α z x)
    (ωFwdTgtNat_m2_app_eq T γ β α z x)
    (ωFwdTgtNat_s2_app_heq T γ β α z x) (ωFwdTgtNat_s1_app_heq T γ β α z x)

/-! ### Section 4B.1: Strictification Conjugation Helpers -/

private theorem bicat_triangle_inv_wnat (C : Bicategory) {w0 w1 w2 : C.Obj}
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

def r5Hom_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0))))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) :=
  C.hcomp (C.id₂ f1) (r4Hom C f2 f3 f4 f5)

def r5Inv_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) :=
  C.hcomp (C.id₂ f1) (r4Inv C f2 f3 f4 f5)

theorem r5_inv_hom_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Inv_w C f1 f2 f3 f4 f5) (r5Hom_w C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.id₁ w0)))))) := by
  dsimp only [r5Inv_w, r5Hom_w]; rw [C.interchange, C.id_vcomp, r4_inv_hom, C.hcomp_id]

theorem r5_hom_inv_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    (f1 : C.Hom w4 w5) (f2 : C.Hom w3 w4) (f3 : C.Hom w2 w3) (f4 : C.Hom w1 w2) (f5 : C.Hom w0 w1) :
    C.vcomp (r5Hom_w C f1 f2 f3 f4 f5) (r5Inv_w C f1 f2 f3 f4 f5) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 f5)))) := by
  dsimp only [r5Inv_w, r5Hom_w]; rw [C.interchange, C.id_vcomp, r4_hom_inv, C.hcomp_id]

def r6Hom_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0)))))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 f6))))) :=
  C.hcomp (C.id₂ f1) (r5Hom_w C f2 f3 f4 f5 f6)

def r6Inv_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.Hom2 (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 f6)))))
           (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0))))))) :=
  C.hcomp (C.id₂ f1) (r5Inv_w C f2 f3 f4 f5 f6)

theorem r6_inv_hom_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 w6 : C.Obj}
    (f1 : C.Hom w5 w6) (f2 : C.Hom w4 w5) (f3 : C.Hom w3 w4)
    (f4 : C.Hom w2 w3) (f5 : C.Hom w1 w2) (f6 : C.Hom w0 w1) :
    C.vcomp (r6Inv_w C f1 f2 f3 f4 f5 f6) (r6Hom_w C f1 f2 f3 f4 f5 f6) =
      C.id₂ (C.comp₁ f1 (C.comp₁ f2 (C.comp₁ f3 (C.comp₁ f4 (C.comp₁ f5 (C.comp₁ f6 (C.id₁ w0))))))) := by
  dsimp only [r6Inv_w, r6Hom_w]; rw [C.interchange, C.id_vcomp, r5_inv_hom_w, C.hcomp_id]

theorem r_conj_hcomp_id_left_w (C : Bicategory) {w0 w1 w2 : C.Obj}
    (a : C.Hom w1 w2) {p q : BicatPath1 C w0 w1} {fp fq : C.Hom w0 w1}
    (rH : C.Hom2 q.eval₁ fq) (rI : C.Hom2 fp p.eval₁)
    (X : (strictifyBicat C).Hom2 p q) :
    C.vcomp (C.hcomp (C.id₂ a) rH)
      (C.vcomp ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil)) X)
        (C.hcomp (C.id₂ a) rI)) =
      C.hcomp (C.id₂ a) (C.vcomp rH (C.vcomp X rI)) := by
  dsimp only [strictifyBicat, strictifyBicatCore, BicatPath1.evalCompHom, BicatPath1.evalCompInv]
  rw [C.triangle, bicat_triangle_inv_wnat]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.vcomp_id, C.id_vcomp,
      ← C.vcomp_assoc (C.hcomp (C.rightUnitorHom a) _), C.interchange, C.rightUnitor_hom_inv,
      C.vcomp_id, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp]

theorem r2_conj_lift32_w (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    (m : C.Hom2 (C.comp₁ b1 (C.comp₁ b2 b3)) (C.comp₁ a1 a2)) :
    C.vcomp (r2Hom C a1 a2) (C.vcomp (lift32 C m) (r3Inv C b1 b2 b3)) = m := by
  dsimp only [lift32]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r2Hom C a1 a2), r2_hom_inv, C.id_vcomp, r3_hom_inv, C.vcomp_id]

theorem r3_conj_lift23_w (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {a1 : C.Hom w1 w4} {a2 : C.Hom w0 w1}
    {b1 : C.Hom w3 w4} {b2 : C.Hom w2 w3} {b3 : C.Hom w0 w2}
    (m : C.Hom2 (C.comp₁ a1 a2) (C.comp₁ b1 (C.comp₁ b2 b3))) :
    C.vcomp (r3Hom C b1 b2 b3) (C.vcomp (lift23 C m) (r2Inv C a1 a2)) = m := by
  dsimp only [lift23]
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (r3Hom C b1 b2 b3), r3_hom_inv, C.id_vcomp, r2_hom_inv, C.vcomp_id]

theorem r_conj_hcomp_lift2_right_w (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    {s2 : C.Hom w2 w4} {s1 : C.Hom w1 w2}
    {t2 : C.Hom w3 w4} {t1 : C.Hom w1 w3}
    (m : C.Hom2 (C.comp₁ s2 s1) (C.comp₁ t2 t1))
    (q : BicatPath1 C w0 w1) (fq : C.Hom w0 w1)
    (rQ : C.Hom2 q.eval₁ fq) (rQInv : C.Hom2 fq q.eval₁)
    (hQ_hom_inv : C.vcomp rQ rQInv = C.id₂ fq)
    (hQ_inv_hom : C.vcomp rQInv rQ = C.id₂ q.eval₁) :
    C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ))
      (C.vcomp ((strictifyBicat C).hcomp (lift2 C m) ((strictifyBicat C).id₂ q))
        (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv))) =
      C.vcomp (C.assocHom t2 t1 fq)
        (C.vcomp (C.hcomp m (C.id₂ fq)) (C.assocInv s2 s1 fq)) := by
  have hStepT : C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ))
      (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) q) =
      C.vcomp (C.assocHom t2 t1 fq) (C.hcomp (r2Hom C t2 t1) rQ) := by
    dsimp only [r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle t1 q.eval₁, ← C.vcomp_assoc (C.hcomp (C.id₂ t2) _), C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ t2) (C.rightUnitorHom t1) rQ
  have hStepS : C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQ))
      (BicatPath1.evalCompHom C (.cons s2 (.cons s1 .nil)) q) =
      C.vcomp (C.assocHom s2 s1 fq) (C.hcomp (r2Hom C s2 s1) rQ) := by
    dsimp only [r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle s1 q.eval₁, ← C.vcomp_assoc (C.hcomp (C.id₂ s2) _), C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ s2) (C.rightUnitorHom s1) rQ
  have hStepSInv : C.vcomp (BicatPath1.evalCompInv C (.cons s2 (.cons s1 .nil)) q)
      (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv)) =
      C.vcomp (C.hcomp (r2Inv C s2 s1) rQInv) (C.assocInv s2 s1 fq) := by
    have hL : C.vcomp
        (C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQ))
          (BicatPath1.evalCompHom C (.cons s2 (.cons s1 .nil)) q))
        (C.vcomp (BicatPath1.evalCompInv C (.cons s2 (.cons s1 .nil)) q)
          (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv))) =
        C.id₂ (C.comp₁ s2 (C.comp₁ s1 fq)) := by
      rw [C.vcomp_assoc, ← C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
          BicatPath1.evalComp_hom_inv, C.id_vcomp,
          C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, hQ_hom_inv, C.hcomp_id, C.hcomp_id]
    rw [hStepS] at hL
    have hPre := congrArg (fun w => C.vcomp
      (C.vcomp (C.hcomp (r2Inv C s2 s1) rQInv) (C.assocInv s2 s1 fq)) w) hL
    simp only [C.vcomp_assoc] at hPre
    rw [C.vcomp_id, ← C.vcomp_assoc (C.assocInv s2 s1 fq), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (r2Inv C s2 s1) _), C.interchange, r2_inv_hom,
        hQ_inv_hom, C.hcomp_id, C.id_vcomp] at hPre
    exact hPre
  change C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ))
    (C.vcomp
      (C.vcomp (BicatPath1.evalCompHom C (.cons t2 (.cons t1 .nil)) q)
        (C.vcomp (C.hcomp (lift2 C m) (C.id₂ q.eval₁))
          (BicatPath1.evalCompInv C (.cons s2 (.cons s1 .nil)) q)))
      (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv))) = _
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ)), hStepT, C.vcomp_assoc, hStepSInv]
  congr 1
  simp only [← C.vcomp_assoc]
  congr 1
  rw [C.interchange, C.interchange, C.vcomp_id, hQ_hom_inv]
  congr 1
  rw [C.vcomp_assoc]
  exact r2_conj_lift2 C m

theorem r_conj_hcomp_lift23_right_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
    {s2 : C.Hom w2 w5} {s1 : C.Hom w1 w2}
    {t3 : C.Hom w4 w5} {t2 : C.Hom w3 w4} {t1 : C.Hom w1 w3}
    (m : C.Hom2 (C.comp₁ s2 s1) (C.comp₁ t3 (C.comp₁ t2 t1)))
    (q : BicatPath1 C w0 w1) (fq : C.Hom w0 w1)
    (rQ : C.Hom2 q.eval₁ fq) (rQInv : C.Hom2 fq q.eval₁)
    (hQ_hom_inv : C.vcomp rQ rQInv = C.id₂ fq)
    (hQ_inv_hom : C.vcomp rQInv rQ = C.id₂ q.eval₁) :
    C.vcomp (C.hcomp (C.id₂ t3) (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ)))
      (C.vcomp ((strictifyBicat C).hcomp (lift23 C m) ((strictifyBicat C).id₂ q))
        (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv))) =
      C.vcomp (C.hcomp (C.id₂ t3) (C.assocHom t2 t1 fq))
        (C.vcomp (C.assocHom t3 (C.comp₁ t2 t1) fq)
          (C.vcomp (C.hcomp m (C.id₂ fq)) (C.assocInv s2 s1 fq))) := by
  have hStepT : C.vcomp (C.hcomp (C.id₂ t3) (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ)))
      (BicatPath1.evalCompHom C (.cons t3 (.cons t2 (.cons t1 .nil))) q) =
      C.vcomp (C.hcomp (C.id₂ t3) (C.assocHom t2 t1 fq))
        (C.vcomp (C.assocHom t3 (C.comp₁ t2 t1) fq)
          (C.hcomp (r3Hom C t3 t2 t1) rQ)) := by
    dsimp only [r3Hom, BicatPath1.evalCompHom]
    rw [C.triangle t1 q.eval₁]
    have hInner : C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ))
        (C.vcomp (C.hcomp (C.id₂ t2) (C.hcomp (C.rightUnitorHom t1) (C.id₂ q.eval₁)))
          (C.assocHom t2 (C.comp₁ t1 (C.id₁ w1)) q.eval₁)) =
        C.vcomp (C.assocHom t2 t1 fq) (C.hcomp (C.hcomp (C.id₂ t2) (C.rightUnitorHom t1)) rQ) := by
      rw [← C.vcomp_assoc, C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, C.vcomp_id]
      exact C.assoc_natural (C.id₂ t2) (C.rightUnitorHom t1) rQ
    rw [← C.vcomp_assoc (C.hcomp (C.id₂ t3) _), C.interchange, C.id_vcomp]
    erw [hInner]
    have hSplit : C.hcomp (C.id₂ t3)
        (C.vcomp (C.assocHom t2 t1 fq) (C.hcomp (C.hcomp (C.id₂ t2) (C.rightUnitorHom t1)) rQ)) =
        C.vcomp (C.hcomp (C.id₂ t3) (C.assocHom t2 t1 fq))
          (C.hcomp (C.id₂ t3) (C.hcomp (C.hcomp (C.id₂ t2) (C.rightUnitorHom t1)) rQ)) := by
      rw [C.interchange, C.id_vcomp]
    rw [hSplit, C.vcomp_assoc]
    congr 1
    exact C.assoc_natural (C.id₂ t3) (C.hcomp (C.id₂ t2) (C.rightUnitorHom t1)) rQ
  have hStepS : C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQ))
      (BicatPath1.evalCompHom C (.cons s2 (.cons s1 .nil)) q) =
      C.vcomp (C.assocHom s2 s1 fq) (C.hcomp (r2Hom C s2 s1) rQ) := by
    dsimp only [r2Hom, BicatPath1.evalCompHom]
    rw [C.triangle s1 q.eval₁, ← C.vcomp_assoc (C.hcomp (C.id₂ s2) _), C.interchange, C.id_vcomp,
        C.interchange, C.id_vcomp, C.vcomp_id]
    exact C.assoc_natural (C.id₂ s2) (C.rightUnitorHom s1) rQ
  have hStepSInv : C.vcomp (BicatPath1.evalCompInv C (.cons s2 (.cons s1 .nil)) q)
      (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv)) =
      C.vcomp (C.hcomp (r2Inv C s2 s1) rQInv) (C.assocInv s2 s1 fq) := by
    have hL : C.vcomp
        (C.vcomp (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQ))
          (BicatPath1.evalCompHom C (.cons s2 (.cons s1 .nil)) q))
        (C.vcomp (BicatPath1.evalCompInv C (.cons s2 (.cons s1 .nil)) q)
          (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv))) =
        C.id₂ (C.comp₁ s2 (C.comp₁ s1 fq)) := by
      rw [C.vcomp_assoc, ← C.vcomp_assoc (BicatPath1.evalCompHom C _ _),
          BicatPath1.evalComp_hom_inv, C.id_vcomp,
          C.interchange, C.id_vcomp, C.interchange, C.id_vcomp, hQ_hom_inv, C.hcomp_id, C.hcomp_id]
    rw [hStepS] at hL
    have hPre := congrArg (fun w => C.vcomp
      (C.vcomp (C.hcomp (r2Inv C s2 s1) rQInv) (C.assocInv s2 s1 fq)) w) hL
    simp only [C.vcomp_assoc] at hPre
    rw [C.vcomp_id, ← C.vcomp_assoc (C.assocInv s2 s1 fq), C.assoc_inv_hom, C.id_vcomp,
        ← C.vcomp_assoc (C.hcomp (r2Inv C s2 s1) _), C.interchange, r2_inv_hom,
        hQ_inv_hom, C.hcomp_id, C.id_vcomp] at hPre
    exact hPre
  change C.vcomp (C.hcomp (C.id₂ t3) (C.hcomp (C.id₂ t2) (C.hcomp (C.id₂ t1) rQ)))
    (C.vcomp
      (C.vcomp (BicatPath1.evalCompHom C (.cons t3 (.cons t2 (.cons t1 .nil))) q)
        (C.vcomp (C.hcomp (lift23 C m) (C.id₂ q.eval₁))
          (BicatPath1.evalCompInv C (.cons s2 (.cons s1 .nil)) q)))
      (C.hcomp (C.id₂ s2) (C.hcomp (C.id₂ s1) rQInv))) = _
  simp only [C.vcomp_assoc]
  rw [← C.vcomp_assoc (C.hcomp (C.id₂ t3) _), hStepT, C.vcomp_assoc, C.vcomp_assoc, hStepSInv]
  congr 1; congr 1
  simp only [← C.vcomp_assoc]
  congr 1
  rw [C.interchange, C.interchange, C.vcomp_id, hQ_hom_inv]
  congr 1
  rw [C.vcomp_assoc]
  exact r3_conj_lift23_w C m

theorem r3_conj_hcomp_lift32_id_w (C : Bicategory) {w0 w1 w2 w3 w4 w5 : C.Obj}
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
    rw [C.triangle t1 (C.comp₁ α (C.id₁ w0)),
        ← C.vcomp_assoc (C.hcomp (C.id₂ t2) _), C.interchange, C.id_vcomp,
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
  congr 1; congr 1
  rw [C.vcomp_assoc]
  exact r2_conj_lift32_w C m

theorem s2_hcomp_id2_split_w (C : Bicategory) {w0 w1 w2 w3 : C.Obj}
    (a : C.Hom w2 w3) (b : C.Hom w1 w2) {p q : BicatPath1 C w0 w1}
    (Ψ : (strictifyBicat C).Hom2 p q) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a (.cons b .nil))) Ψ =
      (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil))
        ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons b .nil)) Ψ) := by
  let S := strictifyBicat C
  have h0 := S.hcomp_assoc (S.id₂ (.cons a .nil)) (S.id₂ (.cons b .nil)) Ψ
  change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h0
  rw [S.id_vcomp, S.vcomp_id, S.hcomp_id] at h0
  exact h0

theorem s2_hcomp_id3_split_w (C : Bicategory) {w0 w1 w2 w3 w4 : C.Obj}
    (a : C.Hom w3 w4) (b : C.Hom w2 w3) (c : C.Hom w1 w2) {p q : BicatPath1 C w0 w1}
    (Ψ : (strictifyBicat C).Hom2 p q) :
    (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a (.cons b (.cons c .nil)))) Ψ =
      (strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons a .nil))
        ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons b .nil))
          ((strictifyBicat C).hcomp ((strictifyBicat C).id₂ (.cons c .nil)) Ψ)) := by
  let S := strictifyBicat C
  have h1 := S.hcomp_assoc (S.id₂ (.cons a .nil)) (S.id₂ (.cons b (.cons c .nil))) Ψ
  change S.vcomp (S.id₂ _) _ = S.vcomp _ (S.id₂ _) at h1
  rw [S.id_vcomp, S.vcomp_id, S.hcomp_id] at h1
  exact h1.trans (congrArg (S.hcomp (S.id₂ (.cons a .nil))) (s2_hcomp_id2_split_w C b c Ψ))

/-! ### Section 4B.2: Canonical 3-Factor Split `ωFwdM3` and RHS Bicategorical Lemma -/

/-- Split `id h₁ ⊗ (β ⊗ (α ⊗ id x))` into `(id h₁ ⊗ (β ⊗ id(f₂⊗x))) ∘ (id h₁ ⊗ (id g₁ ⊗ (α ⊗ id x)))`. -/
def ωFwdM_split (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    B.Hom2
      (T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.comp₂ α (T.id₂ x))))
      (B.comp₁
        (T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))))
        (T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))))) :=
  let B := T.hom z d
  let P := gpsCompL T z c d h₁
  B.vcomp
    (P.mapCompInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))))
    (P.mapHom2 (gpsComp2Split T β (T.comp₂ α (T.id₂ x))))

/-- Canonical 3-factor split `u3 ⇛ c3 ∘ (c2 ∘ c1)` shared by LHS and RHS of `ωFwdInv_nat`. -/
def ωFwdM3 (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    let u3 := T.comp₂ γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    B.Hom2 u3 (B.comp₁ c3 (B.comp₁ c2 c1)) :=
  let B := T.hom z d
  let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
  B.vcomp
    (B.hcomp (B.id₂ c3) (ωFwdM_split T β α x))
    (gpsComp2Split T γ (T.comp₂ β (T.comp₂ α (T.id₂ x))))

set_option maxHeartbeats 800000 in
/-- Core inner RHS identity (without the rightmost `b1S` whisker): relates
`gpsBinAssocPsNat h₁ g₁`, `yonedaCompNatBicat γ β`, and `gpsComp2Split (γ⊗β) (α⊗id x)`
to `(T.assoc z b c d).toFun.natHom ((γ, β), α ⊗ id x)` via `ωFwdM3`. -/
private theorem ωFwdInv_nat_rhs_inner (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    let a2S := T.assoc₂ h₂ g₂ (T.comp₁ f₂ x)
    let rA := T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x))
    let lA := T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let a1_2 := T.assoc₂ h₁ g₁ (T.comp₁ f₂ x)
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let a1S := T.assoc₂ h₁ g₁ (T.comp₁ f₁ x)
    let nat_gb_a := (T.assoc z b c d).toFun.natHom
      (a := ((h₁, g₁), T.comp₁ f₁ x)) (b := ((h₂, g₂), T.comp₁ f₂ x))
      ((γ, β), T.comp₂ α (T.id₂ x))
    B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x)))))
      (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 lA))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 a1_2) lA)
          (B.vcomp (B.hcomp (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x)) (B.id₂ lA))
            (B.vcomp (B.assocInv a2S rA lA)
              (B.hcomp (B.id₂ a2S) (gpsComp2Split T (T.comp₂ γ β) (T.comp₂ α (T.id₂ x)))))))) =
    B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 a1S))
      (B.vcomp (B.assocHom c3 (B.comp₁ c2 c1) a1S)
        (B.vcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ a1S)) nat_gb_a)) := by
  intro B a2S rA lA c3 c2 a1_2 c1 a1S nat_gb_a
  let Q := ((T.hom c d).prod (T.hom b c)).prod (T.hom z b)
  let S_assoc := (T.comp z b d).comp ((T.comp b c d).prod (Pseudofunctor.id (T.hom z b)))
  let R_assoc := (T.comp z c d).comp
    (((Pseudofunctor.id (T.hom c d)).prod (T.comp z b c)).comp
      (Pseudofunctor.prodAssoc (T.hom c d) (T.hom b c) (T.hom z b)))
  let A := (T.assoc z b c d).toFun
  let q2 : Q.Hom ((h₁, g₁), T.comp₁ f₂ x) ((h₂, g₂), T.comp₁ f₂ x) :=
    ((γ, β), T.id₂ (T.comp₁ f₂ x))
  let q1 : Q.Hom ((h₁, g₁), T.comp₁ f₁ x) ((h₁, g₁), T.comp₁ f₂ x) :=
    ((T.id₂ h₁, T.id₂ g₁), T.comp₂ α (T.id₂ x))
  let q0 : Q.Hom ((h₁, g₁), T.comp₁ f₁ x) ((h₂, g₂), T.comp₁ f₂ x) :=
    ((γ, β), T.comp₂ α (T.id₂ x))
  let ν : Q.Hom2 q0 (Q.comp₁ q2 q1) :=
    (((T.hom c d).rightUnitorInv γ, (T.hom b c).rightUnitorInv β),
      (T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x)))
  -- Sub-lemma 1: R_assoc side collapses to ωFwdM3
  have hR_M3 :
      B.vcomp (B.assocHom c3 c2 c1)
        (B.vcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ c1))
          (B.vcomp (R_assoc.mapCompInv q2 q1) (R_assoc.mapHom2 ν))) =
      ωFwdM3 T γ β α x := by
    let F := T.comp z c d
    let G := T.comp z b c
    let P_cd := (T.hom c d).prod (T.hom z c)
    let p_c3 : P_cd.Hom (h₁, T.comp₁ g₂ (T.comp₁ f₂ x)) (h₂, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
      (γ, T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let p_c2 : P_cd.Hom (h₁, T.comp₁ g₁ (T.comp₁ f₂ x)) (h₁, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
      (T.id₂ h₁, T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let p_c1 : P_cd.Hom (h₁, T.comp₁ g₁ (T.comp₁ f₁ x)) (h₁, T.comp₁ g₁ (T.comp₁ f₂ x)) :=
      (T.id₂ h₁, T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let p_q2 : P_cd.Hom (h₁, T.comp₁ g₁ (T.comp₁ f₂ x)) (h₂, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
      (γ, T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let p_b2 : P_cd.Hom (h₁, T.comp₁ g₁ (T.comp₁ f₁ x)) (h₁, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
      (T.id₂ h₁, T.comp₂ β (T.comp₂ α (T.id₂ x)))
    have hF_assoc_inv :
        B.vcomp (B.assocHom c3 c2 c1)
          (B.vcomp (B.hcomp (F.mapCompInv p_c3 p_c2) (B.id₂ c1))
            (F.mapCompInv (P_cd.comp₁ p_c3 p_c2) p_c1)) =
        B.vcomp (B.hcomp (B.id₂ c3) (F.mapCompInv p_c2 p_c1))
          (B.vcomp (F.mapCompInv p_c3 (P_cd.comp₁ p_c2 p_c1))
            (F.mapHom2 (P_cd.assocHom p_c3 p_c2 p_c1))) := by
      have hA := F.map_assoc p_c3 p_c2 p_c1
      have hPre := congrArg (fun w => (T.hom z d).vcomp
        ((T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ c3) (F.mapCompInv p_c2 p_c1))
          (F.mapCompInv p_c3 (P_cd.comp₁ p_c2 p_c1)))
        ((T.hom z d).vcomp w
          ((T.hom z d).vcomp ((T.hom z d).hcomp (F.mapCompInv p_c3 p_c2) ((T.hom z d).id₂ c1))
            (F.mapCompInv (P_cd.comp₁ p_c3 p_c2) p_c1)))) hA
      simp only [(T.hom z d).vcomp_assoc] at hPre
      rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp (F.mapCompHom p_c3 p_c2) ((T.hom z d).id₂ c1)),
          (T.hom z d).interchange, (T.hom z d).id_vcomp, F.mapComp_hom_inv, (T.hom z d).hcomp_id, (T.hom z d).id_vcomp,
          F.mapComp_hom_inv, (T.hom z d).vcomp_id] at hPre
      rw [← (T.hom z d).vcomp_assoc (F.mapCompInv p_c3 (P_cd.comp₁ p_c2 p_c1)) (F.mapCompHom p_c3 (P_cd.comp₁ p_c2 p_c1)),
          F.mapComp_inv_hom, (T.hom z d).id_vcomp,
          ← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ c3) (F.mapCompInv p_c2 p_c1)) ((T.hom z d).hcomp ((T.hom z d).id₂ (F.mapHom p_c3)) (F.mapCompHom p_c2 p_c1)),
          (T.hom z d).interchange, (T.hom z d).id_vcomp, F.mapComp_inv_hom, (T.hom z d).hcomp_id, (T.hom z d).id_vcomp] at hPre
      exact hPre.symm
    let σ1 : P_cd.Hom2 p_q2 (P_cd.comp₁ p_c3 p_c2) :=
      ((T.hom c d).rightUnitorInv γ, (T.hom z c).leftUnitorInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))))
    let sBA : (T.hom z c).Hom2 (T.comp₂ β (T.comp₂ α (T.id₂ x)))
        ((T.hom z c).comp₁ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
          (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))) :=
      gpsComp2Split T β (T.comp₂ α (T.id₂ x))
    have hR_pair :
        B.vcomp (R_assoc.mapCompInv q2 q1) (R_assoc.mapHom2 ν) =
        B.vcomp (F.mapCompInv p_q2 p_c1) (F.mapHom2 ((T.hom c d).rightUnitorInv γ, sBA)) := by
      dsimp only [B, R_assoc, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id,
        Pseudofunctor.prodAssoc, q2, q1, q0, ν, F, G, p_q2, p_c1, sBA, gpsComp2Split,
        GPSTricategoryData.comp₃]
      simp only [(T.hom z d).vcomp_assoc]
      refine congrArg ((T.hom z d).vcomp (F.mapCompInv p_q2 p_c1)) ?_
      rw [← F.map_vcomp]
      refine congrArg F.mapHom2 (Prod.ext ?_ ?_)
      · change (T.hom c d).vcomp
            ((T.hom c d).vcomp ((T.hom c d).id₂ ((T.hom c d).comp₁ γ (T.id₂ h₁)))
              ((T.hom c d).id₂ ((T.hom c d).comp₁ γ (T.id₂ h₁))))
            ((T.hom c d).rightUnitorInv γ) =
          (T.hom c d).rightUnitorInv γ
        rw [(T.hom c d).id_vcomp, (T.hom c d).id_vcomp]
      · dsimp only
        let P_bc := (T.hom b c).prod (T.hom z b)
        let r1 : P_bc.Hom (g₁, T.comp₁ f₂ x) (g₂, T.comp₁ f₂ x) := (β, T.id₂ (T.comp₁ f₂ x))
        let r2 : P_bc.Hom (g₁, T.comp₁ f₁ x) (g₁, T.comp₁ f₂ x) := (T.id₂ g₁, T.comp₂ α (T.id₂ x))
        have hId : G.mapHom2 (P_bc.id₂ (P_bc.comp₁ r1 r2)) = (T.hom z c).id₂ (G.mapHom (P_bc.comp₁ r1 r2)) :=
          G.map_id₂ (P_bc.comp₁ r1 r2)
        rw [hId, (T.hom z c).vcomp_id]
    have hLHS :
        B.vcomp (B.assocHom c3 c2 c1)
          (B.vcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ c1))
            (B.vcomp (R_assoc.mapCompInv q2 q1) (R_assoc.mapHom2 ν))) =
        B.vcomp (B.hcomp (B.id₂ c3) (F.mapCompInv p_c2 p_c1))
          (B.vcomp (F.mapCompInv p_c3 (P_cd.comp₁ p_c2 p_c1))
            (F.mapHom2 (P_cd.vcomp (P_cd.assocHom p_c3 p_c2 p_c1)
              (P_cd.vcomp (P_cd.hcomp σ1 (P_cd.id₂ p_c1))
                ((T.hom c d).rightUnitorInv γ, sBA))))) := by
      rw [hR_pair]
      have hsp : B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ c1) =
          B.vcomp (B.hcomp (F.mapCompInv p_c3 p_c2) (B.id₂ c1))
            (B.hcomp (F.mapHom2 σ1) (B.id₂ c1)) := by
        dsimp only [gpsComp2Split, GPSTricategoryData.comp₃, F, p_c3, p_c2, σ1]
        rw [B.interchange, B.id_vcomp]
      rw [hsp]
      simp only [B.vcomp_assoc]
      have hNat := F.mapCompInv_natural σ1 (P_cd.id₂ p_c1)
      rw [F.map_id₂] at hNat
      rw [← B.vcomp_assoc (B.hcomp (F.mapHom2 σ1) (B.id₂ c1)), hNat, B.vcomp_assoc,
          ← B.vcomp_assoc (B.hcomp (F.mapCompInv p_c3 p_c2) (B.id₂ c1)),
          ← B.vcomp_assoc (B.assocHom c3 c2 c1), hF_assoc_inv]
      simp only [B.vcomp_assoc]
      rw [← F.map_vcomp, ← F.map_vcomp]
    have hRHS :
        ωFwdM3 T γ β α x =
        B.vcomp (B.hcomp (B.id₂ c3) (F.mapCompInv p_c2 p_c1))
          (B.vcomp (F.mapCompInv p_c3 (P_cd.comp₁ p_c2 p_c1))
            (F.mapHom2 (P_cd.vcomp
              (P_cd.hcomp (P_cd.id₂ p_c3)
                (((T.hom c d).leftUnitorInv (T.id₂ h₁), sBA) : P_cd.Hom2 p_b2 (P_cd.comp₁ p_c2 p_c1)))
              (((T.hom c d).rightUnitorInv γ, (T.hom z c).leftUnitorInv (T.comp₂ β (T.comp₂ α (T.id₂ x)))) : P_cd.Hom2 (γ, T.comp₂ β (T.comp₂ α (T.id₂ x))) (P_cd.comp₁ p_c3 p_b2))))) := by
      let p_mid : P_cd.Hom (h₁, T.comp₁ g₁ (T.comp₁ f₁ x)) (h₁, T.comp₁ g₂ (T.comp₁ f₂ x)) :=
        (T.id₂ h₁, (T.hom z c).comp₁ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))))
      have hsp1 : (T.hom z d).hcomp ((T.hom z d).id₂ c3)
            ((T.hom z d).vcomp ((T.hom z d).vcomp (F.mapCompInv p_c2 p_c1)
              (F.mapHom2 (((T.hom c d).leftUnitorInv (T.id₂ h₁), (T.hom z c).id₂ p_mid.2) : P_cd.Hom2 p_mid (P_cd.comp₁ p_c2 p_c1))))
              (F.mapHom2 (((T.hom c d).id₂ (T.id₂ h₁), sBA) : P_cd.Hom2 p_b2 p_mid))) =
          (T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ c3) (F.mapCompInv p_c2 p_c1))
            ((T.hom z d).hcomp ((T.hom z d).id₂ c3) (F.mapHom2 (((T.hom c d).leftUnitorInv (T.id₂ h₁), sBA) : P_cd.Hom2 p_b2 (P_cd.comp₁ p_c2 p_c1)))) := by
        rw [(T.hom z d).vcomp_assoc, ← F.map_vcomp]
        have hM : P_cd.vcomp (((T.hom c d).leftUnitorInv (T.id₂ h₁), (T.hom z c).id₂ p_mid.2) : P_cd.Hom2 p_mid (P_cd.comp₁ p_c2 p_c1))
            (((T.hom c d).id₂ (T.id₂ h₁), sBA) : P_cd.Hom2 p_b2 p_mid) =
            (((T.hom c d).leftUnitorInv (T.id₂ h₁), sBA) : P_cd.Hom2 p_b2 (P_cd.comp₁ p_c2 p_c1)) :=
          Prod.ext ((T.hom c d).vcomp_id _) ((T.hom z c).id_vcomp _)
        rw [hM, (T.hom z d).interchange, (T.hom z d).id_vcomp]
      change (T.hom z d).vcomp
          ((T.hom z d).hcomp ((T.hom z d).id₂ c3)
            ((T.hom z d).vcomp ((T.hom z d).vcomp (F.mapCompInv p_c2 p_c1)
              (F.mapHom2 (((T.hom c d).leftUnitorInv (T.id₂ h₁), (T.hom z c).id₂ p_mid.2) : P_cd.Hom2 p_mid (P_cd.comp₁ p_c2 p_c1))))
              (F.mapHom2 (((T.hom c d).id₂ (T.id₂ h₁), sBA) : P_cd.Hom2 p_b2 p_mid))))
          ((T.hom z d).vcomp (F.mapCompInv p_c3 p_b2)
            (F.mapHom2 (((T.hom c d).rightUnitorInv γ, (T.hom z c).leftUnitorInv (T.comp₂ β (T.comp₂ α (T.id₂ x)))) : P_cd.Hom2 (γ, T.comp₂ β (T.comp₂ α (T.id₂ x))) (P_cd.comp₁ p_c3 p_b2)))) =
        _
      rw [hsp1]
      dsimp only [B]
      simp only [(T.hom z d).vcomp_assoc]
      have hNat := F.mapCompInv_natural (P_cd.id₂ p_c3) (((T.hom c d).leftUnitorInv (T.id₂ h₁), sBA) : P_cd.Hom2 p_b2 (P_cd.comp₁ p_c2 p_c1))
      rw [F.map_id₂] at hNat
      rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ c3) (F.mapHom2 _)), hNat, (T.hom z d).vcomp_assoc, ← F.map_vcomp]
    rw [hLHS, hRHS]
    congr 1; congr 1
    refine congrArg F.mapHom2 (Prod.ext ?_ ?_)
    · -- 1st coord (T.hom c d):
      change (T.hom c d).vcomp ((T.hom c d).assocHom γ (T.id₂ h₁) (T.id₂ h₁))
          ((T.hom c d).vcomp
            ((T.hom c d).hcomp ((T.hom c d).rightUnitorInv γ) ((T.hom c d).id₂ (T.id₂ h₁)))
            ((T.hom c d).rightUnitorInv γ)) =
        (T.hom c d).vcomp
          ((T.hom c d).hcomp ((T.hom c d).id₂ γ) ((T.hom c d).leftUnitorInv (T.id₂ h₁)))
          ((T.hom c d).rightUnitorInv γ)
      rw [(T.hom c d).rightUnitorInv_natural ((T.hom c d).rightUnitorInv γ),
          (T.hom c d).rightUnitorInv_comp γ (T.id₂ h₁)]
      simp only [(T.hom c d).vcomp_assoc]
      rw [← (T.hom c d).vcomp_assoc ((T.hom c d).assocHom γ (T.id₂ h₁) (T.id₂ h₁)),
          (T.hom c d).assoc_hom_inv, (T.hom c d).id_vcomp,
          (T.hom c d).leftUnitorInv_id_eq_rightUnitorInv_id h₁]
    · -- 2nd coord (T.hom z c):
      change (T.hom z c).vcomp
          ((T.hom z c).assocHom (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
            (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x))))
          ((T.hom z c).vcomp
            ((T.hom z c).hcomp ((T.hom z c).leftUnitorInv (T.comp₂ β (T.id₂ (T.comp₁ f₂ x))))
              ((T.hom z c).id₂ (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))))
            sBA) =
        (T.hom z c).vcomp
          ((T.hom z c).hcomp ((T.hom z c).id₂ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))) sBA)
          ((T.hom z c).leftUnitorInv (T.comp₂ β (T.comp₂ α (T.id₂ x))))
      rw [← (T.hom z c).vcomp_assoc ((T.hom z c).assocHom _ _ _),
          ← (T.hom z c).leftUnitorInv_comp (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
            (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))]
      exact ((T.hom z c).leftUnitorInv_natural sBA).symm
  -- Sub-lemma 2: S_assoc side splits into `(id rA ⋆ gpsBinSrcIsoHom) ∘ gpsComp2Split (γ⊗β) (α⊗id x)`
  have hS_split :
      B.vcomp (S_assoc.mapCompInv q2 q1) (S_assoc.mapHom2 ν) =
      B.vcomp (B.hcomp (B.id₂ rA) (gpsBinSrcIsoHom T z h₁ g₁ (T.comp₂ α (T.id₂ x))))
        (gpsComp2Split T (T.comp₂ γ β) (T.comp₂ α (T.id₂ x))) := by
    let F2 := T.comp z b d
    let C := T.comp b c d
    let P_bd := (T.hom b d).prod (T.hom z b)
    let p_gb : ((T.hom c d).prod (T.hom b c)).Hom (h₁, g₁) (h₂, g₂) := (γ, β)
    let p_id : ((T.hom c d).prod (T.hom b c)).Hom (h₁, g₁) (h₁, g₁) := (T.id₂ h₁, T.id₂ g₁)
    have hC_ru :
        (T.hom b d).vcomp (C.mapCompInv p_gb p_id)
          (C.mapHom2 (((T.hom c d).rightUnitorInv γ, (T.hom b c).rightUnitorInv β) : ((T.hom c d).prod (T.hom b c)).Hom2 p_gb (((T.hom c d).prod (T.hom b c)).comp₁ p_gb p_id))) =
        (T.hom b d).vcomp
          ((T.hom b d).hcomp ((T.hom b d).id₂ (T.comp₂ γ β)) (C.mapIdHom (h₁, g₁)))
          ((T.hom b d).rightUnitorInv (T.comp₂ γ β)) := by
      have hRU := C.map_rightUnitor (a := (h₁, g₁)) (b := (h₂, g₂)) p_gb
      have hPre := congrArg (fun w => (T.hom b d).vcomp
        ((T.hom b d).vcomp (C.mapCompInv p_gb p_id)
          (C.mapHom2 (((T.hom c d).rightUnitorInv γ, (T.hom b c).rightUnitorInv β) : ((T.hom c d).prod (T.hom b c)).Hom2 p_gb (((T.hom c d).prod (T.hom b c)).comp₁ p_gb p_id))))
        ((T.hom b d).vcomp w ((T.hom b d).rightUnitorInv (T.comp₂ γ β)))) hRU
      simp only [(T.hom b d).vcomp_assoc] at hPre
      rw [← (T.hom b d).vcomp_assoc (C.mapHom2 (((T.hom c d).rightUnitorInv γ, (T.hom b c).rightUnitorInv β) : ((T.hom c d).prod (T.hom b c)).Hom2 p_gb (((T.hom c d).prod (T.hom b c)).comp₁ p_gb p_id))),
          ← C.map_vcomp] at hPre
      have hIdP : ((T.hom c d).prod (T.hom b c)).vcomp
            (((T.hom c d).rightUnitorInv γ, (T.hom b c).rightUnitorInv β) : ((T.hom c d).prod (T.hom b c)).Hom2 p_gb (((T.hom c d).prod (T.hom b c)).comp₁ p_gb p_id))
            (((T.hom c d).rightUnitorHom γ, (T.hom b c).rightUnitorHom β) : ((T.hom c d).prod (T.hom b c)).Hom2 (((T.hom c d).prod (T.hom b c)).comp₁ p_gb p_id) p_gb) =
          ((T.hom c d).prod (T.hom b c)).id₂ (a := (h₁, g₁)) (b := (h₂, g₂))
            (((T.hom c d).prod (T.hom b c)).comp₁ p_gb p_id) :=
        Prod.ext ((T.hom c d).rightUnitor_inv_hom γ) ((T.hom b c).rightUnitor_inv_hom β)
      rw [hIdP, C.map_id₂, (T.hom b d).id_vcomp,
          ← (T.hom b d).vcomp_assoc (C.mapCompInv p_gb p_id),
          C.mapComp_inv_hom, (T.hom b d).id_vcomp,
          (T.hom b d).rightUnitor_hom_inv, (T.hom b d).vcomp_id] at hPre
      exact hPre.symm
    dsimp only [B, S_assoc, gpsBinSrcIsoHom, gpsComp2Split, gpsCompL, Pseudofunctor.fixLeft,
      GPSTricategoryData.comp₃, Pseudofunctor.comp, Pseudofunctor.prod, Pseudofunctor.id, q2, q1, q0, ν, F2, C, P_bd]
    let p_r2 : P_bd.Hom (T.comp₁ h₁ g₁, T.comp₁ f₂ x) (T.comp₁ h₂ g₂, T.comp₁ f₂ x) :=
      (T.comp₂ γ β, T.id₂ (T.comp₁ f₂ x))
    let p_l1 : P_bd.Hom (T.comp₁ h₁ g₁, T.comp₁ f₁ x) (T.comp₁ h₁ g₁, T.comp₁ f₂ x) :=
      (T.id₂ (T.comp₁ h₁ g₁), T.comp₂ α (T.id₂ x))
    let p_l2 : P_bd.Hom (T.comp₁ h₁ g₁, T.comp₁ f₁ x) (T.comp₁ h₁ g₁, T.comp₁ f₂ x) :=
      (C.mapHom p_id, T.comp₂ α (T.id₂ x))
    have hNat := F2.mapCompInv_natural (P_bd.id₂ p_r2)
      ((C.mapIdHom (h₁, g₁), (T.hom z b).id₂ (T.comp₂ α (T.id₂ x))) : P_bd.Hom2 p_l1 p_l2)
    rw [F2.map_id₂] at hNat
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp ((T.hom z d).id₂ rA) _), hNat]
    simp only [(T.hom z d).vcomp_assoc]
    rw [← F2.map_vcomp, ← F2.map_vcomp]
    congr 1
    refine congrArg F2.mapHom2 (Prod.ext ?_ ?_)
    · exact hC_ru
    · change (T.hom z b).vcomp ((T.hom z b).id₂ _) ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x))) =
        (T.hom z b).vcomp ((T.hom z b).hcomp ((T.hom z b).id₂ (T.id₂ (T.comp₁ f₂ x))) ((T.hom z b).id₂ (T.comp₂ α (T.id₂ x))))
          ((T.hom z b).leftUnitorInv (T.comp₂ α (T.id₂ x)))
      rw [(T.hom z b).hcomp_id]
  -- Combine via A.nat_comp q2 q1 and A.nat_naturality ν
  have hA_comp := A.nat_comp q2 q1
  have hA_nat := A.nat_naturality ν
  have hKey :
      B.vcomp (B.hcomp (R_assoc.mapCompInv q2 q1) (B.id₂ a1S))
        (B.vcomp (B.hcomp (R_assoc.mapHom2 ν) (B.id₂ a1S)) nat_gb_a) =
      B.vcomp (B.assocInv (R_assoc.mapHom q2) (R_assoc.mapHom q1) a1S)
        (B.vcomp (B.hcomp (B.id₂ (R_assoc.mapHom q2)) (A.natHom q1))
          (B.vcomp (B.assocHom (R_assoc.mapHom q2) a1_2 (S_assoc.mapHom q1))
            (B.vcomp (B.hcomp (A.natHom q2) (B.id₂ (S_assoc.mapHom q1)))
              (B.vcomp (B.assocInv a2S (S_assoc.mapHom q2) (S_assoc.mapHom q1))
                (B.hcomp (B.id₂ a2S) (B.vcomp (S_assoc.mapCompInv q2 q1) (S_assoc.mapHom2 ν))))))) := by
    have hA_c : (T.hom z d).vcomp (A.natHom (Q.comp₁ q2 q1))
          ((T.hom z d).hcomp ((T.hom z d).id₂ a2S) (S_assoc.mapCompHom q2 q1)) =
        (T.hom z d).vcomp ((T.hom z d).hcomp (R_assoc.mapCompHom q2 q1) ((T.hom z d).id₂ a1S))
          ((T.hom z d).vcomp ((T.hom z d).assocInv (R_assoc.mapHom q2) (R_assoc.mapHom q1) a1S)
            ((T.hom z d).vcomp ((T.hom z d).hcomp ((T.hom z d).id₂ (R_assoc.mapHom q2)) (A.natHom q1))
              ((T.hom z d).vcomp ((T.hom z d).assocHom (R_assoc.mapHom q2) a1_2 (S_assoc.mapHom q1))
                ((T.hom z d).vcomp ((T.hom z d).hcomp (A.natHom q2) ((T.hom z d).id₂ (S_assoc.mapHom q1)))
                  ((T.hom z d).assocInv a2S (S_assoc.mapHom q2) (S_assoc.mapHom q1)))))) := hA_comp
    have h1 := congrArg (fun w => (T.hom z d).vcomp
      ((T.hom z d).hcomp (R_assoc.mapCompInv q2 q1) ((T.hom z d).id₂ a1S))
      ((T.hom z d).vcomp w ((T.hom z d).hcomp ((T.hom z d).id₂ a2S) (S_assoc.mapCompInv q2 q1)))) hA_c
    simp only [(T.hom z d).vcomp_assoc] at h1
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp (R_assoc.mapCompInv q2 q1) ((T.hom z d).id₂ a1S)) ((T.hom z d).hcomp (R_assoc.mapCompHom q2 q1) ((T.hom z d).id₂ a1S)),
        (T.hom z d).interchange, (T.hom z d).id_vcomp, S_assoc.mapComp_hom_inv, (T.hom z d).hcomp_id, (T.hom z d).vcomp_id,
        (T.hom z d).interchange, (T.hom z d).id_vcomp, R_assoc.mapComp_inv_hom, (T.hom z d).hcomp_id, (T.hom z d).id_vcomp] at h1
    have h2 := congrArg (fun w => (T.hom z d).vcomp ((T.hom z d).hcomp (R_assoc.mapCompInv q2 q1) ((T.hom z d).id₂ a1S)) w) hA_nat
    rw [← (T.hom z d).vcomp_assoc ((T.hom z d).hcomp (R_assoc.mapCompInv q2 q1) ((T.hom z d).id₂ a1S)) (A.natHom (Q.comp₁ q2 q1)), h1] at h2
    simp only [(T.hom z d).vcomp_assoc] at h2
    rw [(T.hom z d).interchange, (T.hom z d).id_vcomp] at h2
    exact h2
  -- Rewrite RHS using hR_M3.symm and hKey
  rw [← hR_M3]
  have hSplitM3 :
      B.hcomp (B.vcomp (B.assocHom c3 c2 c1)
        (B.vcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ c1))
          (B.vcomp (R_assoc.mapCompInv q2 q1) (R_assoc.mapHom2 ν)))) (B.id₂ a1S) =
      B.vcomp (B.hcomp (B.assocHom c3 c2 c1) (B.id₂ a1S))
        (B.vcomp (B.hcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ c1)) (B.id₂ a1S))
          (B.vcomp (B.hcomp (R_assoc.mapCompInv q2 q1) (B.id₂ a1S))
            (B.hcomp (R_assoc.mapHom2 ν) (B.id₂ a1S)))) := by
    simp only [B.interchange, B.id_vcomp]
  rw [hSplitM3]
  simp only [B.vcomp_assoc]
  rw [hKey, hS_split]
  let srcIso : B.Hom2 lA (S_assoc.mapHom q1) := gpsBinSrcIsoHom T z h₁ g₁ (T.comp₂ α (T.id₂ x))
  -- Normalize implicit object arguments on LHS (eliminating `gpsCompL.mapObj`)
  change B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2)
      (B.vcomp (A.natHom q1) (B.hcomp (B.id₂ a1_2) srcIso))))
    (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 lA))
      (B.vcomp (B.assocHom c3 (B.comp₁ c2 a1_2) lA)
        (B.vcomp (B.hcomp (B.vcomp (B.assocHom c3 c2 a1_2)
            (B.vcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2))
              (A.natHom q2))) (B.id₂ lA))
          (B.vcomp (B.assocInv a2S rA lA)
            (B.hcomp (B.id₂ a2S) (gpsComp2Split T (T.comp₂ γ β) (T.comp₂ α (T.id₂ x)))))))) = _
  have hL_sp1 :
      B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2)
        (B.vcomp (A.natHom q1) (B.hcomp (B.id₂ a1_2) srcIso))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (A.natHom q1)))
        (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ a1_2) srcIso))) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
  have hL_sp2 :
      B.hcomp (B.vcomp (B.assocHom c3 c2 a1_2)
        (B.vcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2))
          (A.natHom q2))) (B.id₂ lA) =
      B.vcomp (B.hcomp (B.assocHom c3 c2 a1_2) (B.id₂ lA))
        (B.vcomp (B.hcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2)) (B.id₂ lA))
          (B.hcomp (A.natHom q2) (B.id₂ lA))) := by
    simp only [B.interchange, B.id_vcomp]
  rw [hL_sp1, hL_sp2]
  simp only [B.vcomp_assoc]
  -- Move `srcIso` down past `assocHom`s and `yonedaCompNatBicat` to `gpsComp2Split`
  -- Step A: on RHS, apply pentagon to `B.hcomp (B.id₂ c3) (B.assocHom c2 c1 a1S) ∘ B.assocHom c3 (c2 ∘ c1) a1S ∘ (B.assocHom c3 c2 c1 ⋆ id a1S)`
  have hPent1 := B.pentagon c3 c2 c1 a1S
  rw [← B.vcomp_assoc (B.assocHom c3 (B.comp₁ c2 c1) a1S),
      ← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 a1S)),
      hPent1]
  simp only [B.vcomp_assoc]
  -- Step B: naturality of `assocHom` on `(gpsComp2Split, id c1, id a1S)`
  rw [← B.vcomp_assoc (B.assocHom (B.comp₁ c3 c2) c1 a1S),
      ← B.assoc_natural (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ c1) (B.id₂ a1S),
      B.vcomp_assoc,
      ← B.vcomp_assoc (B.assocHom (R_assoc.mapHom q2) c1 a1S),
      B.assoc_hom_inv, B.id_vcomp]
  -- Step C: naturality of `assocHom c3 c2 (c1 ∘ a1S)` on `gpsComp2Split` and `A.natHom q1`
  have hSwap1 :
      B.vcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.hcomp (B.id₂ c1) (B.id₂ a1S)))
        (B.hcomp (B.id₂ (R_assoc.mapHom q2)) (A.natHom q1)) =
      B.vcomp (B.hcomp (B.id₂ (B.comp₁ c3 c2)) (A.natHom q1))
        (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ (B.comp₁ a1_2 (S_assoc.mapHom q1)))) := by
    rw [B.hcomp_id, B.interchange, B.vcomp_id, B.id_vcomp, B.interchange, B.id_vcomp, B.vcomp_id]
  rw [← B.vcomp_assoc (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) _), hSwap1, B.vcomp_assoc]
  -- Push `B.assocHom c3 c2 _` past `B.hcomp (B.id₂ (B.comp₁ c3 c2)) (A.natHom q1)`
  rw [← B.vcomp_assoc (B.assocHom c3 c2 _), ← B.hcomp_id c3 c2,
      ← B.assoc_natural (B.id₂ c3) (B.id₂ c2) (A.natHom q1), B.vcomp_assoc]
  -- Now the top `B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (A.natHom q1))` matches on LHS and RHS!
  congr 1
  -- First push `id c3 ⋆ id c2 ⋆ (id a1_2 ⋆ srcIso)` past `B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 lA)` and `B.assocHom c3 (c2 ∘ a1_2) lA`
  have hPush2 :
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ a1_2) srcIso)))
        (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 lA)) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (S_assoc.mapHom q1)))
        (B.hcomp (B.id₂ c3) (B.hcomp (B.hcomp (B.id₂ c2) (B.id₂ a1_2)) srcIso)) := by
    rw [B.interchange, B.id_vcomp, B.interchange, B.id_vcomp]
    exact congrArg (B.hcomp (B.id₂ c3)) (B.assoc_natural (B.id₂ c2) (B.id₂ a1_2) srcIso)
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp (B.id₂ a1_2) srcIso))),
      hPush2, B.vcomp_assoc]
  have hPush3 :
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.hcomp (B.id₂ c2) (B.id₂ a1_2)) srcIso))
        (B.assocHom c3 (B.comp₁ c2 a1_2) lA) =
      B.vcomp (B.assocHom c3 (B.comp₁ c2 a1_2) (S_assoc.mapHom q1))
        (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.id₂ a1_2))) srcIso) := by
    rw [B.hcomp_id c2 a1_2]
    exact B.assoc_natural (B.id₂ c3) (B.id₂ (B.comp₁ c2 a1_2)) srcIso
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.hcomp (B.id₂ c2) (B.id₂ a1_2)) srcIso)), hPush3, B.vcomp_assoc]
  -- Push `srcIso` past `(assocHom c3 c2 a1_2 ⋆ id lA)`, `(gpsComp2Split ⋆ id a1_2) ⋆ id lA`, `(A.natHom q2 ⋆ id lA)`
  have hPush4 :
      B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.id₂ a1_2))) srcIso)
        (B.vcomp (B.hcomp (B.assocHom c3 c2 a1_2) (B.id₂ lA))
          (B.vcomp (B.hcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2)) (B.id₂ lA))
            (B.hcomp (A.natHom q2) (B.id₂ lA)))) =
      B.vcomp (B.hcomp (B.assocHom c3 c2 a1_2) (B.id₂ (S_assoc.mapHom q1)))
        (B.vcomp (B.hcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2)) (B.id₂ (S_assoc.mapHom q1)))
          (B.vcomp (B.hcomp (A.natHom q2) (B.id₂ (S_assoc.mapHom q1)))
            (B.hcomp (B.id₂ (B.comp₁ a2S rA)) srcIso))) := by
    rw [B.hcomp_id c2 a1_2, B.hcomp_id c3 (B.comp₁ c2 a1_2)]
    simp only [← B.vcomp_assoc]
    rw [B.interchange, B.id_vcomp, B.vcomp_id,
        B.interchange, B.vcomp_id,
        B.interchange, B.vcomp_id,
        B.interchange, B.vcomp_id,
        B.interchange, B.vcomp_id,
        B.interchange, B.vcomp_id, B.id_vcomp]
  have hPush4' :
      B.vcomp (B.vcomp (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.id₂ a1_2))) srcIso)
        (B.hcomp (B.assocHom c3 c2 a1_2) (B.id₂ lA)))
        (B.hcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2)) (B.id₂ lA)))
        (B.hcomp (A.natHom q2) (B.id₂ lA)) =
      B.vcomp (B.hcomp (B.assocHom c3 c2 a1_2) (B.id₂ (S_assoc.mapHom q1)))
        (B.vcomp (B.hcomp (B.hcomp (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2)) (B.id₂ (S_assoc.mapHom q1)))
          (B.vcomp (B.hcomp (A.natHom q2) (B.id₂ (S_assoc.mapHom q1)))
            (B.hcomp (B.id₂ (B.comp₁ a2S rA)) srcIso))) := by
    simp only [B.vcomp_assoc]
    exact hPush4
  rw [← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.id₂ a1_2))) srcIso),
      ← B.vcomp_assoc (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.id₂ a1_2))) srcIso) _),
      ← B.vcomp_assoc (B.vcomp (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.id₂ a1_2))) srcIso) _) _),
      hPush4']
  simp only [B.vcomp_assoc]
  -- Now apply pentagon on LHS for `(c3, c2, a1_2, S_assoc.mapHom q1)`!
  rw [← B.vcomp_assoc (B.assocHom c3 (B.comp₁ c2 a1_2) (S_assoc.mapHom q1)),
      ← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (S_assoc.mapHom q1))),
      B.pentagon c3 c2 a1_2 (S_assoc.mapHom q1)]
  simp only [B.vcomp_assoc]
  -- Cancel outer `B.assocHom c3 c2 _`!
  congr 1
  -- Naturality of `assocHom` on `(gpsComp2Split, id a1_2, id (S_assoc.mapHom q1))`
  rw [← B.vcomp_assoc (B.assocHom (B.comp₁ c3 c2) a1_2 (S_assoc.mapHom q1)),
      ← B.assoc_natural (gpsComp2Split T γ (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))) (B.id₂ a1_2) (B.id₂ (S_assoc.mapHom q1)),
      B.vcomp_assoc, B.hcomp_id a1_2 (S_assoc.mapHom q1)]
  congr 1; congr 1; congr 1
  -- Remaining goal: `(id (a2S ∘ rA) ⋆ srcIso) ∘ assocInv a2S rA lA ∘ (id a2S ⋆ gpsComp2Split) = assocInv a2S rA (S_assoc q1) ∘ (id a2S ⋆ ((id rA ⋆ srcIso) ∘ gpsComp2Split))`
  rw [← B.hcomp_id a2S rA,
      ← B.vcomp_assoc (B.hcomp (B.hcomp (B.id₂ a2S) (B.id₂ rA)) srcIso),
      B.assocInv_natural (B.id₂ a2S) (B.id₂ rA) srcIso,
      B.vcomp_assoc, B.interchange, B.id_vcomp]
  rfl

set_option maxHeartbeats 800000 in
/-- Full RHS bicategorical evaluation (including the rightmost `b1S` whisker): relates the
conjugated `ωFwdSrcNat` to `ωFwdM3` and `T.pentTgtNat γ β α (T.id₂ x)`. -/
theorem ωFwdInv_nat_rhs_bicat (T : GPSTricategory) {a b c d z : T.Obj}
    {h₁ h₂ : T.Hom₁ c d} {g₁ g₂ : T.Hom₁ b c} {f₁ f₂ : T.Hom₁ a b}
    (γ : T.Hom₂ h₁ h₂) (β : T.Hom₂ g₁ g₂) (α : T.Hom₂ f₁ f₂) (x : T.Hom₁ z a) :
    let B := T.hom z d
    let a2S := T.assoc₂ h₂ g₂ (T.comp₁ f₂ x)
    let b2S := T.assoc₂ (T.comp₁ h₂ g₂) f₂ x
    let u0 := T.comp₂ (T.comp₂ (T.comp₂ γ β) α) (T.id₂ x)
    let rA := T.comp₂ (T.comp₂ γ β) (T.id₂ (T.comp₁ f₂ x))
    let lA := T.comp₂ (T.id₂ (T.comp₁ h₁ g₁)) (T.comp₂ α (T.id₂ x))
    let b1S := T.assoc₂ (T.comp₁ h₁ g₁) f₁ x
    let c3 := T.comp₂ γ (T.id₂ (T.comp₁ g₂ (T.comp₁ f₂ x)))
    let c2 := T.comp₂ (T.id₂ h₁) (T.comp₂ β (T.id₂ (T.comp₁ f₂ x)))
    let a1_2 := T.assoc₂ h₁ g₁ (T.comp₁ f₂ x)
    let c1 := T.comp₂ (T.id₂ h₁) (T.comp₂ (T.id₂ g₁) (T.comp₂ α (T.id₂ x)))
    let a1S := T.assoc₂ h₁ g₁ (T.comp₁ f₁ x)
    let C3 : B.Hom2 (B.comp₁ c3 (B.comp₁ c2 (B.comp₁ a1_2 (B.comp₁ lA b1S))))
        (B.comp₁ c3 (B.comp₁ c2 (B.comp₁ c1 (B.comp₁ a1S b1S)))) :=
      B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2)
        (B.vcomp (B.assocHom c1 a1S b1S)
          (B.vcomp (B.hcomp ((gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x))) (B.id₂ b1S))
            (B.assocInv a1_2 lA b1S))))
    let C2 : B.Hom2 (B.comp₁ a2S (B.comp₁ rA (B.comp₁ lA b1S)))
        (B.comp₁ c3 (B.comp₁ c2 (B.comp₁ a1_2 (B.comp₁ lA b1S)))) :=
      B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (B.comp₁ lA b1S)))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 a1_2) (B.comp₁ lA b1S))
          (B.vcomp (B.hcomp (yonedaCompNatBicat T z γ β (T.comp₁ f₂ x)) (B.id₂ (B.comp₁ lA b1S)))
            (B.assocInv a2S rA (B.comp₁ lA b1S))))
    let C1 : B.Hom2 (B.comp₁ a2S (B.comp₁ b2S u0))
        (B.comp₁ a2S (B.comp₁ rA (B.comp₁ lA b1S))) :=
      B.hcomp (B.id₂ a2S) (yonedaCompNatBicat T z (T.comp₂ γ β) α x)
    B.vcomp C3 (B.vcomp C2 C1) =
    B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom c1 a1S b1S)))
      (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 (B.comp₁ c1 a1S) b1S))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 a1S)) b1S)
          (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 a1S)) (B.id₂ b1S))
            (B.vcomp (B.hcomp (B.assocHom c3 (B.comp₁ c2 c1) a1S) (B.id₂ b1S))
              (B.vcomp (B.hcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ a1S)) (B.id₂ b1S))
                (B.vcomp (B.assocInv (T.comp₂ γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))) a1S b1S)
                  (B.vcomp (T.pentTgtNat γ β α (T.id₂ x)) (B.assocInv a2S b2S u0)))))))) := by
  intro B a2S b2S u0 rA lA b1S c3 c2 a1_2 c1 a1S C3 C2 C1
  let nat_gb_a := (T.assoc z b c d).toFun.natHom
    (a := ((h₁, g₁), T.comp₁ f₁ x)) (b := ((h₂, g₂), T.comp₁ f₂ x))
    ((γ, β), T.comp₂ α (T.id₂ x))
  let nat_gba := (T.assoc z a b d).toFun.natHom
    (a := ((T.comp₁ h₁ g₁, f₁), x)) (b := ((T.comp₁ h₂ g₂, f₂), x))
    ((T.comp₂ γ β, α), T.id₂ x)
  let nat_a : B.Hom2 (B.comp₁ a1_2 lA) (B.comp₁ c1 a1S) :=
    (gpsBinAssocPsNat T z h₁ g₁).natHom (T.comp₂ α (T.id₂ x))
  let ycn : B.Hom2 (B.comp₁ a2S rA) (B.comp₁ c3 (B.comp₁ c2 a1_2)) :=
    yonedaCompNatBicat T z γ β (T.comp₁ f₂ x)
  -- Whisker `ωFwdInv_nat_rhs_inner` by `B.id₂ b1S`
  have hInnerW :
      B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) nat_a)) (B.id₂ b1S))
        (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 lA)) (B.id₂ b1S))
          (B.vcomp (B.hcomp (B.assocHom c3 (B.comp₁ c2 a1_2) lA) (B.id₂ b1S))
            (B.vcomp (B.hcomp (B.hcomp ycn (B.id₂ lA)) (B.id₂ b1S))
              (B.vcomp (B.hcomp (B.assocInv a2S rA lA) (B.id₂ b1S))
                (B.hcomp (B.hcomp (B.id₂ a2S) (gpsComp2Split T (T.comp₂ γ β) (T.comp₂ α (T.id₂ x)))) (B.id₂ b1S)))))) =
      B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 c1 a1S)) (B.id₂ b1S))
        (B.vcomp (B.hcomp (B.assocHom c3 (B.comp₁ c2 c1) a1S) (B.id₂ b1S))
          (B.vcomp (B.hcomp (B.hcomp (ωFwdM3 T γ β α x) (B.id₂ a1S)) (B.id₂ b1S))
            (B.hcomp nat_gb_a (B.id₂ b1S)))) := by
    simp only [B.interchange, B.id_vcomp]
    exact congrArg (fun w => B.hcomp w (B.id₂ b1S)) (ωFwdInv_nat_rhs_inner T γ β α x)
  -- Unfold `T.pentTgtNat` on RHS
  have hPentTgt :
      T.pentTgtNat γ β α (T.id₂ x) =
      B.vcomp (B.assocHom (T.comp₂ γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))) a1S b1S)
        (B.vcomp (B.hcomp nat_gb_a (B.id₂ b1S))
          (B.vcomp (B.assocInv a2S (T.comp₂ (T.comp₂ γ β) (T.comp₂ α (T.id₂ x))) b1S)
            (B.vcomp (B.hcomp (B.id₂ a2S) nat_gba) (B.assocHom a2S b2S u0)))) := rfl
  rw [hPentTgt]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.assocInv (T.comp₂ γ (T.comp₂ β (T.comp₂ α (T.id₂ x)))) a1S b1S),
      B.assoc_inv_hom, B.id_vcomp,
      B.assoc_hom_inv, B.vcomp_id]
  -- Now on RHS, apply `hInnerW.symm` to the block `(ωFwdM3 ⋆ id a1S) ⋆ id b1S ∘ (nat_gb_a ⋆ id b1S)`!
  -- First, match `C3 ∘ C2 ∘ C1` on LHS by pushing `assocHom _ _ b1S` all the way to the top.
  change B.vcomp
    (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2)
      (B.vcomp (B.assocHom c1 a1S b1S)
        (B.vcomp (B.hcomp nat_a (B.id₂ b1S)) (B.assocInv a1_2 lA b1S)))))
    (B.vcomp
      (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (B.comp₁ lA b1S)))
        (B.vcomp (B.assocHom c3 (B.comp₁ c2 a1_2) (B.comp₁ lA b1S))
          (B.vcomp (B.hcomp ycn (B.id₂ (B.comp₁ lA b1S)))
            (B.assocInv a2S rA (B.comp₁ lA b1S)))))
      (B.hcomp (B.id₂ a2S) (yonedaCompNatBicat T z (T.comp₂ γ β) α x))) = _
  -- Expand `yonedaCompNatBicat T z (T.comp₂ γ β) α x` in C1
  have hC1 :
      B.hcomp (B.id₂ a2S) (yonedaCompNatBicat T z (T.comp₂ γ β) α x) =
      B.vcomp (B.hcomp (B.id₂ a2S) (B.assocHom rA lA b1S))
        (B.vcomp (B.hcomp (B.id₂ a2S) (B.hcomp (gpsComp2Split T (T.comp₂ γ β) (T.comp₂ α (T.id₂ x))) (B.id₂ b1S)))
          (B.hcomp (B.id₂ a2S) nat_gba)) := by
    dsimp only [yonedaCompNatBicat, nat_gba]
    simp only [B.interchange, B.id_vcomp]
    rfl
  rw [hC1]
  simp only [B.vcomp_assoc]
  -- Push `B.hcomp (B.id₂ a2S) nat_gba` to match RHS tail!
  -- On LHS: simplify `B.assocInv a2S rA (lA ∘ b1S) ∘ (id a2S ⋆ assocHom rA lA b1S)` using pentagon!
  have hPentA :
      B.vcomp (B.assocInv a2S rA (B.comp₁ lA b1S)) (B.hcomp (B.id₂ a2S) (B.assocHom rA lA b1S)) =
      B.vcomp (B.assocHom (B.comp₁ a2S rA) lA b1S)
        (B.vcomp (B.hcomp (B.assocInv a2S rA lA) (B.id₂ b1S))
          (B.assocInv a2S (B.comp₁ rA lA) b1S)) := by
    have hP := B.pentagon a2S rA lA b1S
    have h2 := congrArg (fun w => B.vcomp (B.assocInv a2S rA (B.comp₁ lA b1S))
      (B.vcomp w (B.vcomp (B.hcomp (B.assocInv a2S rA lA) (B.id₂ b1S))
        (B.assocInv a2S (B.comp₁ rA lA) b1S)))) hP
    simp only [B.vcomp_assoc] at h2
    rw [← B.vcomp_assoc (B.assocInv a2S rA (B.comp₁ lA b1S)) (B.assocHom a2S rA (B.comp₁ lA b1S)),
        B.assoc_inv_hom, B.id_vcomp,
        ← B.vcomp_assoc (B.hcomp (B.assocHom a2S rA lA) (B.id₂ b1S)),
        B.interchange, B.id_vcomp, B.assoc_hom_inv, B.hcomp_id, B.id_vcomp,
        B.assoc_hom_inv, B.vcomp_id] at h2
    exact h2
  rw [← B.vcomp_assoc (B.assocInv a2S rA (B.comp₁ lA b1S)), hPentA]
  simp only [B.vcomp_assoc]
  -- Naturality of `assocInv a2S _ b1S` on `gpsComp2Split`:
  rw [← B.vcomp_assoc (B.assocInv a2S (B.comp₁ rA lA) b1S),
      ← B.assocInv_natural (B.id₂ a2S) (gpsComp2Split T (T.comp₂ γ β) (T.comp₂ α (T.id₂ x))) (B.id₂ b1S),
      B.vcomp_assoc]
  -- Naturality of `assocHom _ lA b1S` on `ycn`:
  rw [← B.vcomp_assoc (B.hcomp ycn (B.id₂ (B.comp₁ lA b1S))),
      ← B.hcomp_id lA b1S,
      B.assoc_natural ycn (B.id₂ lA) (B.id₂ b1S),
      B.vcomp_assoc]
  -- Now move `assocHom c3 (c2 ∘ a1_2) (lA ∘ b1S) ∘ assocHom (c3 ∘ (c2 ∘ a1_2)) lA b1S` via pentagon!
  rw [← B.vcomp_assoc (B.assocHom c3 (B.comp₁ c2 a1_2) (B.comp₁ lA b1S)),
      ← B.pentagon c3 (B.comp₁ c2 a1_2) lA b1S]
  simp only [B.vcomp_assoc]
  -- Move `B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (lA ∘ b1S)) ∘ B.hcomp (B.id₂ c3) (B.assocHom (c2 ∘ a1_2) lA b1S)` via pentagon!
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 (B.comp₁ lA b1S))),
      B.interchange, B.id_vcomp, ← B.pentagon c2 a1_2 lA b1S]
  have hSpP2 :
      B.hcomp (B.id₂ c3)
        (B.vcomp (B.hcomp (B.id₂ c2) (B.assocHom a1_2 lA b1S))
          (B.vcomp (B.assocHom c2 (B.comp₁ a1_2 lA) b1S)
            (B.hcomp (B.assocHom c2 a1_2 lA) (B.id₂ b1S)))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom a1_2 lA b1S)))
        (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 (B.comp₁ a1_2 lA) b1S))
          (B.hcomp (B.id₂ c3) (B.hcomp (B.assocHom c2 a1_2 lA) (B.id₂ b1S)))) := by
    simp only [B.interchange, B.id_vcomp]
  rw [hSpP2]
  simp only [B.vcomp_assoc]
  -- Cancel `assocInv a1_2 lA b1S` with `assocHom a1_2 lA b1S` inside `C3`!
  have hC3_sp :
      B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2)
        (B.vcomp (B.assocHom c1 a1S b1S)
          (B.vcomp (B.hcomp nat_a (B.id₂ b1S))
            (B.assocInv a1_2 lA b1S)))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom c1 a1S b1S)))
        (B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp nat_a (B.id₂ b1S))))
          (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocInv a1_2 lA b1S)))) := by
    simp only [B.interchange, B.id_vcomp]
  rw [hC3_sp]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocInv a1_2 lA b1S))),
      B.interchange, B.id_vcomp, B.interchange, B.id_vcomp,
      B.assoc_inv_hom, B.hcomp_id, B.hcomp_id, B.id_vcomp]
  -- Now push `(id c3 ⋆ (id c2 ⋆ (nat_a ⋆ id b1S)))` past `id c3 ⋆ assocHom c2 (a1_2 ∘ lA) b1S` and `assocHom c3 _ b1S`!
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.hcomp nat_a (B.id₂ b1S)))),
      B.interchange, B.id_vcomp,
      B.assoc_natural (B.id₂ c2) nat_a (B.id₂ b1S),
      ← B.vcomp_assoc (B.hcomp (B.id₂ c3) _), B.interchange, B.id_vcomp]
  have hPushA3 :
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.hcomp (B.id₂ c2) nat_a) (B.id₂ b1S)))
        (B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.assocHom c2 a1_2 lA) (B.id₂ b1S)))
          (B.assocHom c3 (B.comp₁ (B.comp₁ c2 a1_2) lA) b1S)) =
      B.vcomp (B.assocHom c3 (B.comp₁ c2 (B.comp₁ c1 a1S)) b1S)
        (B.vcomp (B.hcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) nat_a)) (B.id₂ b1S))
          (B.hcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 a1_2 lA)) (B.id₂ b1S))) := by
    rw [B.assoc_natural (B.id₂ c3) (B.assocHom c2 a1_2 lA) (B.id₂ b1S),
        ← B.vcomp_assoc (B.hcomp (B.id₂ c3) _),
        B.assoc_natural (B.id₂ c3) (B.hcomp (B.id₂ c2) nat_a) (B.id₂ b1S),
        B.vcomp_assoc]
  have hSpA :
      B.hcomp (B.id₂ c3) (B.vcomp (B.hcomp (B.id₂ c2) (B.assocHom c1 a1S b1S))
        (B.vcomp (B.assocHom c2 (B.comp₁ c1 a1S) b1S)
          (B.hcomp (B.hcomp (B.id₂ c2) nat_a) (B.id₂ b1S)))) =
      B.vcomp (B.hcomp (B.id₂ c3) (B.hcomp (B.id₂ c2) (B.assocHom c1 a1S b1S)))
        (B.vcomp (B.hcomp (B.id₂ c3) (B.assocHom c2 (B.comp₁ c1 a1S) b1S))
          (B.hcomp (B.id₂ c3) (B.hcomp (B.hcomp (B.id₂ c2) nat_a) (B.id₂ b1S)))) := by
    simp only [B.interchange, B.id_vcomp]
  rw [hSpA]
  simp only [B.vcomp_assoc]
  rw [← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.assocHom c2 a1_2 lA) (B.id₂ b1S))),
      ← B.vcomp_assoc (B.hcomp (B.id₂ c3) (B.hcomp (B.hcomp (B.id₂ c2) nat_a) (B.id₂ b1S))),
      hPushA3]
  simp only [B.vcomp_assoc]
  -- Cancel the top 3 matching `assocHom` factors!
  congr 1; congr 1; congr 1
  -- Remaining goal is literally `hInnerW` followed by `(assocInv a2S _ b1S) ∘ (id a2S ⋆ nat_gba)`!
  have hWrap := congrArg (fun w => B.vcomp w
    (B.vcomp (B.assocInv a2S (T.comp₂ (T.comp₂ γ β) (T.comp₂ α (T.id₂ x))) b1S)
      (B.hcomp (B.id₂ a2S) nat_gba))) hInnerW
  simp only [B.vcomp_assoc] at hWrap
  exact hWrap

end TriDHTT
